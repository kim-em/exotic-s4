import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutBoundaryClass
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutEuler
import ExoticS4.External.DiffTopSurfaceCapping
import ExoticS4.Lib.HomotopySphere.MathlibRecognition
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
import TauCeti.Geometry.Manifold.Morse.CWModel.Puncture

/-! # Euler characteristic of a real-gap cut component

Capping its boundary circles raises the Euler characteristic by their
number. The capped oriented surface has Euler characteristic at most two
by singular homology (X 1489–1496).
-/

open Set Topology TauCeti Module
open scoped Manifold BigOperators
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem eulerChar_eq_of_surface_hasEulerCharacteristic {M E : Type} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [FiniteCWType M] (hE : finrank ℝ E = 2)
    {χ : ℤ} (hχ : HasEulerCharacteristic ℚ M χ) :
    eulerChar M = χ := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let A := AugmentedSingular.chain ℚ M
  have hV : ∀ i ≥ 4, A.Vanishes i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 2 := ⟨i - 2, by omega⟩
    exact AugmentedComplex.vanishes_iff.mpr
      ((HomotopySphere.isZero_singularHomology_iff ℚ M (j + 1)).mp
        (isZero_singularHomology_of_lt (M := M) (E := E)
          (ModuleCat.of ℚ ℚ) hE (by omega)))
  have h' : A.HasEulerCharacteristic (1 - χ) := hχ
  have hsum := AugmentedComplex.HasEulerCharacteristic.unique
    (AugmentedComplex.HasEulerCharacteristic.of_vanishing_above (n := 3) hV h'.finite) h'
  have hz (i : ℕ) (hv : A.Vanishes i) : finrank ℚ (A.H i) = 0 := by
    have := AugmentedComplex.vanishes_iff.mp hv
    exact Module.finrank_zero_of_subsingleton
  have hR (j : ℕ) :
      finrank ℚ (A.H (j + 2)) =
        finrank ℚ (ExoticS4.HomotopySphere.singularHomology ℚ M (j + 1)) :=
    (HomotopySphere.singularHomologyEquiv ℚ M (j + 1)).finrank_eq.symm
  have hs : A.partialEulerSum 3 = 1 - eulerChar M := by
    rw [eulerChar_eq_one_sub_finrank_add_finrank M ℚ hE]
    norm_num [AugmentedComplex.partialEulerSum,
      hz 0 AugmentedSingular.Suspension.vanishes_augmentation_of_nonempty,
      hz 1 AugmentedSingular.Paths.vanishes_reduced_zero, Finset.sum_range_succ, hR 0, hR 1]
    ring
  omega

private theorem drawingGapCutComponentCompact {n : ℕ}
    (v : ConnectedComponents (drawingGapCut n)) : CompactSpace (↥v.opens) := by
  let : CompactSpace (drawingGapCut n) := isCompact_iff_compactSpace.mp (isCompact_drawingGapCut n)
  exact isCompact_iff_compactSpace.mp v.isClopen_opens.1.isCompact

/-- The upper bound on the Euler characteristic of a connected cut component,
obtained by capping each of its boundary circles (X 1489–1496). -/
theorem drawingGapCutComponent_euler_le {n : ℕ} (v : ConnectedComponents (drawingGapCut n))
    {χ : ℤ} (hχ : HasEulerCharacteristic ℚ (drawingGapCutComponent v) χ) :
    χ ≤ 2 - (drawingGapCutSideCount v : ℤ) := by
  let := drawingGapCutComponentCompact v
  let o := (drawingGapCutOrientation n).restrict v.opens
  obtain ⟨M, _, _, _, _, _, _, P, hP, ⟨orientation⟩, ⟨retract⟩, ⟨centres⟩⟩ :=
    External.DiffTop.exists_cappedSurface (↥v.opens) o
  let := FiniteCWType.of_isManifold M 𝓘(ℝ, Fin 2 → ℝ)
  let := hP.finiteCWType_compl_of_isManifold 𝓘(ℝ, Fin 2 → ℝ)
  let U : TopologicalSpace.Opens M := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  let : ChartedSpace (Fin 2 → ℝ) ↥Pᶜ := inferInstanceAs (ChartedSpace (Fin 2 → ℝ) U)
  let := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) (↥v.opens)
  let : PathConnectedSpace (↥v.opens) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let : PathConnectedSpace ↥Pᶜ := retract.pathConnectedSpace
  have he := eulerChar_eq_of_surface_hasEulerCharacteristic (E := Fin 2 → ℝ)
    (by simp) (hχ.homotopyEquiv retract)
  have hc := eulerChar_compl_of_finite (E := Fin 2 → ℝ) hP
  rw [show finrank ℝ (Fin 2 → ℝ) = 2 by simp] at hc
  change eulerChar ↥Pᶜ = eulerChar M - (1 : ℤ) * P.ncard at hc
  have hb : P.ncard = drawingGapCutSideCount v := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (centres.trans (drawingGapCutComponentBoundaryLabels v))
  rw [orientation.eulerChar_eq_two_sub_finrank_singularHomology_one (by simp), hb, he] at hc
  omega

private theorem oppositeOrEqual_of_signed_sum_zero {n : ℕ} (e f : Pants.Edge n) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : a • cuffEndpointDifference e + b • cuffEndpointDifference f = 0) :
    e = f := by
  apply eq_of_cuffEndpointDifference_eq_or_eq_neg
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [one_zsmul, neg_one_zsmul] at h
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · exact Or.inl (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h))
  · exact Or.inl (sub_eq_zero.mp (by simpa only [sub_eq_add_neg, add_comm] using h)).symm
  · exact Or.inr (eq_neg_of_add_eq_zero_left (by simpa only [← neg_add, neg_eq_zero] using h))

private theorem no_single_cuff_component {n : ℕ} (v : ConnectedComponents (drawingGapCut n))
    (e : Pants.Edge n)
    (h : ∀ (f : Pants.Edge n) (side : Bool), drawingGapCutSideComponent f side = v ↔ f = e) :
    False := by
  have hstep (a b) (hab : drawingGapCutIncidence a b) : a = v ↔ b = v := by
    obtain ⟨f, rfl, rfl⟩ := hab
    exact (h f false).trans (h f true).symm
  have hpaths {a b} (hab : Relation.EqvGen drawingGapCutIncidence a b) : a = v ↔ b = v := by
    induction hab with
    | rel a b hab => exact hstep a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hall (w : ConnectedComponents (drawingGapCut n)) : w = v :=
    (hpaths (drawingGapCutIncidence_connected v w)).mp rfl
  have h₀ : (Sum.inl (0 : Fin 78) : Pants.Edge n) = e :=
    (h (.inl 0) false).mp (hall (drawingGapCutSideComponent (.inl 0) false))
  have h₁ : (Sum.inl (1 : Fin 78) : Pants.Edge n) = e :=
    (h (.inl 1) false).mp (hall (drawingGapCutSideComponent (.inl 1) false))
  exact (by decide : (0 : Fin 78) ≠ 1) (Sum.inl.inj (h₀.trans h₁.symm))

/-- Every cut component has at least three boundary circles. The signed
boundary relation excludes one cuff and excludes two distinct cuffs. Both
sides of a single cuff alone would give an isolated component
(X 1489–1496). -/
theorem drawingGapCutSideCount_ge_three {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) :
    3 ≤ drawingGapCutSideCount v := by
  classical
  let S := {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}
  let _ := Fintype.ofFinite S
  have hc : drawingGapCutSideCount v = Fintype.card S := Nat.card_eq_fintype_card
  rw [hc]
  by_contra! hcard
  have hpos : 0 < Fintype.card S := by
    obtain ⟨e, side, h⟩ := exists_drawingGapCutSideComponent v
    exact Fintype.card_pos_iff.mpr ⟨⟨⟨e, side⟩, h⟩⟩
  obtain ⟨a, ha, hz⟩ := drawingGapCutComponent_signed_boundary_relation v
  have hcases : Fintype.card S = 1 ∨ Fintype.card S = 2 := by omega
  rcases hcases with h₁ | h₂
  · let k := (Fintype.equivFinOfCardEq h₁).symm
    rw [← k.sum_comp] at hz
    simp only [Fin.sum_univ_one] at hz
    rcases ha (k 0) with h | h
    · exact cuffEndpointDifference_ne_zero _ (by simpa [h] using hz)
    · exact cuffEndpointDifference_ne_zero _ (by simpa [h] using hz)
  · let k := (Fintype.equivFinOfCardEq h₂).symm
    rw [← k.sum_comp] at hz
    simp only [Fin.sum_univ_two] at hz
    let e := (k 0).val.1
    have he : (k 1).val.1 = e := (oppositeOrEqual_of_signed_sum_zero
      (k 0).val.1 (k 1).val.1 _ _ (ha (k 0)) (ha (k 1)) hz).symm
    have hsides : (k 0).val.2 ≠ (k 1).val.2 := by
      intro hs
      exact (by decide : (0 : Fin 2) ≠ 1)
        (k.injective (Subtype.ext (Prod.ext he.symm hs)))
    apply no_single_cuff_component v e
    intro f side
    constructor
    · intro hf
      let p : S := ⟨(f, side), hf⟩
      obtain ⟨i, hp⟩ := k.surjective p
      fin_cases i
      · exact congrArg (fun s : S ↦ s.val.1) hp.symm
      · exact (congrArg (fun s : S ↦ s.val.1) hp.symm).trans he
    · rintro rfl
      have h0 := (k 0).property
      have h1 := (k 1).property
      change drawingGapCutSideComponent e (k 0).val.2 = v at h0
      rw [he] at h1
      cases h0s : (k 0).val.2 <;> cases h1s : (k 1).val.2 <;> cases side <;>
        simp_all

/-- The Euler sum and the lower bound of three boundary circles force each
component to have Euler characteristic minus one and exactly three boundary
circles (X 1489–1496). -/
theorem drawingGapCutComponent_pants_numbers {n : ℕ}
    (v : ConnectedComponents (drawingGapCut n)) :
    HasEulerCharacteristic ℚ (drawingGapCutComponent v) (-1) ∧
      drawingGapCutSideCount v = 3 := by
  classical
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  obtain ⟨χ, hχ, hsum⟩ := drawingGapCut_pantsCountSum n
  have hb (w : ConnectedComponents (drawingGapCut n)) := drawingGapCutSideCount_ge_three w
  have hbound (w : ConnectedComponents (drawingGapCut n)) :=
    drawingGapCutComponent_euler_le w (hχ w)
  have hn w : 0 ≤ 3 * (-χ w) - (drawingGapCutSideCount w : ℤ) := by
    specialize hb w
    specialize hbound w
    omega
  have hv := Finset.single_le_sum (fun w _ ↦ hn w) (Finset.mem_univ v)
  rw [hsum] at hv
  have hχv : χ v = -1 := by
    specialize hb v
    specialize hbound v
    omega
  exact ⟨hχv ▸ hχ v, by have := hn v; omega⟩

end ExoticS4.KnotBar.PlanarHandlebody
