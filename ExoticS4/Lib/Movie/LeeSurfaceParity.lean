module

public import ExoticS4.Lib.Movie.LeeGraft
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Geometry.Manifold.Morse.CWModel.Puncture
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Euler parity of Lee sheets from an oriented capping

The middle cup pairing on a closed oriented surface is alternating and
nondegenerate over the rationals. Comparing a sheet to the complement of
the cap centres then gives the Euler parity needed for the integer exponent
in Ren–Willis equation (12) (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open CategoryTheory Module Set TauCeti
open scoped ContDiff ContinuousMap Manifold Topology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (Fin 2 → ℝ) M] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M]

omit [ConnectedSpace M] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M] in
/-- The first rational Betti number of a closed oriented surface is even,
by its middle-dimensional cup pairing (F l.1294–1306; Ren–Willis equation (12)). -/
private theorem even_bettiNumber_one [FiniteCWType M] (o : HomologicalOrientation M (Fin 2 → ℝ) 2) :
    Even (bettiNumber ℚ M 1) := by
  have := finite_singularCohomology_of_finiteCWType M ℚ 1
  let B := (TopCat.of M).singularCupPairing ℚ (show 1 + 1 = 2 from rfl)
    (o.fundamentalClassOver (by simp) ℚ)
  have hAlt : B.IsAlt :=
    (TopCat.of M).isAlt_singularCupPairing ℚ (IsRegular.of_ne_zero two_ne_zero).left odd_one _ _
  have hnd : B.Nondegenerate :=
    o.nondegenerate_singularCupPairing_fundamentalClassOver (by simp) _
  rw [bettiNumber_def, ← (TopCat.of M).finrank_singularCohomology (k := ℚ) 1]
  exact LinearMap.BilinForm.IsAlt.even_finrank hAlt hnd

omit [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M] in
/-- The Euler characteristic of a closed connected oriented surface is even
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem even_eulerChar_capped [FiniteCWType M] (o : HomologicalOrientation M (Fin 2 → ℝ) 2) :
    Even (eulerChar M) := by
  rw [o.eulerChar_eq_two_sub_finrank_singularHomology_one (by simp), ← bettiNumber_def]
  exact even_two.sub ((Int.even_natCast _).mpr (even_bettiNumber_one o))

variable {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)

/-- Compare a sheet with its oriented capping minus the centres of the caps.
The punctures are in bijection with all incident boundary circles. The
orientation is on the closed capping, and the original sheet may have any
number of input balls and outgoing circles (F l.1294–1306). -/
theorem even_exponentNumerator_of_capping (out : LinkComponent L → Sheet F) (c : Sheet F)
    (o : HomologicalOrientation M (Fin 2 → ℝ) 2) {P : Set M} (hP : P.Finite)
    (sheet : {x : F.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ ↥Pᶜ)
    (points : P ≃ {z // out z = c} ⊕
      {z : (i : Fin F.n) × LinkComponent (F.link i) // inputSheet F z.1 z.2 = c}) :
    Even (-(sheetEuler F c) + (Nat.card {z // out z = c} : ℤ) -
      Nat.card {z : (i : Fin F.n) × LinkComponent (F.link i) // inputSheet F z.1 z.2 = c}) := by
  let := FiniteCWType.of_isManifold M 𝓘(ℝ, Fin 2 → ℝ)
  let := hP.finiteCWType_compl_of_isManifold 𝓘(ℝ, Fin 2 → ℝ)
  let O : TopologicalSpace.Opens M := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  let : ChartedSpace (Fin 2 → ℝ) ↥Pᶜ := inferInstanceAs (ChartedSpace (Fin 2 → ℝ) O)
  have hc := eulerChar_compl_of_finite (E := Fin 2 → ℝ) hP
  rw [show finrank ℝ (Fin 2 → ℝ) = 2 by simp] at hc
  change eulerChar ↥Pᶜ = eulerChar M - (1 : ℤ) * P.ncard at hc
  have he := eulerChar_eq_sum_range_finrank_singularHomology (E := Fin 2 → ℝ) (↥Pᶜ) ℚ
  simp only [finrank_fin_fun, ← bettiNumber_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, neg_one_sq, one_mul, neg_one_mul] at he
  have hsheet : sheetEuler F c = eulerChar ↥Pᶜ := by
    dsimp only [sheetEuler]
    rw [sheet.bettiNumber_eq ℚ 0, sheet.bettiNumber_eq ℚ 1, sheet.bettiNumber_eq ℚ 2, he]
    ring
  have := hP.to_subtype
  have : Finite {z // out z = c} :=
    Finite.of_injective (points.symm ∘ Sum.inl) (points.symm.injective.comp Sum.inl_injective)
  have : Finite {z : (i : Fin F.n) × LinkComponent (F.link i) // inputSheet F z.1 z.2 = c} :=
    Finite.of_injective (points.symm ∘ Sum.inr) (points.symm.injective.comp Sum.inr_injective)
  have hcard := Nat.card_congr points
  rw [Nat.card_sum, Nat.card_coe_set_eq] at hcard
  obtain ⟨d, hd⟩ := even_eulerChar_capped o
  rw [hsheet, hc]
  refine ⟨(Nat.card {z // out z = c} : ℤ) - d, ?_⟩
  omega


/-- The integer exponent numerator on every actual sheet is even, given only
the standard intrinsic capping theorem for compact oriented surfaces. The
compact cutoff and identification of cap centres with the incident circles
come from the original filling (F l.590–598, 1294–1306; Ren–Willis (12)). -/
theorem even_exponentNumerator_of_surfaceCapping (c : Sheet F)
    (cap : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
      [IsManifold (𝓡∂ 2) ∞ N], Manifold.Orientation (𝓡∂ 2) N (Fin 2) →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
        (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
        P.Finite ∧ Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
        Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N))) :
    Even (-(sheetEuler F c) + (Nat.card {z // (endRadius F).outputSheet z = c} : ℤ) -
      Nat.card {z : InputCircle F // inputSheet F z.1 z.2 = c}) := by
  obtain ⟨e, N, _, _, _, _, _, _, _, inside, ⟨o⟩, ⟨sheet⟩, ⟨edge⟩⟩ :=
    exists_compact_oriented_sheet F c
  obtain ⟨M, _, _, _, _, _, _, P, hP, ⟨orient⟩, ⟨retract⟩, ⟨centres⟩⟩ := cap N o
  have he : Function.Bijective edge.continuous.connectedComponentsMap :=
    edge.isQuotientMap.isCoinducing.connectedComponentsMap_bijective (fun x => by
      have hfibre : edge ⁻¹' {x} = {edge.symm x} := by
        ext y
        change edge y = x ↔ y = edge.symm x
        exact ⟨fun h => edge.injective (h.trans (edge.apply_symm_apply x).symm),
          fun h => (congrArg edge h).trans (edge.apply_symm_apply x)⟩
      rw [hfibre]
      exact isConnected_singleton)
  let mark := (centres.trans (Equiv.ofBijective _ he)).trans (coreBoundaryComponents e c inside)
  rw [← e.outputSheet_eq (endRadius F)]
  exact even_exponentNumerator_of_capping F e.outputSheet c orient hP (sheet.trans retract) mark

/-- A capped connected shell composes the geometric Lee operations along any
single circular seam. The two pieces may have genus and the target may have
any number of circles (F l.1294–1306; Ren–Willis equation (12)). -/
theorem operation_graft_connected_of_capping {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (hG : G.IsInUnitBall) (graft : B.IsSubstAlong i G D a)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (c : Sheet B)
    (o : HomologicalOrientation M (Fin 2 → ℝ) 2) {P : Set M} (hP : P.Finite)
    (sheet : {x : B.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ ↥Pᶜ)
    (points : P ≃ LinkComponent L ⊕ InputCircle B) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) := by
  let : ConnectedSpace (linkSupport (B.link i)) := seam.connectedSpace_iff.mpr inferInstance
  let : Unique (LinkComponent (B.link i)) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (seam.symm 1))
  let : Unique (Fin B.n) := ⟨⟨i⟩, fun j => Fin.ext (by omega)⟩
  have hin : Nat.card (InputCircle B) = 1 :=
    (Nat.card_congr (Equiv.uniqueSigma _ : InputCircle B ≃ LinkComponent (B.link i))).trans
      Nat.card_unique
  let out := (endRadius B).outputSheet
  let ext : {z // out z = c} ≃ LinkComponent L :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  let int : {z : InputCircle B // inputSheet B z.1 z.2 = c} ≃ InputCircle B :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  have parity := even_exponentNumerator_of_capping B out c o hP sheet
    (points.trans (Equiv.sumCongr ext.symm int.symm))
  rw [Nat.card_congr ext, Nat.card_congr int, hin] at parity
  exact operation_graft_connected_of_even hB hG graft seam c parity

end ExoticS4.Movie.LeeFilling
