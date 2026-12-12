/- Matching presentations of the resolved sweep RIII words, MWW lines 624–667. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientCoordinates
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormalCoefficients
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning

/-!
# Matching presentations of the signed sweep cubes

Follow each outgoing cut of the actual resolution to the next cut. The
interior arcs encountered in that order give the six subdivision cylinders
for each ordinary resolution. At the circle resolution the existing signed
delooping supplies the two shifted copies of the same matching.
-/

public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open Equiv CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

private def interiorPath (nextArc : Arcs → Arcs) : ℕ → Arcs → List Arcs
  | 0, _ => []
  | n + 1, p =>
    if (cutLabel p).isSome then [] else p :: interiorPath nextArc n (nextArc p)

private def cutPath (w : Bool) (x : SweepResolution) (c : Fin 3) : List Arcs :=
  interiorPath (next w x) 8 (next w x (cut c))

private def internalArcs (w : Bool) (x : SweepResolution) : List Arcs :=
  (labels.flatMap (cutPath w x)).reverse

private def insertionSites (w : Bool) (x : SweepResolution) : List (Fin 3) :=
  labels.flatMap fun c => List.replicate (cutPath w x c).length (matching w x c)

private theorem matching_bijective (w : Bool) (x : SweepResolution) :
    Function.Bijective (matching w x) := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private noncomputable def clipped (w : Bool) (x : SweepResolution) : Perm (Fin 3) :=
  Equiv.ofBijective (matching w x) (matching_bijective w x)

/-- The three-cut matching obtained by following the open arcs of a resolution. -/
noncomputable def matchingWeb (w : Bool) (x : SweepResolution) : Web (Fin 3) (Fin 3) :=
  ⟨clipped w x, Function.Embedding.refl _⟩

@[simp] theorem matchingWeb_next (w : Bool) (x : SweepResolution) (c : Fin 3) :
    (matchingWeb w x).next c = matching w x c := by rfl

private noncomputable def stages (w : Bool) (x : SweepResolution) :
    (m : ℕ) → Web (Fin 3) (NormalArcs m)
  | 0 => matchingWeb w x
  | m + 1 => (stages w x m).subdivide (normalOld m ((insertionSites w x)[m]?.getD 0))

private def arcMap (w : Bool) (x : SweepResolution) (p : NormalArcs 6) : Arcs :=
  let i := (normalCodeOf p).val
  if i < 6 then ((internalArcs w x)[i]?).getD (cut 0)
  else cut (Fin.ofNat 3 (i - 6))

private theorem arcMap_bijective (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) : Function.Bijective (arcMap w x) := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem arcMap_next (w : Bool) (x : SweepResolution) (p : NormalArcs 6)
    (hx : x ≠ circleResolution) :
    next w x (arcMap w x p) = arcMap w x ((stages w x 6).next p) := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem arcMap_out (w : Bool) (x : SweepResolution) (c : Fin 3)
    (hx : x ≠ circleResolution) :
    arcMap w x ((stages w x 6).out c) = cut c := by
  obtain ⟨⟨a, b⟩, d⟩ := x
  decide +revert

private noncomputable def arcEquiv (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) : NormalArcs 6 ≃ Arcs :=
  Equiv.ofBijective (arcMap w x) (arcMap_bijective w x hx)

private theorem matching_resolution (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) :
    resolution w x.1.1 x.1.2 x.2 = (stages w x 6).relabel (arcEquiv w x hx) := by
  apply Web.ext
  · ext p
    rw [resolution_next, Web.relabel_next]
    let e := arcEquiv w x hx
    have h := arcMap_next w x (e.symm p) hx
    change successor w x.1.1 x.1.2 x.2 (e (e.symm p)) =
      e ((stages w x 6).next (e.symm p)) at h
    simpa only [Equiv.apply_symm_apply] using h
  · exact Function.Embedding.ext fun c =>
      (cut_eq_out w x c).symm.trans (arcMap_out w x c hx).symm

/-- The split circle has the matching of the single outer turnback. -/
theorem matchingWeb_circle (w : Bool) :
    matchingWeb w circleResolution = smoothing w true := by
  apply Web.ext
  · apply Equiv.ext
    intro i
    decide +revert
  · rfl

section Cubes

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private noncomputable def stagesIso (w : Bool) (x : SweepResolution) (n : ℤ) : (m : ℕ) →
    (⟨Fin 3, matchingWeb w x, n⟩ : FoamCat P k (Fin 3)) ≅
      (⟨NormalArcs m, stages w x m, n⟩ : FoamCat P k (Fin 3))
  | 0 => Iso.refl _
  | m + 1 => stagesIso w x n m ≪≫
      FoamCat.subdivisionIso (⟨NormalArcs m, stages w x m, n⟩ : FoamCat P k (Fin 3))
        (normalOld m ((insertionSites w x)[m]?.getD 0))

/-- The matching determined by the actual six open-arc subdivisions is
isomorphic to the corresponding ordinary resolution by generated foam
cylinders (MWW lines 624–667, F lines 1272–1283). -/
noncomputable def matchingCylinder (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) (n : ℤ) :
    (⟨Fin 3, matchingWeb w x, n⟩ : FoamCat P k (Fin 3)) ≅
      (⟨Arcs, resolution w x.1.1 x.1.2 x.2, n⟩ : FoamCat P k (Fin 3)) :=
  stagesIso w x n 6 ≪≫
    (⟨NormalArcs 6, stages w x 6, n⟩ : FoamCat P k (Fin 3)).relabelIso (arcEquiv w x hx) ≪≫
    eqToIso (congrArg (fun W => (⟨Arcs, W, n⟩ : FoamCat P k (Fin 3)))
      (matching_resolution w x hx).symm)

private def stageColour (w : Bool) (x : SweepResolution) (σ : Fin 3 → Bool) :
    (m : ℕ) → NormalArcs m → Bool
  | 0 => σ
  | m + 1 =>
    let τ := stageColour w x σ m
    Web.extend (τ (normalOld m ((insertionSites w x)[m]?.getD 0))) τ

private theorem stageColour_adm (w : Bool) (x : SweepResolution) (σ : Fin 3 → Bool) (m : ℕ) :
    (stages w x m).Adm (stageColour w x σ m) := by
  induction m with
  | zero =>
    intro p hp
    exact (hp ⟨p, rfl⟩).elim
  | succ m ih =>
    exact (Web.subdivide_adm _ _ _).mpr ⟨ih, rfl⟩

private theorem stageColour_eq (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) (b : SweepResolution) (p : NormalArcs 6) :
    stageColour w x (bit b) 6 p = colour w x b false (arcMap w x p) := by
  obtain ⟨⟨a, b₁⟩, c⟩ := x
  obtain ⟨⟨d, e⟩, f⟩ := b
  decide +revert

private theorem stagesIso_hom_apply (w : Bool) (x : SweepResolution) (n : ℤ)
    (m : ℕ) (σ : Fin 3 → Bool) (τ : NormalArcs m → Bool) :
    (stagesIso (P := P) (k := k) w x n m).hom.val σ τ =
      Web.chi (τ = stageColour w x σ m) := by
  induction m with
  | zero =>
    rw [stagesIso, Iso.refl_hom, FoamCat.id_val]
    change (matchingWeb w x).proj σ τ = Web.chi (τ = σ)
    by_cases h : σ = τ
    · subst τ
      have ha : (matchingWeb w x).Adm σ := stageColour_adm w x σ 0
      rw [Web.proj_apply_self, Web.chi_pos ha, Web.chi_pos rfl]
    · rw [Web.proj_apply_ne _ h, Web.chi_neg (Ne.symm h)]
  | succ m ih =>
    rw [stagesIso, Iso.trans_hom, FoamCat.comp_val]
    change ((stagesIso w x n m).hom.val ⬝
      (stages w x m).insertMat (normalOld m ((insertionSites w x)[m]?.getD 0))) σ τ = _
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (stageColour w x σ m)]
    · rw [ih, Web.chi_pos rfl, one_mul]
      simp [Web.insertMat, stageColour, stageColour_adm]
    · intro b _ hb
      rw [ih, Web.chi_neg hb, zero_mul]
    · simp

private theorem comp_same_arcs_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, n⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) : (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The generated cylinder uses exactly the computed open-arc colour
extension, with coefficient one in each boundary colouring. -/
theorem matchingCylinder_hom_apply (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) (n : ℤ) (b : SweepResolution) (τ : Arcs → Bool) :
    (matchingCylinder (P := P) (k := k) w x hx n).hom.val (bit b) τ =
      Web.chi (τ = colour w x b false) := by
  unfold matchingCylinder
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, ← Category.assoc, comp_same_arcs_val]
  simp only [FoamCat.comp_val, FoamCat.relabelIso, FoamCat.homMk_val]
  rw [Web.mul_relabelMat_apply, stagesIso_hom_apply]
  change (Web.chi (τ ∘ arcEquiv w x hx = stageColour w x (bit b) 6) : R) *
    Web.chi ((stages w x 6).Adm (τ ∘ arcEquiv w x hx)) = Web.chi (τ = colour w x b false)
  by_cases h : τ ∘ arcEquiv w x hx = stageColour w x (bit b) 6
  · rw [Web.chi_pos h, h, Web.chi_pos (stageColour_adm w x (bit b) 6), one_mul]
    apply (Web.chi_pos _).symm
    apply (arcEquiv w x hx).surjective.injective_comp_right
    exact h.trans (funext (stageColour_eq w x hx b))
  · rw [Web.chi_neg h, zero_mul]
    apply (Web.chi_neg _).symm
    rintro rfl
    exact h (funext (stageColour_eq w x hx b)).symm

private theorem colour_independent (w : Bool) (x b : SweepResolution) (c d : Bool)
    (p : Arcs) (hx : x ≠ circleResolution) : colour w x b c p = colour w x b d p := by
  obtain ⟨⟨a, b₁⟩, x₃⟩ := x
  obtain ⟨⟨b₁', b₂⟩, b₃⟩ := b
  decide +revert

private theorem boundaryBits_of_out (w : Bool) (x b : SweepResolution) (τ : Arcs → Bool)
    (h : (resolution w x.1.1 x.1.2 x.2).bdOut τ = bit b) : boundaryBits τ = b := by
  have hc (c : Fin 3) : bit (boundaryBits τ) c = bit b c :=
    (bit_boundaryBits τ c).trans ((congrArg τ (cut_eq_out w x c)).trans (congrFun h c))
  have hinj : Function.Injective bit := by
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ he
    exact Prod.ext (Prod.ext (congrFun he 0) (congrFun he 1)) (congrFun he 2)
  exact hinj (funext hc)

private theorem matchingCylinder_mul_hom (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) (n : ℤ) {I : Type} (M : Matrix (Arcs → Bool) I R)
    (b : SweepResolution) (i : I) :
    ((matchingCylinder (P := P) (k := k) w x hx n).hom.val ⬝ M) (bit b) i =
      M (colour w x b false) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (colour w x b false)]
  · rw [matchingCylinder_hom_apply, Web.chi_pos rfl, one_mul]
  · intro τ _ ht
    rw [matchingCylinder_hom_apply, Web.chi_neg ht, zero_mul]
  · simp

/-- The inverse cylinder projects to the prescribed boundary colour with
coefficient one on its unique admissible extension. -/
theorem matchingCylinder_inv_apply (w : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) (n : ℤ) (b : SweepResolution) (τ : Arcs → Bool) :
    (matchingCylinder (P := P) (k := k) w x hx n).inv.val τ (bit b) =
      Web.chi (τ = colour w x b false) := by
  let e := matchingCylinder (P := P) (k := k) w x hx n
  by_cases h : τ = colour w x b false
  · rw [h, Web.chi_pos rfl,
      ← matchingCylinder_mul_hom (P := P) (k := k) w x hx n e.inv.val b (bit b)]
    change (e.hom.val ⬝ e.inv.val) (bit b) (bit b) = 1
    rw [← FoamCat.comp_val, e.hom_inv_id, FoamCat.id_val, Web.proj_apply_self]
    exact Web.chi_pos (stageColour_adm w x (bit b) 0)
  · rw [Web.chi_neg h]
    by_contra hn
    have hs := e.inv.property.supported τ (bit b) hn
    have hb := boundaryBits_of_out w x b τ hs.2.2.1
    apply h
    have he := colour_of_adm w x τ hs.1
    rw [hb] at he
    exact he.trans (funext fun p => colour_independent w x b _ _ p hx)

/-- After conjugating a foam by the matching cylinders, its eight diagonal
coefficients are exactly its original finite-colour readings. -/
theorem matchingCylinder_transport_apply (w v : Bool) (x y : SweepResolution)
    (hx : x ≠ circleResolution) (hy : y ≠ circleResolution) (n m : ℤ) (b : SweepResolution)
    (f : (⟨Arcs, resolution w x.1.1 x.1.2 x.2, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Arcs, resolution v y.1.1 y.1.2 y.2, m⟩ : FoamCat P k (Fin 3))) :
    ((matchingCylinder w x hx n).hom ≫ f ≫
      (matchingCylinder v y hy m).inv).val (bit b) (bit b) =
      f.val (colour w x b false) (colour v y b false) := by
  rw [FoamCat.comp_val, FoamCat.comp_val]
  let e := matchingCylinder (P := P) (k := k) w x hx n
  let d := matchingCylinder (P := P) (k := k) v y hy m
  change (e.hom.val ⬝ (f.val ⬝ d.inv.val)) (bit b) (bit b) = _
  rw [matchingCylinder_mul_hom (P := P) (k := k) w x hx n (f.val ⬝ d.inv.val) b (bit b)]
  rw [Matrix.mul_apply, Finset.sum_eq_single (colour v y b false)]
  · rw [matchingCylinder_inv_apply, Web.chi_pos rfl, mul_one]
  · intro τ _ ht
    rw [matchingCylinder_inv_apply, Web.chi_neg ht, mul_zero]
  · simp

private theorem ordinary_mem (x : SweepResolution) :
    (⟨x, .ordinary⟩ : State) ∈ states → x ≠ circleResolution := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem high_mem (x : SweepResolution) :
    (⟨x, .high⟩ : State) ∈ states → x = circleResolution := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem low_mem (x : SweepResolution) :
    (⟨x, .low⟩ : State) ∈ states → x = circleResolution := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem circle_index (w p q r : Bool) :
    sweepResolutionIndex (P := P) (k := k) w p q r circleResolution =
      signedCircleIndex w p q r := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem ordinary_ne (w p q r : Bool) (x : SweepResolution)
    (hx : x ≠ circleResolution) :
    sweepResolutionIndex (P := P) (k := k) w p q r x ≠ signedCircleIndex w p q r := by
  rw [← circle_index]
  exact (sweepResolutionIndex_bijective w p q r).injective.ne hx

/-- The named index of each finite state in the actual signed delooped cube. -/
noncomputable def stateIndex (w p q r : Bool) :
    {x : State // x ∈ states} → (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι
  | ⟨⟨x, .ordinary⟩, hx⟩ =>
      signedPlainIndex w p q r (sweepResolutionIndex w p q r x)
        (ordinary_ne w p q r x (ordinary_mem x hx))
  | ⟨⟨_, .high⟩, _⟩ => signedSplitCircleIndex w p q r false
  | ⟨⟨_, .low⟩, _⟩ => signedSplitCircleIndex w p q r true

private theorem stateIndex_first (w p q r : Bool) (s : {x : State // x ∈ states}) :
    (stateIndex (P := P) (k := k) w p q r s).1 =
      sweepResolutionIndex w p q r s.val.resolution := by
  obtain ⟨⟨x, sh⟩, h⟩ := s
  cases sh with
  | ordinary => rfl
  | high =>
    cases high_mem x h
    exact (circle_index w p q r).symm
  | low =>
    cases low_mem x h
    exact (circle_index w p q r).symm

private theorem stateIndex_injective (w p q r : Bool) :
    Function.Injective (stateIndex (P := P) (k := k) w p q r) := by
  intro a b h
  have hab : a.val.resolution = b.val.resolution :=
    (sweepResolutionIndex_bijective w p q r).injective
      ((stateIndex_first w p q r a).symm.trans
        ((congrArg Sigma.fst h).trans (stateIndex_first w p q r b)))
  obtain ⟨⟨x, sx⟩, hx⟩ := a
  obtain ⟨⟨y, sy⟩, hy⟩ := b
  change x = y at hab
  subst y
  cases sx <;> cases sy
  · rfl
  · exact (ordinary_mem x hx (high_mem x hy)).elim
  · exact (ordinary_mem x hx (low_mem x hy)).elim
  · exact (ordinary_mem x hy (high_mem x hx)).elim
  · rfl
  · exact (Bool.false_ne_true (signedSplitCircleIndex_injective w p q r h)).elim
  · exact (ordinary_mem x hy (low_mem x hx)).elim
  · exact (Bool.false_ne_true (signedSplitCircleIndex_injective w p q r h).symm).elim
  · rfl

private theorem states_length : states.length = 9 := by decide

private theorem states_nodup : states.Nodup := by decide

/-- Enumeration of the resolved states by the nine positions in the finite list. -/
noncomputable def stateListEquiv : Fin 9 ≃ {x : State // x ∈ states} :=
  Equiv.ofBijective
    (fun j => ⟨states.get (j.cast states_length.symm), List.get_mem _ _⟩) (by
      constructor
      · intro i j h
        exact Fin.cast_injective _ (states_nodup.get_inj_iff.mp (congrArg Subtype.val h))
      · intro ⟨a, ha⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
        exact ⟨j.cast states_length, rfl⟩)

/-- The nine finite states exhaust the summands of the actual delooped cube. -/
noncomputable def stateIndexEquiv (w p q r : Bool) :
    {x : State // x ∈ states} ≃ (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι := by
  let f := stateIndex (P := P) (k := k) w p q r
  letI : Fintype {x : State // x ∈ states} := Fintype.ofEquiv _ stateListEquiv
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  exact ⟨stateIndex_injective w p q r, (Fintype.card_congr stateListEquiv.symm).trans
    ((Fintype.card_fin 9).trans (signedDelooped_card w p q r).symm)⟩

private theorem circle_degree (p q r : Bool) :
    degree ((p, q), r) circleResolution = signedCircleShift p r := by
  decide +revert

private theorem resolved_degree (w p q r : Bool) (x : SweepResolution) :
    (signedWord (P := P) (k := k) w p q r).complex.deg (sweepResolutionIndex w p q r x) =
      degree ((p, q), r) x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  exact signedIndex_deg w p q r _ _ _

/-- The physical degree of each named summand agrees with the cube degree. -/
theorem stateIndex_deg (w p q r : Bool) (s : {x : State // x ∈ states}) :
    (signedDeloopedComplex (P := P) (k := k) w p q r).deg (stateIndex w p q r s) =
      degree ((p, q), r) s.val.resolution := by
  obtain ⟨⟨x, sh⟩, h⟩ := s
  cases sh with
  | ordinary => exact resolved_degree w p q r x
  | high =>
    cases high_mem x h
    change (signedWord (P := P) (k := k) w p q r).complex.deg (signedCircleIndex w p q r) =
      degree ((p, q), r) circleResolution
    rw [← circle_index]
    exact resolved_degree w p q r circleResolution
  | low =>
    cases low_mem x h
    change (signedWord (P := P) (k := k) w p q r).complex.deg (signedCircleIndex w p q r) =
      degree ((p, q), r) circleResolution
    rw [← circle_index]
    exact resolved_degree w p q r circleResolution

/-- Generated subdivision cylinders put every summand of the actual signed
delooped cube in the three-cut matching presentation, including both shifts
of the circle (MWW lines 624–667). -/
noncomputable def stateMatchingIso (w p q r : Bool) (s : {x : State // x ∈ states}) :
    (⟨Fin 3, matchingWeb w s.val.resolution,
      degree ((p, q), r) s.val.resolution + s.val.shift.degree⟩ : FoamCat P k (Fin 3)) ≅
    (signedDeloopedComplex (P := P) (k := k) w p q r).X.X (stateIndex w p q r s) := by
  obtain ⟨⟨x, sh⟩, h⟩ := s
  cases sh with
  | ordinary =>
    let i := sweepResolutionIndex (P := P) (k := k) w p q r x
    let hn := ordinary_ne (P := P) (k := k) w p q r x (ordinary_mem x h)
    have ho := (object_cast (signedDeloopedVertex_plain w p q r i hn) PUnit.unit).trans
      (sweepResolutionIndex_obj (P := P) (k := k) w p q r x)
    rw [resolved_degree] at ho
    exact eqToIso (by simp [CircleShift.degree]) ≪≫ matchingCylinder w x (ordinary_mem x h) _ ≪≫
      eqToIso ho.symm
  | high =>
    cases high_mem x h
    have ho := object_cast (signedDeloopedVertex_circle (P := P) (k := k) w p q r) false
    refine eqToIso ?_ ≪≫ eqToIso ho.symm
    change (⟨Fin 3, matchingWeb w circleResolution, degree ((p, q), r) circleResolution + 1⟩ :
      FoamCat P k (Fin 3)) = ⟨Fin 3, smoothing w true, signedCircleShift p r + 1⟩
    rw [circle_degree,
      show matchingWeb w circleResolution = smoothing w true from matchingWeb_circle w]
  | low =>
    cases low_mem x h
    have ho := object_cast (signedDeloopedVertex_circle (P := P) (k := k) w p q r) true
    refine eqToIso ?_ ≪≫ eqToIso ho.symm
    change (⟨Fin 3, matchingWeb w circleResolution, degree ((p, q), r) circleResolution + (-1)⟩ :
      FoamCat P k (Fin 3)) = ⟨Fin 3, smoothing w true, signedCircleShift p r + (-1)⟩
    rw [circle_degree,
      show matchingWeb w circleResolution = smoothing w true from matchingWeb_circle w]

/-- The finite set of physical smoothing and circle-shift labels. -/
abbrev ResolvedState := {x : State // x ∈ states}

noncomputable instance : Fintype ResolvedState := by exact Fintype.ofEquiv _ stateListEquiv

private noncomputable def namedDelooped (w p q r : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.reindex (signedDeloopedComplex w p q r) ResolvedState (stateIndexEquiv w p q r)

private noncomputable def matchingFamily (w p q r : Bool) (s : ResolvedState) :
    Mat_ (FoamCat P k (Fin 3)) :=
  (Mat_.embedding _).obj ⟨Fin 3, matchingWeb w s.val.resolution,
    degree ((p, q), r) s.val.resolution + s.val.shift.degree⟩

private noncomputable def matchingFamilyIso (w p q r : Bool) (s : ResolvedState) :
    (Mat_.embedding (FoamCat P k (Fin 3))).obj ((namedDelooped w p q r).X.X s) ≅
      matchingFamily w p q r s :=
  (Mat_.embedding _).mapIso (stateMatchingIso w p q r s).symm

/-- The actual signed cube expressed using its nine three-cut matchings. The
differential is transported by the existing circle splitting and the
generated subdivision cylinders. -/
noncomputable def matchingCx (w p q r : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.reindex (Cx.expand (namedDelooped w p q r)
    (matchingFamily w p q r) (matchingFamilyIso w p q r))
    ResolvedState (Equiv.sigmaPUnit ResolvedState).symm

/-- An entry of the actual differential between named matching objects. -/
noncomputable def matchingDifferential (w p q r : Bool) (i j : ResolvedState) :
    (⟨Fin 3, matchingWeb w i.val.resolution,
      degree ((p, q), r) i.val.resolution + i.val.shift.degree⟩ : FoamCat P k (Fin 3)) ⟶
    (⟨Fin 3, matchingWeb w j.val.resolution,
      degree ((p, q), r) j.val.resolution + j.val.shift.degree⟩ : FoamCat P k (Fin 3)) :=
  (matchingCx w p q r).d i j

/-- The differential in matching coordinates is the original signed matrix
between the matching cylinders for the two resolutions. -/
theorem matchingDifferential_eq (w p q r : Bool) (i j : ResolvedState) :
    matchingDifferential (P := P) (k := k) w p q r i j =
      (stateMatchingIso w p q r i).hom ≫
        (signedDeloopedComplex w p q r).d (stateIndex w p q r i) (stateIndex w p q r j) ≫
          (stateMatchingIso w p q r j).inv := by
  exact Cx.expand_d_apply
    (namedDelooped w p q r) (matchingFamily w p q r) (matchingFamilyIso w p q r)
    ⟨i, PUnit.unit⟩ ⟨j, PUnit.unit⟩

/-- The generated chain isomorphism from the nine matchings to the original
signed cube. -/
noncomputable def matchingCxIso (w p q r : Bool) :
    matchingCx w p q r ≅ (signedWord (P := P) (k := k) w p q r).complex := by
  let K := namedDelooped (P := P) (k := k) w p q r
  let Y := matchingFamily (P := P) (k := k) w p q r
  let e := matchingFamilyIso (P := P) (k := k) w p q r
  exact Cx.reindexIso (Cx.expand K Y e) ResolvedState (Equiv.sigmaPUnit ResolvedState).symm ≪≫
    (Cx.expandIso K Y e).symm ≪≫
    Cx.reindexIso (signedDeloopedComplex w p q r) ResolvedState (stateIndexEquiv w p q r) ≪≫
    (signedDeloopIso w p q r).symm

/-- Transport an actual RIII candidate to the matching cubes by the same
chain isomorphisms on both sides. -/
noncomputable def matchingMap (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) :
    matchingCx (P := P) (k := k) false s s r ⟶ matchingCx true r s s :=
  (matchingCxIso (P := P) (k := k) false s s r).hom ≫ F ≫ (matchingCxIso true r s s).inv

/-- The relative permutation of the two three-cut matchings. -/
noncomputable def matchingRelative (x y : State) : Perm (Fin 3) :=
  (matchingWeb true y.resolution).next * (matchingWeb false x.resolution).next⁻¹

private theorem matching_find (w : Bool) (x : SweepResolution) (c : Fin 3) :
    matching w x ((labels.find? fun j => matching w x j == c).getD c) = c := by
  obtain ⟨⟨a, b⟩, d⟩ := x
  decide +revert

/-- Following the actual cuts computes the relative permutation used for
both support and grading of matching arrows. -/
theorem matchingRelative_apply (x y : State) (c : Fin 3) :
    matchingRelative x y c = relative x y c := by
  unfold matchingRelative relative
  rw [Perm.mul_apply]
  apply congrArg ((matchingWeb true y.resolution).next : Fin 3 → Fin 3)
  apply (matchingWeb false x.resolution).next.injective
  rw [show (matchingWeb false x.resolution).next ((matchingWeb false x.resolution).next⁻¹ c) =
    c from (matchingWeb false x.resolution).next.apply_symm_apply c]
  rw [matchingWeb_next, matching_find]

/-- Taking a step along a relative cycle preserves its computed representative. -/
theorem representative_step (x y : State) (c : Fin 3) :
    representative x y (relative x y c) = representative x y c := by
  obtain ⟨⟨⟨a, b⟩, c₁⟩, hx⟩ := x
  obtain ⟨⟨⟨d, e⟩, f⟩, hy⟩ := y
  change representative ⟨((a, b), c₁), .ordinary⟩ ⟨((d, e), f), .ordinary⟩
      (relative ⟨((a, b), c₁), .ordinary⟩ ⟨((d, e), f), .ordinary⟩ c) = _
  change _ = representative ⟨((a, b), c₁), .ordinary⟩ ⟨((d, e), f), .ordinary⟩ c
  clear hx hy
  decide +revert

/-- A cut and its computed representative lie on the same relative cycle. -/
theorem representative_cycle (x y : State) (c : Fin 3) :
    (matchingRelative x y).SameCycle c (representative x y c) := by
  have ht : representative x y c = c ∨ representative x y c = relative x y c ∨
      representative x y c = relative x y (relative x y c) := by
    unfold representative
    rcases min_choice c (min (relative x y c) (relative x y (relative x y c))) with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr (min_choice _ _)
  rcases ht with h | h | h
  · exact h.symm.sameCycle _
  · exact ⟨1, by rw [zpow_one, matchingRelative_apply, h]⟩
  · exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply,
      matchingRelative_apply, matchingRelative_apply, h]⟩

private theorem representative_invariant (x y : State) {c d : Fin 3}
    (h : (matchingRelative x y).SameCycle c d) :
    representative x y c = representative x y d := by
  obtain ⟨n, rfl⟩ := h
  have step (i : Fin 3) : representative x y (matchingRelative x y i) = representative x y i :=
    (congrArg (representative x y) (matchingRelative_apply x y i)).trans
      (representative_step x y i)
  have back (i : Fin 3) :
      representative x y ((matchingRelative x y)⁻¹ i) = representative x y i := by
    have hi := step ((matchingRelative x y).symm i)
    rw [Equiv.apply_symm_apply] at hi
    exact hi.symm
  refine Int.induction_on n ?_ ?_ ?_
  · simp
  · intro j ih
    rw [show (j : ℤ) + 1 = 1 + j from add_comm _ _, zpow_one_add, Perm.mul_apply, step]
    exact ih
  · intro j ih
    rw [show -(j : ℤ) - 1 = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
      Perm.mul_apply, back]
    exact ih

/-- The finite representative of each relative cycle is its least outgoing
label. This identifies the representatives used in the coefficient calculation
with the actual same-cycle quotient of the matching permutation. -/
noncomputable def matchingCycleEquiv (x y : State) :
    Quotient (Perm.SameCycle.setoid (matchingRelative x y)) ≃
      {c : Fin 3 // representative x y c = c} where
  toFun := Quotient.lift
    (fun c => ⟨representative x y c,
      (representative_invariant x y (representative_cycle x y c)).symm⟩)
    (fun _ _ h => Subtype.ext (representative_invariant x y h))
  invFun := fun c => Quotient.mk _ c.val
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ c => exact Quotient.sound (representative_cycle x y c).symm
  right_inv c := Subtype.ext c.property

/-- The inverse sends a representative cut to its class in the relative cycle quotient. -/
theorem matchingCycleEquiv_symm_apply (x y : State)
    (c : {c : Fin 3 // representative x y c = c}) :
    (matchingCycleEquiv x y).symm c = Quotient.mk _ c.val := by rfl

private theorem representative_card (x y : State) :
    Fintype.card {c : Fin 3 // representative x y c = c} = (cycles x y).length := by
  obtain ⟨⟨⟨a, b⟩, c⟩, hx⟩ := x
  obtain ⟨⟨⟨d, e⟩, f⟩, hy⟩ := y
  change Fintype.card {i : Fin 3 // representative ⟨((a, b), c), .ordinary⟩
    ⟨((d, e), f), .ordinary⟩ i = i} =
    (cycles ⟨((a, b), c), .ordinary⟩ ⟨((d, e), f), .ordinary⟩).length
  clear hx hy
  decide +revert

/-- The finite cycle count is precisely the cycle count in the grading of the
matching Hom lattice (F lines 1206–1211). -/
theorem matchingCycles_card (x y : State) :
    Nat.card (Quotient (Perm.SameCycle.setoid (matchingRelative x y))) = (cycles x y).length :=
  (Nat.card_congr (matchingCycleEquiv x y)).trans
    (Nat.card_eq_fintype_card.trans (representative_card x y))

end Cubes

section Entries

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The same matching as an object of the arc model, whose convention uses
the inverse of the successor on fully cut arcs. -/
noncomputable def matchingArc (w : Bool) (x : State) : Arc P k (Fin 3) :=
  ⟨(matchingWeb w x.resolution).next⁻¹⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The web of a matching as an object of the arc model. -/
theorem matchingWeb_obj (w : Bool) (x : SweepResolution) (n : ℤ) :
    MatchingModel.obj P (⟨(matchingWeb w x).next⁻¹⟩ : Arc P k (Fin 3)) n =
      ⟨Fin 3, matchingWeb w x, n⟩ := by
  simp only [MatchingModel.obj, MatchingModel.web, inv_inv]
  rfl

/-- The quantum shift on the matching summand, including the split circle. -/
def matchingShift (p q r : Bool) (x : State) : ℤ :=
  degree ((p, q), r) x.resolution + x.shift.degree

private theorem matchingCx_obj (w p q r : Bool) (i : ResolvedState) :
    (matchingCx (P := P) (k := k) w p q r).X.X i =
      MatchingModel.obj P (matchingArc (P := P) (k := k) w i.val) (matchingShift p q r i.val) := by
  change (⟨Fin 3, matchingWeb w i.val.resolution, matchingShift p q r i.val⟩ :
    FoamCat P k (Fin 3)) = _
  simp only [MatchingModel.obj, matchingArc, MatchingModel.web, inv_inv]
  rfl

/-- Read one component of an actual RIII candidate as a matching foam in the
quantum shifts of its source and target states. -/
noncomputable def matchingEntry (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j : ResolvedState) :
    MatchingModel.obj P (matchingArc (P := P) (k := k) false i.val) (matchingShift s s r i.val) ⟶
      MatchingModel.obj P (matchingArc (P := P) (k := k) true j.val) (matchingShift r s s j.val) :=
  eqToHom (matchingCx_obj (P := P) (k := k) false s s r i).symm ≫
    (matchingMap s r F).f i j ≫ eqToHom (matchingCx_obj true r s s j)

private theorem matchingMinimum {a b : Arc P k (Fin 3)} {n m : ℤ}
    (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P b m)
    (hq : m - n = 3 - (TauCeti.orbitCount (b.perm⁻¹ * a.perm) : ℤ)) :
    ∃ c : k, f.val = c • Matrix.diagonal (P.theta * P.lam (b.perm⁻¹ * a.perm)) := by
  have hd := MatchingModel.decode_mem_arcDegree P a b (m - n) f.property
  rw [← MatchingModel.closedDegree_eq_arcDegree, hq] at hd
  have hn : (-(Fintype.card (Fin 3) : ℤ) +
      (3 - (TauCeti.orbitCount (b.perm⁻¹ * a.perm) : ℤ))) =
      -(TauCeti.orbitCount (b.perm⁻¹ * a.perm) : ℤ) := by
    simp
    omega
  rw [hn, P.closedDegree_low_eq_span] at hd
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hd
  refine ⟨c, ?_⟩
  calc
    f.val = MatchingModel.encode (k := k) P (MatchingModel.decode (k := k) P f.val) :=
      (MatchingModel.encode_decode P f.property.supported).symm
    _ = MatchingModel.encode (k := k) P (c • P.lam (b.perm⁻¹ * a.perm)) :=
      congrArg (MatchingModel.encode (k := k) P) hc.symm
    _ = c • Matrix.diagonal (P.theta * P.lam (b.perm⁻¹ * a.perm)) := by
      rw [map_smul, MatchingModel.encode_apply]

/-- At the minimum matching degree the actual candidate entry has only an
undotted generator, with an integral scalar. The degree test is exactly
the finite relative cycle count used in the coefficient calculation. -/
theorem matchingEntry_minimum (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j : ResolvedState)
    (hq : matchingShift r s s j.val - matchingShift s s r i.val =
      3 - ((cycles i.val j.val).length : ℤ)) :
    ∃ c : k, (matchingEntry s r F i j).val =
      c • Matrix.diagonal (P.theta * P.lam (matchingRelative i.val j.val)) := by
  apply matchingMinimum (matchingEntry s r F i j)
  change _ = 3 - (TauCeti.orbitCount (matchingRelative i.val j.val) : ℤ)
  simpa only [TauCeti.orbitCount_def, matchingCycles_card] using hq

private def checkUndotted (s r : Bool) : Bool :=
  states.all fun x => states.all fun y =>
    if degree ((s, s), r) x.resolution = degree ((r, s), s) y.resolution ∧
        external false ((s, s), r) x.resolution ≤ external true ((r, s), s) y.resolution then
      y.shift.degree - x.shift.degree != 3 - ((cycles x y).length : ℤ) + 2
    else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Check the nine-by-nine degree pairs for each crossing sign arrangement.
private theorem checkUndotted_true (s r : Bool) : checkUndotted s r = true := by
  cases s <;> cases r <;> decide +kernel

private theorem not_one_dot (s r : Bool) (i j : ResolvedState)
    (hd : degree ((s, s), r) i.val.resolution = degree ((r, s), s) j.val.resolution)
    (hfil : external false ((s, s), r) i.val.resolution ≤
      external true ((r, s), s) j.val.resolution) :
    j.val.shift.degree - i.val.shift.degree ≠ 3 - ((cycles i.val j.val).length : ℤ) + 2 := by
  have hi := List.all_eq_true.mp (checkUndotted_true s r) i.val i.property
  have hj := List.all_eq_true.mp hi j.val j.property
  rw [ite_eq_left ⟨hd, hfil⟩] at hj
  exact bne_iff_ne.mp hj

private theorem matchingDegree_absent {a b : Arc P k (Fin 3)} {n m : ℤ}
    (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P b m)
    (hq : ∀ t : ℕ, m - n ≠
      3 - (TauCeti.orbitCount (b.perm⁻¹ * a.perm) : ℤ) + 2 * t) : f.val = 0 := by
  classical
  have hd := MatchingModel.decode_mem_arcDegree P a b (m - n) f.property
  have hbot : MatchingModel.arcDegree P a b (m - n) = ⊥ := by
    apply le_antisymm _ bot_le
    unfold MatchingModel.arcDegree
    apply iSup_le
    intro t
    have hqt := hq t
    simp only [TauCeti.orbitCount_def, Nat.card_eq_fintype_card] at hqt
    rw [Fintype.card_fin, Nat.cast_ofNat, ite_eq_right hqt]
  rw [hbot, Submodule.mem_bot] at hd
  calc
    f.val = MatchingModel.encode (k := k) P (MatchingModel.decode (k := k) P f.val) :=
      (MatchingModel.encode_decode P f.property.supported).symm
    _ = MatchingModel.encode (k := k) P 0 := congrArg (MatchingModel.encode (k := k) P) hd
    _ = 0 := map_zero _

private theorem shift_bounds (s : CircleShift) : -1 ≤ s.degree ∧ s.degree ≤ 1 := by
  cases s <;> decide

/-- In a homological-degree-zero position allowed by the external filtration,
the actual matching coefficient is either an undotted scalar or zero,
exactly as selected by the finite quantum-degree check. -/
theorem matchingEntry_shape (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j : ResolvedState)
    (hd : degree ((s, s), r) i.val.resolution = degree ((r, s), s) j.val.resolution)
    (hfil : external false ((s, s), r) i.val.resolution ≤
      external true ((r, s), s) j.val.resolution) :
    ∃ c : k, (matchingEntry s r F i j).val =
      if j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
      then c • Matrix.diagonal (P.theta * P.lam (matchingRelative i.val j.val))
      else 0 := by
  have hshift : matchingShift r s s j.val - matchingShift s s r i.val =
      j.val.shift.degree - i.val.shift.degree := by
    simp only [matchingShift, hd]
    omega
  by_cases h : j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
  · obtain ⟨c, hc⟩ := matchingEntry_minimum s r F i j (hshift.trans h)
    exact ⟨c, hc.trans (ite_eq_left h).symm⟩
  · refine ⟨0, (matchingDegree_absent (matchingEntry s r F i j) ?_).trans
      (ite_eq_right h).symm⟩
    intro t
    change matchingShift r s s j.val - matchingShift s s r i.val ≠
      3 - (TauCeti.orbitCount (matchingRelative i.val j.val) : ℤ) + 2 * t
    rw [TauCeti.orbitCount_def, matchingCycles_card, hshift]
    intro ht
    have hb₁ := shift_bounds i.val.shift
    have hb₂ := shift_bounds j.val.shift
    have hcycles : (cycles i.val j.val).length ≤ 3 := List.length_filter_le _ _
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · exact h (by simpa only [Nat.cast_zero, mul_zero, add_zero] using ht)
    · exact not_one_dot s r i j hd hfil
        (by simpa only [Nat.cast_one, mul_one] using ht)

end Entries

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
