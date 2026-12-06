/- First-crossing pivots of the mixed signed R3 cubes (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedMiddlePivots

/-!
# Mixed R3 first-crossing pivots

The first-edge saddle has no preceding tensor factor. The bottom turnback
identifies the circle colour with the active top arc, so the pigment of
the saddle cancels the inverse pigment of the cap or cup.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open Equiv CategoryTheory
open scoped Web

/-- The active top arc other than the arc labelled two. -/
def topActiveArc (w : Bool) : Arcs := .inl (.inl (if w then 0 else 1))

/-- Extend the boundary colours to the resolution with just the bottom turnback. -/
def bottomTurnbackExpand (w : Bool) (σ : Fin 3 → Bool) : Arcs → Bool :=
  circleExpand w (Web.extend (σ (if w then 0 else 1)) σ)

/-- A bottom-turnback colouring matches the circle colour against the active top arc. -/
theorem mixedFirst_outer_adm_iff (w : Bool) (σ : Arcs → Bool) :
    (resolution w false false true).Adm σ ↔
      (resolution w true false true).Adm σ ∧ σ (topActiveArc w) = σ (.inl (.inl 2)) := by
  cases w <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range,
      Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing,
      Equiv.swap_apply_def, topActiveArc] at *
  all_goals grind

/-- The bottom-turnback colouring is determined by its boundary. -/
theorem bottomTurnback_adm_iff (w : Bool) (σ : Arcs → Bool) :
    (resolution w false false true).Adm σ ↔
      σ = bottomTurnbackExpand w (boundary σ) := by
  cases w <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, funext_iff,
      Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing,
      Equiv.swap_apply_def, bottomTurnbackExpand, circleExpand, boundary, Web.extend] at *
  all_goals grind

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem first_positive_oriented_web :
    ((first (P := P) (k := k) true).complex.X.X true).web = smoothing true false :=
  Web.ext (first_oriented_smoothing (P := P) (k := k)) rfl

private theorem second_positive_oriented_web :
    ((second (P := P) (k := k) true).complex.X.X true).web = smoothing false false :=
  Web.ext (second_oriented_smoothing (P := P) (k := k)) rfl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000 in
-- The four endpoint pairs have dependent vertex types and colouring spaces.
/-- The full first-edge matrix for the complementary mixed signs (F l.1283). -/
theorem mixedFirstEdge_val (w p : Bool) :
    signedCubeMatrix (P := P) (k := k) w p p (!p) ((false, p), p) ((true, p), p) =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w p false true).Adm σ ∧
            σ (topActiveArc w) = σ (.inl (.inl 2))) * (P.r (σ (topActiveArc w)) : R)) := by
  cases w <;> cases p
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id]
  case' false.false =>
    change ((stack (stack (second (P := P) (k := k) false) (first false))
      (second true)).complex.d ((false, false), false) ((true, false), false)).val = _
  case' false.true =>
    change ((stack (stack (second (P := P) (k := k) true) (first true))
      (second false)).complex.d
        ((false, true), true) ((true, true), true)).val = _
  case' true.false =>
    change ((stack (stack (first (P := P) (k := k) false) (second false))
      (first true)).complex.d ((false, false), false) ((true, false), false)).val = _
  case' true.true =>
    change ((stack (stack (first (P := P) (k := k) true) (second true))
      (first false)).complex.d
        ((false, true), true) ((true, true), true)).val = _
  all_goals simp only [stack_d_apply, tensor_d_apply]
  all_goals simp only [first_d_self, second_d_self, Pairing.map_zero_right, add_zero,
    Mat_.id_apply_self]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val]
  all_goals simp only [Pairing.tensor, Pairing.matObj, FoamCat.tensorObj, stack_obj, stackObject,
    first_positive_oriented_web, second_positive_oriented_web]
  case' false.false =>
    change (resolution false false false true).proj ⬝
      Web.tmul ((stackWeb (smoothing false false) (smoothing true false)).proj ⬝
        Web.tmul ((smoothing false false).saddleMat P 1 2) (smoothing true false).proj)
        (smoothing false true).proj = _
  case' false.true =>
    change (resolution false true false true).proj ⬝
      Web.tmul ((stackWeb (smoothing false true) (smoothing true false)).proj ⬝
        Web.tmul ((smoothing false true).saddleMat P 1 2) (smoothing true false).proj)
        (smoothing false true).proj = _
  case' true.false =>
    change (resolution true false false true).proj ⬝
      Web.tmul ((stackWeb (smoothing true false) (smoothing false false)).proj ⬝
        Web.tmul ((smoothing true false).saddleMat P 0 2) (smoothing false false).proj)
        (smoothing true true).proj = _
  case' true.true =>
    change (resolution true true false true).proj ⬝
      Web.tmul ((stackWeb (smoothing true true) (smoothing false false)).proj ⬝
        Web.tmul ((smoothing true true).saddleMat P 0 2) (smoothing false false).proj)
        (smoothing true true).proj = _
  all_goals simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  all_goals congr 1
  all_goals funext σ
  case false.false =>
    by_cases h : (resolution false false false true).Adm σ
    · have hs : (stackWeb (smoothing false false) (smoothing true false)).Adm (σ ∘ Sum.inl) :=
        stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, topActiveArc]
    · simp [Web.chi, h]
  case false.true =>
    by_cases h : (resolution false true false true).Adm σ
    · have hs : (stackWeb (smoothing false true) (smoothing true false)).Adm (σ ∘ Sum.inl) :=
        stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, topActiveArc]
    · simp [Web.chi, h]
  case true.false =>
    by_cases h : (resolution true false false true).Adm σ
    · have hs : (stackWeb (smoothing true false) (smoothing false false)).Adm (σ ∘ Sum.inl) :=
        stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, topActiveArc]
    · simp [Web.chi, h]
  case true.true =>
    by_cases h : (resolution true true false true).Adm σ
    · have hs : (stackWeb (smoothing true true) (smoothing false false)).Adm (σ ∘ Sum.inl) :=
        stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, topActiveArc]
    · simp [Web.chi, h]


/-- The first edge arrives at the circle when the first two signs are negative. -/
def mixedFirstCap (w : Bool) :
    (⟨Arcs, resolution w false false true, -1⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  signedCubeArrow w false false true ((false, false), false) ((true, false), false) ≫
    circleProjection w 0

/-- The first edge leaves the circle when the first two signs are positive. -/
def mixedFirstCup (w : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      (⟨Arcs, resolution w false false true, 1⟩ : FoamCat P k (Fin 3)) :=
  circleInclusion w 0 ≫ signedCubeArrow w true true false ((false, true), true)
    ((true, true), true)

/-- The incoming first-edge pivot retains the boundary colouring with coefficient one. -/
theorem mixedFirstCap_apply (w : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    (mixedFirstCap (P := P) (k := k) w).val σ τ =
      Web.chi ((resolution w false false true).Adm σ ∧ boundary σ = τ) := by
  erw [mixedFirstCap, FoamCat.comp_val, signedCubeArrow_val, mixedFirstEdge_val,
    Matrix.diagonal_mul, circleProjection_apply]
  by_cases h : (resolution w false false true).Adm σ
  · have hs := (mixedFirst_outer_adm_iff w σ).mp h
    by_cases hb : boundary σ = τ <;> simp [Web.chi, h, hs.1, hs.2, hb]
  · simp [Web.chi, h]

/-- The outgoing first-edge pivot has the transposed coefficient-one matrix. -/
theorem mixedFirstCup_apply (w : Bool) (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (mixedFirstCup (P := P) (k := k) w).val σ τ =
      Web.chi ((resolution w false false true).Adm τ ∧ boundary τ = σ) := by
  erw [mixedFirstCup, FoamCat.comp_val, signedCubeArrow_val, mixedFirstEdge_val,
    Matrix.mul_diagonal, circleInclusion_apply]
  by_cases h : (resolution w false false true).Adm τ
  · have hs := (mixedFirst_outer_adm_iff w τ).mp h
    by_cases hb : boundary τ = σ <;> simp [Web.chi, h, hs.1, hs.2, hb]
  · have hs : ¬((resolution w true false true).Adm τ ∧
        τ (topActiveArc w) = τ (.inl (.inl 2))) := fun ht =>
      h ((mixedFirst_outer_adm_iff w τ).mpr ht)
    simp [Web.chi, h, hs]

private theorem boundary_bottomTurnbackExpand (w : Bool) (σ : Fin 3 → Bool) :
    boundary (bottomTurnbackExpand w σ) = σ := by
  funext c
  fin_cases c <;> rfl

private theorem bottomTurnbackExpand_adm (w : Bool) (σ : Fin 3 → Bool) :
    (resolution w false false true).Adm (bottomTurnbackExpand w σ) := by
  rw [bottomTurnback_adm_iff, boundary_bottomTurnbackExpand]

private theorem bottomTurnbackExpand_injective (w : Bool) :
    Function.Injective (bottomTurnbackExpand w) :=
  fun σ τ h => (boundary_bottomTurnbackExpand w σ).symm.trans
    ((congrArg boundary h).trans (boundary_bottomTurnbackExpand w τ))

private theorem eq_bottomTurnbackExpand_iff (w : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    σ = bottomTurnbackExpand w τ ↔
      (resolution w false false true).Adm σ ∧ boundary σ = τ :=
  ⟨fun h => ⟨h ▸ bottomTurnbackExpand_adm w τ,
      (congrArg boundary h).trans (boundary_bottomTurnbackExpand w τ)⟩,
    fun h => ((bottomTurnback_adm_iff w σ).mp h.1).trans
      (congrArg (bottomTurnbackExpand w) h.2)⟩

private theorem mixedFirstCup_mul_transpose (w : Bool) :
    (mixedFirstCup (P := P) (k := k) w).val ⬝ (mixedFirstCup w).val.transpose =
      (smoothing w true).proj := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mixedFirstCup_apply,
    ← eq_bottomTurnbackExpand_iff]
  rw [Finset.sum_eq_single (bottomTurnbackExpand w σ)]
  · by_cases h : σ = τ <;>
      simp [Web.chi, (bottomTurnbackExpand_injective w).eq_iff, Web.proj, smoothing_adm, h]
  · intro b _ hb
    simp [Web.chi, hb]
  · simp

private theorem mixedFirstCup_transpose_mul (w : Bool) :
    (mixedFirstCup (P := P) (k := k) w).val.transpose ⬝ (mixedFirstCup w).val =
      (resolution w false false true).proj := by
  ext σ τ
  rw [Matrix.mul_apply]
  erw [Finset.sum_eq_single (boundary σ)]
  · simp only [Matrix.transpose_apply, mixedFirstCup_apply, ← eq_bottomTurnbackExpand_iff]
    by_cases h : (resolution w false false true).Adm σ
    · have hs := (bottomTurnback_adm_iff w σ).mp h
      by_cases he : σ = τ
      · subst τ
        simp [Web.chi, hs.symm, Web.proj, h]
      · simp [Web.chi, hs.symm, Web.proj, h, he, Ne.symm he]
    · by_cases he : σ = τ
      · subst τ
        simp [Web.chi, Web.proj, h]
      · simp [Web.chi, Web.proj, h, he]
  · intro b _ hb
    simp [mixedFirstCup_apply, Web.chi, Ne.symm hb]
  · simp

private theorem mixedFirstCap_transpose (w : Bool) :
    (mixedFirstCap (P := P) (k := k) w).val = (mixedFirstCup w).val.transpose := by
  ext σ τ
  simp only [mixedFirstCap_apply, Matrix.transpose_apply, mixedFirstCup_apply]

/-- The mixed first-edge cap is an isomorphism with its reflected inverse. -/
def mixedFirstCapIso (w : Bool) :
    (⟨Arcs, resolution w false false true, -1⟩ : FoamCat P k (Fin 3)) ≅
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) where
  hom := mixedFirstCap w
  inv := FoamCat.reverseCylinder (by rfl) (mixedFirstCap w)
  hom_inv_id := by
    apply FoamCat.hom_ext
    change (mixedFirstCap (P := P) (k := k) w).val ⬝ (mixedFirstCap w).val.transpose = _
    rw [mixedFirstCap_transpose, Matrix.transpose_transpose]
    exact mixedFirstCup_transpose_mul (P := P) (k := k) w
  inv_hom_id := by
    apply FoamCat.hom_ext
    change (mixedFirstCap (P := P) (k := k) w).val.transpose ⬝ (mixedFirstCap w).val = _
    rw [mixedFirstCap_transpose, Matrix.transpose_transpose]
    exact mixedFirstCup_mul_transpose (P := P) (k := k) w

/-- The mixed first-edge cup is an isomorphism with its reflected inverse. -/
def mixedFirstCupIso (w : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      (⟨Arcs, resolution w false false true, 1⟩ : FoamCat P k (Fin 3)) where
  hom := mixedFirstCup w
  inv := FoamCat.reverseCylinder (by rfl) (mixedFirstCup w)
  hom_inv_id := by
    apply FoamCat.hom_ext
    exact mixedFirstCup_mul_transpose (P := P) (k := k) w
  inv_hom_id := by
    apply FoamCat.hom_ext
    exact mixedFirstCup_transpose_mul (P := P) (k := k) w

end ExoticS4.Gl2.Tangle.ReidemeisterThree
