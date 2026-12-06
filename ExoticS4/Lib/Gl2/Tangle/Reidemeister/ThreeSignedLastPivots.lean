/- Last-crossing pivots of the mixed R3 cubes (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedMiddlePivots

/-!
# Mixed R3 last-crossing pivots

The first turnback supplies an odd degree and the middle oriented term
supplies degree zero. The last-crossing cap and cup therefore have the
same matrices as the corresponding uniform outer pivots.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem stack_d_self_zero (D E : Diagram P k (Fin 3))
    (a : (stack D E).complex.X.ι) : (stack D E).complex.d a a = 0 := by
  by_contra hn
  have h := (stack D E).complex.d_deg a a hn
  omega

private theorem sgn_odd (K : Cx (FoamCat P k (Fin 3))) (i : K.X.ι)
    (h : K.deg i = -1 ∨ K.deg i = 1) :
    K.sgn i i = -𝟙 (K.X.X i) := by
  rcases h with h | h
  all_goals simp [Cx.sgn, h, Mat_.id_apply_self, Int.negOnePow_neg, Units.smul_def]

private theorem first_true_second_false_sgn :
    (stack (first (P := P) (k := k) true) (second false)).complex.sgn
      (false, false) (false, false) =
        -𝟙 ((stack (first (P := P) (k := k) true) (second false)).complex.X.X (false, false)) :=
  sgn_odd _ _ (Or.inl rfl)

private theorem first_false_second_true_sgn :
    (stack (first (P := P) (k := k) false) (second true)).complex.sgn (true, true) (true, true) =
      -𝟙 ((stack (first (P := P) (k := k) false) (second true)).complex.X.X (true, true)) :=
  sgn_odd _ _ (Or.inr rfl)

private theorem second_true_first_false_sgn :
    (stack (second (P := P) (k := k) true) (first false)).complex.sgn
      (false, false) (false, false) =
        -𝟙 ((stack (second (P := P) (k := k) true) (first false)).complex.X.X (false, false)) :=
  sgn_odd _ _ (Or.inl rfl)

private theorem second_false_first_true_sgn :
    (stack (second (P := P) (k := k) false) (first true)).complex.sgn (true, true) (true, true) =
      -𝟙 ((stack (second (P := P) (k := k) false) (first true)).complex.X.X (true, true)) :=
  sgn_odd _ _ (Or.inr rfl)

private theorem first_true_true_web :
    ((first (P := P) (k := k) true).complex.X.X true).web = smoothing true false := by
  exact Web.ext (first_oriented_smoothing (P := P) (k := k)) rfl

private theorem first_true_false_web :
    ((first (P := P) (k := k) true).complex.X.X false).web = smoothing true true := by rfl

private theorem first_false_true_web :
    ((first (P := P) (k := k) false).complex.X.X true).web = smoothing true true := by rfl

private theorem first_false_false_web :
    ((first (P := P) (k := k) false).complex.X.X false).web = smoothing true false := by rfl

private theorem second_true_true_web :
    ((second (P := P) (k := k) true).complex.X.X true).web = smoothing false false := by
  exact Web.ext (second_oriented_smoothing (P := P) (k := k)) rfl

private theorem second_true_false_web :
    ((second (P := P) (k := k) true).complex.X.X false).web = smoothing false true := by rfl

private theorem second_false_true_web :
    ((second (P := P) (k := k) false).complex.X.X true).web = smoothing false true := by rfl

private theorem second_false_false_web :
    ((second (P := P) (k := k) false).complex.X.X false).web = smoothing false false := by rfl

set_option maxHeartbeats 3200000 in
-- The eight signed cubes require reducing their dependent vertex types in each case.
/-- The last edge when the first crossing is a turnback and the middle is oriented. -/
theorem mixedLastEdge_eq_uniform (w p q : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) =
      bif p then negativeFirstEdgeMatrix (P := P) (k := k) w
      else positiveSecondEdgeMatrix (P := P) (k := k) w := by
  cases w <;> cases p <;> cases q
  all_goals dsimp only [signedCubeMatrix, Bool.not, signedIndex, Equiv.ofBijective,
    Equiv.coe_fn_mk, signedVertex, signedWord, MovieTool.R3Input.leftSigned,
    MovieTool.R3Input.rightSigned, cond, Equiv.cast_refl, Equiv.refl, Function.comp_def, id,
    positiveSecondEdgeMatrix, negativeFirstEdgeMatrix, word, vertex, left, right]
  case' false.false.false =>
    change ((stack (stack (second (P := P) (k := k) false) (first false))
      (second true)).complex.d ((true, false), false)
        ((true, false), true)).val = _
  case' false.false.true =>
    change ((stack (stack (second (P := P) (k := k) false) (first true))
      (second true)).complex.d ((true, true), false)
        ((true, true), true)).val = _
  case' false.true.false =>
    change ((stack (stack (second (P := P) (k := k) true) (first false))
      (second false)).complex.d ((false, false), false)
        ((false, false), true)).val = _
  case' false.true.true =>
    change ((stack (stack (second (P := P) (k := k) true) (first true))
      (second false)).complex.d ((false, true), false)
        ((false, true), true)).val = _
  case' true.false.false =>
    change ((stack (stack (first (P := P) (k := k) false) (second false))
      (first true)).complex.d ((true, false), false)
        ((true, false), true)).val = _
  case' true.false.true =>
    change ((stack (stack (first (P := P) (k := k) false) (second true))
      (first true)).complex.d ((true, true), false)
        ((true, true), true)).val = _
  case' true.true.false =>
    change ((stack (stack (first (P := P) (k := k) true) (second false))
      (first false)).complex.d ((false, false), false)
        ((false, false), true)).val = _
  case' true.true.true =>
    change ((stack (stack (first (P := P) (k := k) true) (second true))
      (first false)).complex.d ((false, true), false)
        ((false, true), true)).val = _
  all_goals simp only [stack_d_self_zero, stack_d_apply, tensor_d_apply,
    Pairing.map_zero_left, zero_add]
  all_goals simp only [positiveLeft_upper_sgn, positiveRight_upper_sgn,
    negativeLeft_upper_sgn, negativeRight_upper_sgn,
    first_true_second_false_sgn, first_false_second_true_sgn,
    second_true_first_false_sgn, second_false_first_true_sgn, Pairing.map_neg_left,
    Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor, FoamCat.tensorHom,
    FoamCat.id_val]
  all_goals simp only [Pairing.tensor, Pairing.matObj, FoamCat.tensorObj, stack_obj, stackObject,
    first_true_true_web, first_true_false_web, first_false_true_web, first_false_false_web,
    second_true_true_web, second_true_false_web, second_false_true_web, second_false_false_web]

/-- The incoming last edge at a negative outer crossing, followed by the circle cap. -/
def mixedLastCap (w q : Bool) :
    (⟨Arcs, resolution w true false false, -1⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  match q with
  | false => signedCubeArrow w true false false ((false, false), false) ((false, false), true) ≫
      circleProjection w 0
  | true => signedCubeArrow w true true false ((false, true), false) ((false, true), true) ≫
      circleProjection w 0

/-- The circle cup followed by the outgoing last edge at a positive outer crossing. -/
def mixedLastCup (w q : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ⟶
      (⟨Arcs, resolution w true false false, 1⟩ : FoamCat P k (Fin 3)) :=
  match q with
  | false => circleInclusion w 0 ≫
      signedCubeArrow w false false true ((true, false), false) ((true, false), true)
  | true => circleInclusion w 0 ≫
      signedCubeArrow w false true true ((true, true), false) ((true, true), true)

/-- The mixed last-edge cap has the verified negative outer-pivot matrix. -/
theorem mixedLastCap_val (w q : Bool) :
    (mixedLastCap (P := P) (k := k) w q).val =
      negativeFirstMatrix (P := P) (k := k) w := by
  have h := mixedLastEdge_eq_uniform (P := P) (k := k) w true q
  cases q <;> simp only [mixedLastCap, FoamCat.comp_val, signedCubeArrow_val]
  all_goals erw [h, circleProjection_val_shift w 0 2]
  all_goals exact (negativeFirstMatrix_eq w).symm

/-- The mixed last-edge cup has the verified positive outer-pivot matrix. -/
theorem mixedLastCup_val (w q : Bool) :
    (mixedLastCup (P := P) (k := k) w q).val =
      positiveSecondMatrix (P := P) (k := k) w := by
  have h := mixedLastEdge_eq_uniform (P := P) (k := k) w false q
  cases q <;> simp only [mixedLastCup, FoamCat.comp_val, signedCubeArrow_val]
  all_goals erw [h, circleInclusion_val, circleProjection_val_shift w 0 (-2)]
  all_goals change (circleProjection (P := P) (k := k) w (-2)).val.transpose ⬝
    positiveSecondEdgeMatrix (P := P) (k := k) w = _
  all_goals simpa only [circleInclusion_val] using
    (positiveSecondMatrix_eq (P := P) (k := k) w).symm

/-- The mixed last-edge cap is an isomorphism with its reflected inverse. -/
def mixedLastCapIso (w q : Bool) :
    (⟨Arcs, resolution w true false false, -1⟩ : FoamCat P k (Fin 3)) ≅
      (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy (-1) where
  hom := mixedLastCap w q
  inv := FoamCat.reverseCylinder (by rfl) (mixedLastCap w q)
  hom_inv_id := by
    apply FoamCat.hom_ext
    change (mixedLastCap (P := P) (k := k) w q).val ⬝ (mixedLastCap w q).val.transpose = _
    rw [mixedLastCap_val]
    exact negativeFirstMatrix_mul_transpose (P := P) (k := k) w
  inv_hom_id := by
    apply FoamCat.hom_ext
    change (mixedLastCap (P := P) (k := k) w q).val.transpose ⬝ (mixedLastCap w q).val = _
    rw [mixedLastCap_val]
    exact negativeFirstMatrix_transpose_mul (P := P) (k := k) w

/-- The mixed last-edge cup is an isomorphism with its reflected inverse. -/
def mixedLastCupIso (w q : Bool) :
    (⟨Fin 3, smoothing w true, 0⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      (⟨Arcs, resolution w true false false, 1⟩ : FoamCat P k (Fin 3)) where
  hom := mixedLastCup w q
  inv := FoamCat.reverseCylinder (by rfl) (mixedLastCup w q)
  hom_inv_id := by
    apply FoamCat.hom_ext
    change (mixedLastCup (P := P) (k := k) w q).val ⬝ (mixedLastCup w q).val.transpose = _
    rw [mixedLastCup_val]
    exact positiveSecondMatrix_mul_transpose (P := P) (k := k) w
  inv_hom_id := by
    apply FoamCat.hom_ext
    change (mixedLastCup (P := P) (k := k) w q).val.transpose ⬝ (mixedLastCup w q).val = _
    rw [mixedLastCup_val]
    exact positiveSecondMatrix_transpose_mul (P := P) (k := k) w

end ExoticS4.Gl2.Tangle.ReidemeisterThree
