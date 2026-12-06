/-
Support of the actual negative R3 cube matrices (paper F l.1281–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCoefficients

/-! # Negative cube support
Only one crossing can change from false to true along a cube differential.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The three forward edges of a negative cube. -/
def negativeCubeEdge (a b c x y z : Bool) : Prop :=
  (a = false ∧ x = true ∧ b = y ∧ c = z) ∨
  (a = x ∧ b = false ∧ y = true ∧ c = z) ∨
  (a = x ∧ b = y ∧ c = false ∧ z = true)

instance (a b c x y z : Bool) : Decidable (negativeCubeEdge a b c x y z) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem first_negative_backwards :
    (first (P := P) (k := k) false).complex.d true false = 0 := rfl

private theorem second_negative_backwards :
    (second (P := P) (k := k) false).complex.d true false = 0 := rfl

/-- This non-edge is absent from the raw negative cube differential. -/
theorem negativeCubeMatrix_zero_001110 (w : Bool) :
    negativeCubeMatrix (P := P) (k := k) w false false true true true false = 0 := by
  cases w <;> simp [negativeCubeMatrix, word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_d_self, second_d_self, first_negative_backwards,
    second_negative_backwards, Cx.sgn, Mat_.id_apply, Prod.mk.injEq,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]
  all_goals erw [dite_eq_right (show ((false, false) : Bool × Bool) ≠ (true, true) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- This non-edge is absent from the raw negative cube differential. -/
theorem negativeCubeMatrix_zero_010101 (w : Bool) :
    negativeCubeMatrix (P := P) (k := k) w false true false true false true = 0 := by
  cases w <;> simp [negativeCubeMatrix, word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_d_self, second_d_self, first_negative_backwards,
    second_negative_backwards, Cx.sgn, Mat_.id_apply, Prod.mk.injEq,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]
  all_goals erw [dite_eq_right (show ((false, true) : Bool × Bool) ≠ (true, false) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- This non-edge is absent from the raw negative cube differential. -/
theorem negativeCubeMatrix_zero_000101 (w : Bool) :
    negativeCubeMatrix (P := P) (k := k) w false false false true false true = 0 := by
  cases w <;> simp [negativeCubeMatrix, word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_d_self, second_d_self, first_negative_backwards,
    second_negative_backwards, Cx.sgn, Mat_.id_apply, Prod.mk.injEq,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]
  all_goals erw [dite_eq_right (show ((false, false) : Bool × Bool) ≠ (true, false) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- This non-edge is absent from the raw negative cube differential. -/
theorem negativeCubeMatrix_zero_100011 (w : Bool) :
    negativeCubeMatrix (P := P) (k := k) w true false false false true true = 0 := by
  cases w <;> simp [negativeCubeMatrix, word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_d_self, second_d_self, first_negative_backwards,
    second_negative_backwards, Cx.sgn, Mat_.id_apply, Prod.mk.injEq,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]
  all_goals erw [dite_eq_right (show ((true, false) : Bool × Bool) ≠ (false, true) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- This non-edge is absent from the raw negative cube differential. -/
theorem negativeCubeMatrix_zero_100010 (w : Bool) :
    negativeCubeMatrix (P := P) (k := k) w true false false false true false = 0 := by
  cases w <;> simp [negativeCubeMatrix, word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_d_self, second_d_self, first_negative_backwards,
    second_negative_backwards, Cx.sgn, Mat_.id_apply, Prod.mk.injEq,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]
  all_goals erw [dite_eq_right (show ((true, false) : Bool × Bool) ≠ (false, true) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

/-- This non-edge is absent from the raw negative cube differential. -/
theorem negativeCubeMatrix_zero_100001 (w : Bool) :
    negativeCubeMatrix (P := P) (k := k) w true false false false false true = 0 := by
  cases w <;> simp [negativeCubeMatrix, word, vertex, cond, left, right, stack_d_apply,
    tensor_d_apply, first_d_self, second_d_self, first_negative_backwards,
    second_negative_backwards, Cx.sgn, Mat_.id_apply, Prod.mk.injEq,
    Pairing.map_zero_left, Pairing.map_zero_right, Functor.map_zero]
  all_goals erw [dite_eq_right (show ((true, false) : Bool × Bool) ≠ (false, false) from by decide)]
  all_goals simp only [Pairing.map_zero_left, Functor.map_zero]

end ExoticS4.Gl2.Tangle.ReidemeisterThree
