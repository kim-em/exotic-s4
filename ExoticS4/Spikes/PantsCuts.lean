module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two cut orders for the pants

The tree coordinates describe the two residual seams of the theta spine.
The bar signs apply when both cuts have a live matching variable.
See X l.1818–1839, 3211–3233, 4030–4055 and F l.254–266, 922–983.
-/

@[expose] public section

namespace ExoticS4.Spikes.PantsCuts

variable {G : Type*} [Group G]

/-- In the inner-first chart, `s` follows the front edge and returns along
the inner edge. The outer-return front loop is recovered after a tree change. -/
theorem frontLoop_treeChange (s t : G) :
    (s⁻¹ * t)⁻¹ = t⁻¹ * s := by
  group

/-- The same tree change recovers the outer-return inner loop. -/
theorem innerLoop_treeChange (s t : G) :
    (s⁻¹ * t)⁻¹ * s⁻¹ = t⁻¹ := by
  group

/-- The sign of the comparison on an inner-seam differential component
when the front bar is totalized first. -/
theorem innerFace_order (i j : ℤ) :
    ((i + 1) * j).negOnePow * j.negOnePow = (i * j).negOnePow := by
  simp [add_mul, Int.negOnePow_add, mul_assoc, Int.units_mul_self]

/-- The sign of the comparison on a front-seam differential component
when the inner bar is totalized first. -/
theorem frontFace_order (i j : ℤ) :
    i.negOnePow * (i * j).negOnePow = (i * (j + 1)).negOnePow := by
  simp [mul_add, Int.negOnePow_add, mul_comm]

section BarRow

variable {D : Type*} [CommRing D]

/-- A row of the normalized two-ended bar (F l.254–266, X l.4030–4055).
The coefficient pair denotes `a + v b`, with `v² = 0`, over the dot
ring of the first vertex. The face multiplies by `u + sign * v`. -/
def rowFace (u sign : D) (z : D × D) : D × D :=
  (u * z.1, sign * z.1 + u * z.2)

/-- The two coordinates of the seam face are the actual multiplication
coordinates in the dual numbers of the second vertex. -/
theorem rowFace_dualNumber (u sign : D) (z : DualNumber D) :
    let p := (TrivSqZeroExt.inl u + TrivSqZeroExt.inr sign : DualNumber D) * z
    rowFace u sign (z.fst, z.snd) = (p.fst, p.snd) := by
  ext <;> simp [rowFace, add_comm]

/-- The transverse bar augmentation identifies the two vertex dots. -/
def rowAugment (u : D) (z : D × D) : D :=
  z.1 + u * z.2

/-- The homotopy raises the contracted bar length by one. Its input sign
is the sign of the face at this new length. -/
def rowHomotopy (sign : D) (z : D × D) : D × D :=
  (sign * z.2, 0)

/-- Positive-length contraction identity for the row, with both
coefficient coordinates retained. -/
theorem rowHomotopy_positive (u sign : D) (hs : sign * sign = 1) (z : D × D) :
    rowFace u (-sign) (rowHomotopy (-sign) z) +
      rowHomotopy sign (rowFace u sign z) = z := by
  ext <;> simp [rowFace, rowHomotopy, mul_add, ← mul_assoc, hs, mul_comm u sign]

/-- The lowest length contracts onto the diagonal coefficient. -/
theorem rowHomotopy_zero (u : D) (z : D × D) :
    rowFace u (-1) (rowHomotopy (-1) z) + (rowAugment u z, 0) = z := by
  ext <;> simp [rowFace, rowHomotopy, rowAugment, add_left_comm]

/-- After augmentation the residual bar face has the cyclic coefficient
`(1 + sign) * u`. Odd and even lengths give zero and twice the dot. -/
theorem rowAugment_face (u sign : D) (hu : u * u = 0) (z : D × D) :
    rowAugment u (rowFace u sign z) = (1 + sign) * u * rowAugment u z := by
  dsimp [rowAugment, rowFace]
  linear_combination -(sign * z.2) * hu

/-- The `(1,1)` face with opposite totalization signs has different images
under the unsigned exchange. Its second coordinate records the second vertex dot. -/
theorem unsigned_exchange_fails [CharZero D] (u : D) :
    rowFace u (-1) (1, 0) ≠ -rowFace u (-1) (1, 0) := by
  exact fun h => (show (-1 : D) ≠ 1 by norm_num) (by simpa [rowFace] using congrArg Prod.snd h)

end BarRow

/-- In quantum degree two the length-one word has coordinates in the inner
and front slots. Its boundary has the two dot coefficients below. Contracting
the front or inner bar keeps the corresponding other coordinate. -/
theorem quantumTwo_cycle_recut (inner front : ℚ) :
    (inner + front, -(inner + front)) = (0, 0) ↔ inner = -front := by
  simp only [Prod.mk.injEq, neg_eq_zero, add_eq_zero_iff_eq_neg, and_self]

/-- Homology-zero parallel cores carry the conjugation representation
(X l.1811–1816, 1836–1839). These two based motions act in different orders. -/
theorem frontTransport_not_commute :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 1]
    let Ainv : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let Binv : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; 0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]
    (B * (A * E * Ainv) * Binv) 0 1 = 1 ∧
      (A * (B * E * Binv) * Ainv) 0 1 = 2 := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end ExoticS4.Spikes.PantsCuts
