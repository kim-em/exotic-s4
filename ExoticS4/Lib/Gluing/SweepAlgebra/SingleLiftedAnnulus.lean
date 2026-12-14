module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Trace

/-!
# Two translates of the vacuum for a cyclic sweep

For a primitive annular generator, the two vacuum lifts have displacement
zero and one. The trace of an oriented loop shifts the lift, and powers of
the determinant correct the displacement by even integers
(F l.2457–2468, 2612–2619, 2704–2710).
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.SingleLiftedAnnulus

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrix factor for a positive turn, with rows indexed by target lifts
and columns by source lifts. The arrow from lift one to lift zero requires
an inverse determinant (F l.2612–2619, 2704–2710). -/
def translation (D : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, (↑D⁻¹ : R); 1, 0]
  inv := !![0, 1; (↑D : R), 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]


/-- A homogeneous coefficient multiplied by the translation for its winding.
The inverse powers retain the orientation of the original trace
(F l.2467–2468, 2704–2710). -/
def translate (D : Rˣ) (n : ℤ) (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.scalar (Fin 2) r * (↑(translation D ^ n) : Matrix (Fin 2) (Fin 2) R)

private theorem translate_mul (D : Rˣ) (m n : ℤ) (r s : R) :
    translate D m r * translate D n s = translate D (m + n) (r * s) := by
  rw [translate, translate, translate, _root_.zpow_add, Units.val_mul, map_mul,
    (Matrix.scalar_commute s (fun x => Commute.all s x) _).symm.mul_mul_mul_comm]

/-- The product of the two oriented insertions is the scalar diagonal, with
the original paired trace at the distinguished vacuum (F l.2467–2468, 2704–2710). -/
theorem translate_pair (D : Rˣ) (n : ℤ) (r s : R) :
    translate D n r * translate D (-n) s = Matrix.scalar (Fin 2) (r * s) := by
  rw [translate_mul, add_neg_cancel]; simp [translate]

/-- Compression to the first lift is performed after composing the two
oriented insertions (F l.2467–2468, 2704–2710). -/
theorem translate_pair_apply_zero (D : Rˣ) (n : ℤ) (r s : R) :
    (translate D n r * translate D (-n) s) 0 0 = r * s := by
  simp [translate_pair, Matrix.scalar_apply]

end ExoticS4.SweepAlgebra.SingleLiftedAnnulus
