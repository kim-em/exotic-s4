module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Tactic.NormNum

/-!
# The ordinary flip needs a comparison with transverse placement

Twisting the flip of winding-homogeneous vector spaces by the bicharacter
`(-1)^(d*e)` leaves their composition, zero, cones and label Homs alone.
On the tensor square of the positive two-dimensional core the two possible
flips are not even conjugate (X 3862–3879, 3934–3938, 4298–4302).
-/

public section

namespace ExoticS4.Annular.FiberSign

/-- The sign of exchanging two winding-homogeneous factors. -/
def windingSign (d e : ℤ) := Int.negOnePow (d * e)

/-- These are the two hexagon tests, the unit and the double exchange. -/
theorem windingSign_laws (d e f : ℤ) :
    windingSign d (e + f) = windingSign d e * windingSign d f ∧
    windingSign (d + e) f = windingSign d f * windingSign e f ∧
    windingSign 0 e = 1 ∧ windingSign d 0 = 1 ∧ windingSign d e * windingSign e d = 1 := by
  simp [windingSign, add_mul, mul_add, Int.negOnePow_add, mul_comm e d]

/-- Matrix of the ordinary exchange in the ordered tensor basis
`00, 01, 10, 11` of the square of the positive core. -/
def flip : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- No choice of tensorator on the two core factors conjugates the
winding-twisted exchange back to the ordinary flip in characteristic zero. -/
theorem no_tensorator_on_core :
    ¬ ∃ u : (Matrix (Fin 4) (Fin 4) ℚ)ˣ,
      (u : Matrix _ _ _) * flip * (↑u⁻¹ : Matrix _ _ _) =
        (windingSign 1 1 : ℤ) • flip := by
  rintro ⟨u, hu⟩
  have ht : flip.trace = 2 := by norm_num [Matrix.trace, Fin.sum_univ_succ, flip, Matrix.diag]
  have h := (Matrix.trace_units_conj u flip).symm.trans (congrArg Matrix.trace hu)
  norm_num [windingSign, ht, Matrix.trace_neg] at h

end ExoticS4.Annular.FiberSign
