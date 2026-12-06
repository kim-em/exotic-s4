/- The inclusion-side MM15 cone in dual coordinates (BN l.922–975, 1940–1945). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Coordinates

/-!
# The dual of the reduced MM15 cone comparison

The inclusion-side cone uses the reversed saddle and the dual of the R2
projection. The circle summands use the basis dual to the cup and dotted cup
basis. The signed geometric identification with the drawings of Figure 7
requires a comparison with the oriented event maps.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory
open ExoticS4.Spikes

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- In the dual coordinates the left inclusion-side map has two possibly
nonzero entries, in the two middle smoothing states of Figure 7. -/
theorem inclusionBefore_entries (x y z : Bool) (e : R) :
    (T2.beforeSaddle P x y z).transpose * (T2.projectBefore P y z e).transpose =
      !![0; -e * T2.saddle P x z; T2.saddle P y z; 0] := by
  ext i j
  fin_cases j
  fin_cases i <;>
    simp [T2.beforeSaddle, T2.projectBefore, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]

/-- The after-braid inclusion-side map has the same two signed coefficients. -/
theorem inclusionAfter_entries (x y z : Bool) (e : R) :
    (T2.afterSaddle P x y z).transpose * (projectAfter P x z e).transpose =
      !![0; -e * T2.saddle P x z; T2.saddle P y z; 0] := by
  rw [← Matrix.transpose_mul, reduced_saddle_eq, Matrix.transpose_mul]
  exact inclusionBefore_entries (P := P) x y z e

end ExoticS4.Gl2.Tangle.MovieMove.MM15
