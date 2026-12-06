/- Reduced MM15 saddle maps (Bar-Natan l.922–975, 1940–1945; F l.1346–1354). -/
module

public import ExoticS4.Spikes.T2BarTwo

/-!
# The two reduced saddle maps in the T2 presentation of MM15

The full saddle-slide homotopy lives before R2 contraction. The reduced maps
can be compared by composing the two saddle bundles with the projections on
their turnback sides. These are the maps for the projection variant of the
cone construction. Bar-Natan's displayed inclusion variant reverses the
saddle, so identifying the drawings also involves the circle duality.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15
open ExoticS4.Spikes

variable {R : Type} [CommRing R] [Invertible (2 : R)] (P : Pigments R)

/-- Cap correction and surviving component of the after-braid projection.
The surviving middle state is `01`. The cap kills the undotted cup and
picks out the dotted cup. -/
def projectAfter (x z : Bool) (e : R) : Matrix (Fin 1) (Fin 5) R :=
  !![0, 0, -e * T2.saddle P x z, 1, 0]

/-- Both turnback-side reductions give the same two entries of the cone map.
The bottom cup in the after-braid saddle contributes the dotted-cup coordinate
with coefficient one, so its cap correction is `-e * saddle x z`. -/
theorem reduced_saddle_eq (x y z : Bool) (e : R) :
    projectAfter P x z e * T2.afterSaddle P x y z =
      T2.projectBefore P y z e * T2.beforeSaddle P x y z := by
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [projectAfter, T2.afterSaddle, T2.projectBefore, T2.beforeSaddle, Matrix.mul_apply,
      Fin.sum_univ_succ]

end ExoticS4.Gl2.Tangle.MovieMove.MM15
