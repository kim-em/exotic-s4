/-
Exact-height coordinates of a placed cup, saddle or cap (F l.582–598).
-/
module

public import ExoticS4.Lib.Movie.MorseMatching
public import ExoticS4.Lib.Movie.MorseModelEndpoints
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Elementary height models with their full normal parameter

The reference quadratic is the cup, cap or port saddle. The actual critical
value function remains in the local model, so the comparison keeps the original
ordered normal values and the actual height simultaneously.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel

open Set Gl2.Tangle
open scoped ContDiff

/-- The index of each ascending quadratic height model. -/
def Kind.index : Kind → ℕ
  | .birth => 0
  | .saddle => 1
  | .death => 2

/-- Send signed squares of signature `(1, 1)` to the product saddle. The
matrix has positive determinant in the ordered surface coordinates. -/
def saddleCoordinates : Domain ≃L[ℝ] Domain :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 + p.2, p.2 - p.1)
      invFun := fun p => ((p.1 - p.2) / 2, (p.1 + p.2) / 2)
      left_inv := fun p => Prod.ext (by ring) (by ring)
      right_inv := fun p => Prod.ext (by ring) (by ring)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp [smul_eq_mul] <;> ring }

/-- The coordinate conversion to the graph variables of the three frozen cores. -/
def Kind.coordinates (kind : Kind) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Domain :=
  let asPair := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  match kind with
  | .birth => asPair
  | .saddle => asPair.trans saddleCoordinates
  | .death => asPair

/-- Select the chart model of the actual frozen event and its decorated endpoints. -/
def Core.kind {R k : Type} [CommRing R] {P : Gl2.Pigments R} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B} {m : Morse D.diagram E.diagram} :
    Core m → Kind
  | .cup _ => .birth
  | .band _ => .saddle
  | .cap _ => .death

/-- The frozen core's quadratic is exactly the signed Euclidean form in these
coordinates. The saddle has the same port axes as the graph model. -/
theorem height_coordinates (kind : Kind) (v : EuclideanSpace ℝ (Fin 2)) :
    height kind (kind.coordinates v) = morseQuadratic kind.index v := by
  cases kind <;> simp [Kind.coordinates, Kind.index, height, morseQuadratic, Fin.sum_univ_two,
    saddleCoordinates, ContinuousLinearEquiv.finTwoArrow, LinearEquiv.finTwoArrow] <;> ring

variable {A P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {h : A → ℝ} {N : A → P} {x : A}

/-- F l.587–598. Place a normalized framed Morse germ in the planar variables
of its frozen model, with the critical value function on the original ordered
normal space. On the zero fibre the reference model differs in height only by
the event height. -/
theorem exists_coreCoordinates (kind : Kind) (K : MorseHeightChart h N x 2 kind.index) :
    ∃ ψ : OpenPartialHomeomorph A (P × Domain), ψ.source = K.chart.source ∧
      ψ x = (N x, 0) ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ z ∈ ψ.source, (ψ z).1 = N z ∧
        h z = K.criticalValue (N z) + height kind (ψ z).2 := by
  let C := (ContinuousLinearEquiv.refl ℝ P).prodCongr kind.coordinates
  exact ⟨K.chart.transHomeomorph C.toHomeomorph, rfl,
    by simp [C, K.center], C.contDiff.comp_contDiffOn K.smooth,
    K.smooth_inv.comp C.symm.contDiff.contDiffOn (fun _ hz => hz),
    fun z hz => ⟨K.normal_eq z hz, (K.height_eq z hz).trans
      (congrArg (K.criticalValue (N z) + ·) (height_coordinates kind (K.chart z).2).symm)⟩⟩

end ExoticS4.Movie.MorseModel
