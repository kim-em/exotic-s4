module

public import ExoticS4.Lib.Movie.ExceptionalModel

/-!
# Geometric endpoints of the MM9 overlap

Bar–Natan Figure 12, l.1308–1319, and F l.596–601, 1272–1283.
The two placed R2 moves share the same middle level of the cubic double
locus. Both blue strands are oriented by increasing graph coordinate.
The ordered depths are fixed, and swapping the displayed coordinates
gives the mirrored crossings. This reads the geometric overlap before
either particular algebraic cut system is chosen.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM9Endpoints

open ExceptionalModel
open ExceptionalQuadruple (Plane planarDet)

/-- Regular model levels before, between and after the two R2 events. -/
inductive Scene
  | before
  | middle
  | after
  deriving DecidableEq

namespace Scene

/-- A positive outer parameter and three regular movie heights. -/
def height : Scene → ℝ
  | .before => -3 / 256
  | .middle => 0
  | .after => 3 / 256

/-- The fixed sheet of the actual MM9 model. Blue travels in increasing `u`. -/
def lower (scene : Scene) (u : ℝ) : FlagAmbientSpace :=
  (doubleGraph fun s t v => t - cubicHeight s v).sheet (1 / 64) (0 : Fin 2) (scene.height, u)

/-- The moving sheet, at depth one, with the same blue direction. -/
def upper (scene : Scene) (u : ℝ) : FlagAmbientSpace :=
  (doubleGraph fun s t v => t - cubicHeight s v).sheet (1 / 64) (1 : Fin 2) (scene.height, u)

/-- The planar coordinates in the mirrored movie. -/
def mirror (p : FlagAmbientSpace) : Plane := (p.1.2.1, p.1.1)

/-- The two actual sheets are always disjoint in space and the same sheet
stays over at all three crossings. -/
theorem depth_order (scene : Scene) (u v : ℝ) : (scene.lower u).2 < (scene.upper v).2 := by
  change (0 : ℝ) < 1
  norm_num

/-- A projected intersection must use the same graph parameter on both sheets. -/
theorem crossing_iff (scene : Scene) (u v : ℝ) :
    mirror (scene.lower u) = mirror (scene.upper v) ↔
      u = v ∧ cubicHeight (1 / 64) v = scene.height := by
  change (0 = scene.height - cubicHeight (1 / 64) v ∧ u = v) ↔ _
  grind

/-- Exact crossing positions in all three regular levels. -/
theorem crossings (scene : Scene) (u : ℝ) :
    mirror (scene.lower u) = mirror (scene.upper u) ↔
      match scene with
      | .before => u = -1 / 4
      | .middle => u = -1 / 8 ∨ u = 0 ∨ u = 1 / 8
      | .after => u = 1 / 4 := by
  simp only [crossing_iff, true_and]
  cases scene
  · change u ^ 3 - (1 / 64) * u = -3 / 256 ↔ u = -1 / 4
    constructor
    · intro h
      have hf : (u + 1 / 4) * ((u - 1 / 8) ^ 2 + 1 / 32) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hf with h | h
      · linarith
      · nlinarith [sq_nonneg (u - 1 / 8)]
    · rintro rfl
      norm_num
  · change u ^ 3 - (1 / 64) * u = 0 ↔ u = -1 / 8 ∨ u = 0 ∨ u = 1 / 8
    have h : (u + 1 / 8) * u * (u - 1 / 8) = u ^ 3 - (1 / 64) * u := by ring
    rw [← h, mul_eq_zero, mul_eq_zero]
    grind
  · change u ^ 3 - (1 / 64) * u = 3 / 256 ↔ u = 1 / 4
    constructor
    · intro h
      have hf : (u - 1 / 4) * ((u + 1 / 8) ^ 2 + 1 / 32) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hf with h | h
      · linarith
      · nlinarith [sq_nonneg (u + 1 / 8)]
    · rintro rfl
      norm_num

/-- The crossing determinant reads the oriented overpass vector first in the
mirrored plane. The two blue tangent vectors point toward increasing `u`. -/
def crossingDet (scene : Scene) (u : ℝ) : ℝ :=
  planarDet (deriv (mirror ∘ scene.upper) u) (deriv (mirror ∘ scene.lower) u)

/-- Exact signed determinant on the two actual oriented sheets. -/
theorem crossingDet_eq (scene : Scene) (u : ℝ) :
    scene.crossingDet u = 1 / 64 - 3 * u ^ 2 := by
  have hU : HasDerivAt (mirror ∘ scene.lower) (0, 1) u := by
    simpa [lower, doubleGraph, mirror, Function.comp_def] using
      (hasDerivAt_const u (0 : ℝ)).prodMk (hasDerivAt_id u)
  have hO : HasDerivAt (mirror ∘ scene.upper) (-(3 * u ^ 2 - 1 / 64), 1) u := by
    simpa [upper, doubleGraph, mirror, Function.comp_def] using
      (((hasDerivAt_cubicHeight (1 / 64) u).const_sub scene.height).prodMk (hasDerivAt_id u))
  rw [crossingDet, hO.deriv, hU.deriv]
  simp [planarDet]

/-- In shared left-to-right order the overlap crossings have signs `-,+,-`.
Each R2 uses a neighboring opposite-sign pair and the two pairs share the
middle crossing. Both outer regular scenes have the remaining negative sign. -/
theorem crossing_signs :
    Scene.before.crossingDet (-1 / 4) < 0 ∧
    Scene.middle.crossingDet (-1 / 8) < 0 ∧ 0 < Scene.middle.crossingDet 0 ∧
    Scene.middle.crossingDet (1 / 8) < 0 ∧ Scene.after.crossingDet (1 / 4) < 0 := by
  norm_num [crossingDet_eq]

end Scene

/-- At each R2 the left-to-right orientation is parallel. The earlier tangency
is on the right and the later tangency is on the left of the common clip. -/
theorem tangencies {t u : ℝ} :
    (t - cubicHeight (1 / 64) u = 0 ∧
      deriv (fun v => t - cubicHeight (1 / 64) v) u = 0) ↔
    (0 < u ∧ t = -(2 * u ^ 3) ∧ 3 * u ^ 2 = 1 / 64) ∨
    (u < 0 ∧ t = -(2 * u ^ 3) ∧ 3 * u ^ 2 = 1 / 64) := by
  rw [cubic_tangency_iff]
  grind

end ExoticS4.Movie.MM9Endpoints
