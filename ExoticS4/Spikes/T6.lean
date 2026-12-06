/- The fixed-end MM7 branch path (F l.596–601; Bar-Natan Fig. 12, l.1298–1319). -/
module

public import ExoticS4.Lib.Movie.MM7BoundaryComparison

/-! The slanted upper edge and complete normal transport for T6. -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.T6

open ProjectionBranch
open HeightGraph (Ambient)
open scoped ContDiff

/-- The upper edge that keeps the outer crossing at depth 1/4. -/
def upperHeight (s : ℝ) : ℝ := (1 / 4 : ℝ) ^ 4 - s * (1 / 4 : ℝ) ^ 2

/-- The two roots along the slanted edge, before excluding zero depth.
The second root enters at s = 1/16, strictly inside the outer crossing. -/
theorem upper_crossings (s u : ℝ) :
    MM7.height (s, u) = upperHeight s ↔
      u ^ 2 = (1 / 4 : ℝ) ^ 2 ∨ u ^ 2 = s - (1 / 4 : ℝ) ^ 2 := by
  have factor : MM7.height (s, u) - upperHeight s =
      (u ^ 2 - (1 / 4 : ℝ) ^ 2) * (u ^ 2 - (s - (1 / 4 : ℝ) ^ 2)) := by
    simp only [MM7.height, upperHeight]
    ring
  rw [← sub_eq_zero, factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Both heights of this graph are cut off at the two fixed depth collars.
The pair contains the branch parameter and the reference still height. -/
def horizontal (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  u * (MM7.depthCutoff u * (p.2 + p.1 * u ^ 2) - u ^ 4)

/-- The ordered normal map on a fixed spatial slice. The ambient height coordinate
is left in the chart for comparison with the original FramedBranchModels map. -/
def normal (p : ℝ × ℝ) (z : Ambient) : ℝ × ℝ :=
  (z.1.1 - horizontal p z.2, z.1.2.1 - z.2 ^ 2)

/-- The graph coefficient varies jointly smoothly along a rounded parameter path. -/
theorem smooth_horizontal : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => horizontal z.1 z.2) := by
  fun_prop [horizontal, MM7.depthCutoff]

/-- The corrected normal map agrees with the reference chart at its actual
height, throughout the entire active depth range. -/
theorem normal_core (s : ℝ) (z : Ambient) (hu : z.2 ^ 2 ≤ 1) :
    normal (s, z.1.2.2) z = HeightGraph.normal MM7.relativeHeight s z := by
  rw [MM7.normal_relativeHeight_eq_on_core s z hu]
  simp only [normal, horizontal, MM7.depthCutoff, HeightGraph.normal, MM7.height,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - z.2 ^ 2 by linarith),
    one_mul, Prod.mk.injEq, and_true]
  ring

/-- The horizontal curve is stationary in both ends simultaneously. -/
theorem horizontal_collar (p : ℝ × ℝ) (u : ℝ) (hu : 2 ≤ u ^ 2) :
    horizontal p u = -(u ^ 5) := by
  simp only [horizontal, MM7.depthCutoff, Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr hu), zero_mul, zero_sub, mul_neg, ← pow_succ']

/-- Spatial shear transporting the actual ordered normals between two stills. -/
def shear (p q : ℝ × ℝ) (z : Ambient) : Ambient :=
  ((z.1.1 - horizontal p z.2 + horizontal q z.2, z.1.2), z.2)

/-- Transport preserves the full normal function. -/
theorem normal_shear (p q : ℝ × ℝ) (z : Ambient) :
    normal q (shear p q z) = normal p z := by
  simp [normal, shear]

/-- The shear is pointwise identity on both collars of the actual path. -/
theorem shear_collar (p q : ℝ × ℝ) (z : Ambient) (hu : 2 ≤ z.2 ^ 2) :
    shear p q z = z := by
  simp [shear, horizontal_collar _ _ hu]

/-- A closed parameter path gives exact closing transport, including the normal germs. -/
theorem shear_refl (p : ℝ × ℝ) (z : Ambient) : shear p p z = z := by
  simp [shear]

end ExoticS4.Movie.T6
