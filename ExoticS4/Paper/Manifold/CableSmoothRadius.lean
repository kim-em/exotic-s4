module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth changes of radius for the cable orbit annulus

The radial change reverses the two ends while agreeing with complex inversion
near the marked cone (X l.619–623).
-/

set_option autoImplicit false

open scoped ContDiff

namespace ExoticS4.KnotBar.CableBar

public noncomputable section

/-- A smooth, nondecreasing interpolation from 0 to the identity. -/
def smoothPositive (r : ℝ) : ℝ := r * Real.smoothTransition (100 * r)

theorem smoothPositive_zero_of_nonpos {r : ℝ} (h : r ≤ 0) : smoothPositive r = 0 := by
  rw [smoothPositive, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem smoothPositive_eq_self {r : ℝ} (h : 1 / 100 ≤ r) : smoothPositive r = r := by
  rw [smoothPositive, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem smoothPositive_nonneg (r : ℝ) : 0 ≤ smoothPositive r := by
  rcases le_or_gt r 0 with h | h
  · rw [smoothPositive_zero_of_nonpos h]
  · exact mul_nonneg h.le (Real.smoothTransition.nonneg _)

theorem smoothPositive_le_self {r : ℝ} (h : 0 ≤ r) : smoothPositive r ≤ r :=
  mul_le_of_le_one_right h (Real.smoothTransition.le_one _)

theorem monotone_smoothPositive : Monotone smoothPositive := by
  intro r s hrs
  rcases le_or_gt r 0 with hr | hr
  · rw [smoothPositive_zero_of_nonpos hr]
    exact smoothPositive_nonneg s
  · exact mul_le_mul hrs (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (hr.le.trans hrs)

theorem contDiff_smoothPositive : ContDiff ℝ ∞ smoothPositive :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

end

end ExoticS4.KnotBar.CableBar
