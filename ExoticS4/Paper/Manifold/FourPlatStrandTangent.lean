import ExoticS4.Paper.Manifold.FourPlatComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oriented core tangents in the four-plat chart

The height derivative on the left inner strand and the horizontal derivative
on the crossing circle specify the oriented core tangents used for the normal
meridians (X, lines 926–961 and 1034–1035).
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

private theorem rotated_re (z : Circle) (θ : ℝ) :
    ((z * Circle.exp θ : Circle) : ℂ).re =
      (z : ℂ).re * Real.cos θ - (z : ℂ).im * Real.sin θ := by
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.mul_re, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

private theorem rotated_im (z : Circle) (θ : ℝ) :
    ((z * Circle.exp θ : Circle) : ℂ).im =
      (z : ℂ).re * Real.sin θ + (z : ℂ).im * Real.cos θ := by
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

/-- The derivative in the positive circle direction of the height of the actual
surviving strand (X, lines 926–930). -/
theorem strandHeight_hasDerivAt_rotate (z : Circle) :
    HasDerivAt (fun θ : ℝ ↦ (strand (z * Circle.exp θ)).2)
      ((z : ℂ).re * (1 / 2 - 4 * (z : ℂ).im)) 0 := by
  have hr := ((Real.hasDerivAt_cos 0).const_mul (z : ℂ).re).sub
    ((Real.hasDerivAt_sin 0).const_mul (z : ℂ).im)
  have hi := ((Real.hasDerivAt_sin 0).const_mul (z : ℂ).re).add
    ((Real.hasDerivAt_cos 0).const_mul (z : ℂ).im)
  have h := (((hr.pow 2).const_mul (2 : ℝ)).sub_const 1).add (hi.div_const 2)
  convert h using 1
  · funext θ
    simp only [strand, rotated_re, rotated_im]
    rfl
  · simp
    ring

/-- The positively parametrized left inner strand points upward through the
twist box (X, lines 926–950 and 1034–1035). -/
theorem strandHeight_deriv_pos_of_left_inner {z : Circle}
    (hx : (z : ℂ).re < 0) (hy : 1 / 8 < (z : ℂ).im) :
    0 < deriv (fun θ : ℝ ↦ (strand (z * Circle.exp θ)).2) 0 := by
  rw [(strandHeight_hasDerivAt_rotate z).deriv]
  exact mul_pos_of_neg_of_neg hx (by linarith)

/-- At the unit parameter, the positively oriented crossing core has chart tangent
`(0, 1, 0)` in real, imaginary and height coordinates (X, lines 947–955). -/
theorem crossingCore_tangent_one :
    HasDerivAt (fun θ : ℝ ↦ (crossing (Circle.exp θ)).1.re) 0 0 ∧
      HasDerivAt (fun θ : ℝ ↦ (crossing (Circle.exp θ)).1.im) 1 0 ∧
      HasDerivAt (fun θ : ℝ ↦ (crossing (Circle.exp θ)).2) 0 0 := by
  refine ⟨?_, ?_, hasDerivAt_const _ _⟩
  · simpa [crossing, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] using
      (Real.hasDerivAt_cos 0).sub_const 1
  · simpa [crossing, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] using Real.hasDerivAt_sin 0

end ExoticS4.KnotBar.Satellite.FourPlat
