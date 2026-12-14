import ExoticS4.Paper.Manifold.SatelliteRadialOuterCut
import ExoticS4.Paper.Manifold.SatelliteRadialOuterRegular

/-!
# The derivative of the native radius at a regular outer rim

The smoothed radial parametrization of the end pants uses distance from
the strand center. The native outer seam uses distance from the center of
the outer disk. The squared norm of the planar ray gives the derivative
of the native radius in the radial parameter at the outer rim
(Paper X, §2.2, lines 652–656 and §2.4, lines 857–898).
-/

open TauCeti Set

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle

private theorem norm_sq_ray (b : Bool) (w : Circle) (r : ℝ) :
    ‖ray b w r‖ ^ 2 = r ^ 2 + 2 * r * (center b).re * (w : ℂ).re + (center b).re ^ 2 := by
  let c := (center b).re
  have hc : center b = (c : ℂ) := by cases b <;> rfl
  have hw := congrArg (fun x : ℝ ↦ x ^ 2) (Circle.norm_coe w)
  rw [Complex.sq_norm, Complex.normSq_apply] at hw
  change ‖ray b w r‖ ^ 2 = r ^ 2 + 2 * r * c * (w : ℂ).re + c ^ 2
  rw [Complex.sq_norm, ray, hc, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero, zero_add]
  linear_combination r ^ 2 * hw

/-- Given a direction with facing coordinate strictly less than `1 / 4`,
the derivative in the radial parameter at `1` of the distance from the
outer disk center is one sixteenth of the sum of the strand-centered radius
and the scalar projection of the strand center onto the ray direction
(for the end pants of Paper X, §2.2, lines 652–656 and §2.4, lines 857–898). -/
theorem hasDerivAt_nativeRimRadius (b : Bool) {θ : ℝ}
    (hθ : facing b (Circle.exp θ) < 1 / 4) :
    HasDerivAt (fun t ↦ ‖ray b (Circle.exp θ) (radius b θ t)‖)
      ((radius b θ 1 + (center b).re * (Circle.exp θ : ℂ).re) / 16) 1 := by
  let w := Circle.exp θ
  let c := (center b).re
  let k := c * (w : ℂ).re
  let r := radius b θ
  let Q : ℝ → ℝ := fun t ↦ r t ^ 2 + 2 * k * r t + c ^ 2
  have hnorm (t : ℝ) : ‖ray b w (r t)‖ ^ 2 = Q t := by
    rw [norm_sq_ray]
    dsimp [Q, k]
    ring
  have hrim : ‖ray b w (r 1)‖ = 2 := by
    change ‖ray b (Circle.exp θ) (radius b θ 1)‖ = 2
    rw [radius_one, ← outerRadius_exp, ← halfAnnulus_outer]
    exact (halfAnnulus_on_rim b w).mpr hθ.le
  have h4 : Q 1 = 4 := by rw [← hnorm 1, hrim]; norm_num
  have hr := hasDerivAt_radius_one_of_slopes_ne b ((slopeB_lt_slopeA_iff_facing b θ).mpr hθ).ne'
  have hQ : HasDerivAt Q ((r 1 + k) / 4) 1 := by
    convert ((hr.pow 2).add (hr.const_mul (2 * k))).add_const (c ^ 2) using 1
    change (r 1 + k) / 4 = (2 : ℝ) * r 1 ^ (2 - 1) * (1 / 8) + 2 * k * (1 / 8)
    norm_num
    ring
  have hsqrt := (Real.hasDerivAt_sqrt (show Q 1 ≠ 0 by rw [h4]; norm_num)).comp 1 hQ
  rw [h4, show √(4 : ℝ) = 2 by norm_num] at hsqrt
  have he : Real.sqrt ∘ Q = fun t ↦ ‖ray b w (r t)‖ := by
    funext t
    rw [Function.comp_apply, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
  rw [he] at hsqrt
  convert hsqrt using 1
  dsimp [r, k, c, w]
  ring

/-- Given a direction with facing coordinate strictly less than `1 / 4`,
the derivative of the native radius in the radial parameter at `1` is
strictly positive for either end-pants strand
(Paper X, §2.2, lines 652–656 and §2.4, lines 857–898). -/
theorem deriv_nativeRimRadius_pos (b : Bool) {θ : ℝ}
    (hθ : facing b (Circle.exp θ) < 1 / 4) :
    0 < deriv (fun t ↦ ‖ray b (Circle.exp θ) (radius b θ t)‖) 1 := by
  rw [(hasDerivAt_nativeRimRadius b hθ).deriv]
  let w := Circle.exp θ
  let c := (center b).re
  let r := radius b θ 1
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1 / 4).trans_le
    (radius_mem_Icc b θ (show (1 : ℝ) ∈ Icc 0 1 by norm_num)).1
  have hc : c ^ 2 ≤ 1 := by cases b <;> norm_num [c, EndPantsAnnuli.center]
  have hnorm : ‖ray b w r‖ = 2 := by
    change ‖ray b (Circle.exp θ) (radius b θ 1)‖ = 2
    rw [radius_one, ← outerRadius_exp, ← halfAnnulus_outer]
    exact (halfAnnulus_on_rim b w).mpr hθ.le
  have h := norm_sq_ray b w r
  rw [hnorm] at h
  change (2 : ℝ) ^ 2 = r ^ 2 + 2 * r * c * (w : ℂ).re + c ^ 2 at h
  apply div_pos _ (by norm_num)
  change 0 < r + c * (w : ℂ).re
  by_contra! hbad
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hbad, sq_nonneg r]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle
