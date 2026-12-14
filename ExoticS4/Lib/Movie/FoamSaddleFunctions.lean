module

public import ExoticS4.Lib.Movie.FoamCupModel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth cutoff functions for a collared saddle

The chronological coefficient is constant near both ends, linear near
its unique zero, and the radial cutoff is nonnegative and decreasing.
These functions make the saddle stationary on the whole radial side
collar, rather than allowing its four endpoints to move
(BHPW Figure 1, l.458–487, l.597–627).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped ContDiff

/-- The radial cutoff, equal to one near the origin and zero on the
outer annulus (BHPW l.597–620). -/
def cutoff (s : ℝ) : ℝ := 1 - Real.smoothTransition (4 * s - 1)

/-- The radial cutoff is smooth everywhere (BHPW l.597–620). -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The radial cutoff never changes sign (BHPW l.597–620). -/
theorem cutoff_nonneg (s : ℝ) : 0 ≤ cutoff s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

/-- The cutoff is at most one (BHPW l.597–620). -/
theorem cutoff_le_one (s : ℝ) : cutoff s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- The central disk is unchanged by the cutoff (BHPW l.597–620). -/
theorem cutoff_inner {s : ℝ} (hs : s ≤ 1 / 4) : cutoff s = 1 := by
  simp [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s - 1 ≤ 0)]

/-- The whole outer annulus is stationary (BHPW l.597–620). -/
theorem cutoff_outer {s : ℝ} (hs : 1 / 2 ≤ s) : cutoff s = 0 := by
  simp [cutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * s - 1)]

/-- The cutoff decreases with squared radius (BHPW l.597–620). -/
theorem antitone_cutoff : Antitone cutoff := by
  intro s t h
  exact sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1

/-- Its differential has the sign needed to exclude extra height
critical points in the annulus (BHPW l.597–620). -/
theorem deriv_cutoff_nonpos (s : ℝ) : deriv cutoff s ≤ 0 :=
  antitone_cutoff.deriv_nonpos

/-- The chronological coefficient uses the positive radial rescaling
of the cup construction (BHPW l.597–620). -/
def timeCoefficient (t : ℝ) : ℝ :=
  (4 * t - 2) * FoamCupModel.radialScale ((4 * t - 2) ^ 2)

/-- Smoothness includes the critical height and both ends of each
product collar (BHPW l.597–620). -/
theorem contDiff_timeCoefficient : ContDiff ℝ ∞ timeCoefficient := by
  exact ((contDiff_const.mul contDiff_id).sub contDiff_const).mul
    (FoamCupModel.contDiff_radialScale.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2))

/-- The chronological coefficient vanishes at exactly the central
height (BHPW l.597–620). -/
theorem timeCoefficient_eq_zero_iff (t : ℝ) : timeCoefficient t = 0 ↔ t = 1 / 2 := by
  rw [timeCoefficient, mul_eq_zero]
  have h := (FoamCupModel.radialScale_pos ((4 * t - 2) ^ 2)).ne'
  constructor
  · intro ht
    rcases ht with ht | ht
    · linarith
    · exact (h ht).elim
  · intro ht
    left
    linarith

/-- The incoming coefficient is constant on a whole neighbourhood of
height zero (BHPW l.597–620). -/
theorem timeCoefficient_lower {t : ℝ} (ht : t ≤ 1 / 4) :
    timeCoefficient t = -(1 / 2) := by
  have hs : 1 / 2 ≤ (4 * t - 2) ^ 2 := by nlinarith
  rw [timeCoefficient, FoamCupModel.radialScale_outer hs, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (by linarith : 4 * t - 2 ≤ 0)]
  field_simp [show 4 * t - 2 ≠ 0 by linarith]

/-- The outgoing coefficient is constant near height one
(BHPW l.597–620). -/
theorem timeCoefficient_upper {t : ℝ} (ht : 3 / 4 ≤ t) :
    timeCoefficient t = 1 / 2 := by
  have hs : 1 / 2 ≤ (4 * t - 2) ^ 2 := by nlinarith
  rw [timeCoefficient, FoamCupModel.radialScale_outer hs,
    Real.sqrt_sq (by linarith : 0 ≤ 4 * t - 2)]
  field_simp [show 4 * t - 2 ≠ 0 by linarith]

/-- In the middle band the defining equation is the ordinary Morse
saddle equation (BHPW l.597–620). -/
theorem timeCoefficient_middle {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    timeCoefficient t = 4 * t - 2 := by
  have hs : 4 * (4 * t - 2) ^ 2 - 1 ≤ 0 := by
    nlinarith [ht.1, ht.2, sq_nonneg (4 * t - 2)]
  simp [timeCoefficient, FoamCupModel.radialScale, FoamCupModel.radialDenominator,
    Real.smoothTransition.zero_of_nonpos hs]

/-- The defining equation is transverse to time at its sole spatial
critical point (BHPW l.597–620). -/
theorem hasDerivAt_timeCoefficient_center : HasDerivAt timeCoefficient 4 (1 / 2) := by
  have h : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 (1 / 2) := by
    simpa using (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).sub_const 2)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 8 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 5 / 8)] with t ht
  exact timeCoefficient_middle ⟨ht.1.le, ht.2.le⟩

end ExoticS4.Movie.FoamSaddleModel
