/- Fixed radial collars for planar smoothings (F l.1189–1195, 1281–1282). -/
module

public import ExoticS4.Lib.Movie.SquareSmoothing
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A smooth coefficient for fixed radial endpoint collars

The coefficient vanishes up to one quarter and equals the parameter from
one half onwards. Pairing its values at t and 1-t leaves radial segments
on both endpoint neighborhoods, with no stationary points on the arc.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function Real
open scoped ContDiff

/-- A smooth coefficient, flat near zero and linear beyond one half
(F l.1189–1195, 1281–1282). -/
def squareCollarCoefficient (t : ℝ) : ℝ := t * smoothTransition (4 * t - 1)

/-- The coefficient vanishes on a fixed initial neighborhood
(F l.1189–1195, 1281–1282). -/
theorem squareCollarCoefficient_zero {t : ℝ} (ht : t ≤ 1 / 4) :
    squareCollarCoefficient t = 0 := by
  simp [squareCollarCoefficient, smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0)]

/-- The coefficient is exactly linear beyond one half
(F l.1189–1195, 1281–1282). -/
theorem squareCollarCoefficient_eq {t : ℝ} (ht : 1 / 2 ≤ t) :
    squareCollarCoefficient t = t := by
  simp [squareCollarCoefficient, smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1)]

/-- Smoothness holds on the whole real line, including both joins
(F l.1189–1195, 1281–1282). -/
theorem contDiff_squareCollarCoefficient : ContDiff ℝ ∞ squareCollarCoefficient :=
  contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The coefficient is nonnegative for a nonnegative parameter
(F l.1189–1195, 1281–1282). -/
theorem squareCollarCoefficient_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ squareCollarCoefficient t :=
  mul_nonneg ht (smoothTransition.nonneg _)

/-- The coefficient does not exceed a nonnegative parameter
(F l.1189–1195, 1281–1282). -/
theorem squareCollarCoefficient_le {t : ℝ} (ht : 0 ≤ t) :
    squareCollarCoefficient t ≤ t :=
  mul_le_of_le_one_right ht (smoothTransition.le_one _)

/-- The actual derivative used for regularity of the smoothing
(F l.1189–1195, 1281–1282). -/
theorem hasDerivAt_squareCollarCoefficient (t : ℝ) :
    HasDerivAt squareCollarCoefficient
      (smoothTransition (4 * t - 1) + t * (deriv smoothTransition (4 * t - 1) * 4)) t := by
  convert (hasDerivAt_id t).mul
    (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul 4).sub_const 1)) using 1
  all_goals first | rfl | simp

/-- The coefficient derivative is nonnegative at nonnegative parameters
(F l.1189–1195, 1281–1282). -/
theorem deriv_squareCollarCoefficient_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv squareCollarCoefficient t :=
  (hasDerivAt_squareCollarCoefficient t).deriv.symm ▸
    add_nonneg (smoothTransition.nonneg _)
      (mul_nonneg ht (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)))

/-- On the linear part the derivative is at least one, including the
junction at one half (F l.1189–1195, 1281–1282). -/
theorem one_le_deriv_squareCollarCoefficient {t : ℝ} (ht : 1 / 2 ≤ t) :
    1 ≤ deriv squareCollarCoefficient t :=
  calc
    1 = smoothTransition (4 * t - 1) :=
      (smoothTransition.one_of_one_le (by linarith)).symm
    _ ≤ smoothTransition (4 * t - 1) + t * (deriv smoothTransition (4 * t - 1) * 4) :=
      le_add_of_nonneg_right (mul_nonneg (by linarith)
        (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)))
    _ = deriv squareCollarCoefficient t := (hasDerivAt_squareCollarCoefficient t).deriv.symm

/-- The two complementary coefficients determine the original interval
parameter exactly (F l.1189–1195, 1281–1282). -/
theorem squareCollarCoefficient_pair_injective {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h₀ : squareCollarCoefficient (1 - t) = squareCollarCoefficient (1 - u))
    (h₁ : squareCollarCoefficient t = squareCollarCoefficient u) : t = u := by
  by_cases ht' : 1 / 2 ≤ t
  all_goals by_cases hu' : 1 / 2 ≤ u
  all_goals first
    | exact (squareCollarCoefficient_eq ht').symm.trans (h₁.trans (squareCollarCoefficient_eq hu'))
    | linarith [squareCollarCoefficient_eq ht', squareCollarCoefficient_le hu.1]
    | linarith [squareCollarCoefficient_eq hu', squareCollarCoefficient_le ht.1]
    | linarith [squareCollarCoefficient_eq (t := 1 - t) (by linarith),
        squareCollarCoefficient_eq (t := 1 - u) (by linarith)]

/-- At least one of the complementary coefficients is at least one
half; the pair therefore avoids the center (F l.1189–1195, 1281–1282). -/
theorem squareCollarCoefficient_sum_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < squareCollarCoefficient (1 - t) + squareCollarCoefficient t := by
  by_cases ht' : 1 / 2 ≤ t
  all_goals first
    | linarith [squareCollarCoefficient_eq ht',
        squareCollarCoefficient_nonneg (t := 1 - t) (by linarith [ht.2])]
    | linarith [squareCollarCoefficient_eq (t := 1 - t) (by linarith),
        squareCollarCoefficient_nonneg ht.1]

end ExoticS4.Movie.SmoothSphericalCrossings
