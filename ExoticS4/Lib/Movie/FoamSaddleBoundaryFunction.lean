module

public import ExoticS4.Lib.Movie.FoamSaddleFunctions
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth parametrization of the saddle ends

The increasing function `s ↦ s - cutoff(s)` has everywhere positive
derivative. Its smooth inverse gives explicit smooth parametrizations
of the two arcs at each end, including the stationary radial segments
(BHPW l.597–620).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FoamSaddleModel

open Set Function Topology
open scoped ContDiff

/-- The scalar change of squared radius for the two end arcs
(BHPW l.597–620). -/
def radiusChange (s : ℝ) : ℝ := s - cutoff s

/-- The scalar change is smooth (BHPW l.597–620). -/
theorem contDiff_radiusChange : ContDiff ℝ ∞ radiusChange := contDiff_id.sub contDiff_cutoff

/-- Its derivative is at least one (BHPW l.597–620). -/
theorem hasDerivAt_radiusChange (s : ℝ) :
    HasDerivAt radiusChange (1 - deriv cutoff s) s :=
  (hasDerivAt_id s).sub (contDiff_cutoff.differentiable (by simp) s).hasDerivAt

/-- The change of radius is strictly increasing (BHPW l.597–620). -/
theorem strictMono_radiusChange : StrictMono radiusChange := by
  intro s t h
  have hc := antitone_cutoff h.le
  dsimp [radiusChange]
  linarith

/-- Every real squared-radius parameter has exactly one inverse image
(BHPW l.597–620). -/
theorem surjective_radiusChange : Surjective radiusChange := by
  intro q
  apply intermediate_value_univ q (q + 1) contDiff_radiusChange.continuous
  constructor
  · exact sub_le_self q (cutoff_nonneg q)
  · dsimp [radiusChange]
    linarith [cutoff_le_one (q + 1)]

/-- The increasing change of radius as an actual homeomorphism
(BHPW l.597–620). -/
def radiusHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective radiusChange strictMono_radiusChange
    surjective_radiusChange).toHomeomorph

/-- The inverse is smooth by the nonvanishing derivative, not merely
continuous (BHPW l.597–620). -/
theorem contDiff_radiusInverse : ContDiff ℝ ∞ radiusHomeomorph.symm := by
  apply radiusHomeomorph.contDiff_symm_deriv
    (f' := fun s => 1 - deriv cutoff s)
  · intro s
    linarith [deriv_cutoff_nonpos s]
  · exact hasDerivAt_radiusChange
  · exact contDiff_radiusChange

/-- The squared spatial radius over the arc parameter `u`
(BHPW l.597–620). -/
def arcRadiusSq (u : ℝ) : ℝ := radiusHomeomorph.symm (u ^ 2)

/-- The inverse radius satisfies its exact defining equation
(BHPW l.597–620). -/
theorem arcRadiusSq_equation (u : ℝ) :
    arcRadiusSq u - cutoff (arcRadiusSq u) = u ^ 2 :=
  radiusHomeomorph.apply_symm_apply (u ^ 2)

/-- The inverse radius is no smaller than the squared arc parameter
(BHPW l.597–620). -/
theorem sq_le_arcRadiusSq (u : ℝ) : u ^ 2 ≤ arcRadiusSq u := by
  linarith [arcRadiusSq_equation u, cutoff_nonneg (arcRadiusSq u)]

/-- Every point of an end arc stays away from the saddle origin
(BHPW l.597–620). -/
theorem arcRadiusSq_pos (u : ℝ) : 0 < arcRadiusSq u := by
  have hn := (sq_nonneg u).trans (sq_le_arcRadiusSq u)
  by_contra h
  have hz : arcRadiusSq u = 0 := le_antisymm (le_of_not_gt h) hn
  have he := arcRadiusSq_equation u
  rw [hz, cutoff_inner (by norm_num : (0 : ℝ) ≤ 1 / 4)] at he
  nlinarith [sq_nonneg u]

/-- Parameters in the compact interval give points in the closed disk
(BHPW l.597–620). -/
theorem arcRadiusSq_le_one {u : ℝ} (hu : u ^ 2 ≤ 1) : arcRadiusSq u ≤ 1 := by
  by_contra h
  have he := arcRadiusSq_equation u
  rw [cutoff_outer (by linarith : 1 / 2 ≤ arcRadiusSq u)] at he
  linarith

/-- Interior parameters give points in the open disk
(BHPW l.597–620). -/
theorem arcRadiusSq_lt_one {u : ℝ} (hu : u ^ 2 < 1) : arcRadiusSq u < 1 := by
  by_contra h
  have he := arcRadiusSq_equation u
  rw [cutoff_outer (by linarith : 1 / 2 ≤ arcRadiusSq u)] at he
  linarith

/-- Outside the central part of the arc, the inverse radius is the
original squared parameter. This yields exact radial segments
(BHPW l.597–620). -/
theorem arcRadiusSq_outer {u : ℝ} (hu : 1 / 2 ≤ u ^ 2) : arcRadiusSq u = u ^ 2 := by
  have he := arcRadiusSq_equation u
  rw [cutoff_outer (hu.trans (sq_le_arcRadiusSq u)), sub_zero] at he
  exact he

/-- The positive sum coordinate of the upper end arc
(BHPW l.597–620). -/
def arcSum (u : ℝ) : ℝ := Real.sqrt (2 * arcRadiusSq u - u ^ 2)

/-- The square-root argument is strictly positive everywhere
(BHPW l.597–620). -/
theorem arcSum_argument_pos (u : ℝ) : 0 < 2 * arcRadiusSq u - u ^ 2 := by
  linarith [arcRadiusSq_pos u, sq_le_arcRadiusSq u]

/-- The whole end-arc parametrization is smooth, including its
radial transitions (BHPW l.597–620). -/
theorem contDiff_arcSum : ContDiff ℝ ∞ arcSum := by
  exact ((contDiff_const.mul (contDiff_radiusInverse.comp (contDiff_id.pow 2))).sub
    (contDiff_id.pow 2)).sqrt (fun u => (arcSum_argument_pos u).ne')

/-- The end-arc sum coordinate is positive (BHPW l.597–620). -/
theorem arcSum_pos (u : ℝ) : 0 < arcSum u := Real.sqrt_pos.mpr (arcSum_argument_pos u)

/-- The square of the sum coordinate retains the exact radius
(BHPW l.597–620). -/
theorem arcSum_sq (u : ℝ) : arcSum u ^ 2 = 2 * arcRadiusSq u - u ^ 2 :=
  Real.sq_sqrt (arcSum_argument_pos u).le

/-- The sum coordinate on the radial parts is the absolute value of
the parameter (BHPW l.597–620). -/
theorem arcSum_outer {u : ℝ} (hu : 1 / 2 ≤ u ^ 2) : arcSum u = |u| := by
  rw [arcSum, arcRadiusSq_outer hu, show 2 * u ^ 2 - u ^ 2 = u ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

end ExoticS4.Movie.FoamSaddleModel
