module

public import TauCeti.Analysis.Calculus.Gradient.InteriorBall
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Interior tangent balls at regular sublevels

A regular `C²` sublevel admits an interior tangent ball whose closed ball meets the
level set only at the contact point. This is the ball condition for the Hopf
boundary lemma used to compare cuff markings in the formalization of Paper X, §2.2,
lines 652–656, and §2.4, lines 864–883.
-/

public section

open Filter Metric Set
open scoped Topology

namespace ExoticS4

/-- Shrinking a tangent ball by a factor of two about its point of tangency puts its
punctured closed ball inside the original open ball. -/
private theorem exists_puncturedClosedBall_subset_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p y : E} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ sphere y r) :
    ∃ c : E, ∃ R > 0, p ∈ sphere c R ∧ closedBall c R \ {p} ⊆ ball y r := by
  let c := y + (1 / 2 : ℝ) • (p - y)
  have hpc : p - c = (1 / 2 : ℝ) • (p - y) := by
    dsimp [c]
    module
  have hnorm : ‖p - y‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hp
  refine ⟨c, r / 2, by positivity, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, hpc, norm_smul, hnorm]
    norm_num
    ring
  · rintro z ⟨hz, hzp⟩
    rw [mem_closedBall, dist_eq_norm] at hz
    have hne : (2 : ℝ) • (z - c) ≠ p - y := by
      intro he
      apply hzp
      rw [mem_singleton_iff]
      have h := congrArg (fun x : E ↦ (1 / 2 : ℝ) • x) he
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, ← hpc] at h
      exact sub_left_inj.mp h
    have hzle : ‖(2 : ℝ) • (z - c)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hsum : (1 / 2 : ℝ) • ((2 : ℝ) • (z - c)) + (1 / 2 : ℝ) • (p - y) =
        z - y := by
      dsimp [c]
      module
    rw [mem_ball, dist_eq_norm, ← hsum]
    exact norm_combo_lt_of_ne hzle hnorm.le hne (by norm_num) (by norm_num) (by norm_num)

/-- Given a `C²` function `ρ` at `p` with `fderiv ℝ ρ p ≠ 0` and a neighborhood `U ∈ 𝓝 p`, there
exists an interior tangent ball whose punctured closed ball lies in `{z | ρ z < ρ p} ∩ U`, with
`e` the outward unit radial vector at `p`. -/
theorem exists_puncturedClosedBall_subset_regularSublevel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : E → ℝ} {p : E} (hρ : ContDiffAt ℝ 2 ρ p)
    (hreg : fderiv ℝ ρ p ≠ 0) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ c e : E, ∃ R > 0, ‖e‖ = 1 ∧ p = c + R • e ∧
      closedBall c R \ {p} ⊆ {z | ρ z < ρ p} ∩ U := by
  obtain ⟨y, r, hr, hp, hball⟩ := hρ.exists_ball_subset_lt_of_fderiv_ne_zero hreg hU
  obtain ⟨c, R, hR, hc, hsub⟩ := exists_puncturedClosedBall_subset_ball hr hp
  let e := R⁻¹ • (p - c)
  have hpc : ‖p - c‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hc
  refine ⟨c, e, R, hR, ?_, ?_, hsub.trans hball⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hpc, inv_mul_cancel₀ hR.ne']
  · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

end ExoticS4
