import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.PDE.Perron.ExteriorCone

/-!
# Exterior cones for differentiable defining functions

The unit outward normal gives the exterior cone condition used for the side annuli
in X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

open Asymptotics Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

namespace ExoticS4

/-- Given a differentiable function `f` at `ξ` with nonzero differential `f'` such that `Ω` lies
locally in the strict sublevel `{x | f x < f ξ}`, `Ω` satisfies the exterior cone condition at `ξ`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_exteriorCone_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} {ξ : E} {f : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' ξ) (hf' : f' ≠ 0)
    (hside : ∀ᶠ x in 𝓝 ξ, x ∈ Ω → f x < f ξ) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c < 1, ∃ ρ > 0,
      ∀ x ∈ Ω, dist x ξ < ρ → ⟪e, x - ξ⟫_ℝ < c * ‖x - ξ‖ := by
  let v : E := (toDual ℝ E).symm f'
  have hv : v ≠ 0 := by
    intro hv
    apply hf'
    calc
      f' = toDual ℝ E v := ((toDual ℝ E).apply_symm_apply f').symm
      _ = 0 := by rw [hv, map_zero]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have herror := hf.isLittleO.bound (show 0 < ‖v‖ / 2 by positivity)
  have hlocal := hside.and herror
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  refine ⟨e, he, 1 / 2, by norm_num, ρ, hρ, fun x hx hdist ↦ ?_⟩
  obtain ⟨hfx, hrem⟩ := hball (mem_ball.mpr hdist)
  have hrem' : -(‖v‖ / 2 * ‖x - ξ‖) ≤ f x - f ξ - f' (x - ξ) :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using hrem)).1
  have hlt : f' (x - ξ) < 1 / 2 * ‖x - ξ‖ * ‖v‖ := by
    linarith only [hfx hx, hrem']
  change ⟪‖v‖⁻¹ • v, x - ξ⟫_ℝ < 1 / 2 * ‖x - ξ‖
  rw [real_inner_smul_left, toDual_symm_apply, ← div_eq_inv_mul]
  exact (div_lt_iff₀ hn).2 hlt

/-- Given an open set `Ω` in a finite-dimensional real inner product space and a differentiable
defining function `f` at `ξ` with nonzero outward differential `f'` such that `Ω` lies locally in
`{x | f x < f ξ}`, there exists a Perron barrier for `Ω` at `ξ` (X, §2.2, lines 652–656, and
§2.4, lines 864–883). -/
theorem exists_isBarrier_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {ξ : E} {f : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hΩ : IsOpen Ω) (hf : HasFDerivAt f f' ξ) (hf' : f' ≠ 0)
    (hside : ∀ᶠ x in 𝓝 ξ, x ∈ Ω → f x < f ξ) :
    ∃ w, TauCeti.IsBarrier Ω ξ w := by
  obtain ⟨e, he, c, hc, ρ, hρ, hcone⟩ := exists_exteriorCone_of_hasFDerivAt hf hf' hside
  exact TauCeti.exists_isBarrier_of_exterior_cone hΩ he hc hρ hcone

end ExoticS4
