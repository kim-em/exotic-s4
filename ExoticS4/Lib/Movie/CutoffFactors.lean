/-
Localized displacement factors for GM.6a (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.SmallDisplacement
public import TauCeti.Analysis.Calculus.ContDiff.Cutoff

/-!
# Cutoff factors with exact smooth interpolation

A sufficiently small coordinate map can be localized by any fixed smooth compact
cutoff. The resulting displacement is globally Lipschitz-small and therefore
produces an actual ball-supported motion. This supplies a local construction;
covering and the finite residual induction are still separate.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter
open scoped Manifold ContDiff Topology NNReal

/-- A compact cutoff has a quantitative `C¹` threshold making its localized
displacement smooth, compactly supported and globally Lipschitz with constant `1/2`.
The coordinate map itself need only be smooth near the cutoff's closed support. -/
theorem exists_lipschitz_cutoff_displacement {χ : E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    ∃ ε > 0, ∀ g : E4 → E4,
      (∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ g x) →
      (∀ x ∈ tsupport χ, ‖g x - x‖ ≤ ε) →
      (∀ x ∈ tsupport χ, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ ≤ ε) →
      ContDiff ℝ ∞ (fun x => χ x • (g x - x)) ∧
      HasCompactSupport (fun x => χ x • (g x - x)) ∧
      LipschitzWith (1 / 2) (fun x => χ x • (g x - x)) := by
  obtain ⟨B₀, hB₀⟩ := hcompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hcompact.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  let B := max B₀ 0 + max B₁ 0 + 1
  have hB : 0 < B := by positivity
  refine ⟨1 / (4 * B), by positivity, fun g hg hg₀ hg₁ => ?_⟩
  have hu : ContDiff ℝ ∞ (fun x => χ x • (g x - x)) := by
    simpa only [Pi.sub_apply, id_eq, add_sub_cancel_left] using
      (hχ.contDiff_cutoff_perturbation_of_contDiffAt hg).sub contDiff_id
  refine ⟨hu, hcompact.smul_right, lipschitzWith_of_smallDisplacement_fderiv hu ?_⟩
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hraw := DifferentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le_of_bounds
      (hχ.differentiable (by simp) x) ((hg x hx).differentiableAt (by simp))
      ((hB₀ x hx).trans (le_max_left B₀ 0))
      ((hB₁ x hx).trans (le_max_left B₁ 0)) (hg₀ x hx) (hg₁ x hx)
    have hd : fderiv ℝ (fun y => y + χ y • (g y - y)) x =
        ContinuousLinearMap.id ℝ E4 + fderiv ℝ (fun y => χ y • (g y - y)) x :=
      ((hasFDerivAt_id x).add (hu.differentiable (by simp) x).hasFDerivAt).fderiv
    have hbound : ‖fderiv ℝ (fun x => χ x • (g x - x)) x‖ ≤
        (max B₀ 0 + max B₁ 0) * (1 / (4 * B)) := by
      simpa only [hd, add_sub_cancel_left] using hraw
    have hBprod : B * (1 / (4 * B)) = 1 / 4 := by field_simp
    have hmul : (max B₀ 0 + max B₁ 0) * (1 / (4 * B)) ≤ B * (1 / (4 * B)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    exact hbound.trans (hmul.trans (hBprod.le.trans (by norm_num)))
  · have hzero : fderiv ℝ (fun x => χ x • (g x - x)) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hx (tsupport_smul_subset_left χ (fun y => g y - y) h))
    simp only [hzero, norm_zero, NNReal.coe_nonneg]

/-- Construct the actual ambient cutoff factor. Its endpoint agrees with `g`
where the cutoff equals one and fixes every zero of the displacement at all times. -/
theorem exists_supportedMotion_cutoff {X : ClosedSmooth4} {o : X.Orientation}
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    ∃ ε > 0, ∀ g : E4 → E4,
      (∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ g x) →
      (∀ x ∈ tsupport χ, ‖g x - x‖ ≤ ε) →
      (∀ x ∈ tsupport χ, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ ≤ ε) →
      ∃ a : SupportedMotion X o, range a.chart ⊆ range f ∧
        (∀ t y, a.motion (t, f y) =
          f (y + Real.smoothTransition (t : ℝ) • (χ y • (g y - y)))) ∧
        (∀ y, χ y = 1 → a.motion.final (f y) = f (g y)) ∧
        (∀ t y, g y = y → a.motion (t, f y) = f y) := by
  obtain ⟨ε, hε, hlocal⟩ := exists_lipschitz_cutoff_displacement hχ hcompact
  refine ⟨ε, hε, fun g hg hg₀ hg₁ => ?_⟩
  obtain ⟨hu, huc, hulip⟩ := hlocal g hg hg₀ hg₁
  obtain ⟨a, haf, heq⟩ := exists_supportedMotion_smallDisplacement f hfo hu huc hulip
    (by norm_num : (1 / 2 : ℝ≥0) < 1)
  refine ⟨a, haf, heq, ?_, ?_⟩
  · intro y hy
    simpa only [TauCeti.Diffeotopy.final_apply, Set.Icc.coe_one,
      Real.smoothTransition.one, hy, one_smul, add_sub_cancel] using heq 1 y
  · intro t y hy
    simpa only [hy, sub_self, smul_zero, add_zero] using heq t y

/-- Removing a local correction from the left fixes each point where the
correction agrees with the original endpoint. This determines the residual order. -/
theorem residual_final_fix_of_agree {X : ClosedSmooth4} {o : X.Orientation}
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a : SupportedMotion X o)
    {x : X} (hx : Φ.final x = a.motion.final x) :
    (Φ.trans a.motion.symm).final x = x := by
  simp only [TauCeti.Diffeotopy.final_trans, TauCeti.Diffeotopy.final_symm,
    Diffeomorph.coe_trans, Function.comp_apply, hx, Diffeomorph.symm_apply_apply]

/-- The residual and the local correction recover the original endpoint exactly. -/
theorem residual_final_recover {X : ClosedSmooth4} {o : X.Orientation}
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a : SupportedMotion X o) :
    (Φ.trans a.motion.symm).final.trans a.motion.final = Φ.final := by
  simp only [TauCeti.Diffeotopy.final_trans, TauCeti.Diffeotopy.final_symm,
    Diffeomorph.trans_assoc, Diffeomorph.symm_trans_self, Diffeomorph.trans_refl]

/-- Protected fixed points survive a local correction and its residual throughout time. -/
theorem residual_fix {X : ClosedSmooth4} {o : X.Orientation}
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a : SupportedMotion X o)
    {x : X} (hΦ : ∀ t, Φ (t, x) = x) (ha : ∀ t, a.motion (t, x) = x) (t) :
    (Φ.trans a.motion.symm) (t, x) = x := by
  simpa only [TauCeti.Diffeotopy.trans_apply, hΦ t] using
    a.motion.symm_apply_eq_self_iff.mpr (ha t)

end ExoticS4.Movie
