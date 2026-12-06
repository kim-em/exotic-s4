/-
A smooth ball correction and the next fragmentation residual (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.ResidualFamilies

/-!
# One step of the finite spatial induction

A correction of a smooth residual family has a jointly smooth endpoint and inverse.
The next residual therefore satisfies the same regularity invariant. Every fixed
point of the old residual is fixed by the correction throughout its motion.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Movie
open Set Metric Function
open scoped Manifold ContDiff Topology NNReal
variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Keep a specified compact support certificate when extending a displacement.
This common support is essential for smooth dependence on external parameters. -/
theorem exists_supportedMotion_displacement_support
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {u : E4 → E4} (hu : ContDiff ℝ ∞ u)
    (hlip : LipschitzWith (1 / 2) u) {K : Set E4} (hK : IsCompact K)
    (hzero : ∀ y ∉ K, u y = 0) :
    ∃ a : SupportedMotion X o, range a.chart ⊆ range f ∧
      (∀ t y, a.motion (t, f y) = f (y + Real.smoothTransition (t : ℝ) • u y)) ∧
      ∀ t x, x ∉ f '' K → a.motion (t, x) = x := by
  obtain ⟨Φ, hΦf, hfix⟩ := TauCeti.Diffeotopy.exists_extend_of_isCompact
    (f.isLocalDiffeomorph rfl (by simp))
    ((f.isLocalDiffeomorph rfl (by simp)).isLocalHomeomorph.isOpenEmbedding_of_injective
      f.isEmbedding.injective)
    (smallDisplacementMotion hu hlip (by norm_num)) hK
    (fun t y hy => smallDisplacementMotion_fix hu hlip (by norm_num) (hzero y hy) t)
  obtain ⟨β, hβ, hcover, hβf⟩ := exists_ballChart_cover_compact f hfo
    (hK.image f.contMDiff.continuous) (image_subset_range _ _)
  exact ⟨⟨β, hβ, Φ, fun t x hx => hfix t x (fun hxK => hx (hcover hxK))⟩,
    hβf, fun t y => by simpa only [smallDisplacementMotion_apply] using hΦf t y, hfix⟩

/-- Construct a smooth family of actual ball-supported corrections of a smooth
stationary residual. The next residual is smooth because the endpoint inverse is
jointly smooth. All old fixed points are protected throughout each correction. -/
theorem exists_smooth_residual_step
    {R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    {T : Set FragmentParameter} (hT : IsCompact T)
    (hstationary : ∀ p ∈ T, R p = Diffeomorph.refl (𝓡 4) X ∞)
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    ∃ (U : Set FragmentParameter) (a : FragmentParameter → SupportedMotion X o),
      IsOpen U ∧ T ⊆ U ∧
      ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
        (fun q : FragmentParameter × X => (a q.1).motion.final q.2) ∧
      (∀ p, range (a p).chart ⊆ range f) ∧
      (∀ p ∈ U, ∀ y, χ y = 1 → (a p).motion.final (f y) = R p (f y)) ∧
      (∀ p x, R p x = x → ∀ t, (a p).motion (t, x) = x) := by
  obtain ⟨U, u, hU, hTU, hu, hlip, hzero, hagree, hprotect⟩ :=
    exists_residual_cutoff_family hR hT hstationary f hχ hcompact
  have hup (p : FragmentParameter) : ContDiff ℝ ∞ (u p) := by
    simpa only [Function.uncurry_def, Function.comp_def, id_eq] using
      hu.comp (contDiff_const.prodMk contDiff_id)
  choose a ha heq hfix using fun p => exists_supportedMotion_displacement_support
    f hfo (hup p) (hlip p) hcompact (hzero p)
  have hfinal (p) (y) : (a p).motion.final (f y) = f (y + u p y) := by
    simpa only [TauCeti.Diffeotopy.final_apply, Set.Icc.coe_one,
      Real.smoothTransition.one, one_smul] using heq p 1 y
  refine ⟨U, a, hU, hTU, contMDiff_disc_family f hcompact hu hfinal
    (fun p x hx => by simpa only [TauCeti.Diffeotopy.final_apply] using hfix p 1 x hx), ha,
    fun p hp y hy => (hfinal p y).trans (hagree p hp y hy), ?_⟩
  intro p x hx t
  by_cases hxf : x ∈ range f
  · obtain ⟨y, rfl⟩ := hxf
    simpa only [hprotect p y hx, smul_zero, add_zero] using heq p t y
  · exact hfix p t x (fun hm => hxf (image_subset_range _ _ hm))

/-- Remove the correction on the left: the coordinate order is `a⁻¹ ∘ R`. -/
def residualFamily (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (a : FragmentParameter → SupportedMotion X o) (p : FragmentParameter) :
    X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X := (R p).trans (a p).motion.final.symm

/-- Smoothness, and hence fresh C¹ control, survives each residual correction. -/
theorem contMDiff_residualFamily
    {R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    {a : FragmentParameter → SupportedMotion X o}
    (ha : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => (a q.1).motion.final q.2)) :
    ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => residualFamily R a q.1 q.2) := by
  exact (Diffeomorph.contMDiff_symm_family (f := fun p => (a p).motion.final) ha (by simp)).comp
    (contMDiff_fst.prodMk hR)

/-- Exact agreement kills the residual on the new core. -/
theorem residualFamily_fix_of_agree
    (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (a : FragmentParameter → SupportedMotion X o) (p : FragmentParameter)
    {x : X} (hx : (a p).motion.final x = R p x) : residualFamily R a p x = x := by
  simp only [residualFamily, Diffeomorph.coe_trans, comp_apply, ← hx,
    Diffeomorph.symm_apply_apply]

/-- Fixed points from all previous cores survive removal of the next correction. -/
theorem residualFamily_fix
    (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (a : FragmentParameter → SupportedMotion X o) (p : FragmentParameter)
    {x : X} (hR : R p x = x) (ha : (a p).motion.final x = x) :
    residualFamily R a p x = x :=
  residualFamily_fix_of_agree R a p (ha.trans hR.symm)

/-- Recover the previous residual without commuting any factors. -/
theorem residualFamily_recover
    (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (a : FragmentParameter → SupportedMotion X o) (p : FragmentParameter) :
    (residualFamily R a p).trans (a p).motion.final = R p := by
  simp only [residualFamily, Diffeomorph.trans_assoc, Diffeomorph.symm_trans_self,
    Diffeomorph.trans_refl]

end ExoticS4.Movie
