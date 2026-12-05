/-
Supported small displacement interpolations for GM.6a (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.LocalFactors
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend

/-!
# Small displacement motions in an oriented disc

Lipschitz-small smooth displacements interpolate to the identity through actual
smooth diffeotopies with jointly smooth inverse. Compact support allows extension
through an oriented global disc to the existing ball-supported motion structure.
Finite spatial fragmentation of an arbitrary ambient motion is still separate.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric unitInterval
open scoped Manifold ContDiff Topology NNReal

/-- Smooth transition parameters have norm at most one. -/
theorem norm_smoothTransition_le_one (t : ℝ) : ‖Real.smoothTransition t‖ ≤ 1 := by
  simpa only [Real.norm_of_nonneg (Real.smoothTransition.nonneg t)] using
    Real.smoothTransition.le_one t

/-- The inverse displacement interpolation is jointly smooth. -/
theorem contDiff_smallDisplacement_inverse {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 =>
      (hlip.idAddSmulHomeomorph hK (Real.smoothTransition q.1)
        (norm_smoothTransition_le_one q.1)).symm q.2) := by
  exact contDiff_iff_contDiffAt.mpr fun q =>
    hlip.contDiffAt_idAddSmulHomeomorph_symm hK Real.smoothTransition.contDiff
      norm_smoothTransition_le_one isOpen_univ hu.contDiffOn (by simp) (mem_univ _)

/-- Restrict the smooth inverse family to the time interval. -/
theorem contMDiff_smallDisplacement_inverse {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (fun p : I × E4 =>
      (hlip.idAddSmulHomeomorph hK (Real.smoothTransition (p.1 : ℝ))
        (norm_smoothTransition_le_one p.1)).symm p.2) := by
  have hinc : ContMDiff ((𝓡∂ 1).prod (𝓡 4)) 𝓘(ℝ, ℝ × E4) ∞
      (fun p : I × E4 => ((p.1 : ℝ), p.2)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hinv : ContMDiff 𝓘(ℝ, ℝ × E4) 𝓘(ℝ, E4) ∞
      (fun q : ℝ × E4 =>
        (hlip.idAddSmulHomeomorph hK (Real.smoothTransition q.1)
          (norm_smoothTransition_le_one q.1)).symm q.2) :=
    (contDiff_smallDisplacement_inverse hu hlip hK).contMDiff
  exact hinv.comp hinc

/-- Smooth interpolation of a Lipschitz-small displacement. -/
def smallDisplacementMotion {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) :
    TauCeti.Diffeotopy (𝓡 4) ∞ E4 where
  toDiffeomorph :=
    { toFun := fun p => (p.1, p.2 + Real.smoothTransition (p.1 : ℝ) • u p.2)
      invFun := fun p => (p.1,
        (hlip.idAddSmulHomeomorph hK (Real.smoothTransition (p.1 : ℝ))
          (norm_smoothTransition_le_one p.1)).symm p.2)
      left_inv := fun p => by
        exact Prod.ext rfl (by simpa only [LipschitzWith.coe_idAddSmulHomeomorph] using
          ((hlip.idAddSmulHomeomorph hK
          (Real.smoothTransition (p.1 : ℝ))
          (norm_smoothTransition_le_one p.1)).symm_apply_apply p.2))
      right_inv := fun p => by
        exact Prod.ext rfl (by simpa only [LipschitzWith.coe_idAddSmulHomeomorph] using
          ((hlip.idAddSmulHomeomorph hK (Real.smoothTransition (p.1 : ℝ))
            (norm_smoothTransition_le_one p.1)).apply_symm_apply p.2))
      contMDiff_toFun := contMDiff_fst.prodMk
        (contMDiff_snd.add
          ((Real.smoothTransition.contDiff.contMDiff.comp
            (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).smul
            (hu.contMDiff.comp contMDiff_snd)))
      contMDiff_invFun := contMDiff_fst.prodMk
        (contMDiff_smallDisplacement_inverse hu hlip hK) }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    change x + Real.smoothTransition 0 • u x = x
    simp only [Real.smoothTransition.zero, zero_smul, add_zero]

@[simp] theorem smallDisplacementMotion_apply {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) (p : I × E4) :
    smallDisplacementMotion hu hlip hK p =
      p.2 + Real.smoothTransition (p.1 : ℝ) • u p.2 := rfl

/-- The interpolation fixes every zero of its displacement at every time. -/
theorem smallDisplacementMotion_fix {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1)
    {x : E4} (hx : u x = 0) (t : I) : smallDisplacementMotion hu hlip hK (t, x) = x := by
  simp only [smallDisplacementMotion_apply, hx, smul_zero, add_zero]

/-- The prescribed displacement is the exact endpoint. -/
theorem smallDisplacementMotion_final {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) (x : E4) :
    (smallDisplacementMotion hu hlip hK).final x = x + u x := by
  simp only [TauCeti.Diffeotopy.final_apply, smallDisplacementMotion_apply,
    Set.Icc.coe_one, Real.smoothTransition.one, one_smul]

/-- Extend a compactly supported small displacement in an oriented disc to an
actual ball-supported ambient motion, with the exact interpolation on the disc. -/
theorem exists_supportedMotion_smallDisplacement {X : ClosedSmooth4} {o : X.Orientation}
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {u : E4 → E4} {K : ℝ≥0} (hu : ContDiff ℝ ∞ u) (hcompact : HasCompactSupport u)
    (hlip : LipschitzWith K u) (hK : K < 1) :
    ∃ a : SupportedMotion X o, range a.chart ⊆ range f ∧
      ∀ t y, a.motion (t, f y) = f (y + Real.smoothTransition (t : ℝ) • u y) := by
  have hlocal := f.isLocalDiffeomorph rfl (by simp)
  obtain ⟨Φ, hΦf, hfix⟩ := TauCeti.Diffeotopy.exists_extend_of_isCompact hlocal
    (hlocal.isLocalHomeomorph.isOpenEmbedding_of_injective f.isEmbedding.injective)
    (smallDisplacementMotion hu hlip hK) hcompact
    (fun t x hx => smallDisplacementMotion_fix hu hlip hK
      (image_eq_zero_of_notMem_tsupport hx) t)
  obtain ⟨β, hβ, hcover, hβf⟩ := exists_ballChart_cover_compact f hfo
    (hcompact.image f.contMDiff.continuous) (image_subset_range _ _)
  exact ⟨⟨β, hβ, Φ, fun t x hx => hfix t x (fun hxK => hx (hcover hxK))⟩,
    hβf, fun t y => by simpa only [smallDisplacementMotion_apply] using hΦf t y⟩

/-- A uniform derivative bound supplies the Lipschitz hypothesis for interpolation. -/
theorem lipschitzWith_of_smallDisplacement_fderiv {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hbound : ∀ x, ‖fderiv ℝ u x‖ ≤ (K : ℝ)) :
    LipschitzWith K u := by
  exact lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp))
    (fun x => by exact_mod_cast hbound x)

end ExoticS4.Movie
