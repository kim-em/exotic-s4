/-
Supported local isotopy sections for labelled closed 3-balls in an open interior region.
-/
module

public import ExoticS4.Lib.Annular.FramedExterior

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley.Convergence
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Supported local isotopy sections for interior closed 3-balls

Let `N` be a Hausdorff, second-countable smooth 3-manifold (possibly with corners), and let `U` be
an open subset of its interior. Given finitely many pairwise disjoint orientation-preserving smooth
embeddings `e : Fin (n + 1) → C^∞⟮𝓡∂ 3, D₃; I, N⟯` into `U`, nearby tuples are reached by a
continuous family of ambient diffeomorphisms from the identity, supported in a fixed compact subset
of `U`, stationary at the reference configuration, and with inverses varying continuously in the
weak Whitney topology.

The construction proceeds in four stages:
1. **Continuous Seeley extension on `D₃`** (`ballSeeleyExt`): using radial cutoffs and
   `TauCeti.HalfSpaceExtension.seeleyExtension`, construct a continuous linear extension operator
   `C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯ → C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, F), F⟯` agreeing with `f` on `D₃`.
2. **Open-ball chart extension** (`exists_openBall_extension`): extend a single smooth embedding
   `e₀ : D₃ → V` (`V ⊆ I.interior N`) to a diffeomorphism `ψ : ball 0 (1 + 2δ) ≃ₘ W₀ ⊆ V` via
   `IsCompact.exists_euclidean_retraction` and `ballSeeleyExt`.
3. **Single-ball supported local isotopy section** (`exists_singleBallMotion`): for `e'` near `e₀`,
   extend `ψ⁻¹ ∘ e' - id` by `ballSeeleyExt`, cut off inside `ball 0 (1 + δ)`, deform linearly
   from `id` to `id + ρ • E(ψ⁻¹ ∘ e' - id)` via `LipschitzWith.idAddDiffeomorph`, obtain weak
   Whitney continuity of inverses on a compact enclosing ball from `TauCeti.continuous_symm`, and
   extend by the identity to `N` via `IsLocalDiffeomorph.exists_diffeomorph_extend_of_isCompact`.
4. **Finite disjoint assembly** (`hasSupportedBallSections_of_subset_interior`): separate the
   pairwise disjoint compact balls in `U` and compose the single-ball motions.
-/

noncomputable section

open Set Metric Filter Topology TopologicalSpace Function Manifold TauCeti
  TauCeti.EuclideanHalfSpace TauCeti.HalfSpaceExtension
open scoped ContDiff Manifold NNReal TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

namespace ExoticS4.BallSections

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

local instance : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩

/-! ### Section 1: Continuous Seeley extension on `D₃` -/

section BallSeeleyExtension

/-- Inner bump on `E₃`: equal to `1` on `closedBall 0 (5 / 8)` and supported in `ball 0 (3 / 4)`. -/
private def innerBump : ContDiffBump (0 : E₃) :=
  ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩

/-- Time cutoff on `ℝ`: equal to `1` on `[-3/8, 3/8]` and vanishing outside `(-7/16, 7/16)`. -/
private def collarCutT (t : ℝ) : ℝ :=
  Real.smoothTransition (16 * (t + 7 / 16)) * Real.smoothTransition (16 * (7 / 16 - t))

/-- Radial cutoff on `E₃`: equal to `1` on `1 / 2 ≤ ‖y‖ ≤ 3 / 2` and vanishing outside
`3 / 8 < ‖y‖ < 13 / 8`. -/
private def collarCutY (y : E₃) : ℝ :=
  Real.smoothTransition (8 * (‖y‖ - 3 / 8)) * Real.smoothTransition (8 * (13 / 8 - ‖y‖))

/-- Product cutoff on `ℝ × E₃` for the collar Seeley extension. -/
private def collarCut (q : ℝ × E₃) : ℝ := collarCutT q.1 * collarCutY q.2

/-- Open collar domain in `ℝ × E₃` where `(1 - t) • (‖y‖⁻¹ • y)` is smooth into `D₃` for `t ≥ 0`. -/
private def collarOpen : Set (ℝ × E₃) :=
  Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ {y : E₃ | 1 / 4 < ‖y‖ ∧ ‖y‖ < 7 / 4}

/-- Compact collar support box inside `collarOpen`. -/
private def collarCompact : Set (ℝ × E₃) :=
  Icc (-7 / 16 : ℝ) (7 / 16) ×ˢ {y : E₃ | 3 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 13 / 8}

private theorem isOpen_collarOpen : IsOpen collarOpen :=
  isOpen_Ioo.prod ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const))

private theorem isCompact_collarCompact : IsCompact collarCompact := by
  refine isCompact_Icc.prod ?_
  have hsub : {y : E₃ | 3 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 13 / 8} ⊆ closedBall (0 : E₃) (13 / 8) := by
    intro y hy; simpa [mem_closedBall, dist_zero_right] using hy.2
  have hcl : IsClosed {y : E₃ | 3 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 13 / 8} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : E₃) (13 / 8)).of_isClosed_subset hcl hsub

private theorem collarCompact_subset_collarOpen : collarCompact ⊆ collarOpen := by
  rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem contDiff_collarCutT : ContDiff ℝ ∞ collarCutT :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private theorem collarCutT_eq_one {t : ℝ} (ht1 : -3 / 8 ≤ t) (ht2 : t ≤ 3 / 8) :
    collarCutT t = 1 := by
  unfold collarCutT
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem collarCutT_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Icc (-7 / 16 : ℝ) (7 / 16)) :
    collarCutT t = 0 := by
  unfold collarCutT
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 16 * (t + 7 / 16)) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 16 * (7 / 16 - t)) (by linarith), mul_zero]

private theorem collarCutY_eq_one {y : E₃} (hy1 : 1 / 2 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 3 / 2) :
    collarCutY y = 1 := by
  unfold collarCutY
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem collarCutY_eq_zero_of_norm_le {y : E₃} (hy : ‖y‖ ≤ 3 / 8) :
    collarCutY y = 0 := by
  unfold collarCutY
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem collarCutY_eq_zero_of_le_norm {y : E₃} (hy : 13 / 8 ≤ ‖y‖) :
    collarCutY y = 0 := by
  unfold collarCutY
  rw [Real.smoothTransition.zero_of_nonpos (x := 8 * (13 / 8 - ‖y‖)) (by linarith), mul_zero]

private theorem contDiff_collarCutY : ContDiff ℝ ∞ collarCutY := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < 1 / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact collarCutY_eq_zero_of_norm_le (by linarith)
  · have hne : y ≠ 0 := fun h ↦ by simp [h] at hy
    have hnorm : ContDiffAt ℝ ∞ (fun z : E₃ ↦ ‖z‖) y := contDiffAt_id.norm ℝ hne
    exact ((Real.smoothTransition.contDiff.contDiffAt.comp y
        (contDiffAt_const.mul (hnorm.sub contDiffAt_const))).mul
      (Real.smoothTransition.contDiff.contDiffAt.comp y
        (contDiffAt_const.mul (contDiffAt_const.sub hnorm))))

private theorem contDiff_collarCut : ContDiff ℝ ∞ collarCut :=
  (contDiff_collarCutT.comp contDiff_fst).mul (contDiff_collarCutY.comp contDiff_snd)

private theorem tsupport_collarCut_subset : tsupport collarCut ⊆ collarCompact := by
  refine closure_minimal ?_ isCompact_collarCompact.isClosed
  intro ⟨t, y⟩ hne
  by_contra hnot
  apply hne
  simp only [collarCut, collarCompact, mem_prod, mem_Icc, mem_ofPred_eq, not_and_or,
    not_le] at hnot ⊢
  rcases hnot with (ht | ht) | (hy | hy)
  · rw [collarCutT_eq_zero_of_notMem (by
      simp only [mem_Icc, not_and, not_le]; intro h; linarith), zero_mul]
  · rw [collarCutT_eq_zero_of_notMem (by
      simp only [mem_Icc, not_and, not_le]; intro _; exact ht), zero_mul]
  · rw [collarCutY_eq_zero_of_norm_le hy.le, mul_zero]
  · rw [collarCutY_eq_zero_of_le_norm hy.le, mul_zero]

/-- Polar projection `(t, y) ↦ (1 - t) • (‖y‖⁻¹ • y)` from the collar into `E₃`. -/
private def polarProj (q : ℝ × E₃) : E₃ := (1 - q.1) • (‖q.2‖⁻¹ • q.2)

private theorem polarProj_mem_closedBall {q : ℝ × E₃}
    (ht0 : 0 ≤ q.1) (ht1 : q.1 < 1 / 2) (hy : q.2 ≠ 0) :
    polarProj q ∈ D₃ := by
  rw [mem_closedBall_zero_iff, polarProj, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hy),
    mul_one]
  linarith

private theorem polarProj_self {x : E₃} (hx : x ≠ 0) :
    polarProj (1 - ‖x‖, x) = x := by
  simp only [polarProj, sub_sub_cancel, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

private theorem contDiffOn_polarProj : ContDiffOn ℝ ∞ polarProj collarOpen := by
  intro ⟨t, y⟩ hq
  have hy : y ≠ 0 := by
    have : (1 / 4 : ℝ) < ‖y‖ := hq.2.1
    intro h; simp [h] at this; linarith
  have hnorm : ContDiffAt ℝ ∞ (fun q : ℝ × E₃ ↦ ‖q.2‖) (t, y) :=
    contDiffAt_snd.norm ℝ hy
  have hinv : ContDiffAt ℝ ∞ (fun q : ℝ × E₃ ↦ ‖q.2‖⁻¹) (t, y) :=
    hnorm.inv (norm_ne_zero_iff.2 hy)
  exact ((contDiffAt_const.sub contDiffAt_fst).smul (hinv.smul contDiffAt_snd)).contDiffWithinAt

/-- Identification of `ℝ × E₃` with `EuclideanSpace ℝ (Fin 1) × E₃` taking `upperHalfSpace E₃` to
the half-space model range `range ((𝓡∂ 1).prod 𝓘(ℝ, E₃))`. -/
private def halfModelEquiv : (ℝ × E₃) ≃L[ℝ] (EuclideanSpace ℝ (Fin 1) × E₃) :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ E₃)

@[simp] private theorem halfModelEquiv_apply_fst (q : ℝ × E₃) :
    (halfModelEquiv q).1 0 = q.1 := rfl

@[simp] private theorem halfModelEquiv_apply_snd (q : ℝ × E₃) :
    (halfModelEquiv q).2 = q.2 := rfl

@[simp] private theorem halfModelEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 1) × E₃) :
    halfModelEquiv.symm p = (p.1 0, p.2) := rfl

/-- The half-space collar manifold `{(t, y) ∈ EuclideanHalfSpace 1 × E₃ | t < 1/2, 1/4 < ‖y‖ < 7/4}`
as an open submanifold of `EuclideanHalfSpace 1 × E₃`. -/
private def collarManifold : Opens (EuclideanHalfSpace 1 × E₃) :=
  ⟨{p | p.1.val 0 < 1 / 2 ∧ 1 / 4 < ‖p.2‖ ∧ ‖p.2‖ < 7 / 4},
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      continuous_subtypeVal).comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))⟩

/-- The polar projection as a bundled smooth map `collarManifold → D₃`. -/
private def collarPolarMap : C^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, E₃), collarManifold; 𝓡∂ 3, D₃⟯ :=
  ⟨fun p ↦ ⟨polarProj (p.val.1.val 0, p.val.2),
      polarProj_mem_closedBall p.val.1.property (show p.val.1.val 0 < 1 / 2 from p.property.1) (by
        intro h; dsimp only at h
        have h1 : (1 / 4 : ℝ) < ‖p.val.2‖ := p.property.2.1
        rw [h, norm_zero] at h1; linarith)⟩, by
    rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
    have hcomp : (Subtype.val ∘ fun p : collarManifold ↦
        (⟨polarProj (p.val.1.val 0, p.val.2),
          polarProj_mem_closedBall p.val.1.property p.property.1 (by
            intro h; dsimp only at h
            have h1 : (1 / 4 : ℝ) < ‖p.val.2‖ := p.property.2.1
            rw [h, norm_zero] at h1; linarith)⟩ : D₃)) =
        polarProj ∘ (fun p : collarManifold ↦ (p.val.1.val 0, p.val.2)) := rfl
    rw [hcomp]
    intro p
    have hmem : (p.val.1.val 0, p.val.2) ∈ collarOpen :=
      ⟨⟨by linarith [p.val.1.property], p.property.1⟩, p.property.2⟩
    have hfst : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : EuclideanHalfSpace 1 ↦ t.val 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff
    have hinner : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) 𝓘(ℝ, ℝ × E₃) ∞
        (fun q : collarManifold ↦ (q.val.1.val 0, q.val.2)) :=
      (hfst.comp (contMDiff_fst.comp contMDiff_subtypeVal)).prodMk_space
        (contMDiff_snd.comp contMDiff_subtypeVal)
    exact (contDiffOn_polarProj.contDiffAt (isOpen_collarOpen.mem_nhds hmem)).contMDiffAt.comp p
      (hinner p)⟩

section ExtensionMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open Classical in
/-- Inner piece of the ball extension: `χ_in x • f x` on `D₃`, `0` outside. -/
private def innerPart (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) (x : E₃) : F :=
  if h : x ∈ D₃ then innerBump x • f ⟨x, h⟩ else 0

open Classical in
/-- Collar input before Seeley reflection: `(1 - χ_in (polarProj q)) • f (polarProj q)` on the
positive collar, `0` elsewhere. -/
private def collarInput (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) (q : ℝ × E₃) : F :=
  if h : 0 ≤ q.1 ∧ q.1 < 1 / 2 ∧ q.2 ≠ 0 then
    (1 - innerBump (polarProj q)) • f ⟨polarProj q, polarProj_mem_closedBall h.1 h.2.1 h.2.2⟩
  else 0

/-- Outer piece of the ball extension: `collarCutY x • seeleyExtension (...) (1 - ‖x‖, x)`. -/
private def outerPart (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) (x : E₃) : F :=
  collarCutY x • seeleyExtension (fun q ↦ collarCut q • collarInput f q) (1 - ‖x‖, x)

/-- Raw function of the Seeley ball extension `D₃ → E₃`. -/
private def ballSeeleyExtFun (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) (x : E₃) : F :=
  innerPart f x + outerPart f x

omit [CompleteSpace F] in
private theorem innerPart_eq_zero_of_norm_ge (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) {x : E₃}
    (hx : 3 / 4 ≤ ‖x‖) : innerPart f x = 0 := by
  unfold innerPart
  split_ifs with h
  · rw [innerBump.zero_of_le_dist (by simpa [innerBump, dist_zero_right] using hx), zero_smul]
  · rfl

omit [CompleteSpace F] in
private theorem ballSeeleyExtFun_eq_on_closedBall (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯)
    (x : D₃) : ballSeeleyExtFun f x = f x := by
  unfold ballSeeleyExtFun innerPart outerPart
  rw [dite_eq_left x.property]
  by_cases hx1 : ‖(x : E₃)‖ ≤ 5 / 8
  · have hχ : innerBump (x : E₃) = 1 :=
      innerBump.one_of_mem_closedBall
        (by simpa [innerBump, mem_closedBall, dist_zero_right] using hx1)
    have hout : collarCutY (x : E₃) •
        seeleyExtension (fun q ↦ collarCut q • collarInput f q) (1 - ‖(x : E₃)‖, x) = 0 := by
      by_cases hx0 : ‖(x : E₃)‖ ≤ 3 / 8
      · rw [collarCutY_eq_zero_of_norm_le hx0, zero_smul]
      · have hne : (x : E₃) ≠ 0 := fun h ↦ by simp [h] at hx0; linarith
        have ht0 : 0 ≤ 1 - ‖(x : E₃)‖ := by
          have := mem_closedBall_zero_iff.1 x.property; linarith
        rw [seeleyExtension_of_nonneg _ ht0]
        by_cases ht1 : 1 - ‖(x : E₃)‖ < 1 / 2
        · have hcond : 0 ≤ 1 - ‖(x : E₃)‖ ∧ 1 - ‖(x : E₃)‖ < 1 / 2 ∧ (x : E₃) ≠ 0 :=
            ⟨ht0, ht1, hne⟩
          simp only [collarInput, dite_eq_left hcond, polarProj_self hne, hχ, sub_self, zero_smul,
            smul_zero]
        · have hct : collarCutT (1 - ‖(x : E₃)‖) = 0 :=
            collarCutT_eq_zero_of_notMem (by
              simp only [mem_Icc, not_and, not_le]; intro _; linarith)
          simp only [collarCut, hct, zero_mul, zero_smul, smul_zero]
    rw [hχ, one_smul, hout, add_zero]
  · push Not at hx1
    have hx_le : ‖(x : E₃)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
    have hne : (x : E₃) ≠ 0 := fun h ↦ by simp [h] at hx1; linarith
    have ht0 : 0 ≤ 1 - ‖(x : E₃)‖ := by linarith
    have ht1 : 1 - ‖(x : E₃)‖ < 1 / 2 := by linarith
    have hcy : collarCutY (x : E₃) = 1 := collarCutY_eq_one (by linarith) (by linarith)
    have hct : collarCutT (1 - ‖(x : E₃)‖) = 1 := collarCutT_eq_one (by linarith) (by linarith)
    have hcond : 0 ≤ 1 - ‖(x : E₃)‖ ∧ 1 - ‖(x : E₃)‖ < 1 / 2 ∧ (x : E₃) ≠ 0 :=
      ⟨ht0, ht1, hne⟩
    rw [seeleyExtension_of_nonneg _ ht0]
    simp only [collarCut, hcy, hct, mul_one, one_smul, collarInput, dite_eq_left hcond,
      polarProj_self hne]
    rw [sub_smul, one_smul, add_sub_cancel]

omit [CompleteSpace F] in
private theorem ballSeeleyExtFun_zero :
    ballSeeleyExtFun (0 : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) = 0 := by
  funext x
  have h1 : innerPart (0 : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) x = 0 := by
    unfold innerPart; split_ifs <;> simp
  have hci : collarInput (0 : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) = 0 := by
    funext q; unfold collarInput; split_ifs <;> simp
  have h2 : outerPart (0 : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) x = 0 := by
    unfold outerPart
    have hfun : (fun q ↦ collarCut q • collarInput (0 : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) q) = 0 := by
      funext q; simp [hci]
    rw [hfun]
    have hsz : seeleyExtension (0 : ℝ × E₃ → F) (1 - ‖x‖, x) = 0 := by
      by_cases ht : 0 ≤ 1 - ‖x‖
      · rw [seeleyExtension_of_nonneg _ ht]; rfl
      · rw [seeleyExtension_of_neg _ (lt_of_not_ge ht)]; simp
    rw [hsz, smul_zero]
  simp [ballSeeleyExtFun, h1, h2]

omit [CompleteSpace F] in
private theorem contDiff_innerPart (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    ContDiff ℝ ∞ (innerPart f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 7 / 8
  · have hmem : x ∈ ball (0 : E₃) (7 / 8) := by simpa [mem_ball, dist_zero_right] using hx
    have hsub : ball (0 : E₃) (7 / 8) ⊆ D₃ := fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      have : ‖z‖ < 7 / 8 := by simpa [mem_ball, dist_zero_right] using hz
      linarith
    let U : Opens E₃ := ⟨ball (0 : E₃) (7 / 8), isOpen_ball⟩
    have hinc : ContMDiff 𝓘(ℝ, E₃) (𝓡∂ 3) ∞ (fun z : U ↦ (⟨z.val, hsub z.property⟩ : D₃)) := by
      rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
      exact contMDiff_subtypeVal
    have hf0 : ContMDiffAt 𝓘(ℝ, E₃) 𝓘(ℝ, F) ∞
        (fun z : U ↦ innerBump z.val • f ⟨z.val, hsub z.property⟩) ⟨x, hmem⟩ :=
      ((innerBump.contDiff.contMDiff.comp contMDiff_subtypeVal).smul
        (f.contMDiff.comp hinc)).contMDiffAt
    have hf1 : ContMDiffAt 𝓘(ℝ, E₃) 𝓘(ℝ, F) ∞ (innerPart f) x := by
      refine (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hmem⟩)).mp ?_
      refine hf0.congr_of_eventuallyEq ?_
      filter_upwards with z
      simp only [innerPart, dite_eq_left (hsub z.property)]
    exact hf1.contDiffAt
  · push Not at hx
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 / 4 : ℝ) < ‖x‖ by linarith)] with z hz
    exact innerPart_eq_zero_of_norm_ge f hz.le

private theorem collarManifold_extChartAt_spec (p0 : collarManifold)
    {q' : ℝ × E₃} (hq' : q' ∈ upperHalfSpace E₃ ∩ collarOpen) :
    halfModelEquiv q' ∈ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).target ∧
      (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).symm (halfModelEquiv q') =
        ⟨(⟨(halfModelEquiv q').1, mem_upperHalfSpace.1 hq'.1⟩, q'.2),
          show (halfModelEquiv q').1 0 < 1 / 2 ∧ 1 / 4 < ‖q'.2‖ ∧ ‖q'.2‖ < 7 / 4 from
            ⟨hq'.2.1.2, hq'.2.2⟩⟩ := by
  have ht0 : 0 ≤ q'.1 := mem_upperHalfSpace.1 hq'.1
  have ht0' : 0 ≤ (halfModelEquiv q').1 0 := ht0
  have hmem_t : halfModelEquiv q' ∈ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).target := by
    rw [Opens.extChartAt_target_eq]
    refine ⟨?_, ?_⟩
    · simp [extChartAt, range_modelWithCornersEuclideanHalfSpace, ht0]
    · simp only [extChartAt, collarManifold]
      change ((𝓡∂ 1).symm (halfModelEquiv q').1).val 0 < 1 / 2 ∧
        1 / 4 < ‖q'.2‖ ∧ ‖q'.2‖ < 7 / 4
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le ht0']
      exact ⟨hq'.2.1.2, hq'.2.2⟩
  refine ⟨hmem_t, ?_⟩
  apply Subtype.ext
  have hval := collarManifold.coe_extChartAt_symm_apply p0 hmem_t
  rw [hval]
  apply Prod.ext
  · apply Subtype.ext
    ext i; fin_cases i
    simp [extChartAt, modelWithCornersEuclideanHalfSpace_symm_apply_of_le ht0']
  · simp [extChartAt]

omit [CompleteSpace F] in
private theorem contDiffOn_collarInput (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    ContDiffOn ℝ ∞ (collarInput f) (upperHalfSpace E₃ ∩ collarOpen) := by
  intro q hq
  have ht0 : 0 ≤ q.1 := mem_upperHalfSpace.1 hq.1
  have ht1 : q.1 < 1 / 2 := hq.2.1.2
  have hy1 : 1 / 4 < ‖q.2‖ := hq.2.2.1
  have hy2 : ‖q.2‖ < 7 / 4 := hq.2.2.2
  have hp0_mem : (⟨(halfModelEquiv q).1, ht0⟩, q.2) ∈ collarManifold :=
    show (halfModelEquiv q).1 0 < 1 / 2 ∧ 1 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 7 / 4 from ⟨ht1, hy1, hy2⟩
  let p0 : collarManifold := ⟨(⟨(halfModelEquiv q).1, ht0⟩, q.2), hp0_mem⟩
  have hcomp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) 𝓘(ℝ, F) ∞ (f.comp collarPolarMap) :=
    (f.comp collarPolarMap).contMDiff
  have hsrc : extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0 p0 = halfModelEquiv q := by
    rw [collarManifold.extChartAt_apply p0 p0]
    apply Prod.ext
    · ext i; fin_cases i; simp [extChartAt, p0]
    · simp [extChartAt, p0]
  have hmaps : MapsTo halfModelEquiv (upperHalfSpace E₃ ∩ collarOpen)
      (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).target :=
    fun _ hq' ↦ (collarManifold_extChartAt_spec p0 hq').1
  have hfp : ContDiffWithinAt ℝ ∞ (fun q' : ℝ × E₃ ↦
      (f.comp collarPolarMap) ((extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).symm (halfModelEquiv q')))
      (upperHalfSpace E₃ ∩ collarOpen) q := by
    have hmd : ContDiffWithinAt ℝ ∞
        ((f.comp collarPolarMap) ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).symm)
        (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).target (halfModelEquiv q) := by
      rw [← hsrc]
      have h0 := (hcomp p0).prop
      have hsub : (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).target ⊆
          (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).symm ⁻¹' univ ∩
            range ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) :=
        fun z hz ↦ ⟨trivial, extChartAt_target_subset_range p0 hz⟩
      exact h0.mono hsub
    exact hmd.comp q halfModelEquiv.contDiff.contDiffWithinAt hmaps
  have hcut : ContDiffWithinAt ℝ ∞ (fun q' : ℝ × E₃ ↦ 1 - innerBump (polarProj q'))
      (upperHalfSpace E₃ ∩ collarOpen) q :=
    contDiffWithinAt_const.sub
      ((innerBump.contDiff.contDiffAt.comp q (contDiffOn_polarProj.contDiffAt
        (isOpen_collarOpen.mem_nhds hq.2))).contDiffWithinAt)
  refine (hcut.smul hfp).congr (fun q' hq' ↦ ?_) ?_
  · have hne : q'.2 ≠ 0 := fun h ↦ by have := hq'.2.2.1; simp [h] at this; linarith
    have hcond : 0 ≤ q'.1 ∧ q'.1 < 1 / 2 ∧ q'.2 ≠ 0 := ⟨mem_upperHalfSpace.1 hq'.1, hq'.2.1.2, hne⟩
    simp only [collarInput, dite_eq_left hcond]
    change (1 - innerBump (polarProj q')) • f _ =
      (1 - innerBump (polarProj q')) •
        (f.comp collarPolarMap) ((extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).symm (halfModelEquiv q'))
    rw [(collarManifold_extChartAt_spec p0 hq').2]
    rfl
  · have hne : q.2 ≠ 0 := fun h ↦ by have := hq.2.2.1; simp [h] at this; linarith
    have hcond : 0 ≤ q.1 ∧ q.1 < 1 / 2 ∧ q.2 ≠ 0 := ⟨ht0, ht1, hne⟩
    simp only [collarInput, dite_eq_left hcond]
    change (1 - innerBump (polarProj q)) • f _ =
      (1 - innerBump (polarProj q)) •
        (f.comp collarPolarMap) ((extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) p0).symm (halfModelEquiv q))
    rw [(collarManifold_extChartAt_spec p0 hq).2]
    rfl

private theorem contDiff_outerPart (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    ContDiff ℝ ∞ (outerPart f) := by
  have hg : ContDiffOn ℝ ∞ (fun q ↦ collarCut q • collarInput f q) (upperHalfSpace E₃) :=
    contDiffOn_smul_of_tsupport_subset contDiff_collarCut.contDiffOn (contDiffOn_collarInput f)
      isOpen_collarOpen (tsupport_collarCut_subset.trans collarCompact_subset_collarOpen)
  have hsee : ContDiff ℝ ∞ (seeleyExtension (fun q ↦ collarCut q • collarInput f q)) :=
    contDiff_seeleyExtension (n := ⊤) hg
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 4
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
    simp only [outerPart, collarCutY_eq_zero_of_norm_le (y := z) (by linarith), zero_smul]
  · have hne : x ≠ 0 := fun h ↦ by simp [h] at hx
    have hnorm : ContDiffAt ℝ ∞ (fun z : E₃ ↦ ‖z‖) x := contDiffAt_id.norm ℝ hne
    exact contDiff_collarCutY.contDiffAt.smul
      (hsee.contDiffAt.comp x ((contDiffAt_const.sub hnorm).prodMk contDiffAt_id))

/-- **Continuous Seeley extension operator from `D₃` to `E₃`.** -/
private def ballSeeleyExt (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, F), F⟯ :=
  ⟨ballSeeleyExtFun f, ((contDiff_innerPart f).add (contDiff_outerPart f)).contMDiff⟩

private theorem ballSeeleyExt_apply_closedBall (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) (x : D₃) :
    ballSeeleyExt f x = f x :=
  ballSeeleyExtFun_eq_on_closedBall f x

private theorem ballSeeleyExt_zero :
    ballSeeleyExt (0 : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) = 0 := by
  ext x; exact congrFun ballSeeleyExtFun_zero x

omit [CompleteSpace F] in
/-- Pointwise scalar multiplication of a smooth vector-valued map by a smooth scalar function. -/
private def smulContMDiffMap
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    C^∞⟮I, M; 𝓘(ℝ, F), F⟯ :=
  ⟨fun x ↦ φ x • f x, φ.contMDiff.smul f.contMDiff⟩

omit [CompleteSpace F] in
/-- Multiplying a smooth vector-valued map by a fixed smooth scalar function is continuous in the
weak Whitney topology. -/
private theorem continuous_smul_fixed_manifoldWeakWhitney
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    Continuous (smulContMDiffMap (F := F) φ) := by
  let smulMap : C^∞⟮𝓘(ℝ, ℝ × F), ℝ × F; 𝓘(ℝ, F), F⟯ :=
    ⟨fun p ↦ p.1 • p.2, (contDiff_fst.smul contDiff_snd).contMDiff⟩
  have hpair : Continuous (fun f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ ↦ φ.prodMkSpace f) :=
    (ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney I M).comp
      (continuous_const.prodMk continuous_id)
  exact ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney (I := I) (M := M) smulMap).comp
    hpair).congr fun f ↦ ContMDiffMap.ext fun x ↦ by
      rw [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.prodMkSpace_apply]
      rfl

omit [CompleteSpace F] in
private def innerPartMap (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, F), F⟯ :=
  ⟨innerPart f, (contDiff_innerPart f).contMDiff⟩

omit [CompleteSpace F] in
private theorem continuous_innerPartMap : Continuous (innerPartMap (F := F)) := by
  let U : Bool → Opens E₃
    | true => ⟨ball (0 : E₃) (7 / 8), isOpen_ball⟩
    | false => ⟨{x : E₃ | 3 / 4 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  refine ContMDiffMap.continuous_of_forall_continuous_restrict U (fun x ↦ ?_) fun b ↦ ?_
  · by_cases hx : ‖x‖ < 7 / 8
    · exact ⟨true, by simpa [U, mem_ball, dist_zero_right] using hx⟩
    · exact ⟨false, by simp only [U, Opens.mem_mk, mem_ofPred_eq]; linarith⟩
  · cases b
    · refine (continuous_const (y := (0 : C^∞⟮𝓘(ℝ, E₃), U false; 𝓘(ℝ, F), F⟯))).congr fun f ↦
        ContMDiffMap.ext fun z ↦ ?_
      rw [ContMDiffMap.restrict_apply]
      exact (innerPart_eq_zero_of_norm_ge f z.property.le).symm
    · have hsub : (U true : Set E₃) ⊆ D₃ := fun z hz ↦ by
        rw [mem_closedBall_zero_iff]
        have : ‖z‖ < 7 / 8 := by simpa [U, mem_ball, dist_zero_right] using hz
        linarith
      let incIn : C^∞⟮𝓘(ℝ, E₃), U true; 𝓡∂ 3, D₃⟯ :=
        ⟨fun z ↦ ⟨z.val, hsub z.property⟩, by
          rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
          exact contMDiff_subtypeVal⟩
      let φIn : C^∞⟮𝓘(ℝ, E₃), U true; 𝓘(ℝ), ℝ⟯ :=
        ⟨fun z ↦ innerBump z.val, innerBump.contDiff.contMDiff.comp contMDiff_subtypeVal⟩
      have hcomp : Continuous (fun f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯ ↦ f.comp incIn) :=
        ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
          (continuous_id.prodMk continuous_const)
      refine ((continuous_smul_fixed_manifoldWeakWhitney φIn).comp hcomp).congr fun f ↦
        ContMDiffMap.ext fun z ↦ ?_
      rw [Function.comp_apply, ContMDiffMap.restrict_apply]
      change innerBump z.val • (f.comp incIn) z = innerPart f z.val
      rw [ContMDiffMap.comp_apply]
      simp only [innerPart, dite_eq_left (hsub z.property), incIn, ContMDiffMap.coeFn_mk]

private def collarRef : collarManifold :=
  ⟨(⟨0, by simp⟩, EuclideanSpace.single (0 : Fin 3) 1), by
    have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    change (0 : EuclideanSpace ℝ (Fin 1)) 0 < 1 / 2 ∧
      1 / 4 < ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ∧
      ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ < 7 / 4
    rw [h1]
    norm_num⟩

private theorem preimage_collarManifold_extChartAt_target :
    halfModelEquiv ⁻¹' (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target =
      upperHalfSpace E₃ ∩ collarOpen := by
  ext q
  constructor
  · intro hq
    rw [mem_preimage, Opens.extChartAt_target_eq] at hq
    have ht0 : 0 ≤ q.1 := by
      simpa [extChartAt, range_modelWithCornersEuclideanHalfSpace] using hq.1
    have ht0' : 0 ≤ (halfModelEquiv q).1 0 := ht0
    have hcm : q.1 < 1 / 2 ∧ 1 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 7 / 4 := by
      have h2 : ((𝓡∂ 1).symm (halfModelEquiv q).1).val 0 < 1 / 2 ∧
          1 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 7 / 4 := hq.2
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le ht0'] at h2
      exact h2
    exact ⟨mem_upperHalfSpace.2 ht0, ⟨⟨by linarith, hcm.1⟩, hcm.2⟩⟩
  · intro hq
    exact (collarManifold_extChartAt_spec collarRef hq).1

private def collarWeight : C^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, E₃), collarManifold; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p ↦ 1 - innerBump (polarProj (p.val.1.val 0, p.val.2)), by
    intro p
    have hmem : (p.val.1.val 0, p.val.2) ∈ collarOpen :=
      ⟨⟨by linarith [p.val.1.property], p.property.1⟩, p.property.2⟩
    have hfst : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : EuclideanHalfSpace 1 ↦ t.val 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff
    have hinner : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) 𝓘(ℝ, ℝ × E₃) ∞
        (fun q : collarManifold ↦ (q.val.1.val 0, q.val.2)) :=
      (hfst.comp (contMDiff_fst.comp contMDiff_subtypeVal)).prodMk_space
        (contMDiff_snd.comp contMDiff_subtypeVal)
    have hcomp : ContDiffAt ℝ ∞ (fun q : ℝ × E₃ ↦ 1 - innerBump (polarProj q))
        (p.val.1.val 0, p.val.2) :=
      contDiffAt_const.sub
        ((innerBump.contDiff.comp_contDiffOn contDiffOn_polarProj).contDiffAt
          (isOpen_collarOpen.mem_nhds hmem))
    have h := hcomp.contMDiffAt.comp p (hinner p)
    exact h⟩

private def seeleyPartMap (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    C^∞⟮𝓘(ℝ, ℝ × E₃), ℝ × E₃; 𝓘(ℝ, F), F⟯ :=
  ⟨seeleyExtension (fun q ↦ collarCut q • collarInput f q),
    (contDiff_seeleyExtension (n := ⊤)
      (contDiffOn_smul_of_tsupport_subset contDiff_collarCut.contDiffOn (contDiffOn_collarInput f)
        isOpen_collarOpen
        (tsupport_collarCut_subset.trans collarCompact_subset_collarOpen))).contMDiff⟩

private theorem continuous_seeleyPartMap : Continuous (seeleyPartMap (F := F)) := by
  let g : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯ →
      C^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, E₃), collarManifold; 𝓘(ℝ, F), F⟯ :=
    fun f ↦ smulContMDiffMap collarWeight (f.comp collarPolarMap)
  have hg_cont : Continuous g :=
    (continuous_smul_fixed_manifoldWeakWhitney collarWeight).comp
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        (continuous_id.prodMk continuous_const))
  have hcolEq : ∀ (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) {q : ℝ × E₃},
      q ∈ upperHalfSpace E₃ ∩ collarOpen →
      collarInput f q =
        (g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm ∘ halfModelEquiv) q := by
    intro f q hq
    have hne : q.2 ≠ 0 := fun h ↦ by have := hq.2.2.1; simp [h] at this; linarith
    have hcond : 0 ≤ q.1 ∧ q.1 < 1 / 2 ∧ q.2 ≠ 0 := ⟨mem_upperHalfSpace.1 hq.1, hq.2.1.2, hne⟩
    simp only [collarInput, dite_eq_left hcond, Function.comp_apply]
    rw [(collarManifold_extChartAt_spec collarRef hq).2]
    rfl
  rw [continuous_iff_continuousAt]
  intro f₀
  have hconv : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ →
      TendstoUniformlyOn (fun f q ↦ iteratedFDerivWithin ℝ m (collarInput f) (upperHalfSpace E₃) q)
        (fun q ↦ iteratedFDerivWithin ℝ m (collarInput f₀) (upperHalfSpace E₃) q) (𝓝 f₀)
        (upperHalfSpace E₃ ∩ collarCompact) := by
    intro m _
    let C : Set (EuclideanSpace ℝ (Fin 1) × E₃) :=
      halfModelEquiv '' (upperHalfSpace E₃ ∩ collarCompact)
    have hC : IsCompact C :=
      (isCompact_collarCompact.inter_left isClosed_upperHalfSpace).image halfModelEquiv.continuous
    have hC_sub : C ⊆ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target := by
      rintro _ ⟨q, hq, rfl⟩
      exact (collarManifold_extChartAt_spec collarRef
        ⟨hq.1, collarCompact_subset_collarOpen hq.2⟩).1
    have htu_g0 := ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt
      (f₀ := g f₀) (x := collarRef) (y := (0 : F)) hC hC_sub
      (fun _ _ ↦ by simp [extChartAt]) (m := m) (by simp)
    have htu_g : TendstoUniformlyOn
        (fun f w ↦ iteratedFDerivWithin ℝ m
          (extChartAt 𝓘(ℝ, F) (0 : F) ∘ g f ∘
            (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
          (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target w)
        (fun w ↦ iteratedFDerivWithin ℝ m
          (extChartAt 𝓘(ℝ, F) (0 : F) ∘ g f₀ ∘
            (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
          (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target w) (𝓝 f₀) C :=
      fun u hu ↦ hg_cont.continuousAt.tendsto.eventually (htu_g0 u hu)
    have htu_pull : TendstoUniformlyOn
        (fun f q ↦ iteratedFDerivWithin ℝ m
          (g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
          (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target (halfModelEquiv q))
        (fun q ↦ iteratedFDerivWithin ℝ m
          (g f₀ ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
          (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target (halfModelEquiv q))
        (𝓝 f₀) (upperHalfSpace E₃ ∩ collarCompact) := by
      have h0 := (htu_g.comp halfModelEquiv).mono (s' := upperHalfSpace E₃ ∩ collarCompact)
        (fun q hq ↦ mem_image_of_mem _ hq)
      refine (h0.congr (.of_forall fun f q _ ↦ ?_)).congr_right fun q _ ↦ ?_
      · simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp]
      · simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp]
    let L := ContinuousLinearEquiv.continuousMultilinearMapCongrLeft F
      (fun _ : Fin m ↦ halfModelEquiv)
    have htu_L := L.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn htu_pull
    have hpt : ∀ (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) {q : ℝ × E₃},
        q ∈ upperHalfSpace E₃ ∩ collarCompact →
        L (iteratedFDerivWithin ℝ m
            (g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
            (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target (halfModelEquiv q)) =
          iteratedFDerivWithin ℝ m (collarInput f) (upperHalfSpace E₃) q := by
      intro f q hq
      have hq_open : q ∈ upperHalfSpace E₃ ∩ collarOpen :=
        ⟨hq.1, collarCompact_subset_collarOpen hq.2⟩
      have h1 : iteratedFDerivWithin ℝ m (collarInput f) (upperHalfSpace E₃) q =
          iteratedFDerivWithin ℝ m (collarInput f) (upperHalfSpace E₃ ∩ collarOpen) q :=
        (iteratedFDerivWithin_inter_open isOpen_collarOpen hq_open.2).symm
      have h2 : iteratedFDerivWithin ℝ m (collarInput f) (upperHalfSpace E₃ ∩ collarOpen) q =
          iteratedFDerivWithin ℝ m
            ((g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm) ∘ halfModelEquiv)
            (upperHalfSpace E₃ ∩ collarOpen) q :=
        iteratedFDerivWithin_congr (fun q' hq' ↦ hcolEq f hq') hq_open m
      have h3 : iteratedFDerivWithin ℝ m
            ((g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm) ∘ halfModelEquiv)
            (upperHalfSpace E₃ ∩ collarOpen) q =
          L (iteratedFDerivWithin ℝ m
            (g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
            (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).target (halfModelEquiv q)) := by
        rw [← preimage_collarManifold_extChartAt_target]
        exact halfModelEquiv.iteratedFDerivWithin_comp_right
          (g f ∘ (extChartAt ((𝓡∂ 1).prod 𝓘(ℝ, E₃)) collarRef).symm)
          (uniqueDiffOn_extChartAt_target collarRef)
          (collarManifold_extChartAt_spec collarRef hq_open).1 m
      exact (h1.trans (h2.trans h3)).symm
    exact (htu_L.congr (.of_forall fun f q hq ↦ hpt f hq)).congr_right fun q hq ↦ hpt f₀ hq
  have hsee := tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_smul (n := ⊤)
    isOpen_collarOpen isCompact_collarCompact collarCompact_subset_collarOpen
    contDiff_collarCut tsupport_collarCut_subset
    (fun f ↦ contDiffOn_collarInput f) (contDiffOn_collarInput f₀) hconv
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff_chartIteratedFDeriv.2 fun x m hm ↦ ?_
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  have hS : IsCompact (((seeleyPartMap f₀).chartIteratedFDeriv x m hm) '' K) :=
    hK.image ((seeleyPartMap f₀).chartIteratedFDeriv x m hm).continuous
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_thickening_subset_open hU (mapsTo_iff_image_subset.1 hKU)
  have htu := Metric.tendstoUniformlyOn_iff.1 (hsee m (by simp)) δ hδ
  filter_upwards [htu] with f hf z hz
  refine hδU (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩)
  rw [dist_comm]
  have heval (f' : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
      ((seeleyPartMap f').chartIteratedFDeriv x m hm) z =
        iteratedFDeriv ℝ m (seeleyPartMap f') z.val :=
    (ContMDiffMap.chartIteratedFDeriv_self_apply (seeleyPartMap f') x m hm z).trans
      (ContMDiffMap.iteratedFDerivContinuousMap_apply (seeleyPartMap f') m hm z.val)
  rw [heval f₀, heval f]
  exact hf z.val (mem_univ _)

private def outerPartMap (f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯) :
    C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, F), F⟯ :=
  ⟨outerPart f, (contDiff_outerPart f).contMDiff⟩

private theorem continuous_outerPartMap : Continuous (outerPartMap (F := F)) := by
  let V : Bool → Opens E₃
    | true => ⟨{x : E₃ | 1 / 4 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
    | false => ⟨ball (0 : E₃) (3 / 8), isOpen_ball⟩
  refine ContMDiffMap.continuous_of_forall_continuous_restrict V (fun x ↦ ?_) fun b ↦ ?_
  · by_cases hx : ‖x‖ < 3 / 8
    · exact ⟨false, by simpa [V, mem_ball, dist_zero_right] using hx⟩
    · exact ⟨true, by simp only [V, Opens.mem_mk, mem_ofPred_eq]; linarith⟩
  · cases b
    · refine (continuous_const (y := (0 : C^∞⟮𝓘(ℝ, E₃), V false; 𝓘(ℝ, F), F⟯))).congr fun f ↦
        ContMDiffMap.ext fun z ↦ ?_
      have hz : ‖(z : E₃)‖ < 3 / 8 := by
        have h : (z : E₃) ∈ ball (0 : E₃) (3 / 8) := z.property
        rwa [mem_ball_zero_iff] at h
      rw [ContMDiffMap.restrict_apply]
      change (0 : F) = outerPart f z.val
      simp only [outerPart, collarCutY_eq_zero_of_norm_le hz.le, zero_smul]
    · let radialLift : C^∞⟮𝓘(ℝ, E₃), V true; 𝓘(ℝ, ℝ × E₃), ℝ × E₃⟯ :=
        ⟨fun z ↦ (1 - ‖z.val‖, z.val), by
          intro z
          have hne : (z : E₃) ≠ 0 := fun h ↦ by
            have h1 : (1 / 4 : ℝ) < ‖(z : E₃)‖ := z.property
            rw [h, norm_zero] at h1; linarith
          have hnorm : ContMDiffAt 𝓘(ℝ, E₃) 𝓘(ℝ) ∞ (fun w : V true ↦ ‖w.val‖) z :=
            (contDiffAt_id.norm ℝ hne).contMDiffAt.comp z contMDiff_subtypeVal.contMDiffAt
          exact (contMDiffAt_const.sub hnorm).prodMk_space contMDiff_subtypeVal.contMDiffAt⟩
      let φOut : C^∞⟮𝓘(ℝ, E₃), V true; 𝓘(ℝ), ℝ⟯ :=
        ⟨fun z ↦ collarCutY z.val, contDiff_collarCutY.contMDiff.comp contMDiff_subtypeVal⟩
      have hcomp : Continuous (fun f : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, F), F⟯ ↦
          (seeleyPartMap f).comp radialLift) :=
        ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
          (continuous_seeleyPartMap.prodMk continuous_const)
      refine ((continuous_smul_fixed_manifoldWeakWhitney φOut).comp hcomp).congr fun f ↦
        ContMDiffMap.ext fun z ↦ ?_
      rw [Function.comp_apply, ContMDiffMap.restrict_apply]
      change collarCutY z.val • ((seeleyPartMap f).comp radialLift) z = outerPart f z.val
      rw [ContMDiffMap.comp_apply]
      rfl

/-- The Seeley ball extension operator is continuous in the weak Whitney topology. -/
private theorem continuous_ballSeeleyExt : Continuous (ballSeeleyExt (F := F)) := by
  let _ := ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
    (I := 𝓘(ℝ, E₃)) (M := E₃) (F := F) (n := ∞)
  exact (continuous_innerPartMap.add continuous_outerPartMap).congr fun f ↦
    ContMDiffMap.ext fun _ ↦ rfl

end ExtensionMap

end BallSeeleyExtension

/-! ### Section 2: Extending a single ball embedding to an open-ball chart -/

section OpenBallExtension

private theorem ball_subset_thickening_closedBall {δ : ℝ} (hδ : 0 < δ) :
    ball (0 : E₃) (1 + δ) ⊆ Metric.thickening δ D₃ := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  rw [Metric.mem_thickening_iff]
  by_cases h1 : ‖y‖ ≤ 1
  · exact ⟨y, mem_closedBall_zero_iff.2 h1, by simpa using hδ⟩
  · push Not at h1
    have hpos : 0 < ‖y‖ := by linarith
    let z : E₃ := ‖y‖⁻¹ • y
    refine ⟨z, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm]
      have hsub : y - z = (1 - ‖y‖⁻¹) • y := by
        simp [z, sub_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by
        have : ‖y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le; linarith), sub_mul, one_mul,
        inv_mul_cancel₀ hpos.ne']
      linarith

private theorem exists_pos_ball_subset_of_isOpen {S : Set E₃} (hS : IsOpen S) (hD : D₃ ⊆ S) :
    ∃ δ > 0, ball (0 : E₃) (1 + δ) ⊆ S := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : E₃) 1).exists_thickening_subset_open hS hD
  exact ⟨δ, hδ, (ball_subset_thickening_closedBall hδ).trans hthick⟩

private theorem exists_pos_injOn_ball_of_isLocalDiffeomorphOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [T2Space M]
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) {ψ₀ : E₃ → M}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ψ₀ (ball (0 : E₃) (1 + δ₂)))
    (hinj : InjOn ψ₀ D₃) :
    ∃ δ > 0, 2 * δ < δ₂ ∧ InjOn ψ₀ (ball (0 : E₃) (1 + 2 * δ)) := by
  by_contra hnot
  push Not at hnot
  have hpair : ∀ k : ℕ, ∃ x y : E₃,
      x ∈ ball (0 : E₃) (1 + δ₂ / (k + 2 : ℝ)) ∧
      y ∈ ball (0 : E₃) (1 + δ₂ / (k + 2 : ℝ)) ∧
      ψ₀ x = ψ₀ y ∧ x ≠ y := by
    intro k
    have hd_pos : 0 < δ₂ / (2 * (k + 2 : ℝ)) := by positivity
    have hd_lt : 2 * (δ₂ / (2 * (k + 2 : ℝ))) < δ₂ := by
      have hk : (1 : ℝ) < (k + 2 : ℝ) := by linarith
      calc 2 * (δ₂ / (2 * (k + 2 : ℝ))) = δ₂ / (k + 2 : ℝ) := by field_simp
        _ < δ₂ / 1 := div_lt_div_of_pos_left hδ₂ zero_lt_one hk
        _ = δ₂ := div_one δ₂
    have hnot_inj := hnot (δ₂ / (2 * (k + 2 : ℝ))) hd_pos hd_lt
    have heq_r : 1 + 2 * (δ₂ / (2 * (k + 2 : ℝ))) = 1 + δ₂ / (k + 2 : ℝ) := by
      congr 1; field_simp
    rw [heq_r] at hnot_inj
    unfold InjOn at hnot_inj
    push Not at hnot_inj
    obtain ⟨x₁, hx₁, x₂, hx₂, hψeq, hneq⟩ := hnot_inj
    exact ⟨x₁, x₂, hx₁, hx₂, hψeq, hneq⟩
  choose x y hx hy hψ hne using hpair
  let K : Set (E₃ × E₃) := closedBall (0 : E₃) (1 + δ₂ / 2) ×ˢ closedBall (0 : E₃) (1 + δ₂ / 2)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E₃) (1 + δ₂ / 2)).prod (isCompact_closedBall (0 : E₃) (1 + δ₂ / 2))
  have hmemK : ∀ k : ℕ, (x k, y k) ∈ K := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith
    have hdiv : δ₂ / (k + 2 : ℝ) ≤ δ₂ / 2 := div_le_div_of_nonneg_left hδ₂.le two_pos hk
    refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · exact ((mem_ball_zero_iff.1 (hx k)).le).trans (by linarith)
    · exact ((mem_ball_zero_iff.1 (hy k)).le).trans (by linarith)
  obtain ⟨⟨px, py⟩, -, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmemK
  have hx_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 px) :=
    (continuous_fst.tendsto (px, py)).comp hφ_lim
  have hy_lim : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 py) :=
    (continuous_snd.tendsto (px, py)).comp hφ_lim
  have hrad_lim : Tendsto (fun k : ℕ ↦ 1 + δ₂ / (φ k + 2 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (φ k + 2 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ δ₂ / (φ k + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.add h2
  have hpx : px ∈ D₃ := by
    rw [mem_closedBall_zero_iff]
    exact le_of_tendsto_of_tendsto' hx_lim.norm hrad_lim fun k ↦
      (mem_ball_zero_iff.1 (hx (φ k))).le
  have hpy : py ∈ D₃ := by
    rw [mem_closedBall_zero_iff]
    exact le_of_tendsto_of_tendsto' hy_lim.norm hrad_lim fun k ↦
      (mem_ball_zero_iff.1 (hy (φ k))).le
  have hpx_ball : px ∈ ball (0 : E₃) (1 + δ₂) := by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.1 hpx]
  have hpy_ball : py ∈ ball (0 : E₃) (1 + δ₂) := by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.1 hpy]
  have hψ_px : Tendsto (fun k ↦ ψ₀ (x (φ k))) atTop (𝓝 (ψ₀ px)) :=
    (hloc ⟨px, hpx_ball⟩).contMDiffAt.continuousAt.tendsto.comp hx_lim
  have hψ_py : Tendsto (fun k ↦ ψ₀ (y (φ k))) atTop (𝓝 (ψ₀ py)) :=
    (hloc ⟨py, hpy_ball⟩).contMDiffAt.continuousAt.tendsto.comp hy_lim
  have hψ_eq : ψ₀ px = ψ₀ py :=
    tendsto_nhds_unique hψ_px (by simpa only [← hψ] using hψ_py)
  have hxy : px = py := hinj hpx hpy hψ_eq
  subst hxy
  have hloc_px := hloc ⟨px, hpx_ball⟩
  have hUinj : InjOn ψ₀ hloc_px.localInverse.target := fun a ha b hb hab ↦ by
    rw [← hloc_px.localInverse_left_inv ha, ← hloc_px.localInverse_left_inv hb, hab]
  have hevx : ∀ᶠ k in atTop, x (φ k) ∈ hloc_px.localInverse.target :=
    hx_lim.eventually (hloc_px.localInverse.open_target.mem_nhds hloc_px.localInverse_mem_target)
  have hevy : ∀ᶠ k in atTop, y (φ k) ∈ hloc_px.localInverse.target :=
    hy_lim.eventually (hloc_px.localInverse.open_target.mem_nhds hloc_px.localInverse_mem_target)
  obtain ⟨k, hkx, hky⟩ := (hevx.and hevy).exists
  exact hne (φ k) (hUinj hkx hky (hψ (φ k)))

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]

/-- Any smooth embedding of `D₃` into an open interior subset `V ⊆ I.interior N` extends to a
diffeomorphism from an open ball `ball (0 : E₃) (1 + 2 * δ)` onto an open subset `W₀ ⊆ V`. -/
private theorem exists_openBall_extension
    {V : Opens N} (hVint : (V : Set N) ⊆ I.interior N)
    (e₀ : C^∞⟮𝓡∂ 3, D₃; I, N⟯) (he₀ : IsSmoothEmbedding (𝓡∂ 3) I ∞ e₀)
    (he₀V : ∀ x, e₀ x ∈ V) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (W₀ : Opens N)
      (ψ : Opens.mk (ball (0 : E₃) (1 + 2 * δ)) isOpen_ball ≃ₘ⟮𝓘(ℝ, E₃), I⟯ W₀),
      (W₀ : Set N) ⊆ V ∧
      ∀ x : D₃, (ψ ⟨x.val, mem_ball_zero_iff.2 (by
        have := mem_closedBall_zero_iff.1 x.property; linarith)⟩ : N) = e₀ x := by
  have : Nonempty (I.interior N) := ⟨⟨e₀ ⟨0, by simp⟩, hVint (he₀V _)⟩⟩
  let Vint : Opens (I.interior N) :=
    ⟨Subtype.val ⁻¹' (V : Set N), V.isOpen.preimage continuous_subtypeVal⟩
  let e₀Int : D₃ → I.interior N := fun x ↦ ⟨e₀ x, hVint (he₀V x)⟩
  have he₀Int_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E₃) ∞ e₀Int := by
    intro x
    have hloc := I.isLocalDiffeomorph_subtypeVal_interior (n := ∞) (e₀Int x)
    have hcont : ContinuousAt e₀Int x := (e₀.contMDiff.continuous.subtype_mk _).continuousAt
    have hinv : e₀Int =ᶠ[𝓝 x] fun z ↦ hloc.localInverse (e₀ z) := by
      filter_upwards [hcont.eventually
        (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)] with z hz
      exact (hloc.localInverse_left_inv hz).symm
    exact (hloc.contMDiffAt_localInverse.comp x (e₀.contMDiff x)).congr_of_eventuallyEq hinv
  let e₀V : D₃ → Vint := fun x ↦ ⟨e₀Int x, he₀V x⟩
  have he₀V_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E₃) ∞ e₀V :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 he₀Int_smooth
  have hKV : IsCompact (range e₀V) := isCompact_range he₀V_smooth.continuous
  have hKV_ne : (range e₀V).Nonempty := ⟨e₀V ⟨0, by simp⟩, mem_range_self _⟩
  obtain ⟨WV, -, hKWV, m, Φ, hΦ, VE, hVEo, hΦVE, R, hR, -, hRΦ⟩ :=
    hKV.exists_euclidean_retraction (I := 𝓘(ℝ, E₃)) hKV_ne
  let fΦ : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯ :=
    ⟨Φ ∘ e₀V, hΦ.comp he₀V_smooth⟩
  let EΦ := ballSeeleyExt fΦ
  have hEΦ_VE : D₃ ⊆ EΦ ⁻¹' VE := by
    intro x hx
    have hEq : EΦ x = Φ (e₀V ⟨x, hx⟩) := ballSeeleyExt_apply_closedBall fΦ ⟨x, hx⟩
    rw [mem_preimage, hEq]
    exact hΦVE (mem_image_of_mem Φ (hKWV (mem_range_self (⟨x, hx⟩ : D₃))))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
    exists_pos_ball_subset_of_isOpen (hVEo.preimage EΦ.contMDiff.continuous) hEΦ_VE
  let ψ₀ : E₃ → Vint := R ∘ EΦ
  have hψ₀_smooth : ContMDiffOn 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ψ₀ (ball (0 : E₃) (1 + δ₁)) :=
    hR.comp EΦ.contMDiff.contMDiffOn hδ₁_sub
  have hψ₀_eq : ∀ x : D₃, ψ₀ x = e₀V x := fun x ↦ by
    change R (EΦ x) = e₀V x
    rw [ballSeeleyExt_apply_closedBall fΦ x]
    exact hRΦ (e₀V x) (hKWV (mem_range_self x))
  have hloc_D : ∀ x ∈ D₃, IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ψ₀ x := by
    intro x hx
    have hx_ball : x ∈ ball (0 : E₃) (1 + δ₁) := by
      rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.1 hx]
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hψ₀_smooth isOpen_ball hx_ball
      BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
    -- Show `mfderiv ψ₀ x` is injective using `ψ₀ ∘ Subtype.val = e₀V` and `he₀.isImmersion`.
    have hcomp_eq : ψ₀ ∘ (Subtype.val : D₃ → E₃) = e₀V := funext hψ₀_eq
    have hψ_diff : MDifferentiableAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x :=
      (hψ₀_smooth.contMDiffAt (isOpen_ball.mem_nhds hx_ball)).mdifferentiableAt (by simp)
    have hinc_diff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩ :=
      (TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := 1)).mdifferentiable one_ne_zero _
    have hchain_has : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V (⟨x, hx⟩ : D₃)
        ((mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x).comp
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) (⟨x, hx⟩ : D₃))) := by
      rw [← hcomp_eq]
      exact hψ_diff.hasMFDerivAt.comp (⟨x, hx⟩ : D₃) hinc_diff.hasMFDerivAt
    have hchain : (mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) (⟨x, hx⟩ : D₃)) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V (⟨x, hx⟩ : D₃) :=
      hchain_has.mfderiv.symm
    have he₀V_inj : Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩) := by
      have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩ :=
        he₀V_smooth.mdifferentiable (by simp) _
      have h2 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val ∘ e₀V) ⟨x, hx⟩
          ((mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) (Subtype.val : Vint → I.interior N) (e₀V ⟨x, hx⟩)).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩)) :=
        ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _).hasMFDerivAt.comp _
          h1.hasMFDerivAt
      have h3 : HasMFDerivAt (𝓡∂ 3) I (Subtype.val ∘ (Subtype.val ∘ e₀V)) ⟨x, hx⟩
          ((mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) (Subtype.val : Vint → I.interior N) (e₀V ⟨x, hx⟩)).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩)) :=
        (I.hasMFDerivAt_subtypeVal_comp_iff).2 h2
      have he₀_mf : mfderiv (𝓡∂ 3) I e₀ ⟨x, hx⟩ =
          (mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) (Subtype.val : Vint → I.interior N) (e₀V ⟨x, hx⟩)).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩) := h3.mfderiv
      have hinj_e₀ := he₀.isImmersion.mfderiv_injective (by simp) ⟨x, hx⟩
      rw [he₀_mf] at hinj_e₀
      exact Function.Injective.of_comp hinj_e₀
    intro v w hvw
    let v' := (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) ⟨x, hx⟩).symm v
    let w' := (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) ⟨x, hx⟩).symm w
    have hv' : mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩ v' = v :=
      TauCeti.mfderiv_subtypeVal_closedBall_symm_apply ⟨x, hx⟩ v
    have hw' : mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩ w' = w :=
      TauCeti.mfderiv_subtypeVal_closedBall_symm_apply ⟨x, hx⟩ w
    have heq' : mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩ v' =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) e₀V ⟨x, hx⟩ w' := by
      have hL := congrArg (fun L ↦ L v') hchain
      have hR := congrArg (fun L ↦ L w') hchain
      have hmid : (mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩) v' =
          (mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩) w' := by
        change mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩ v') =
          mfderiv 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ψ₀ x
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) ⟨x, hx⟩ w')
        rw [hv', hw', hvw]
      exact (hL.symm.trans hmid).trans hR
    have hvw' : v' = w' := he₀V_inj heq'
    exact (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) ⟨x, hx⟩).symm.injective hvw'
  have hopen_loc : IsOpen {x : E₃ | IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ψ₀ x} :=
    isOpen_iff_mem_nhds.2 fun _ hx ↦ hx.eventually
  obtain ⟨δ₂', hδ₂', hδ₂'_sub⟩ := exists_pos_ball_subset_of_isOpen hopen_loc hloc_D
  let δ₂ := min δ₁ δ₂'
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ hδ₂'
  have hloc_on : IsLocalDiffeomorphOn 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ ψ₀ (ball (0 : E₃) (1 + δ₂)) := by
    intro ⟨x, hx⟩
    apply hδ₂'_sub
    rw [mem_ball_zero_iff] at hx ⊢
    exact hx.trans_le (by linarith [min_le_right δ₁ δ₂'])
  have hinj_D : InjOn ψ₀ D₃ := by
    intro x hx y hy hxy
    have hx' := hψ₀_eq ⟨x, hx⟩
    have hy' := hψ₀_eq ⟨y, hy⟩
    have hval : e₀ ⟨x, hx⟩ = e₀ ⟨y, hy⟩ := by
      have := congrArg (fun z : Vint ↦ (z.val.val : N)) (hx'.symm.trans (hxy.trans hy'))
      exact this
    exact congrArg Subtype.val (he₀.isEmbedding.injective hval)
  obtain ⟨δ, hδ, h2δ_lt, hinj_ball⟩ :=
    exists_pos_injOn_ball_of_isLocalDiffeomorphOn hδ₂ hloc_on hinj_D
  let B : Opens E₃ := Opens.mk (ball (0 : E₃) (1 + 2 * δ)) isOpen_ball
  let f : B → N := fun x ↦ ((ψ₀ x.val).val.val : N)
  have hf_loc : IsLocalDiffeomorph 𝓘(ℝ, E₃) I ∞ f := by
    intro x
    have hx_d2 : x.val ∈ ball (0 : E₃) (1 + δ₂) := by
      rw [mem_ball_zero_iff]; linarith [mem_ball_zero_iff.1 x.property]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞ (fun z : B ↦ ψ₀ z.val) x :=
      IsLocalDiffeomorphAt.comp (hg := hloc_on ⟨x.val, hx_d2⟩)
        (hf := TauCeti.isLocalDiffeomorph_subtype_val x)
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) ∞
        (fun z : B ↦ (ψ₀ z.val).val) x :=
      IsLocalDiffeomorphAt.comp (hg := TauCeti.isLocalDiffeomorph_subtype_val (ψ₀ x.val)) (hf := h1)
    exact IsLocalDiffeomorphAt.comp
      (hg := I.isLocalDiffeomorph_subtypeVal_interior (n := ∞) (ψ₀ x.val).val) (hf := h2)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply hinj_ball x.property y.property
    exact Subtype.ext (Subtype.ext hxy)
  refine ⟨δ, hδ, hf_loc.image, hf_loc.diffeomorphOfInjective hf_inj, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (ψ₀ y.val).property
  · rw [IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply]
    change ((ψ₀ x.val).val.val : N) = e₀ x
    rw [hψ₀_eq x]

end OpenBallExtension

/-! ### Section 3: Single-ball supported local isotopy section -/

section SingleBallMotion

/-- Continuity in the manifold weak Whitney topology into an arbitrary target manifold can be
checked on any open cover of the source. -/
private theorem continuous_of_forall_continuous_restrict_manifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {F G N' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N'] [ChartedSpace G N'] [IsManifold J ∞ N']
    {ι : Type*} (U : ι → Opens M) (hU : ∀ x : M, ∃ i, x ∈ U i)
    {P : Type*} [TopologicalSpace P] {g : P → C^∞⟮IM, M; J, N'⟯}
    (hg : ∀ i, Continuous (fun p ↦ (g p).restrict (U i))) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff.mpr fun x y m hm K hK V hV h₀ ↦ ?_
  simp only [ContMDiffMap.mem_chartJetSet] at h₀ ⊢
  refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
  obtain ⟨i, hi⟩ := hU ((extChartAt IM x).symm w)
  let z : U i := ⟨(extChartAt IM x).symm w, hi⟩
  let τ : E → E := fun v ↦ extChartAt IM (z : M) ((extChartAt IM x).symm v)
  have hzs : (extChartAt IM x).symm w ∈ (extChartAt IM (z : M)).source :=
    mem_extChartAt_source (z : M)
  have hv : τ w ∈ (extChartAt IM z).target := by
    rw [(U i).extChartAt_target_eq z]
    exact ⟨(extChartAt IM (z : M)).map_source hzs, by
      simpa only [τ, mem_preimage, (extChartAt IM (z : M)).left_inv hzs, SetLike.mem_coe] using hi⟩
  have hτ : Tendsto τ (𝓝[(extChartAt IM x).target] w.val) (𝓝[(extChartAt IM z).target] τ w.val) :=
    (U i).tendsto_extChartAt_restrict x z w.property hi hzs
  have hz_eq : (extChartAt IM z).symm (τ w) = z := by
    apply Subtype.ext
    rw [(U i).coe_extChartAt_symm_apply z hv]
    exact (extChartAt IM (z : M)).left_inv hzs
  have hsrc₀ : (g p₀).restrict (U i) ((extChartAt IM z).symm (τ w)) ∈ (extChartAt J y).source := by
    rw [hz_eq, ContMDiffMap.restrict_apply]
    exact (h₀ w hw).1
  have hφ := continuousOn_extChartAt_symm (I := IM) x w w.property
  have hUi_ev : ∀ᶠ q : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] w.val,
      (extChartAt IM x).symm q.2 ∈ U i :=
    tendsto_snd.eventually (hφ.eventually ((U i).isOpen.mem_nhds hi))
  have hS_ev : ∀ᶠ q : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] w.val,
      (extChartAt IM x).symm q.2 ∈ (extChartAt IM (z : M)).source :=
    tendsto_snd.eventually
      (hφ.eventually ((isOpen_extChartAt_source (I := IM) (z : M)).mem_nhds hzs))
  have hsrc_ev : ∀ᶠ q : P × E in 𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] w.val,
      g q.1 ((extChartAt IM x).symm q.2) ∈ (extChartAt J y).source := by
    have h1 := ((hg i).continuousAt.tendsto.prodMap hτ).eventually
      (ContMDiffMap.eventually_mem_extChartAt_source (f₀ := (g p₀).restrict (U i)) hv hsrc₀)
    filter_upwards [h1, hUi_ev, hS_ev] with q hq1 hqU hqS
    have hτq : τ q.2 ∈ (extChartAt IM z).target := by
      rw [(U i).extChartAt_target_eq z]
      exact ⟨(extChartAt IM (z : M)).map_source hqS, by
        simpa only [τ, mem_preimage, (extChartAt IM (z : M)).left_inv hqS, SetLike.mem_coe]
          using hqU⟩
    have hval : ((extChartAt IM z).symm (τ q.2) : M) = (extChartAt IM x).symm q.2 := by
      rw [(U i).coe_extChartAt_symm_apply z hτq]
      exact (extChartAt IM (z : M)).left_inv hqS
    simpa only [Prod.map_fst, Prod.map_snd, ContMDiffMap.restrict_apply, hval] using hq1
  have hfdb_eq : ∀ (f : C^∞⟮IM, M; J, N'⟯) {v : E},
      v ∈ (extChartAt IM x).target → (extChartAt IM x).symm v ∈ U i →
      (extChartAt IM x).symm v ∈ (extChartAt IM (z : M)).source →
      f ((extChartAt IM x).symm v) ∈ (extChartAt J y).source →
      iteratedFDerivWithin ℝ m (extChartAt J y ∘ f ∘ (extChartAt IM x).symm)
          (extChartAt IM x).target v =
        (ftaylorSeriesWithin ℝ (extChartAt J y ∘ f.restrict (U i) ∘ (extChartAt IM z).symm)
            (extChartAt IM z).target (τ v)).taylorComp
          (ftaylorSeriesWithin ℝ (extChartAt IM (z : M) ∘ (extChartAt IM x).symm)
            (extChartAt IM x).target v) m := by
    intro f v hv_t hvU hvS hfy
    have hτv : τ v ∈ (extChartAt IM z).target := by
      rw [(U i).extChartAt_target_eq z]
      exact ⟨(extChartAt IM (z : M)).map_source hvS, by
        simpa only [τ, mem_preimage, (extChartAt IM (z : M)).left_inv hvS, SetLike.mem_coe]
          using hvU⟩
    have hcomp := ContMDiffMap.iteratedFDerivWithin_extChartAt_comp f
      (ContMDiffMap.id : C^∞⟮IM, M; IM, M⟯) hv_t hvS hfy hm
    have hid : f.comp (ContMDiffMap.id : C^∞⟮IM, M; IM, M⟯) = f := ContMDiffMap.ext fun _ ↦ rfl
    have hidcoe : ((ContMDiffMap.id : C^∞⟮IM, M; IM, M⟯) : M → M) = _root_.id := rfl
    rw [hid, hidcoe] at hcomp
    have hft := ContMDiffMap.ftaylorSeriesWithin_restrict_extChartAt
      (extChartAt J y ∘ f) (U i) z hτv
    have hft' : ftaylorSeriesWithin ℝ
          (extChartAt J y ∘ f.restrict (U i) ∘ (extChartAt IM z).symm)
          (extChartAt IM z).target (τ v) =
        ftaylorSeriesWithin ℝ (extChartAt J y ∘ f ∘ (extChartAt IM (z : M)).symm)
          (extChartAt IM (z : M)).target (τ v) := by
      simpa only [Function.comp_assoc, ContMDiffMap.coe_restrict] using hft
    rw [hft']
    simpa only [τ, Function.id_comp, id_eq] using hcomp
  have hjg (k : ℕ) (hk : k ≤ m) :
      Tendsto (fun q : P × E ↦ ftaylorSeriesWithin ℝ
        (extChartAt J y ∘ (g q.1).restrict (U i) ∘ (extChartAt IM z).symm)
        (extChartAt IM z).target (τ q.2) k)
        (𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] w.val)
        (𝓝 (ftaylorSeriesWithin ℝ
          (extChartAt J y ∘ (g p₀).restrict (U i) ∘ (extChartAt IM z).symm)
          (extChartAt IM z).target (τ w) k)) := by
    have hk' : (k : WithTop ℕ∞) ≤ ∞ := (Nat.cast_le.mpr hk).trans hm
    exact (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt (f₀ := (g p₀).restrict (U i))
      hv hsrc₀ hk').comp (((hg i).continuousAt.tendsto).prodMap hτ)
  have hjp (k : ℕ) (hk : k ≤ m) :
      Tendsto (fun q : P × E ↦ ftaylorSeriesWithin ℝ
        (extChartAt IM (z : M) ∘ (extChartAt IM x).symm) (extChartAt IM x).target q.2 k)
        (𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] w.val)
        (𝓝 (ftaylorSeriesWithin ℝ (extChartAt IM (z : M) ∘ (extChartAt IM x).symm)
          (extChartAt IM x).target w k)) :=
    (TauCeti.continuousWithinAt_ftaylorSeriesWithin_extChartAt_comp_symm x z w.property hzs
      (k := k) ((Nat.cast_le.mpr hk).trans hm)).tendsto.comp tendsto_snd
  have hD_lim : Tendsto (fun q : P × E ↦
      iteratedFDerivWithin ℝ m (extChartAt J y ∘ g q.1 ∘ (extChartAt IM x).symm)
        (extChartAt IM x).target q.2)
      (𝓝 p₀ ×ˢ 𝓝[(extChartAt IM x).target] w.val)
      (𝓝 (iteratedFDerivWithin ℝ m (extChartAt J y ∘ g p₀ ∘ (extChartAt IM x).symm)
        (extChartAt IM x).target w)) := by
    have htc := Filter.Tendsto.taylorComp hjg (fun k _ hk ↦ hjp k hk)
    rw [← hfdb_eq (g p₀) w.property hi hzs (h₀ w hw).1] at htc
    refine htc.congr' ?_
    filter_upwards [hUi_ev, hS_ev, hsrc_ev, tendsto_snd.eventually self_mem_nhdsWithin]
      with q hqU hqS hqsrc hqt
    exact (hfdb_eq (g q.1) hqt hqU hqS hqsrc).symm
  have hD_ev := hD_lim.eventually (hV.mem_nhds (h₀ w hw).2)
  rw [nhds_prod_eq]
  have hcomb := (tendsto_id.prodMap (map_nhds_subtypeVal w).le).eventually (hsrc_ev.and hD_ev)
  exact hcomb.mono fun q hq ↦ hq

/-- If a continuous family of diffeomorphisms `F : P → E₃ ≃ₘ E₃` fixes every point outside
`closedBall 0 r`, then `p ↦ (F p).symm` is also continuous in the weak Whitney topology. -/
private theorem continuous_symm_of_fixed_outside_closedBall
    {P : Type*} [TopologicalSpace P] {r : ℝ} (hr : 0 < r)
    (F : P → E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃)
    (hF_cont : Continuous (fun p ↦ (F p).toContMDiffMap))
    (hF_fix : ∀ p x, x ∉ closedBall (0 : E₃) r → F p x = x) :
    Continuous (fun p ↦ (F p).symm.toContMDiffMap) := by
  let R : ℝ := r + 1
  have hR : 0 < R := by linarith
  have hF_symm_fix : ∀ p x, x ∉ closedBall (0 : E₃) r → (F p).symm x = x := fun p x hx ↦
    (F p).toEquiv.symm_apply_eq.2 (hF_fix p x hx).symm
  have hF_maps_ball : ∀ p x, x ∈ closedBall (0 : E₃) R → F p x ∈ closedBall (0 : E₃) R := by
    intro p x hx
    by_contra hnot
    have hnot_r : F p x ∉ closedBall (0 : E₃) r := fun hr_mem ↦
      hnot (closedBall_subset_closedBall (by linarith) hr_mem)
    have hfix := hF_symm_fix p (F p x) hnot_r
    rw [(F p).symm_apply_apply] at hfix
    exact hnot (hfix ▸ hx)
  have hF_symm_maps_ball : ∀ p x, x ∈ closedBall (0 : E₃) R →
      (F p).symm x ∈ closedBall (0 : E₃) R := by
    intro p x hx
    by_contra hnot
    have hnot_r : (F p).symm x ∉ closedBall (0 : E₃) r := fun hr_mem ↦
      hnot (closedBall_subset_closedBall (by linarith) hr_mem)
    have hfix := hF_fix p ((F p).symm x) hnot_r
    rw [(F p).apply_symm_apply] at hfix
    exact hnot (hfix ▸ hx)
  have hmem_D (x : E₃) (hx : x ∈ closedBall (0 : E₃) R) : R⁻¹ • x ∈ D₃ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    calc R⁻¹ * ‖x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hx' (inv_nonneg.2 hR.le)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hmem_R (x : D₃) : R • (x : E₃) ∈ closedBall (0 : E₃) R := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
    have hx' : ‖(x : E₃)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
    nlinarith
  -- Conjugate `F p` by scaling `x ↦ R • x` to get a diffeomorphism `G p : D₃ ≃ₘ D₃`.
  let G (p : P) : D₃ ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ D₃ :=
    { toFun := fun x ↦ ⟨R⁻¹ • F p (R • x.val), hmem_D _ (hF_maps_ball p _ (hmem_R x))⟩
      invFun := fun y ↦ ⟨R⁻¹ • (F p).symm (R • y.val),
        hmem_D _ (hF_symm_maps_ball p _ (hmem_R y))⟩
      left_inv := fun x ↦ Subtype.ext <| by
        simp [smul_smul, mul_inv_cancel₀ hR.ne', inv_mul_cancel₀ hR.ne']
      right_inv := fun y ↦ Subtype.ext <| by
        simp [smul_smul, mul_inv_cancel₀ hR.ne', inv_mul_cancel₀ hR.ne']
      contMDiff_toFun := by
        rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
        exact ((contDiff_const_smul R⁻¹).contMDiff.comp
          ((F p).contMDiff.comp ((contDiff_const_smul R).contMDiff.comp
            (TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := ∞)))))
      contMDiff_invFun := by
        rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
        exact ((contDiff_const_smul R⁻¹).contMDiff.comp
          ((F p).symm.contMDiff.comp ((contDiff_const_smul R).contMDiff.comp
            (TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := ∞))))) }
  -- Prove `p ↦ (G p).toContMDiffMap` is continuous using a 2-set open cover `{U₁, U₂}` of `D₃`.
  have hG_cont : Continuous (fun p ↦ (G p).toContMDiffMap) := by
    let U : Bool → Opens D₃
      | true => ⟨{x : D₃ | ‖(x : E₃)‖ < 1},
          isOpen_lt (continuous_norm.comp continuous_subtypeVal) continuous_const⟩
      | false => ⟨{x : D₃ | r / R < ‖(x : E₃)‖},
          isOpen_lt continuous_const (continuous_norm.comp continuous_subtypeVal)⟩
    refine continuous_of_forall_continuous_restrict_manifold U (fun x ↦ ?_) fun b ↦ ?_
    · by_cases hx : ‖(x : E₃)‖ < 1
      · exact ⟨true, hx⟩
      · have hrR : r / R < 1 := (div_lt_one hR).2 (by linarith)
        exact ⟨false, by change r / R < ‖(x : E₃)‖; linarith⟩
    · cases b
      · refine (continuous_const (y := (ContMDiffMap.id : C^∞⟮𝓡∂ 3, D₃; 𝓡∂ 3, D₃⟯).restrict
            (U false))).congr fun p ↦ ContMDiffMap.ext fun x ↦ Subtype.ext ?_
        rw [ContMDiffMap.restrict_apply, ContMDiffMap.restrict_apply]
        have hxR : r < ‖R • (x : E₃)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
          have hx' : r / R < ‖(x : E₃)‖ := x.property
          exact (div_lt_iff₀' hR).1 hx'
        have hnot : R • (x : E₃) ∉ closedBall (0 : E₃) r := fun h ↦ by
          linarith [mem_closedBall_zero_iff.1 h]
        change (x : E₃) = R⁻¹ • F p (R • x.val)
        rw [hF_fix p _ hnot, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      · -- On `U true = interior D₃`, `G p` lands in `ball 0 1` and includes smoothly into `D₃`.
        let ball1 : Opens E₃ := ⟨ball (0 : E₃) 1, isOpen_ball⟩
        let incBall1 : C^∞⟮𝓘(ℝ, E₃), ball1; 𝓡∂ 3, D₃⟯ :=
          ⟨fun z ↦ ⟨z.val, ball_subset_closedBall z.property⟩, by
            rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
            exact contMDiff_subtypeVal⟩
        let scaleIn : C^∞⟮𝓡∂ 3, U true; 𝓘(ℝ, E₃), E₃⟯ :=
          ⟨fun x ↦ R • x.val.val,
            (contDiff_const_smul R).contMDiff.comp
              ((TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := ∞)).comp
                contMDiff_subtypeVal)⟩
        let scaleOut : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯ :=
          ⟨fun z ↦ R⁻¹ • z, (contDiff_const_smul R⁻¹).contMDiff⟩
        have hraw_cont : Continuous (fun p : P ↦
            scaleOut.comp ((F p).toContMDiffMap.comp scaleIn)) :=
          (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney scaleOut).comp
            (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
              (hF_cont.prodMk continuous_const))
        have hraw_mem : ∀ (p : P) (x : U true),
            (scaleOut.comp ((F p).toContMDiffMap.comp scaleIn)) x ∈ ball1 := by
          intro p x
          change R⁻¹ • F p (R • x.val.val) ∈ ball (0 : E₃) 1
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
          have hx1 : ‖(x.val : E₃)‖ < 1 := x.property
          have hRx_lt : ‖R • (x.val : E₃)‖ < R := by
            rw [norm_smul, Real.norm_of_nonneg hR.le]; nlinarith
          have hFRx_lt : ‖F p (R • x.val.val)‖ < R := by
            by_contra hge
            push Not at hge
            have hnot_r : F p (R • x.val.val) ∉ closedBall (0 : E₃) r := fun h ↦ by
              linarith [mem_closedBall_zero_iff.1 h]
            have hfix := hF_symm_fix p _ hnot_r
            rw [(F p).symm_apply_apply] at hfix
            linarith [hfix.symm ▸ hge]
          calc R⁻¹ * ‖F p (R • x.val.val)‖ < R⁻¹ * R :=
              mul_lt_mul_of_pos_left hFRx_lt (inv_pos.2 hR)
            _ = 1 := inv_mul_cancel₀ hR.ne'
        have hcod := (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
            (𝓡∂ 3) (U true) ball1 incBall1).comp (hraw_cont.subtype_mk hraw_mem)
        refine hcod.congr fun p ↦ ContMDiffMap.ext fun x ↦ Subtype.ext ?_
        rw [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply]
        change ((scaleOut.comp ((F p).toContMDiffMap.comp scaleIn)).codRestrictOpens ball1
            (hraw_mem p) x : E₃) = R⁻¹ • F p (R • x.val.val)
        rw [ContMDiffMap.coe_codRestrictOpens_apply, ContMDiffMap.comp_apply,
          ContMDiffMap.comp_apply]
        rfl
  -- By `Diffeomorph.continuous_symm` on compact `D₃`, `p ↦ (G p).symm` is continuous!
  have hG_symm_cont : Continuous (fun p ↦ (G p).symm.toContMDiffMap) :=
    Diffeomorph.continuous_weakWhitney_iff.1
      (Diffeomorph.continuous_symm.comp (Diffeomorph.continuous_weakWhitney_iff.2 hG_cont))
  -- Recover continuity of `p ↦ (F p).symm` on `E₃` via `{ball 0 R, {x | r < ‖x‖}}`.
  let V : Bool → Opens E₃
    | true => ⟨ball (0 : E₃) R, isOpen_ball⟩
    | false => ⟨{x : E₃ | r < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  refine ContMDiffMap.continuous_of_forall_continuous_restrict V (fun x ↦ ?_) fun b ↦ ?_
  · by_cases hx : ‖x‖ < R
    · exact ⟨true, mem_ball_zero_iff.2 hx⟩
    · exact ⟨false, by change r < ‖x‖; linarith⟩
  · cases b
    · refine (continuous_const (y := (ContMDiffMap.id : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯).restrict
          (V false))).congr fun p ↦ ContMDiffMap.ext fun x ↦ ?_
      rw [ContMDiffMap.restrict_apply, ContMDiffMap.restrict_apply]
      have hnot : (x : E₃) ∉ closedBall (0 : E₃) r := fun h ↦ by
        have hx' : r < ‖(x : E₃)‖ := x.property
        linarith [mem_closedBall_zero_iff.1 h]
      exact (hF_symm_fix p x.val hnot).symm
    · let pullD : C^∞⟮𝓘(ℝ, E₃), V true; 𝓡∂ 3, D₃⟯ :=
        ⟨fun z ↦ ⟨R⁻¹ • z.val, hmem_D _ (ball_subset_closedBall z.property)⟩, by
          rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
          exact (contDiff_const_smul R⁻¹).contMDiff.comp contMDiff_subtypeVal⟩
      let pushE : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, E₃), E₃⟯ :=
        ⟨fun x ↦ R • x.val,
          (contDiff_const_smul R).contMDiff.comp
            (TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := ∞))⟩
      have hcomp := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney pushE).comp
        (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
          (hG_symm_cont.prodMk (continuous_const (y := pullD))))
      refine hcomp.congr fun p ↦ ContMDiffMap.ext fun z ↦ ?_
      rw [Function.comp_apply, ContMDiffMap.comp_apply, Function.comp_apply,
        ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply]
      change R • (R⁻¹ • (F p).symm (R • (R⁻¹ • z.val))) = (F p).symm z.val
      simp [smul_smul, mul_inv_cancel₀ hR.ne']

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]

/-- Extend a continuous family of Euclidean diffeomorphisms `F : P → E₃ ≃ₘ E₃`, fixed outside
`closedBall 0 (1 + δ)`, along an open-ball chart `ψ : ball 0 (1 + 2δ) ≃ₘ W₀` to a family of
ambient diffeomorphisms of `N` supported in a fixed compact subset `K₀ ⊆ W₀`, with both forward
and inverse families continuous in the weak Whitney topology. -/
private theorem exists_diffeomorph_extend_ballChart_family
    {P : Type*} [TopologicalSpace P] {δ : ℝ} (hδ : 0 < δ) {W₀ : Opens N}
    (ψ : Opens.mk (ball (0 : E₃) (1 + 2 * δ)) isOpen_ball ≃ₘ⟮𝓘(ℝ, E₃), I⟯ W₀)
    (F : P → E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃)
    (hF_cont : Continuous (fun p ↦ (F p).toContMDiffMap))
    (hF_symm_cont : Continuous (fun p ↦ (F p).symm.toContMDiffMap))
    (hF_fix : ∀ p x, x ∉ closedBall (0 : E₃) (1 + δ) → F p x = x) :
    ∃ (K₀ : Set N) (Ψ : P → N ≃ₘ⟮I, I⟯ N),
      IsCompact K₀ ∧ K₀ ⊆ W₀ ∧
      Continuous (fun p ↦ (Ψ p).toContMDiffMap) ∧
      Continuous (fun p ↦ (Ψ p).symm.toContMDiffMap) ∧
      (∀ p (x : Opens.mk (ball (0 : E₃) (1 + 2 * δ)) isOpen_ball),
        ∃ hx : F p x.val ∈ ball (0 : E₃) (1 + 2 * δ), Ψ p (ψ x) = ψ ⟨F p x.val, hx⟩) ∧
      ∀ p, ∀ y ∉ K₀, Ψ p y = y := by
  let B : Opens E₃ := Opens.mk (ball (0 : E₃) (1 + 2 * δ)) isOpen_ball
  have hF_maps_B (p : P) (x : B) : F p x.val ∈ B := by
    by_cases hx : x.val ∈ closedBall (0 : E₃) (1 + δ)
    · by_contra hnot
      have hnot_c : F p x.val ∉ closedBall (0 : E₃) (1 + δ) := fun h ↦
        hnot (closedBall_subset_ball (by linarith) h)
      have hsymm : (F p).symm (F p x.val) = F p x.val :=
        (F p).toEquiv.symm_apply_eq.2 (hF_fix p _ hnot_c).symm
      rw [(F p).symm_apply_apply] at hsymm
      exact hnot (hsymm ▸ x.property)
    · rw [hF_fix p _ hx]; exact x.property
  have hF_symm_maps_B (p : P) (x : B) : (F p).symm x.val ∈ B := by
    by_cases hx : x.val ∈ closedBall (0 : E₃) (1 + δ)
    · by_contra hnot
      have hnot_c : (F p).symm x.val ∉ closedBall (0 : E₃) (1 + δ) := fun h ↦
        hnot (closedBall_subset_ball (by linarith) h)
      have hfix := hF_fix p _ hnot_c
      rw [(F p).apply_symm_apply] at hfix
      exact hnot (hfix ▸ x.property)
    · have hsymm : (F p).symm x.val = x.val :=
        (F p).toEquiv.symm_apply_eq.2 (hF_fix p _ hx).symm
      rw [hsymm]; exact x.property
  let FB (p : P) : B ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ B :=
    { toFun := fun x ↦ ⟨F p x.val, hF_maps_B p x⟩
      invFun := fun y ↦ ⟨(F p).symm y.val, hF_symm_maps_B p y⟩
      left_inv := fun x ↦ Subtype.ext ((F p).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((F p).apply_symm_apply y.val)
      contMDiff_toFun :=
        (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 ((F p).contMDiff.comp contMDiff_subtypeVal)
      contMDiff_invFun :=
        (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
          ((F p).symm.contMDiff.comp contMDiff_subtypeVal) }
  let K_B : Set B := Subtype.val ⁻¹' closedBall (0 : E₃) (1 + δ)
  have hK_B : IsCompact K_B := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have hEq : (Subtype.val '' K_B : Set E₃) = closedBall (0 : E₃) (1 + δ) := by
      ext x
      simp only [K_B, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨closedBall_subset_ball (by linarith) hx, hx⟩⟩
    rw [hEq]
    exact isCompact_closedBall (0 : E₃) (1 + δ)
  let K_W : Set W₀ := ψ '' K_B
  have hK_W : IsCompact K_W := hK_B.image ψ.continuous
  let K₀ : Set N := Subtype.val '' K_W
  have hK₀ : IsCompact K₀ := hK_W.image continuous_subtypeVal
  have hK₀W : K₀ ⊆ W₀ := by rintro _ ⟨y, -, rfl⟩; exact y.property
  let Λ (p : P) : W₀ ≃ₘ⟮I, I⟯ W₀ := ψ.symm.trans ((FB p).trans ψ)
  have hΛ_fix (p : P) : ∀ y ∉ K_W, Λ p y = y := by
    intro y hy
    have hnot_c : (ψ.symm y).val ∉ closedBall (0 : E₃) (1 + δ) :=
      fun h ↦ hy ⟨ψ.symm y, h, ψ.apply_symm_apply y⟩
    change ψ ⟨F p (ψ.symm y).val, _⟩ = y
    have hEq : (⟨F p (ψ.symm y).val, hF_maps_B p (ψ.symm y)⟩ : B) = ψ.symm y :=
      Subtype.ext (hF_fix p _ hnot_c)
    rw [hEq, ψ.apply_symm_apply]
  have hext (p : P) := (Λ p).exists_extend_of_isCompact hK_W (hΛ_fix p)
  let Ψ (p : P) : N ≃ₘ⟮I, I⟯ N := (hext p).choose
  have hΨ_W₀ (p : P) (y : W₀) : Ψ p y = Λ p y := (hext p).choose_spec.1 y
  have hΨ_out (p : P) {y : N} (hy : y ∉ K₀) : Ψ p y = y := (hext p).choose_spec.2 y hy
  have hΨ_symm_W₀ (p : P) (y : W₀) : (Ψ p).symm y = (Λ p).symm y :=
    (Ψ p).toEquiv.symm_apply_eq.2 (by
      change y.val = Ψ p ((Λ p).symm y : N)
      rw [hΨ_W₀, (Λ p).apply_symm_apply])
  have hΨ_symm_out (p : P) {y : N} (hy : y ∉ K₀) : (Ψ p).symm y = y :=
    (Ψ p).toEquiv.symm_apply_eq.2 (hΨ_out p hy).symm
  let cov : Bool → Opens N
    | true => W₀
    | false => ⟨K₀ᶜ, hK₀.isClosed.isOpen_compl⟩
  have hcov : ∀ y : N, ∃ b, y ∈ cov b := fun y ↦ by
    by_cases hy : y ∈ K₀
    · obtain ⟨w, -, rfl⟩ := hy; exact ⟨true, w.property⟩
    · exact ⟨false, hy⟩
  let ψInvVal : C^∞⟮I, W₀; 𝓘(ℝ, E₃), E₃⟯ :=
    ⟨fun y ↦ (ψ.symm y).val, contMDiff_subtypeVal.comp ψ.symm.contMDiff⟩
  let ψVal : C^∞⟮𝓘(ℝ, E₃), B; I, N⟯ :=
    ⟨fun x ↦ (ψ x : N), contMDiff_subtypeVal.comp ψ.contMDiff⟩
  have hΨ_cont : Continuous (fun p ↦ (Ψ p).toContMDiffMap) := by
    refine continuous_of_forall_continuous_restrict_manifold cov hcov fun b ↦ ?_
    cases b
    · refine (continuous_const (y := (ContMDiffMap.id : C^∞⟮I, N; I, N⟯).restrict
          (cov false))).congr fun p ↦ ContMDiffMap.ext fun y ↦ ?_
      rw [ContMDiffMap.restrict_apply, ContMDiffMap.restrict_apply]
      exact (hΨ_out p y.property).symm
    · have h1 : Continuous (fun p ↦ (F p).toContMDiffMap.comp ψInvVal) :=
        ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hF_cont.prodMk continuous_const)
      have hmem (p : P) (y : W₀) : ((F p).toContMDiffMap.comp ψInvVal) y ∈ B := by
        rw [ContMDiffMap.comp_apply]; exact hF_maps_B p (ψ.symm y)
      have h2 := (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
        I W₀ B ψVal).comp (h1.subtype_mk hmem)
      refine h2.congr fun p ↦ ContMDiffMap.ext fun y ↦ ?_
      rw [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply]
      have hcod : (((F p).toContMDiffMap.comp ψInvVal).codRestrictOpens B (hmem p)) y =
          ⟨F p (ψ.symm y).val, hF_maps_B p (ψ.symm y)⟩ :=
        Subtype.ext (by
          rw [ContMDiffMap.coe_codRestrictOpens_apply, ContMDiffMap.comp_apply]; rfl)
      change ψVal ((((F p).toContMDiffMap.comp ψInvVal).codRestrictOpens B (hmem p)) y) =
        (Ψ p) y.val
      rw [hcod]; exact (hΨ_W₀ p y).symm
  have hΨ_symm_cont : Continuous (fun p ↦ (Ψ p).symm.toContMDiffMap) := by
    refine continuous_of_forall_continuous_restrict_manifold cov hcov fun b ↦ ?_
    cases b
    · refine (continuous_const (y := (ContMDiffMap.id : C^∞⟮I, N; I, N⟯).restrict
          (cov false))).congr fun p ↦ ContMDiffMap.ext fun y ↦ ?_
      rw [ContMDiffMap.restrict_apply, ContMDiffMap.restrict_apply]
      exact (hΨ_symm_out p y.property).symm
    · have h1 : Continuous (fun p ↦ (F p).symm.toContMDiffMap.comp ψInvVal) :=
        ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hF_symm_cont.prodMk continuous_const)
      have hmem (p : P) (y : W₀) : ((F p).symm.toContMDiffMap.comp ψInvVal) y ∈ B := by
        rw [ContMDiffMap.comp_apply]; exact hF_symm_maps_B p (ψ.symm y)
      have h2 := (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
        I W₀ B ψVal).comp (h1.subtype_mk hmem)
      refine h2.congr fun p ↦ ContMDiffMap.ext fun y ↦ ?_
      rw [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply]
      have hcod : (((F p).symm.toContMDiffMap.comp ψInvVal).codRestrictOpens B (hmem p)) y =
          ⟨(F p).symm (ψ.symm y).val, hF_symm_maps_B p (ψ.symm y)⟩ :=
        Subtype.ext (by
          rw [ContMDiffMap.coe_codRestrictOpens_apply, ContMDiffMap.comp_apply]; rfl)
      change ψVal ((((F p).symm.toContMDiffMap.comp ψInvVal).codRestrictOpens B (hmem p)) y) =
        (Ψ p).symm y.val
      rw [hcod]; exact (hΨ_symm_W₀ p y).symm
  refine ⟨K₀, Ψ, hK₀, hK₀W, hΨ_cont, hΨ_symm_cont, fun p x ↦ ⟨hF_maps_B p x, ?_⟩,
    fun p y hy ↦ hΨ_out p hy⟩
  rw [hΨ_W₀]
  change (ψ ⟨F p (ψ.symm (ψ x)).val, _⟩ : N) = (ψ ⟨F p x.val, _⟩ : N)
  simp [ψ.symm_apply_apply]

/-- For a continuous family `u : P → C^∞(E₃, E₃)` and a compact set `K ⊆ E₃`, the locus where
`‖fderiv ℝ (u p) x‖ < 1 / 2` on `K` is open. -/
private theorem isOpen_forall_norm_fderiv_lt_half {P : Type*} [TopologicalSpace P]
    {K : Set E₃} (hK : IsCompact K) {u : P → C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯}
    (hu : Continuous u) :
    IsOpen {p : P | ∀ x ∈ K, ‖fderiv ℝ (u p) x‖ < 1 / 2} := by
  let K_t : Set (extChartAt 𝓘(ℝ, E₃) (0 : E₃)).target := Subtype.val ⁻¹' K
  have hK_t : IsCompact K_t := by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe]
    simpa [extChartAt_model_space_eq_id] using hK
  have hjet : Continuous (fun p : P ↦ (u p).chartIteratedFDeriv (0 : E₃) 1 (by simp)) :=
    (ContMDiffMap.continuous_chartIteratedFDeriv (0 : E₃) 1 (by simp)).comp hu
  have hopenV : IsOpen {L : E₃ [×1]→L[ℝ] E₃ | ‖L‖ < 1 / 2} :=
    isOpen_lt continuous_norm continuous_const
  have hpre := (ContinuousMap.isOpen_setOfPred_mapsTo hK_t hopenV).preimage hjet
  convert hpre using 1
  ext p
  simp only [mem_preimage, mem_ofPred_eq, MapsTo, K_t]
  constructor
  · intro h z hz
    have hev : ((u p).chartIteratedFDeriv (0 : E₃) 1 (by simp)) z =
        iteratedFDeriv ℝ 1 (u p) z.val :=
      (ContMDiffMap.chartIteratedFDeriv_self_apply (u p) (0 : E₃) 1 (by simp) z).trans
        (ContMDiffMap.iteratedFDerivContinuousMap_apply (u p) 1 (by simp) z.val)
    rw [hev, norm_iteratedFDeriv_one]
    exact h z.val hz
  · intro h x hx
    let z : (extChartAt 𝓘(ℝ, E₃) (0 : E₃)).target := ⟨x, by simp⟩
    have hz := h (x := z) hx
    have hev : ((u p).chartIteratedFDeriv (0 : E₃) 1 (by simp)) z =
        iteratedFDeriv ℝ 1 (u p) x :=
      (ContMDiffMap.chartIteratedFDeriv_self_apply (u p) (0 : E₃) 1 (by simp) z).trans
        (ContMDiffMap.iteratedFDerivContinuousMap_apply (u p) 1 (by simp) x)
    rwa [hev, norm_iteratedFDeriv_one] at hz

/-- Single-ball supported local isotopy section for smooth embeddings near `e₀` inside an open
interior neighbourhood `V ⊆ I.interior N`. -/
private theorem exists_singleBallMotion
    {V : Opens N} (hVint : (V : Set N) ⊆ I.interior N)
    (e₀ : C^∞⟮𝓡∂ 3, D₃; I, N⟯) (he₀ : IsSmoothEmbedding (𝓡∂ 3) I ∞ e₀)
    (he₀V : ∀ x, e₀ x ∈ V) :
    ∃ (W : Opens C^∞⟮𝓡∂ 3, D₃; I, N⟯) (he₀W : e₀ ∈ W) (K₀ : Set N)
      (Ψ : W → unitInterval → N ≃ₘ⟮I, I⟯ N),
      IsCompact K₀ ∧ K₀ ⊆ V ∧
      Continuous (fun p : W × unitInterval ↦ (Ψ p.1 p.2).toContMDiffMap) ∧
      Continuous (fun p : W × unitInterval ↦ (Ψ p.1 p.2).symm.toContMDiffMap) ∧
      (∀ e' y, Ψ e' 0 y = y) ∧
      (∀ t y, Ψ ⟨e₀, he₀W⟩ t y = y) ∧
      (∀ e' t, ∀ y ∉ K₀, Ψ e' t y = y) ∧
      ∀ e' : W, ∀ x : D₃, Ψ e' 1 (e₀ x) = e'.val x := by
  obtain ⟨δ, hδ, W₀, ψ, hW₀V, hψ_eq⟩ := exists_openBall_extension hVint e₀ he₀ he₀V
  let B : Opens E₃ := Opens.mk (ball (0 : E₃) (1 + 2 * δ)) isOpen_ball
  -- Open neighbourhood `W₁` of `e₀` consisting of maps into `W₀`.
  have hW₁_open : IsOpen {e' : C^∞⟮𝓡∂ 3, D₃; I, N⟯ | ∀ x : D₃, e' x ∈ W₀} := by
    have h1 := ContinuousMap.isOpen_setOfPred_mapsTo (K := (univ : Set D₃)) (U := (W₀ : Set N))
      isCompact_univ W₀.isOpen
    have hpre := h1.preimage
      (ContMDiffMap.forgetManifoldWeakWhitney (I := 𝓡∂ 3) (M := D₃) (J := I) (N := N)
        (n := ∞)).continuous
    convert hpre using 1
    ext e'
    simp [MapsTo]
  let W₁ : Opens C^∞⟮𝓡∂ 3, D₃; I, N⟯ := ⟨_, hW₁_open⟩
  have he₀W₁ : e₀ ∈ W₁ := fun x ↦ by
    have hmem : (ψ ⟨x.val, mem_ball_zero_iff.2 (by
        have := mem_closedBall_zero_iff.1 x.property; linarith)⟩ : N) ∈ W₀ :=
      (ψ ⟨x.val, _⟩).property
    rwa [hψ_eq x] at hmem
  -- Displacement `diffMap e' = ψ⁻¹ ∘ e' - id` on `D₃`, extended by `ballSeeleyExt` and cut off.
  let ψInvVal : C^∞⟮I, W₀; 𝓘(ℝ, E₃), E₃⟯ :=
    ⟨fun y ↦ (ψ.symm y).val, contMDiff_subtypeVal.comp ψ.symm.contMDiff⟩
  let incD : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, E₃), E₃⟯ :=
    ⟨Subtype.val, TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := ∞)⟩
  let diffMap (e' : W₁) : C^∞⟮𝓡∂ 3, D₃; 𝓘(ℝ, E₃), E₃⟯ :=
    ψInvVal.comp (e'.val.codRestrictOpens W₀ e'.property) - incD
  have hdiff_cont : Continuous diffMap :=
    ContMDiffMap.continuous_sub_manifoldWeakWhitney.comp
      ((ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney
        (𝓡∂ 3) D₃ W₀ ψInvVal).prodMk continuous_const)
  have hψInv_e₀ (x : D₃) :
      (ψ.symm ⟨e₀ x, he₀W₁ x⟩).val = x.val := by
    let xB : B := ⟨x.val, mem_ball_zero_iff.2 (by
      have := mem_closedBall_zero_iff.1 x.property; linarith)⟩
    have hEq : (⟨e₀ x, he₀W₁ x⟩ : W₀) = ψ xB := Subtype.ext (hψ_eq x).symm
    rw [hEq, ψ.symm_apply_apply]
  have hdiff_e₀ : diffMap ⟨e₀, he₀W₁⟩ = 0 :=
    ContMDiffMap.ext fun x ↦ by
      have hev : (diffMap ⟨e₀, he₀W₁⟩) x =
          (ψInvVal.comp (e₀.codRestrictOpens W₀ he₀W₁)) x - incD x := rfl
      have hcod : (e₀.codRestrictOpens W₀ he₀W₁) x = ⟨e₀ x, he₀W₁ x⟩ :=
        Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply e₀ W₀ he₀W₁ x)
      rw [hev, ContMDiffMap.comp_apply, hcod]
      change (ψ.symm ⟨e₀ x, he₀W₁ x⟩).val - x.val = 0
      rw [hψInv_e₀ x, sub_self]
  let ρ : ContDiffBump (0 : E₃) := ⟨1, 1 + δ, zero_lt_one, by linarith⟩
  let ρMap : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ), ℝ⟯ := ⟨ρ, ρ.contDiff.contMDiff⟩
  let u (e' : W₁) : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯ :=
    smulContMDiffMap ρMap (ballSeeleyExt (diffMap e'))
  have hu_cont : Continuous u :=
    (continuous_smul_fixed_manifoldWeakWhitney ρMap).comp
      (continuous_ballSeeleyExt.comp hdiff_cont)
  have hu_e₀ : u ⟨e₀, he₀W₁⟩ = 0 :=
    ContMDiffMap.ext fun x ↦ by
      change ρ x • ballSeeleyExt (diffMap ⟨e₀, he₀W₁⟩) x = 0
      rw [hdiff_e₀, ballSeeleyExt_zero]
      simp
  have hu_zero_out (e' : W₁) {x : E₃} (hx : x ∉ closedBall (0 : E₃) (1 + δ)) : u e' x = 0 := by
    have hdist : 1 + δ ≤ dist x 0 := by
      have : ¬ ‖x‖ ≤ 1 + δ := by simpa [mem_closedBall_zero_iff] using hx
      simpa [dist_zero_right] using le_of_not_ge this
    change ρ x • ballSeeleyExt (diffMap e') x = 0
    rw [ρ.zero_of_le_dist hdist, zero_smul]
  -- Shrink `W₁` to the open set `W` where `‖fderiv (u e') x‖ < 1/2` on `closedBall 0 (1 + δ)`.
  have hW₂_open : IsOpen
      {e' : W₁ | ∀ x ∈ closedBall (0 : E₃) (1 + δ), ‖fderiv ℝ (u e') x‖ < 1 / 2} :=
    isOpen_forall_norm_fderiv_lt_half (isCompact_closedBall (0 : E₃) (1 + δ)) hu_cont
  let W : Opens C^∞⟮𝓡∂ 3, D₃; I, N⟯ :=
    ⟨Subtype.val '' {e' : W₁ | ∀ x ∈ closedBall (0 : E₃) (1 + δ), ‖fderiv ℝ (u e') x‖ < 1 / 2},
      W₁.isOpen.isOpenMap_subtypeVal _ hW₂_open⟩
  have he₀W : e₀ ∈ W := ⟨⟨e₀, he₀W₁⟩, fun x _ ↦ by
    rw [hu_e₀]; norm_num [fderiv_const], rfl⟩
  let toW₁ (e' : W) : W₁ := ⟨e'.val, by obtain ⟨a, -, ha⟩ := e'.property; exact ha ▸ a.property⟩
  have htoW₁_cont : Continuous toW₁ := continuous_subtypeVal.subtype_mk _
  have hu_lip (e' : W) : LipschitzWith (1 / 2 : ℝ≥0) (u (toW₁ e')) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((contMDiff_iff_contDiff.1 (u (toW₁ e')).contMDiff).differentiable (by simp)) fun x ↦ ?_
    change ‖fderiv ℝ (u (toW₁ e')) x‖ ≤ (1 / 2 : ℝ)
    by_cases hx : x ∈ closedBall (0 : E₃) (1 + δ)
    · obtain ⟨a, ha, hval⟩ := e'.property
      have haeq : toW₁ e' = a := Subtype.ext hval.symm
      rw [haeq]
      exact (ha x hx).le
    · have hzero : (u (toW₁ e') : E₃ → E₃) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        exact hu_zero_out (toW₁ e') hz
      rw [hzero.fderiv_eq]
      norm_num [fderiv_const]
  -- Build the Euclidean isotopy `F : W → unitInterval → E₃ ≃ₘ E₃`.
  let F (e' : W) (t : unitInterval) : E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃ :=
    ((hu_lip e').const_smul_of_norm_le_one (a := (t : ℝ)) (by
      rw [Real.norm_of_nonneg t.property.1]; exact t.property.2)).idAddDiffeomorph
      (by norm_num)
      ((contDiff_const_smul (t : ℝ)).comp (contMDiff_iff_contDiff.1 (u (toW₁ e')).contMDiff))
      (by simp)
  have hF_apply (e' : W) (t : unitInterval) (x : E₃) :
      F e' t x = x + (t : ℝ) • u (toW₁ e') x := by
    dsimp only [F]
    rw [LipschitzWith.coe_idAddDiffeomorph]
  have hF_fix (e' : W) (t : unitInterval) {x : E₃} (hx : x ∉ closedBall (0 : E₃) (1 + δ)) :
      F e' t x = x := by
    rw [hF_apply, hu_zero_out (toW₁ e') hx, smul_zero, add_zero]
  have hF_cont : Continuous (fun p : W × unitInterval ↦ (F p.1 p.2).toContMDiffMap) := by
    let _ := ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
      (I := 𝓘(ℝ, E₃)) (M := E₃) (F := E₃) (n := ∞)
    let _ := (ContMDiffMap.withSeminorms_manifoldWeakWhitney
      (𝕜 := ℝ) (I := 𝓘(ℝ, E₃)) (M := E₃) (F := E₃) (n := ∞)).continuousSMul
    have hc : Continuous (fun p : W × unitInterval ↦
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, E₃), E₃⟯) +
          (p.2 : ℝ) • u (toW₁ p.1)) :=
      continuous_const.add
        ((continuous_subtypeVal.comp continuous_snd).smul
          (hu_cont.comp (htoW₁_cont.comp continuous_fst)))
    exact hc.congr fun p ↦ ContMDiffMap.ext fun x ↦ (hF_apply p.1 p.2 x).symm
  have hF_symm_cont : Continuous (fun p : W × unitInterval ↦ (F p.1 p.2).symm.toContMDiffMap) :=
    continuous_symm_of_fixed_outside_closedBall (by positivity : 0 < 1 + δ)
      (fun p : W × unitInterval ↦ F p.1 p.2) hF_cont fun p x hx ↦ hF_fix p.1 p.2 hx
  -- Extend `F` along `ψ : B ≃ₘ W₀` to a supported ambient isotopy `Ψ : W × unitInterval → N ≃ₘ N`.
  obtain ⟨K₀, Ψp, hK₀, hK₀W, hΨ_cont, hΨ_symm_cont, hΨ_chart, hΨ_out⟩ :=
    exists_diffeomorph_extend_ballChart_family hδ ψ (fun p : W × unitInterval ↦ F p.1 p.2)
      hF_cont hF_symm_cont fun p x hx ↦ hF_fix p.1 p.2 hx
  let Ψ (e' : W) (t : unitInterval) : N ≃ₘ⟮I, I⟯ N := Ψp (e', t)
  refine ⟨W, he₀W, K₀, Ψ, hK₀, hK₀W.trans hW₀V, hΨ_cont, hΨ_symm_cont,
    fun e' y ↦ ?_, fun t y ↦ ?_, fun e' t y hy ↦ hΨ_out (e', t) y hy, fun e' x ↦ ?_⟩
  · by_cases hy : y ∈ K₀
    · let yW : W₀ := ⟨y, hK₀W hy⟩
      obtain ⟨hx, hEq⟩ := hΨ_chart (e', 0) (ψ.symm yW)
      have hy_eq : (ψ (ψ.symm yW) : N) = y := by simp [yW]
      rw [← hy_eq, hEq]
      have hF0 : (⟨F e' 0 (ψ.symm yW).val, hx⟩ : B) = ψ.symm yW :=
        Subtype.ext (by simp [hF_apply])
      rw [hF0, hy_eq]
    · exact hΨ_out (e', 0) y hy
  · by_cases hy : y ∈ K₀
    · let yW : W₀ := ⟨y, hK₀W hy⟩
      obtain ⟨hx, hEq⟩ := hΨ_chart (⟨e₀, he₀W⟩, t) (ψ.symm yW)
      have hy_eq : (ψ (ψ.symm yW) : N) = y := by simp [yW]
      rw [← hy_eq, hEq]
      have hto : toW₁ ⟨e₀, he₀W⟩ = ⟨e₀, he₀W₁⟩ := rfl
      have hFt : (⟨F ⟨e₀, he₀W⟩ t (ψ.symm yW).val, hx⟩ : B) = ψ.symm yW :=
        Subtype.ext (by simp [hF_apply, hto, hu_e₀])
      rw [hFt, hy_eq]
    · exact hΨ_out (⟨e₀, he₀W⟩, t) y hy
  · let xB : B := ⟨x.val, mem_ball_zero_iff.2 (by
      have := mem_closedBall_zero_iff.1 x.property; linarith)⟩
    obtain ⟨hx, hEq⟩ := hΨ_chart (e', 1) xB
    rw [← hψ_eq x]
    change Ψp (e', 1) (ψ xB) = e'.val x
    rw [hEq]
    have hρ : ρ x.val = 1 := ρ.one_of_mem_closedBall (by simp [ρ])
    have hF1 : F e' 1 xB.val = (ψ.symm ⟨e'.val x, (toW₁ e').property x⟩).val := by
      rw [hF_apply]
      change x.val + (1 : ℝ) • (ρ x.val • ballSeeleyExt (diffMap (toW₁ e')) x.val) = _
      rw [hρ, one_smul, one_smul, ballSeeleyExt_apply_closedBall]
      have hev : (diffMap (toW₁ e')) x =
          (ψInvVal.comp (e'.val.codRestrictOpens W₀ (toW₁ e').property)) x - incD x := rfl
      have hcod : (e'.val.codRestrictOpens W₀ (toW₁ e').property) x =
          ⟨e'.val x, (toW₁ e').property x⟩ :=
        Subtype.ext (ContMDiffMap.coe_codRestrictOpens_apply _ _ _ _)
      rw [hev, ContMDiffMap.comp_apply, hcod]
      change x.val + ((ψ.symm ⟨e'.val x, (toW₁ e').property x⟩).val - x.val) = _
      abel
    have hEqB : (⟨F e' 1 xB.val, hx⟩ : B) = ψ.symm ⟨e'.val x, (toW₁ e').property x⟩ :=
      Subtype.ext hF1
    rw [hEqB, ψ.apply_symm_apply]

end SingleBallMotion

/-! ### Section 4: Disjoint finite assembly -/

section DisjointAssembly

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]

/-- Separate finitely many pairwise disjoint compact subsets of an open set `U` in a Hausdorff
space by pairwise disjoint open neighbourhoods contained in `U`. -/
private theorem exists_pairwise_disjoint_open_nhds_compact {m : ℕ} {C : Fin m → Set N}
    (hCc : ∀ i, IsCompact (C i)) (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    {U : Set N} (hUo : IsOpen U) (hCU : ∀ i, C i ⊆ U) :
    ∃ V : Fin m → Opens N,
      (∀ i, C i ⊆ V i) ∧ (∀ i, (V i : Set N) ⊆ U) ∧
      Pairwise (fun i j ↦ Disjoint (V i : Set N) (V j : Set N)) := by
  have hsep (i j : Fin m) (hij : i ≠ j) :
      ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ C i ⊆ A ∧ C j ⊆ B ∧ Disjoint A B :=
    SeparatedNhds.of_isCompact_isCompact (hCc i) (hCc j) (hdisj hij)
  let Vset (i : Fin m) : Set N :=
    U ∩ (⋂ (j : Fin m) (hij : i ≠ j), (hsep i j hij).choose) ∩
      (⋂ (j : Fin m) (hji : j ≠ i), (hsep j i hji).choose_spec.choose)
  have hVopen (i : Fin m) : IsOpen (Vset i) :=
    (hUo.inter (isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun hij ↦ (hsep i j hij).choose_spec.choose_spec.1)).inter
    (isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun hji ↦ (hsep j i hji).choose_spec.choose_spec.2.1)
  refine ⟨fun i ↦ ⟨Vset i, hVopen i⟩, fun i x hx ↦ ?_, fun i x hx ↦ hx.1.1, fun i j hij ↦ ?_⟩
  · refine ⟨⟨hCU i hx, mem_iInter.2 fun j ↦ mem_iInter.2 fun hij ↦
        (hsep i j hij).choose_spec.choose_spec.2.2.1 hx⟩,
      mem_iInter.2 fun j ↦ mem_iInter.2 fun hji ↦
        (hsep j i hji).choose_spec.choose_spec.2.2.2.1 hx⟩
  · refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have h1 : x ∈ (hsep i j hij).choose := mem_iInter.1 (mem_iInter.1 hxi.1.2 j) hij
    have h2 : x ∈ (hsep i j hij).choose_spec.choose := mem_iInter.1 (mem_iInter.1 hxj.2 i) hij
    exact Set.disjoint_left.1 (hsep i j hij).choose_spec.choose_spec.2.2.2.2 h1 h2

/-- Compose a finite family of diffeomorphisms of `N` indexed by `Fin m`. -/
private def composeFin {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) : N ≃ₘ⟮I, I⟯ N :=
  match m with
  | 0 => Diffeomorph.refl I N ∞
  | _ + 1 => (f 0).trans (composeFin (fun i ↦ f i.succ))

omit [IsManifold I ∞ N] [T2Space N] in
private theorem composeFin_apply_of_all_id {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) (y : N)
    (h : ∀ i, f i y = y) : composeFin f y = y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [composeFin, Diffeomorph.coe_trans, Function.comp_apply, h 0]
    exact ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)

omit [IsManifold I ∞ N] [T2Space N] in
private theorem composeFin_eq_on_slice {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N)
    (V : Fin m → Set N) (hdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hsupp : ∀ i, ∀ y ∉ V i, f i y = y) (i : Fin m) {y : N} (hy : y ∈ V i) :
    composeFin f y = f i y := by
  induction m with
  | zero => exact i.elim0
  | succ k ih =>
    revert hy
    refine Fin.cases ?_ ?_ i
    · intro hy
      simp only [composeFin, Diffeomorph.coe_trans, Function.comp_apply]
      have hfy : f 0 y ∈ V 0 := by
        by_contra hnot
        have heq : f 0 (f 0 y) = f 0 y := hsupp 0 (f 0 y) hnot
        have hfix : f 0 y = y := (f 0).injective heq
        exact hnot (hfix.symm ▸ hy)
      exact composeFin_apply_of_all_id _ _ fun j ↦
        hsupp j.succ (f 0 y) (Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero j).symm) hfy)
    · intro j hy
      simp only [composeFin, Diffeomorph.coe_trans, Function.comp_apply]
      have hy0 : y ∉ V 0 := Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero j)) hy
      rw [hsupp 0 y hy0]
      exact ih (fun r ↦ f r.succ) (fun r ↦ V r.succ)
        (fun a b hab ↦ hdisj ((Fin.succ_injective k).ne hab))
        (fun r ↦ hsupp r.succ) j hy

omit [T2Space N] in
private theorem continuous_composeFin {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → N ≃ₘ⟮I, I⟯ N)
    (hf : ∀ i, Continuous (fun x : X ↦ (f i x).toContMDiffMap)) :
    Continuous (fun x : X ↦ (composeFin (fun i ↦ f i x)).toContMDiffMap) := by
  induction m with
  | zero =>
    simp only [composeFin]
    exact continuous_const
  | succ k ih =>
    have hrest := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcomp : Continuous (fun p : C^∞⟮I, N; I, N⟯ × C^∞⟮I, N; I, N⟯ ↦ p.1.comp p.2) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney
    exact hcomp.comp (hrest.prodMk (hf 0))

omit [T2Space N] in
private theorem continuous_composeFin_symm {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → N ≃ₘ⟮I, I⟯ N)
    (hf : ∀ i, Continuous (fun x : X ↦ (f i x).symm.toContMDiffMap)) :
    Continuous (fun x : X ↦ (composeFin (fun i ↦ f i x)).symm.toContMDiffMap) := by
  induction m with
  | zero =>
    simp only [composeFin]
    exact continuous_const
  | succ k ih =>
    have hrest := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcomp : Continuous (fun p : C^∞⟮I, N; I, N⟯ × C^∞⟮I, N; I, N⟯ ↦ p.1.comp p.2) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney
    exact hcomp.comp ((hf 0).prodMk hrest)

end DisjointAssembly

end ExoticS4.BallSections

namespace ExoticS4

open Set Topology TopologicalSpace Manifold TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

/-- Supported local isotopy sections for any finite number `m` of pairwise disjoint
orientation-preserving closed 3-balls in an open interior region `U ⊆ I.interior N`. -/
public theorem hasSupportedBallSections_of_subset_interior
    {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]
    {m : ℕ} {U : Opens N} (hU : (U : Set N) ⊆ I.interior N)
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation I N (Fin 3)} :
    ExoticS4.Annular.HasSupportedBallSections m U disc ambient := by
  intro e
  obtain ⟨V, hCV, hVU, hVdisj⟩ :=
    ExoticS4.BallSections.exists_pairwise_disjoint_open_nhds_compact
      (fun i ↦ isCompact_range (e.val i).contMDiff.continuous)
      e.property.2 U.isOpen (fun i ↦ (e.property.1 i).2.1)
  have hsingle (i : Fin m) :=
    ExoticS4.BallSections.exists_singleBallMotion (I := I) ((hVU i).trans hU)
      (e.val i) (e.property.1 i).1 (fun x ↦ hCV i (mem_range_self x))
  let Wi (i : Fin m) := (hsingle i).choose
  have hei (i : Fin m) : e.val i ∈ Wi i := (hsingle i).choose_spec.choose
  let Ki (i : Fin m) := (hsingle i).choose_spec.choose_spec.choose
  let Ψi (i : Fin m) := (hsingle i).choose_spec.choose_spec.choose_spec.choose
  have hspec (i : Fin m) := (hsingle i).choose_spec.choose_spec.choose_spec.choose_spec
  have hopen_W : IsOpen
      {e' : ExoticS4.Annular.PositiveInputConfiguration m U disc ambient |
        ∀ i : Fin m, e'.val i ∈ Wi i} := by
    have heq :
        {e' : ExoticS4.Annular.PositiveInputConfiguration m U disc ambient |
          ∀ i : Fin m, e'.val i ∈ Wi i} =
        ⋂ i : Fin m,
          (fun e' : ExoticS4.Annular.PositiveInputConfiguration m U disc ambient ↦
            e'.val i) ⁻¹' (Wi i : Set _) := by
      ext e'; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (Wi i).isOpen.preimage ((continuous_apply i).comp continuous_subtypeVal)
  let W : Opens (ExoticS4.Annular.PositiveInputConfiguration m U disc ambient) := ⟨_, hopen_W⟩
  have heW : e ∈ W := hei
  let L : Set N := ⋃ i : Fin m, Ki i
  have hL_compact : IsCompact L := isCompact_iUnion fun i ↦ (hspec i).1
  have hLU : L ⊆ (U : Set N) := iUnion_subset fun i ↦ (hspec i).2.1.trans (hVU i)
  let factor (i : Fin m) : W × unitInterval → N ≃ₘ⟮I, I⟯ N :=
    fun p ↦ Ψi i ⟨p.1.val.val i, p.1.property i⟩ p.2
  have hcoord_cont (i : Fin m) : Continuous (fun p : W × unitInterval ↦
      (⟨p.1.val.val i, p.1.property i⟩, p.2) : W × unitInterval → Wi i × unitInterval) := by
    have hW_val : Continuous (fun w : W ↦ w.val) := continuous_subtypeVal
    have hP_val : Continuous
        (fun e' : ExoticS4.Annular.PositiveInputConfiguration m (U : Set N) disc ambient ↦
          e'.val) := continuous_subtypeVal
    have h1 : Continuous (fun p : W × unitInterval ↦
        (⟨p.1.val.val i, p.1.property i⟩ : Wi i)) :=
      (((continuous_apply i).comp hP_val).comp (hW_val.comp continuous_fst)).subtype_mk _
    exact h1.prodMk continuous_snd
  have hfactor_cont (i : Fin m) :
      Continuous (fun p : W × unitInterval ↦ (factor i p).toContMDiffMap) :=
    (hspec i).2.2.1.comp (hcoord_cont i)
  have hfactor_symm_cont (i : Fin m) :
      Continuous (fun p : W × unitInterval ↦ (factor i p).symm.toContMDiffMap) :=
    (hspec i).2.2.2.1.comp (hcoord_cont i)
  let Φ : W → unitInterval → N ≃ₘ⟮I, I⟯ N :=
    fun e' t ↦ ExoticS4.BallSections.composeFin (fun i ↦ factor i (e', t))
  refine ⟨W, heW, L, Φ, hL_compact, hLU,
    ExoticS4.BallSections.continuous_composeFin factor hfactor_cont,
    ExoticS4.BallSections.continuous_composeFin_symm factor hfactor_symm_cont,
    fun e' y ↦ ?_, fun t y ↦ ?_, fun e' t y hy ↦ ?_, fun e' i x ↦ ?_⟩
  · exact ExoticS4.BallSections.composeFin_apply_of_all_id _ y fun i ↦ (hspec i).2.2.2.2.1 _ y
  · exact ExoticS4.BallSections.composeFin_apply_of_all_id _ y fun i ↦ (hspec i).2.2.2.2.2.1 t y
  · exact ExoticS4.BallSections.composeFin_apply_of_all_id _ y fun i ↦
      (hspec i).2.2.2.2.2.2.1 _ t y (fun h ↦ hy (mem_iUnion.2 ⟨i, h⟩))
  · have hslice := ExoticS4.BallSections.composeFin_eq_on_slice (fun j ↦ factor j (e', 1))
      (fun j ↦ (V j : Set N)) hVdisj
      (fun j z hz ↦ (hspec j).2.2.2.2.2.2.1 _ 1 z (fun h ↦ hz ((hspec j).2.1 h)))
      i (hCV i (mem_range_self x))
    exact hslice.trans ((hspec i).2.2.2.2.2.2.2 ⟨e'.val.val i, e'.property i⟩ x)

end ExoticS4
