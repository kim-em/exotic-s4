/-
Product regions across both blocks of the synthetic bundle.
-/
module

public import ExoticS4.Paper.Manifold.Corner

/-!
# Stationary product regions of `O°`

For an open fiber region fixed by the bundle transition, the two bundle coordinates combine
into one product chart. This is a chart across both blocks, not a chart over a slit base.
The seams at the fixed hole `y` and at the outer hole `z` (X l.493–500) are of this form.
`seamOneChart` and `seamTwoChart` are smooth open partial homeomorphisms out of `OSpace`
with exact annulus-times-pants targets. The seam circle is represented by the annulus in
`ℂ`, as in the block convention of `STATUS.md`. The comparison of their leg sections with
Table 1 is still open; no homology identification is asserted here.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- The filled bundle charted-space structure inherited from `OSpace` (X l.493-500). -/
noncomputable local instance : ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

local instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

instance : Nonempty BundleSpace :=
  Nonempty.map (OpenGlue.inl bundleGlue) inferInstance

/-- Coordinates on a block restricted to an open fiber region. -/
noncomputable def stationaryBlockChart (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens ℂ) : OpenPartialHomeomorph B (ℂ × ℂ) :=
  (B.openPartialHomeomorphSubtypeCoe inferInstance).restrOpen
    {p | (p : ℂ × ℂ).1 ∈ U} (U.isOpen.preimage (continuous_fst.comp continuous_subtypeVal))

@[simp]
theorem stationaryBlockChart_apply (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens ℂ) (p : B) : stationaryBlockChart B U p = p := rfl

@[simp]
theorem stationaryBlockChart_source (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens ℂ) :
    (stationaryBlockChart B U).source = {p : B | (p : ℂ × ℂ).1 ∈ U} := by
  simp [stationaryBlockChart]

/-- The exact target of a block chart. -/
theorem stationaryBlockChart_target (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens ℂ) :
    (stationaryBlockChart B U).target = {p | p ∈ B ∧ p.1 ∈ U} := by
  ext p
  simp [← OpenPartialHomeomorph.image_source_eq_target, stationaryBlockChart_source, and_comm]

variable (U : TopologicalSpace.Opens ℂ)
  (hfix : ∀ w f, f ∈ U → pw (-1) w f = f)

include hfix in
/-- The two coordinate maps agree wherever the bundle blocks are glued. -/
theorem stationary_agree (x : blockA) (hx : x ∈ bundleGlue.source)
    (h1 : x ∈ (stationaryBlockChart blockA U).source)
    (_h2 : bundleGlue x ∈ (stationaryBlockChart blockB U).source) :
    stationaryBlockChart blockA U x = stationaryBlockChart blockB U (bundleGlue x) := by
  simp only [stationaryBlockChart_apply, bundleGlue_apply hx,
    hfix _ _ (by simpa only [stationaryBlockChart_source, mem_ofPred_eq] using h1)]

include hfix in
/-- Common coordinate values in the two blocks describe the same bundle point. -/
theorem stationary_inj (x : blockA) (hx : x ∈ (stationaryBlockChart blockA U).source)
    (y : blockB) (_hy : y ∈ (stationaryBlockChart blockB U).source)
    (h : stationaryBlockChart blockA U x = stationaryBlockChart blockB U y) :
    x ∈ bundleGlue.source ∧ bundleGlue x = y := by
  have hxy : (x : ℂ × ℂ) = y := h
  have hs : x ∈ bundleGlue.source :=
    ⟨x.property.1, mem_baseA_and_baseB.1
      ⟨x.property.2, by simpa only [← hxy] using y.property.2⟩⟩
  refine ⟨hs, Subtype.ext ?_⟩
  simpa only [bundleGlue_apply hs,
    hfix _ _ (by simpa only [stationaryBlockChart_source, mem_ofPred_eq] using hx)] using hxy

/-- A product chart on the glued bundle for any stationary open fiber region. -/
noncomputable def stationaryChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph (e := bundleGlue) (stationaryBlockChart blockA U)
    (stationaryBlockChart blockB U) (stationary_agree U hfix) (stationary_inj U hfix)

/-- A stationary chart covers the entire base pants, rather than a slit subset. -/
theorem stationaryChart_target :
    (stationaryChart U hfix).target =
      {p | p.1 ∉ punctures ∧ p.1 ∈ U ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  rw [stationaryChart, OpenGlue.partialHomeomorph_target,
    stationaryBlockChart_target, stationaryBlockChart_target]
  ext p
  change ((p.1 ∉ punctures ∧ p.2 ∈ baseA) ∧ p.1 ∈ U) ∨
    ((p.1 ∉ punctures ∧ p.2 ∈ baseB) ∧ p.1 ∈ U) ↔
    p.1 ∉ punctures ∧ p.1 ∈ U ∧ p.2 ≠ 0 ∧ p.2 ≠ 1
  have hb : (p.2 ∈ baseA ∨ p.2 ∈ baseB) ↔ (p.2 ≠ 0 ∧ p.2 ≠ 1) :=
    Set.ext_iff.mp baseA_union_baseB p.2
  tauto

/-- Block coordinates are smooth on the restricted source. -/
theorem contMDiffOn_stationaryBlockChart (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryBlockChart B U)
      (stationaryBlockChart B U).source :=
  contMDiff_subtypeVal.contMDiffOn

/-- Inverse block coordinates are smooth on the restricted target. -/
theorem contMDiffOn_stationaryBlockChart_symm (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryBlockChart B U).symm
      (stationaryBlockChart B U).target := fun _p hp ↦
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
    (contMDiffWithinAt_id.congr (fun _q hq ↦ (stationaryBlockChart B U).right_inv hq)
      ((stationaryBlockChart B U).right_inv hp))

/-- Stationary bundle charts are smooth in both directions. -/
theorem contMDiffOn_stationaryChart :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryChart U hfix)
      (stationaryChart U hfix).source :=
  OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
    BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
    (contMDiffOn_stationaryBlockChart _ _) (contMDiffOn_stationaryBlockChart _ _)

/-- Inverse stationary bundle charts are smooth. -/
theorem contMDiffOn_stationaryChart_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryChart U hfix).symm
      (stationaryChart U hfix).target :=
  OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
    BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
    (contMDiffOn_stationaryBlockChart_symm _ _) (contMDiffOn_stationaryBlockChart_symm _ _)

/-- The bundle is an open submanifold of the corner-filled manifold. -/
noncomputable def bundleOpenInclusion : OpenPartialHomeomorph BundleSpace OSpace :=
  OpenGlue.inlHomeomorph fillGlue

@[simp]
theorem bundleInclusion_source : bundleOpenInclusion.source = Set.univ := rfl

/-- The same product chart in the corner-filled manifold `O°`. -/
noncomputable def stationaryOSpaceChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans (stationaryChart U hfix)

/-- Corner filling leaves the stationary coordinate range intact. -/
theorem stationaryOSpaceChart_target :
    (stationaryOSpaceChart U hfix).target = (stationaryChart U hfix).target := by
  simp only [stationaryOSpaceChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ]

/-- Smoothness of the inverse bundle inclusion on its open image in `O°`. -/
theorem contMDiffOn_bundleInclusion_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ bundleOpenInclusion.symm
      bundleOpenInclusion.target := by
  rintro _ ⟨x, -, rfl⟩
  refine (OpenGlue.contMDiffAt_of_comp_isLocalDiffeomorphAt
    (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm x) ?_).contMDiffWithinAt
  exact contMDiffAt_id.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ OpenGlue.inlHomeomorph_symm_inl y)

/-- The product chart is smooth in `O°`. -/
theorem contMDiffOn_stationaryOSpaceChart :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryOSpaceChart U hfix)
      (stationaryOSpaceChart U hfix).source :=
  (contMDiffOn_stationaryChart U hfix).comp' contMDiffOn_bundleInclusion_symm

/-- The inverse product chart is smooth in `O°`. -/
theorem contMDiffOn_stationaryOSpaceChart_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (stationaryOSpaceChart U hfix).symm
      (stationaryOSpaceChart U hfix).target := by
  rw [stationaryOSpaceChart_target]
  exact (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
    OSpace.contMDiffOn_fillGlue_symm).contMDiff.comp_contMDiffOn
      (contMDiffOn_stationaryChart_symm U hfix)

/-- Outside its support the half-twist is exactly the identity. -/
theorem halfTwist_eq_self_of_norm (s : ℝ) {f : ℂ} (hf : 2 ≤ ‖f‖) : halfTwist s f = f :=
  twist_of_ge 0 _ twistProfile_lt (by
    simpa only [sub_zero, Complex.normSq_eq_norm_sq] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg f)).2 hf)

/-- Outside its support the full twist is exactly the identity. -/
theorem fullTwist_eq_self_of_norm (s : ℝ) {f : ℂ} (hf : 2 ≤ ‖f - 2‖) : fullTwist s f = f :=
  twist_of_ge 2 _ twistProfile_lt (by
    simpa only [Complex.normSq_eq_norm_sq] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (f - 2))).2 hf)

/-- A positive full turn is the identity throughout the inner rotating disk. -/
theorem fullTwist_one_eq_self {f : ℂ} (hf : ‖f - 2‖ ≤ 3 / 2) : fullTwist 1 f = f := by
  rw [fullTwist, twistProfile, twist_of_le 2 _ twistProfile_lt (by
    simpa only [Complex.normSq_eq_norm_sq] using
      (sq_le_sq₀ (norm_nonneg (f - 2)) (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 hf),
    exp_sign_two_pi (.inl rfl), mul_one, add_sub_cancel]

/-- The annular fiber region near the fixed hole `y = 3` (seam 1). -/
def seamOneFiber : TopologicalSpace.Opens ℂ :=
  ⟨{f | 0 < ‖f - 3‖ ∧ ‖f - 3‖ < 1 / 4},
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)⟩

/-- The annular fiber region near the outer hole `z = ∞` (seam 2). -/
def seamTwoFiber : TopologicalSpace.Opens ℂ :=
  ⟨{f | 5 < ‖f‖}, isOpen_lt continuous_const continuous_norm⟩

/-- The collar around `y` lies outside the half-twist and inside the full-twist disk. -/
theorem seamOneFiber_norms {f : ℂ} (hf : f ∈ seamOneFiber) :
    2 ≤ ‖f‖ ∧ ‖f - 2‖ ≤ 3 / 2 := by
  have h1 : (3 : ℝ) ≤ ‖f‖ + ‖f - 3‖ := by
    simpa using norm_le_norm_add_norm_sub f (3 : ℂ)
  have h2 : ‖f - 2‖ ≤ ‖f - 3‖ + 1 :=
    calc
      ‖f - 2‖ = ‖(f - 3) + 1‖ := congrArg norm (by ring)
      _ ≤ ‖f - 3‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖f - 3‖ + 1 := by simp
  exact ⟨by linarith [show ‖f - 3‖ < 1 / 4 from hf.2],
    by linarith [show ‖f - 3‖ < 1 / 4 from hf.2]⟩

/-- The outer collar is outside the support of both twists. -/
theorem seamTwoFiber_norms {f : ℂ} (hf : f ∈ seamTwoFiber) :
    2 ≤ ‖f‖ ∧ 2 ≤ ‖f - 2‖ := by
  have h : ‖f‖ - 2 ≤ ‖f - 2‖ := by
    simpa using norm_sub_norm_le f (2 : ℂ)
  exact ⟨by linarith [show 5 < ‖f‖ from hf], by linarith [show 5 < ‖f‖ from hf]⟩

/-- The annulus around `y` avoids all fiber punctures. -/
theorem seamOneFiber_notMem_punctures (f : ℂ) (hf : f ∈ seamOneFiber) : f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [seamOneFiber] at hf

/-- The outer annulus avoids all fiber punctures. -/
theorem seamTwoFiber_notMem_punctures (f : ℂ) (hf : f ∈ seamTwoFiber) : f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num [seamTwoFiber] at hf

/-- The transition fixes the entire annulus around `y`, over every base point. -/
theorem seamOneFiber_fixed (w f : ℂ) (hf : f ∈ seamOneFiber) : pw (-1) w f = f := by
  simp only [pw, halfTwist_eq_self_of_norm (-1) (seamOneFiber_norms hf).1, neg_neg,
    fullTwist_one_eq_self (seamOneFiber_norms hf).2, ite_self]

/-- The transition fixes the outer annulus over every base point. -/
theorem seamTwoFiber_fixed (w f : ℂ) (hf : f ∈ seamTwoFiber) : pw (-1) w f = f := by
  simp only [pw, halfTwist_eq_self_of_norm (-1) (seamTwoFiber_norms hf).1, neg_neg,
    fullTwist_eq_self_of_norm 1 (seamTwoFiber_norms hf).2, ite_self]

/-- The complete product collar chart of seam 1, around the fixed fiber hole `y`.
Its circle coordinate is the argument of `f - 3`. -/
noncomputable def seamOneChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  stationaryOSpaceChart seamOneFiber seamOneFiber_fixed

/-- The complete product collar chart of seam 2, at the outer fiber hole `z`.
The argument of `f` is opposite to the positive meridian at infinity. -/
noncomputable def seamTwoChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  stationaryOSpaceChart seamTwoFiber seamTwoFiber_fixed

/-- When the stationary fiber region avoids the holes, the chart range is exactly its
product with the whole base pants. The annulus is the `S¹ × (0,1)` factor of a seam collar. -/
theorem stationaryOSpaceChart_product_target (hfree : ∀ f ∈ U, f ∉ punctures) :
    (stationaryOSpaceChart U hfix).target = (U : Set ℂ) ×ˢ {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
  rw [stationaryOSpaceChart_target, stationaryChart_target]
  exact Set.ext fun p ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hfree p.1 h.1, h⟩⟩

/-- The seam 1 chart is the annulus about `y` times the entire base pants. -/
theorem seamOneChart_target :
    seamOneChart.target = (seamOneFiber : Set ℂ) ×ˢ {w : ℂ | w ≠ 0 ∧ w ≠ 1} :=
  stationaryOSpaceChart_product_target _ _ seamOneFiber_notMem_punctures

/-- The seam 2 chart is the outer annulus times the entire base pants. -/
theorem seamTwoChart_target :
    seamTwoChart.target = (seamTwoFiber : Set ℂ) ×ˢ {w : ℂ | w ≠ 0 ∧ w ≠ 1} :=
  stationaryOSpaceChart_product_target _ _ seamTwoFiber_notMem_punctures

/-- The seam 1 collar is a smooth product chart in both directions. -/
theorem seamOneChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOneChart seamOneChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamOneChart.symm seamOneChart.target :=
  ⟨contMDiffOn_stationaryOSpaceChart _ _, contMDiffOn_stationaryOSpaceChart_symm _ _⟩

/-- The seam 2 collar is a smooth product chart in both directions. -/
theorem seamTwoChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwoChart seamTwoChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamTwoChart.symm seamTwoChart.target :=
  ⟨contMDiffOn_stationaryOSpaceChart _ _, contMDiffOn_stationaryOSpaceChart_symm _ _⟩

end ExoticS4.KnotBar
