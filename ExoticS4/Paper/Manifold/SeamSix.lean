/-
The half-turn collar at the B end.
-/
module

public import ExoticS4.Paper.Manifold.BaseEndSeams
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Seam 6 in half-turn coordinates

Paper X l.500–513: the inner B-end disk has a rigid half-turn transition. Multiplying its
fiber coordinate by a branch of `√w` cancels this transition. The resulting coordinates
will realize the regular-fiber weights `(1,2)` of (2.1) in the actual `OSpace`.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- Use the constructed `OSpace` charts on the underlying open gluing. -/
noncomputable local instance : ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

/-- The underlying open gluing has the constructed `OSpace` smooth structure. -/
local instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

/-- The principal root squares to its argument. -/
theorem halfTurnRoot_sq (w : ℂ) : Complex.sqrt w ^ 2 = w :=
  Complex.cpow_ofNat_inv_pow w 2

/-- The principal root is nonzero away from the deleted base point. -/
theorem halfTurnRoot_ne_zero {w : ℂ} (hw : w ≠ 0) : Complex.sqrt w ≠ 0 :=
  fun h ↦ hw ((halfTurnRoot_sq w).symm.trans (by simp [h]))

/-- Smoothness of the principal root on its slit domain. -/
theorem contDiffAt_halfTurnRoot {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.sqrt w := by
  refine ((Complex.contDiff_exp.contDiffAt).comp w
    (((Complex.contDiffAt_log hw).restrict_scalars ℝ).div_const 2)).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds
      (Complex.slitPlane_ne_zero hw)) (fun _ hz ↦ sqrt_eq_exp hz)

/-- The second slit root agrees above the real axis and changes sign below it. -/
theorem halfTurnRoot_switch {w : ℂ} (hw : w.im ≠ 0) :
    Complex.I * Complex.sqrt (-w) =
      if 0 < w.im then Complex.sqrt w else -Complex.sqrt w := by
  rcases lt_or_gt_of_ne hw with hl | hu
  · simp [Complex.sqrt_eq_real_add_ite, not_le.mpr hl, not_lt.mpr hl.le,
      sub_eq_add_neg, Complex.ext_iff, le_of_lt (neg_pos.mpr hl)]
  · simp [Complex.sqrt_eq_real_add_ite, hu, hu.le, not_le.mpr (neg_neg_of_pos hu),
      sub_eq_add_neg, Complex.ext_iff]

/-- Multiplication by a nonvanishing smooth root over a slit base domain. -/
noncomputable def halfTurnScale (V : TopologicalSpace.Opens ℂ) (r : ℂ → ℂ)
    (hne : ∀ w ∈ V, r w ≠ 0) (hr : ContDiffOn ℝ ∞ r V) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (p.1 * r p.2, p.2)
  invFun p := (p.1 / r p.2, p.2)
  source := {p | p.2 ∈ V}
  target := {p | p.2 ∈ V}
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p hp := by simp [hne p.2 hp]
  right_inv' p hp := by simp [hne p.2 hp]
  open_source := V.isOpen.preimage continuous_snd
  open_target := V.isOpen.preimage continuous_snd
  continuousOn_toFun :=
    (continuous_fst.continuousOn.mul (hr.continuousOn.comp continuous_snd.continuousOn
      (fun _ hp ↦ hp))).prodMk continuous_snd.continuousOn
  continuousOn_invFun :=
    (continuous_fst.continuousOn.div (hr.continuousOn.comp continuous_snd.continuousOn
      (fun _ hp ↦ hp)) (fun p hp ↦ hne p.2 hp)).prodMk continuous_snd.continuousOn

/-- Smoothness of the root scaling. -/
theorem contDiffOn_halfTurnScale (V : TopologicalSpace.Opens ℂ) (r : ℂ → ℂ)
    (hne : ∀ w ∈ V, r w ≠ 0) (hr : ContDiffOn ℝ ∞ r V) :
    ContDiffOn ℝ ∞ (halfTurnScale V r hne hr) (halfTurnScale V r hne hr).source :=
  (contDiff_fst.contDiffOn.mul (hr.comp contDiff_snd.contDiffOn
    (fun _ hp ↦ hp))).prodMk contDiff_snd.contDiffOn

/-- Smoothness of inverse root scaling. -/
theorem contDiffOn_halfTurnScale_symm (V : TopologicalSpace.Opens ℂ) (r : ℂ → ℂ)
    (hne : ∀ w ∈ V, r w ≠ 0) (hr : ContDiffOn ℝ ∞ r V) :
    ContDiffOn ℝ ∞ (halfTurnScale V r hne hr).symm (halfTurnScale V r hne hr).target :=
  by
    change ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ (p.1 / r p.2, p.2)) {p | p.2 ∈ V}
    simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_apply] using
      (contDiff_fst.contDiffOn.mul ((hr.comp contDiff_snd.contDiffOn
        (fun _ hp ↦ hp)).inv (fun p hp ↦ hne p.2 hp))).prodMk contDiff_snd.contDiffOn

/-- The principal slit, used in the first bundle block. -/
def halfTurnSlitA : TopologicalSpace.Opens ℂ :=
  ⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩

/-- The opposite slit, used in the second bundle block over B. -/
def halfTurnSlitB : TopologicalSpace.Opens ℂ :=
  ⟨{w | -w ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage continuous_neg⟩

/-- The opposite-slit root whose upper branch agrees with the principal root. -/
noncomputable def halfTurnRootB (w : ℂ) : ℂ := Complex.I * Complex.sqrt (-w)

/-- Both slit roots square to the base coordinate. -/
theorem halfTurnRootB_sq (w : ℂ) : halfTurnRootB w ^ 2 = w := by
  simp [halfTurnRootB, mul_pow, Complex.I_sq, halfTurnRoot_sq]

/-- Nonvanishing on the opposite slit. -/
theorem halfTurnRootB_ne_zero (w : ℂ) (hw : w ∈ halfTurnSlitB) :
    halfTurnRootB w ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (halfTurnRoot_ne_zero (Complex.slitPlane_ne_zero hw))

/-- Smoothness on the opposite slit. -/
theorem contDiffOn_halfTurnRootB : ContDiffOn ℝ ∞ halfTurnRootB halfTurnSlitB :=
  fun w hw ↦ (contDiffAt_const.mul ((contDiffAt_halfTurnRoot hw).comp w
    contDiffAt_id.neg)).contDiffWithinAt

/-- Root scaling on the first slit. -/
noncomputable def halfTurnScaleA : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  halfTurnScale halfTurnSlitA Complex.sqrt
    (fun _ hw ↦ halfTurnRoot_ne_zero (Complex.slitPlane_ne_zero hw))
    (fun _ hw ↦ (contDiffAt_halfTurnRoot hw).contDiffWithinAt)

/-- Root scaling on the second slit. -/
noncomputable def halfTurnScaleB : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  halfTurnScale halfTurnSlitB halfTurnRootB halfTurnRootB_ne_zero contDiffOn_halfTurnRootB

/-- The inner rotating B-end region in either product block (X l.500–513). -/
def seamSixRegion : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | ‖p.1‖ < 3 / 2 ∧ p.2 ∈ baseEndAnnulus 0},
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((baseEndAnnulus 0).isOpen.preimage continuous_snd)⟩

/-- The first slit block uses the principal root. -/
noncomputable def seamSixBlockAChart : OpenPartialHomeomorph blockA (ℂ × ℂ) :=
  (halfTurnScaleA.restrOpen seamSixRegion seamSixRegion.isOpen).subtypeRestr inferInstance

/-- The second slit block uses the opposite root. -/
noncomputable def seamSixBlockBChart : OpenPartialHomeomorph blockB (ℂ × ℂ) :=
  (halfTurnScaleB.restrOpen seamSixRegion seamSixRegion.isOpen).subtypeRestr inferInstance

/-- The actual first-block coordinate formula. -/
theorem seamSixBlockAChart_apply (x : blockA) :
    seamSixBlockAChart x = ((x : ℂ × ℂ).1 * Complex.sqrt (x : ℂ × ℂ).2,
      (x : ℂ × ℂ).2) := rfl

/-- The actual second-block coordinate formula. -/
theorem seamSixBlockBChart_apply (x : blockB) :
    seamSixBlockBChart x = ((x : ℂ × ℂ).1 * halfTurnRootB (x : ℂ × ℂ).2,
      (x : ℂ × ℂ).2) := rfl

/-- The first bundle base chart avoids the principal slit. -/
theorem baseA_mem_halfTurnSlit {w : ℂ} (hw : w ∈ baseA) : w ∈ halfTurnSlitA :=
  Complex.mem_slitPlane_iff.mpr (hw.elim Or.inr (fun h ↦ Or.inl h.1))

/-- Over B the second base chart avoids the opposite slit. -/
theorem baseB_mem_halfTurnSlit {w : ℂ} (hw : w ∈ baseB)
    (hB : w ∈ baseEndAnnulus 0) : w ∈ halfTurnSlitB := by
  rcases hw.2 with hi | hr | hr
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (neg_ne_zero.mpr hi))
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (neg_pos.mpr hr))
  · linarith [baseEndAnnulus_zero_re hB]

/-- The first coordinate chart contains exactly the inner B-end region of its block. -/
theorem seamSixBlockAChart_source (x : blockA) :
    x ∈ seamSixBlockAChart.source ↔ (x : ℂ × ℂ) ∈ seamSixRegion := by
  simp [seamSixBlockAChart, OpenPartialHomeomorph.subtypeRestr_source,
    halfTurnScaleA, halfTurnScale,
    baseA_mem_halfTurnSlit x.property.2]

/-- The second coordinate chart contains exactly the inner B-end region of its block. -/
theorem seamSixBlockBChart_source (x : blockB) :
    x ∈ seamSixBlockBChart.source ↔ (x : ℂ × ℂ) ∈ seamSixRegion := by
  simp only [seamSixBlockBChart, OpenPartialHomeomorph.subtypeRestr_source,
    OpenPartialHomeomorph.restrOpen_source, halfTurnScaleB, halfTurnScale,
    mem_preimage, mem_inter_iff, mem_ofPred_eq]
  exact ⟨And.right, fun h ↦ ⟨baseB_mem_halfTurnSlit x.property.2 h.2, h⟩⟩

/-- The inverse half-twist is exactly negation on the inner disk. -/
theorem halfTwist_minus_one_inner {f : ℂ} (hf : ‖f‖ ≤ 3 / 2) :
    halfTwist (-1) f = -f := by
  rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt (by
    simpa only [sub_zero, Complex.normSq_eq_norm_sq] using
      (sq_le_sq₀ (norm_nonneg f) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr hf),
    exp_sign_pi (Or.inr rfl), sub_zero, zero_add, mul_neg_one]

/-- The actual bundle transition on the rotating disk over B. -/
theorem seamSixRegion_transition (w f : ℂ) (hp : (f, w) ∈ seamSixRegion) :
    pw (-1) w f = if 0 < w.im then f else -f := by
  simp only [pw, ite_eq_left (baseEndAnnulus_zero_re hp.2),
    halfTwist_minus_one_inner hp.1.le]

/-- Root scaling cancels the half-turn transition exactly on both overlaps. -/
theorem halfTurnScale_agree (w f : ℂ) (hp : (f, w) ∈ seamSixRegion)
    (hi : w.im ≠ 0) :
    f * Complex.sqrt w = pw (-1) w f * halfTurnRootB w := by
  by_cases h : 0 < w.im
  · simp [seamSixRegion_transition w f hp, halfTurnRootB, halfTurnRoot_switch hi, h]
  · simp [seamSixRegion_transition w f hp, halfTurnRootB, halfTurnRoot_switch hi, h]

/-- Agreement of the coordinate charts at actual glued points. -/
theorem seamSix_agree (x : blockA) (hx : x ∈ bundleGlue.source)
    (h1 : x ∈ seamSixBlockAChart.source)
    (_h2 : bundleGlue x ∈ seamSixBlockBChart.source) :
    seamSixBlockAChart x = seamSixBlockBChart (bundleGlue x) := by
  simpa only [seamSixBlockAChart_apply, seamSixBlockBChart_apply, bundleGlue_apply hx] using
    (congrArg (fun z : ℂ ↦ (z, (x : ℂ × ℂ).2))
      (halfTurnScale_agree (x : ℂ × ℂ).2 (x : ℂ × ℂ).1
        ((seamSixBlockAChart_source x).mp h1) hx.2.2))

/-- Common coordinate values arise only at points identified by the bundle gluing. -/
theorem seamSix_inj (x : blockA) (hx : x ∈ seamSixBlockAChart.source)
    (y : blockB) (_hy : y ∈ seamSixBlockBChart.source)
    (h : seamSixBlockAChart x = seamSixBlockBChart y) :
    x ∈ bundleGlue.source ∧ bundleGlue x = y :=
  let hw : (x : ℂ × ℂ).2 = (y : ℂ × ℂ).2 := by
    simpa only [seamSixBlockAChart_apply, seamSixBlockBChart_apply] using congrArg Prod.snd h
  let hp := (seamSixBlockAChart_source x).mp hx
  let hb : (x : ℂ × ℂ).2 ∈ baseB := by simpa only [hw] using y.property.2
  let hs : x ∈ bundleGlue.source :=
    ⟨x.property.1, mem_baseA_and_baseB.mp ⟨x.property.2, hb⟩⟩
  let hz : (x : ℂ × ℂ).1 * Complex.sqrt (x : ℂ × ℂ).2 =
      (y : ℂ × ℂ).1 * halfTurnRootB (x : ℂ × ℂ).2 := by
    simpa only [seamSixBlockAChart_apply, seamSixBlockBChart_apply, ← hw] using
      congrArg Prod.fst h
  let hf : pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1 = (y : ℂ × ℂ).1 :=
    (mul_right_cancel₀ (halfTurnRootB_ne_zero _ (baseB_mem_halfTurnSlit hb hp.2)))
      ((halfTurnScale_agree _ _ hp hs.2.2).symm.trans hz)
  ⟨hs, Subtype.ext (by simpa only [bundleGlue_apply hs] using
    (show (pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1, (x : ℂ × ℂ).2) =
      ((y : ℂ × ℂ).1, (y : ℂ × ℂ).2) from Prod.ext hf hw))⟩

/-- The seam 6 collar chart across both slit blocks, before the corner inclusion. -/
noncomputable def seamSixBundleChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph seamSixBlockAChart seamSixBlockBChart seamSix_agree seamSix_inj

/-- The seam 6 collar in the constructed corner-filled manifold. -/
noncomputable def seamSixChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans seamSixBundleChart

/-- Both directions of principal root scaling are smooth. -/
theorem halfTurnScaleA_smooth :
    ContDiffOn ℝ ∞ halfTurnScaleA halfTurnScaleA.source ∧
      ContDiffOn ℝ ∞ halfTurnScaleA.symm halfTurnScaleA.target :=
  ⟨contDiffOn_halfTurnScale _ _ _ _, contDiffOn_halfTurnScale_symm _ _ _ _⟩

/-- Both directions of opposite root scaling are smooth. -/
theorem halfTurnScaleB_smooth :
    ContDiffOn ℝ ∞ halfTurnScaleB halfTurnScaleB.source ∧
      ContDiffOn ℝ ∞ halfTurnScaleB.symm halfTurnScaleB.target :=
  ⟨contDiffOn_halfTurnScale _ _ _ _, contDiffOn_halfTurnScale_symm _ _ _ _⟩

/-- Smoothness on the first actual bundle block. -/
theorem seamSixBlockAChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixBlockAChart
      seamSixBlockAChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixBlockAChart.symm
      seamSixBlockAChart.target :=
  ⟨(halfTurnScaleA.restrOpen seamSixRegion seamSixRegion.isOpen).contMDiffOn_subtypeRestr
      inferInstance (halfTurnScaleA_smooth.1.mono inter_subset_left).contMDiffOn,
    (halfTurnScaleA.restrOpen seamSixRegion seamSixRegion.isOpen).contMDiffOn_subtypeRestr_symm
      inferInstance (halfTurnScaleA_smooth.2.mono inter_subset_left).contMDiffOn⟩

/-- Smoothness on the second actual bundle block. -/
theorem seamSixBlockBChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixBlockBChart
      seamSixBlockBChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixBlockBChart.symm
      seamSixBlockBChart.target :=
  ⟨(halfTurnScaleB.restrOpen seamSixRegion seamSixRegion.isOpen).contMDiffOn_subtypeRestr
      inferInstance (halfTurnScaleB_smooth.1.mono inter_subset_left).contMDiffOn,
    (halfTurnScaleB.restrOpen seamSixRegion seamSixRegion.isOpen).contMDiffOn_subtypeRestr_symm
      inferInstance (halfTurnScaleB_smooth.2.mono inter_subset_left).contMDiffOn⟩

/-- Smoothness across the half-turn gluing, in both directions. -/
theorem seamSixBundleChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixBundleChart seamSixBundleChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixBundleChart.symm seamSixBundleChart.target :=
  ⟨OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
      seamSixBlockAChart_smooth.1 seamSixBlockBChart_smooth.1,
    OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
      seamSixBlockAChart_smooth.2 seamSixBlockBChart_smooth.2⟩

/-- Filling the other base end preserves the exact seam 6 coordinate range. -/
theorem seamSixChart_target : seamSixChart.target = seamSixBundleChart.target := by
  simp only [seamSixChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ]

/-- The half-turn collar and its inverse are smooth in `OSpace`. -/
theorem seamSixChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixChart seamSixChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixChart.symm seamSixChart.target :=
  ⟨seamSixBundleChart_smooth.1.comp' contMDiffOn_bundleInclusion_symm,
    by
      rw [seamSixChart_target]
      exact (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
        OSpace.contMDiffOn_fillGlue_symm).contMDiff.comp_contMDiffOn
          seamSixBundleChart_smooth.2⟩

/-- Inside the rotating disk only the two exchanged punctures can occur. -/
theorem halfTurn_inner_punctures (f : ℂ) (hf : ‖f‖ < 3 / 2) :
    f ∉ punctures ↔ f ^ 2 ≠ 1 :=
  let h3 : f ≠ 3 := fun h ↦ by norm_num [h] at hf
  by simp [punctures, sq_eq_one_iff, h3, and_comm]

/-- The scaled coordinates encode the two exchanged holes by the parabola `z²=w`. -/
theorem halfTurn_scaled_punctures (f w r : ℂ) (hr : r ^ 2 = w) (hw : w ≠ 0) :
    (f * r) ^ 2 ≠ w ↔ f ^ 2 ≠ 1 := by
  simp only [ne_eq, mul_pow, hr, mul_eq_right₀ hw]

/-- The rotating-disk radius has a branch-independent polynomial expression. -/
theorem halfTurn_scaled_radius (f w r : ℂ) (hr : r ^ 2 = w) (hw : w ≠ 0) :
    ‖f * r‖ ^ 2 < (3 / 2 : ℝ) ^ 2 * ‖w‖ ↔ ‖f‖ < 3 / 2 :=
  let hn : ‖r‖ ^ 2 = ‖w‖ := by simpa only [norm_pow] using congrArg norm hr
  by rw [norm_mul, mul_pow, hn, mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hw),
    sq_lt_sq₀ (norm_nonneg f) (by norm_num : (0 : ℝ) ≤ 3 / 2)]

/-- The exact fiber conditions in the scaled coordinates. -/
theorem halfTurn_scaled_fiber (f w r : ℂ) (hr : r ^ 2 = w) (hw : w ≠ 0) :
    (f ∉ punctures ∧ ‖f‖ < 3 / 2) ↔
      ((f * r) ^ 2 ≠ w ∧ ‖f * r‖ ^ 2 < (3 / 2 : ℝ) ^ 2 * ‖w‖) :=
  ⟨fun h ↦ ⟨(halfTurn_scaled_punctures f w r hr hw).mpr
      ((halfTurn_inner_punctures f h.2).mp h.1),
      (halfTurn_scaled_radius f w r hr hw).mpr h.2⟩,
    fun h ↦ let hf := (halfTurn_scaled_radius f w r hr hw).mp h.2
      ⟨(halfTurn_inner_punctures f hf).mpr
        ((halfTurn_scaled_punctures f w r hr hw).mp h.1), hf⟩⟩

/-- Slit-independent range of the half-turn collar, including its exceptional core. -/
def seamSixSet : Set (ℂ × ℂ) :=
  {p | p.2 ∈ baseEndAnnulus 0 ∧ p.1 ^ 2 ≠ p.2 ∧
    ‖p.1‖ ^ 2 < (3 / 2 : ℝ) ^ 2 * ‖p.2‖}

/-- The range calculation depends only on the root equation, not its branch. -/
theorem halfTurn_block_target (B : Set ℂ) (D : TopologicalSpace.Opens (ℂ × ℂ))
    (hD : ∀ p, p ∈ D ↔ p.1 ∉ punctures ∧ p.2 ∈ B)
    (r : ℂ → ℂ) (hr : ∀ w, r w ^ 2 = w)
    (e : OpenPartialHomeomorph D (ℂ × ℂ))
    (hsource : ∀ x, x ∈ e.source ↔ (x : ℂ × ℂ) ∈ seamSixRegion)
    (happly : ∀ x, e x = ((x : ℂ × ℂ).1 * r (x : ℂ × ℂ).2, (x : ℂ × ℂ).2))
    (p : ℂ × ℂ) : p ∈ e.target ↔ p ∈ seamSixSet ∧ p.2 ∈ B :=
  (Set.ext_iff.mp e.image_source_eq_target p).symm.trans
    ⟨fun ⟨x, hx, heq⟩ ↦
      let hp := (hsource x).mp hx
      let hd := (hD x).mp x.property
      let hf := (halfTurn_scaled_fiber (x : ℂ × ℂ).1 (x : ℂ × ℂ).2
        (r (x : ℂ × ℂ).2) (hr _) (baseEndAnnulus_zero_avoids hp.2).1).mp ⟨hd.1, hp.1⟩
      let htarget : ((x : ℂ × ℂ).1 * r (x : ℂ × ℂ).2, (x : ℂ × ℂ).2) ∈
          seamSixSet ∧ (x : ℂ × ℂ).2 ∈ B := ⟨⟨hp.2, hf⟩, hd.2⟩
      ((happly x).symm.trans heq) ▸ htarget,
    fun ⟨hp, hb⟩ ↦
      let hw := (baseEndAnnulus_zero_avoids hp.1).1
      let hn : r p.2 ≠ 0 := fun h ↦ hw ((hr p.2).symm.trans (by simp [h]))
      let f := p.1 / r p.2
      let heq : f * r p.2 = p.1 := div_mul_cancel₀ _ hn
      let hf : f ∉ punctures ∧ ‖f‖ < 3 / 2 :=
        (halfTurn_scaled_fiber f p.2 (r p.2) (hr _) hw).mpr
          (by simpa only [heq] using hp.2)
      let x : D := ⟨(f, p.2), (hD _).mpr ⟨hf.1, hb⟩⟩
      ⟨x, (hsource x).mpr ⟨hf.2, hp.1⟩,
        (happly x).trans (show (f * r p.2, p.2) = p from Prod.ext heq rfl)⟩⟩

/-- Exact range of the first slit chart. -/
theorem seamSixBlockAChart_target (p : ℂ × ℂ) :
    p ∈ seamSixBlockAChart.target ↔ p ∈ seamSixSet ∧ p.2 ∈ baseA :=
  halfTurn_block_target baseA blockA (fun _ ↦ Iff.rfl) Complex.sqrt halfTurnRoot_sq
    seamSixBlockAChart seamSixBlockAChart_source seamSixBlockAChart_apply p

/-- Exact range of the second slit chart. -/
theorem seamSixBlockBChart_target (p : ℂ × ℂ) :
    p ∈ seamSixBlockBChart.target ↔ p ∈ seamSixSet ∧ p.2 ∈ baseB :=
  halfTurn_block_target baseB blockB (fun _ ↦ Iff.rfl) halfTurnRootB halfTurnRootB_sq
    seamSixBlockBChart seamSixBlockBChart_source seamSixBlockBChart_apply p

/-- The glued chart covers the entire polynomial region, with no artificial slit. -/
theorem seamSixBundleChart_target : seamSixBundleChart.target = seamSixSet :=
  Set.ext fun p ↦ by
    simp only [seamSixBundleChart, OpenGlue.partialHomeomorph_target, mem_union,
      seamSixBlockAChart_target, seamSixBlockBChart_target]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
      ((Set.ext_iff.mp baseA_union_baseB p.2).mpr
        (baseEndAnnulus_zero_avoids hp.1)).elim
          (fun hb ↦ Or.inl ⟨hp, hb⟩) (fun hb ↦ Or.inr ⟨hp, hb⟩)⟩

/-- The inverse half-turn chart retains the original bundle projection (X l.504–512). -/
theorem seamSixBundleChart_symm_proj {q : ℂ × ℂ} (hq : q ∈ seamSixSet) :
    BundleSpace.proj (seamSixBundleChart.symm q) = q.2 := by
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr
    (baseEndAnnulus_zero_avoids hq.1) with hA | hB
  · have ht := (seamSixBlockAChart_target q).mpr ⟨hq, hA⟩
    have he : seamSixBundleChart.symm q =
        OpenGlue.inl bundleGlue (seamSixBlockAChart.symm q) :=
      OpenGlue.partialHomeomorph_symm_left _ _ seamSix_agree seamSix_inj ht
    rw [he]
    exact (congrArg Prod.snd (seamSixBlockAChart_apply _)).symm.trans
      (congrArg Prod.snd (seamSixBlockAChart.right_inv ht))
  · have ht := (seamSixBlockBChart_target q).mpr ⟨hq, hB⟩
    have he : seamSixBundleChart.symm q =
        OpenGlue.inr bundleGlue (seamSixBlockBChart.symm q) :=
      OpenGlue.partialHomeomorph_symm_right _ _ seamSix_agree seamSix_inj ht
    rw [he]
    exact (congrArg Prod.snd (seamSixBlockBChart_apply _)).symm.trans
      (congrArg Prod.snd (seamSixBlockBChart.right_inv ht))

/-- Seam 6 has the full half-turn collar range in `OSpace`. -/
theorem seamSixChart_target_eq : seamSixChart.target = seamSixSet :=
  seamSixChart_target.trans seamSixBundleChart_target

/-- The explicit half-turn region is open, since it is the range of the constructed chart. -/
theorem isOpen_seamSixSet : IsOpen seamSixSet :=
  seamSixChart_target_eq ▸ seamSixChart.open_target

end ExoticS4.KnotBar
