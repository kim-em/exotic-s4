/-
The global seam 0 product chart over the filled double cover of the base.
-/
module

public import ExoticS4.Paper.Manifold.SeamZeroFilledCoordinates

/-!
# Filling the q leg of seam 0

The two normal changes of `SeamZeroFilledCoordinates` agree by the actual corner
attachment. The lifted base is `ℂ ∖ {0,-1}` after filling the point `s=1`. Thus the
seam is a circle times a pair of pants, with an annular thickness in `OSpace`
(X l.514–523).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- Reuse the corner atlas on the underlying open gluing. -/
noncomputable local instance seamZeroFillingChartedSpace :
    ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

/-- The corner atlas is smooth on the underlying open gluing. -/
local instance seamZeroFillingIsManifold : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

variable {N : TopologicalSpace.Opens ℂ} (hN : N ≤ seamZeroNormalDisk)

private noncomputable def zeroUnfilled : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  seamZeroBundleChart.trans (seamZeroUnfilledChangeIn N hN)

private noncomputable def zeroFilled (N : TopologicalSpace.Opens ℂ) :
    OpenPartialHomeomorph fillBlock (ℂ × ℂ) :=
  (seamZeroFillChangeIn N).subtypeRestr inferInstance

private theorem zeroUnfilled_target :
    (zeroUnfilled hN).target = {q | q.1 ∈ N ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ q.2 ≠ -1} := by
  rw [zeroUnfilled, OpenPartialHomeomorph.trans_target, seamZeroUnfilledChangeIn_target,
    seamZeroBundleChart_target]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, seamZeroUnfilledChangeIn_symm_apply]
  exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦
    ⟨⟨h.1, h.2.2.1⟩, seamZeroOld_mem_disk_of_normalDisk (hN h.1) h.2.2.1, h.2⟩⟩

private theorem zeroFilled_target (N : TopologicalSpace.Opens ℂ) :
    (zeroFilled N).target =
      {q | q.1 ∈ N ∧ q.2 ∈ seamZeroFillBase ∧ seamZeroFillCoordinates q ∈ fillSet} := by
  rw [← seamZeroFillChangeIn_target]
  apply subset_antisymm ((seamZeroFillChangeIn N).subtypeRestr_target_subset _) ?_
  intro q hq
  let e := seamZeroFillChangeIn N
  exact (e.right_inv hq) ▸ e.map_subtype_source
    (inferInstance : Nonempty fillBlock)
    (x := ⟨e.symm q, seamZeroFillChangeIn_subset N (e.map_target hq)⟩)
    (e.map_target hq)

private theorem zeroFilled_symm (q : ℂ × ℂ) (hq : q ∈ (zeroFilled N).target) :
    ((zeroFilled N).symm q : ℂ × ℂ) = seamZeroFillCoordinates q :=
  ((seamZeroFillChangeIn N).subtypeRestr_symm_apply
    (inferInstance : Nonempty fillBlock) hq).trans (seamZeroFillChangeIn_symm_apply N q)

private theorem fillInv_zeroFillCoordinates (q : ℂ × ℂ) (hs : q.2 ∈ seamZeroFillBase) :
    fillInv (seamZeroFillCoordinates q) = (1 + seamZeroRadius q.2 * q.1, q.2 ^ 2) := by
  have hplus : q.2 + 1 ≠ 0 := by
    intro hz
    have ho := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at ho
    linarith [hs.1]
  refine Prod.ext ?_ (by simp [fillInv, seamZeroFillCoordinates])
  simp only [fillInv, seamZeroFillCoordinates, seamZeroRadius, seamZeroCornerScale]
  field_simp [hplus, seamZeroScale_ne_zero q.2]
  ring

private theorem zero_common_target (q : ℂ × ℂ) (hU : q ∈ (zeroUnfilled hN).target)
    (hF : q ∈ (zeroFilled N).target) :
    let y := (zeroFilled N).symm q
    y ∈ fillGlue.target ∧ fillGlue.symm y = (zeroUnfilled hN).symm q := by
  have hqU := hU
  have hqF := hF
  rw [zeroUnfilled_target hN] at hqU
  rw [zeroFilled_target N] at hqF
  let y := (zeroFilled N).symm q
  have hy := zeroFilled_symm q hF
  have hα : (y : ℂ × ℂ).1 ≠ 0 := by
    rw [hy, seamZeroFillCoordinates, sub_ne_zero]
    intro h
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (h.trans (one_pow 2).symm) with hs | hs
    · exact hqU.2.2.1 hs
    · exact hqU.2.2.2 hs
  refine ⟨(fillGlue_target_iff y).2 hα, ?_⟩
  have hInv := fillInv_zeroFillCoordinates q hqF.2.1
  rw [← hy] at hInv
  have hOld : exchangedCoordinatesInv Complex.sqrt (seamZeroOldCoordinates q) = fillInv y := by
    rw [hInv]
    have hroot := slit_sqrt_sq_of_re_pos hqF.2.1.1
    have hne := hqU.2.1
    have ha := seamZeroOld_sqrt_of_normalDisk (hN hqU.1)
    unfold exchangedCoordinatesInv
    rw [ha]
    simp [seamZeroOldCoordinates, hroot, hne]
  rw [fillGlue_symm_eq_seamSeven y hα, zeroUnfilled]
  change (stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv y) =
    seamZeroBundleChart.symm ((seamZeroUnfilledChangeIn N hN).symm q)
  rw [seamZeroUnfilledChangeIn_symm_apply]
  apply (show Function.Injective (bundleOpenInclusion : BundleSpace → OSpace) from
    fun _ _ h ↦ OpenGlue.inl_injective h)
  rw [← seamZeroChart_symm_apply]
  change seamSevenProductChart.symm (fillInv y) = seamZeroChart.symm (seamZeroOldCoordinates q)
  have hC : (seamZeroOldCoordinates q).2 ^ 2 ∈ baseEndAnnulus 1 := by
    have hw : (fillInv ((zeroFilled N).symm q)).2 ∈ baseEndAnnulus 1 := fillInv_mem_C y hα
    rw [hInv] at hw
    exact hw
  have hN := seamZeroOld_mem_disk_of_normalDisk (hN hqU.1) hqU.2.2.1
  rw [seamZero_symm_stationaryC seamSevenRegion seamSevenRegion_fixed _ hN hC
    (hOld.symm ▸ fillInv_mem_seamSevenRegion y hα), hOld]
  rfl

private theorem zero_fill_agree (x : BundleSpace) (hx : x ∈ fillGlue.source)
    (_hU : x ∈ (zeroUnfilled hN).source) (hF : fillGlue x ∈ (zeroFilled N).source) :
    zeroUnfilled hN x = zeroFilled N (fillGlue x) := by
  let q := zeroFilled N (fillGlue x)
  have hqF : q ∈ (zeroFilled N).target := (zeroFilled N).map_source hF
  have hq := hqF
  rw [zeroFilled_target N] at hq
  have hy := zeroFilled_symm q hqF
  rw [(zeroFilled N).left_inv hF] at hy
  have hs : q.2 ≠ 1 := by
    intro h
    have hα := (fillGlue_target_iff (fillGlue x)).1 (fillGlue.map_source hx)
    apply hα
    rw [hy, seamZeroFillCoordinates, h]
    norm_num
  have hqU : q ∈ (zeroUnfilled hN).target := by
    rw [zeroUnfilled_target hN]
    refine ⟨hq.1, ?_, hs, ?_⟩
    · intro h; have hp := hq.2.1.1; rw [h] at hp; norm_num at hp
    · intro h; have hp := hq.2.1.1; rw [h] at hp; norm_num at hp
  have he := (zero_common_target hN q hqU hqF).2
  rw [(zeroFilled N).left_inv hF, fillGlue.left_inv hx] at he
  calc
    zeroUnfilled hN x = q := by rw [he, (zeroUnfilled hN).right_inv hqU]
    _ = zeroFilled N (fillGlue x) := rfl

private theorem zero_fill_inj (x : BundleSpace) (hx : x ∈ (zeroUnfilled hN).source)
    (y : fillBlock) (hy : y ∈ (zeroFilled N).source) (h : zeroUnfilled hN x = zeroFilled N y) :
    x ∈ fillGlue.source ∧ fillGlue x = y := by
  let q := zeroUnfilled hN x
  have hqU : q ∈ (zeroUnfilled hN).target := (zeroUnfilled hN).map_source hx
  have hqF : q ∈ (zeroFilled N).target := by
    change zeroUnfilled hN x ∈ (zeroFilled N).target
    rw [h]
    exact (zeroFilled N).map_source hy
  have he := zero_common_target hN q hqU hqF
  change (zeroFilled N).symm (zeroUnfilled hN x) ∈ fillGlue.target ∧
    fillGlue.symm ((zeroFilled N).symm (zeroUnfilled hN x)) =
      (zeroUnfilled hN).symm (zeroUnfilled hN x) at he
  rw [(zeroUnfilled hN).left_inv hx, h, (zeroFilled N).left_inv hy] at he
  exact ⟨he.2 ▸ fillGlue.map_target he.1, he.2 ▸ fillGlue.right_inv he.1⟩

/-- Glue the two descriptions of seam 0 with the same open normal domain on both sides
of the corner filling (X l.514–523). -/
noncomputable def seamZeroFilledChartIn (N : TopologicalSpace.Opens ℂ)
    (hN : N ≤ seamZeroNormalDisk) : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph (zeroUnfilled hN) (zeroFilled N)
    (zero_fill_agree hN) (zero_fill_inj hN)

/-- The original annular seam 0 collar used in the slot charts (X l.514–523). -/
noncomputable def seamZeroFilledChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  seamZeroFilledChartIn seamZeroAnnulus seamZeroAnnulus_le_normalDisk

private theorem fillCoordinates_one (d : ℂ) :
    seamZeroFillCoordinates (d, 1) = (0, d / 4) := by
  norm_num [seamZeroFillCoordinates, seamZeroCornerScale, seamZeroScale]

private theorem fillCoordinates_one_mem {d : ℂ} (hd : d ∈ seamZeroNormalDisk) :
    seamZeroFillCoordinates (d, 1) ∈ fillSet ↔ 2 < ‖d‖ := by
  rw [fillCoordinates_one]
  change (‖(0 : ℂ)‖ < 1 / 4 ∧ 1 / 2 < ‖d / 4‖ ∧ ‖d / 4‖ < 2) ↔ 2 < ‖d‖
  rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_zero]
  constructor
  · exact fun h ↦ by linarith [h.2.1]
  · intro h
    exact ⟨by norm_num, by linarith, by linarith [hd.2]⟩

/-- Away from the filled leg the normal coordinate may run to the puncture. Over the filled
leg the remaining lower bound is exactly the inner radius of the actual corner block. -/
theorem seamZeroFilledChartIn_target :
    (seamZeroFilledChartIn N hN).target =
      {q | q.1 ∈ N ∧ q.2 ≠ 0 ∧ q.2 ≠ -1 ∧ (q.2 = 1 → 2 < ‖q.1‖)} := by
  rw [seamZeroFilledChartIn, OpenGlue.partialHomeomorph_target,
    zeroUnfilled_target hN, zeroFilled_target N]
  ext q
  rcases q with ⟨d, s⟩
  change (d ∈ N ∧ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1) ∨
    (d ∈ N ∧ s ∈ seamZeroFillBase ∧ seamZeroFillCoordinates (d, s) ∈ fillSet) ↔
      d ∈ N ∧ s ≠ 0 ∧ s ≠ -1 ∧ (s = 1 → 2 < ‖d‖)
  constructor
  · rintro (⟨hd, h0, h1, hn⟩ | ⟨hd, hs, hf⟩)
    · exact ⟨hd, h0, hn, fun he ↦ (h1 he).elim⟩
    · refine ⟨hd, ?_, ?_, fun he ↦ (fillCoordinates_one_mem (hN hd)).1 (he ▸ hf)⟩
      · rintro rfl
        have hr := hs.1
        norm_num at hr
      · rintro rfl
        have hr := hs.1
        norm_num at hr
  · rintro ⟨hd, h0, hn, hf⟩
    by_cases hs : s = 1
    · subst s
      exact .inr ⟨hd, one_mem_seamZeroFillBase, (fillCoordinates_one_mem (hN hd)).2 (hf rfl)⟩
    · exact .inl ⟨hd, h0, hs, hn⟩

/-- The full annular target is a product with the pair of pants `ℂ ∖ {0,-1}`. -/
theorem seamZeroFilledChart_target : seamZeroFilledChart.target =
    {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 0 ∧ q.2 ≠ -1} := by
  rw [seamZeroFilledChart, seamZeroFilledChartIn_target]
  exact Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2, fun _ ↦ lt_trans (by norm_num) h.1.1⟩⟩

/-- Off the filled leg the inverse is the original bundle chart with its normal change. -/
theorem seamZeroFilledChartIn_symm_bundle (q : ℂ × ℂ) (hd : q.1 ∈ N)
    (hs0 : q.2 ≠ 0) (hs1 : q.2 ≠ 1) (hsn : q.2 ≠ -1) :
    (seamZeroFilledChartIn N hN).symm q = seamZeroChart.symm (seamZeroOldCoordinates q) := by
  have hq : q ∈ (zeroUnfilled hN).target := by
    rw [zeroUnfilled_target hN]
    exact ⟨hd, hs0, hs1, hsn⟩
  have he : (seamZeroFilledChartIn N hN).symm q =
      OpenGlue.inl fillGlue ((zeroUnfilled hN).symm q) :=
    OpenGlue.partialHomeomorph_symm_left _ _ (zero_fill_agree hN) (zero_fill_inj hN) hq
  rw [he, seamZeroChart_symm_apply]
  apply congrArg (OpenGlue.inl fillGlue)
  change seamZeroBundleChart.symm ((seamZeroUnfilledChangeIn N hN).symm q) = _
  rw [seamZeroUnfilledChangeIn_symm_apply]

/-- The same inverse formula on the annular slot chart. -/
theorem seamZeroFilledChart_symm_bundle (q : ℂ × ℂ) (hd : q.1 ∈ seamZeroAnnulus)
    (hs0 : q.2 ≠ 0) (hs1 : q.2 ≠ 1) (hsn : q.2 ≠ -1) :
    seamZeroFilledChart.symm q = seamZeroChart.symm (seamZeroOldCoordinates q) :=
  seamZeroFilledChartIn_symm_bundle seamZeroAnnulus_le_normalDisk q hd hs0 hs1 hsn

/-- The filled base point is represented by the actual solid-torus core (X l.514–519). -/
theorem seamZeroFilledChartIn_symm_core (d : ℂ) (hd : d ∈ N) (hr : 2 < ‖d‖) :
    ∃ y : fillBlock, (y : ℂ × ℂ) = (0, d / 4) ∧
      (seamZeroFilledChartIn N hN).symm (d, 1) = OpenGlue.inr fillGlue y := by
  have hq : (d, 1) ∈ (zeroFilled N).target := by
    rw [zeroFilled_target]
    exact ⟨hd, one_mem_seamZeroFillBase, (fillCoordinates_one_mem (hN hd)).2 hr⟩
  exact ⟨(zeroFilled N).symm (d, 1), (zeroFilled_symm _ hq).trans (fillCoordinates_one d),
    OpenGlue.partialHomeomorph_symm_right _ _ (zero_fill_agree hN) (zero_fill_inj hN) hq⟩

/-- The annular slot chart meets the actual solid-torus core. -/
theorem seamZeroFilledChart_symm_core (d : ℂ) (hd : d ∈ seamZeroAnnulus) :
    ∃ y : fillBlock, (y : ℂ × ℂ) = (0, d / 4) ∧
      seamZeroFilledChart.symm (d, 1) = OpenGlue.inr fillGlue y :=
  seamZeroFilledChartIn_symm_core seamZeroAnnulus_le_normalDisk d hd (lt_trans (by norm_num) hd.1)

private theorem zeroUnfilled_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (zeroUnfilled hN) (zeroUnfilled hN).source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (zeroUnfilled hN).symm
      (zeroUnfilled hN).target :=
  ⟨(seamZeroUnfilledChangeIn_smooth N hN).1.contMDiffOn.comp' seamZeroBundleChart_smooth.1,
    seamZeroBundleChart_smooth.2.comp' (seamZeroUnfilledChangeIn_smooth N hN).2.contMDiffOn⟩

private theorem zeroFilled_smooth (N : TopologicalSpace.Opens ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (zeroFilled N) (zeroFilled N).source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (zeroFilled N).symm (zeroFilled N).target :=
  ⟨(seamZeroFillChangeIn N).contMDiffOn_subtypeRestr inferInstance
    (seamZeroFillChangeIn_smooth N).1.contMDiffOn,
    (seamZeroFillChangeIn N).contMDiffOn_subtypeRestr_symm inferInstance
      (seamZeroFillChangeIn_smooth N).2.contMDiffOn⟩

/-- The expanded seam 0 chart is smooth in both directions across the corner filling. -/
theorem seamZeroFilledChartIn_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (seamZeroFilledChartIn N hN)
      (seamZeroFilledChartIn N hN).source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (seamZeroFilledChartIn N hN).symm
      (seamZeroFilledChartIn N hN).target :=
  ⟨OpenGlue.contMDiffOn_partialHomeomorph OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm _ _ _ _
      (zeroUnfilled_smooth hN).1 (zeroFilled_smooth N).1,
    OpenGlue.contMDiffOn_partialHomeomorph_symm OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm _ _ _ _
      (zeroUnfilled_smooth hN).2 (zeroFilled_smooth N).2⟩

/-- The original annular chart is smooth across the corner filling. -/
theorem seamZeroFilledChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilledChart seamZeroFilledChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilledChart.symm seamZeroFilledChart.target :=
  seamZeroFilledChartIn_smooth seamZeroAnnulus_le_normalDisk

end ExoticS4.KnotBar
