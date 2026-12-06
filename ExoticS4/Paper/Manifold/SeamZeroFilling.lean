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

private noncomputable def zeroUnfilled : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  seamZeroBundleChart.trans seamZeroUnfilledChange

private noncomputable def zeroFilled : OpenPartialHomeomorph fillBlock (ℂ × ℂ) :=
  seamZeroFillChange.subtypeRestr inferInstance

private theorem zeroUnfilled_target : zeroUnfilled.target =
    {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ q.2 ≠ -1} := by
  rw [zeroUnfilled, OpenPartialHomeomorph.trans_target, seamZeroUnfilledChange_target,
    seamZeroBundleChart_target]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, seamZeroUnfilledChange_symm_apply]
  exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦
    ⟨⟨h.1, h.2.2.1⟩, seamZeroOld_mem_disk h.1 h.2.2.1, h.2⟩⟩

private theorem zeroFilled_target : zeroFilled.target =
    {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ∈ seamZeroFillBase} := by
  rw [← seamZeroFillChange_target]
  apply subset_antisymm (seamZeroFillChange.subtypeRestr_target_subset _) ?_
  intro q hq
  exact (seamZeroFillChange.right_inv hq) ▸ seamZeroFillChange.map_subtype_source
    (inferInstance : Nonempty fillBlock)
    (x := ⟨seamZeroFillChange.symm q, seamZeroFillChange_subset (seamZeroFillChange.map_target hq)⟩)
    (seamZeroFillChange.map_target hq)

private theorem zeroFilled_symm (q : ℂ × ℂ) (hq : q ∈ zeroFilled.target) :
    (zeroFilled.symm q : ℂ × ℂ) = seamZeroFillCoordinates q :=
  (seamZeroFillChange.subtypeRestr_symm_apply (inferInstance : Nonempty fillBlock) hq).trans
    (seamZeroFillChange_symm_apply q)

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

private theorem zero_common_target (q : ℂ × ℂ) (hU : q ∈ zeroUnfilled.target)
    (hF : q ∈ zeroFilled.target) :
    let y := zeroFilled.symm q
    y ∈ fillGlue.target ∧ fillGlue.symm y = zeroUnfilled.symm q := by
  have hqU := hU
  have hqF := hF
  rw [zeroUnfilled_target] at hqU
  rw [zeroFilled_target] at hqF
  let y := zeroFilled.symm q
  have hy := zeroFilled_symm q hF
  have hα : (y : ℂ × ℂ).1 ≠ 0 := by
    rw [hy, seamZeroFillCoordinates, sub_ne_zero]
    intro h
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (h.trans (one_pow 2).symm) with hs | hs
    · exact hqU.2.2.1 hs
    · exact hqU.2.2.2 hs
  refine ⟨(fillGlue_target_iff y).2 hα, ?_⟩
  have hInv := fillInv_zeroFillCoordinates q hqF.2
  rw [← hy] at hInv
  have hOld : exchangedCoordinatesInv Complex.sqrt (seamZeroOldCoordinates q) = fillInv y := by
    rw [hInv]
    have hroot := slit_sqrt_sq_of_re_pos hqF.2.1
    have hne := hqU.2.1
    have ha := seamZeroOld_sqrt hqU.1
    unfold exchangedCoordinatesInv
    rw [ha]
    simp [seamZeroOldCoordinates, hroot, hne]
  rw [fillGlue_symm_eq_seamSeven y hα, zeroUnfilled]
  change (stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv y) =
    seamZeroBundleChart.symm (seamZeroUnfilledChange.symm q)
  rw [seamZeroUnfilledChange_symm_apply]
  apply (show Function.Injective (bundleOpenInclusion : BundleSpace → OSpace) from
    fun _ _ h ↦ OpenGlue.inl_injective h)
  rw [← seamZeroChart_symm_apply]
  change seamSevenProductChart.symm (fillInv y) = seamZeroChart.symm (seamZeroOldCoordinates q)
  have hC : (seamZeroOldCoordinates q).2 ^ 2 ∈ baseEndAnnulus 1 := by
    have hw : (fillInv (zeroFilled.symm q)).2 ∈ baseEndAnnulus 1 := fillInv_mem_C y hα
    rw [hInv] at hw
    exact hw
  have hN := seamZeroOld_mem_disk hqU.1 hqU.2.2.1
  rw [seamZero_symm_stationaryC seamSevenRegion seamSevenRegion_fixed _ hN hC
    (hOld.symm ▸ fillInv_mem_seamSevenRegion y hα), hOld]
  rfl

private theorem zero_fill_agree (x : BundleSpace) (hx : x ∈ fillGlue.source)
    (_hU : x ∈ zeroUnfilled.source) (hF : fillGlue x ∈ zeroFilled.source) :
    zeroUnfilled x = zeroFilled (fillGlue x) := by
  let q := zeroFilled (fillGlue x)
  have hqF : q ∈ zeroFilled.target := zeroFilled.map_source hF
  have hq := hqF
  rw [zeroFilled_target] at hq
  have hy := zeroFilled_symm q hqF
  rw [zeroFilled.left_inv hF] at hy
  have hs : q.2 ≠ 1 := by
    intro h
    have hα := (fillGlue_target_iff (fillGlue x)).1 (fillGlue.map_source hx)
    apply hα
    rw [hy, seamZeroFillCoordinates, h]
    norm_num
  have hqU : q ∈ zeroUnfilled.target := by
    rw [zeroUnfilled_target]
    refine ⟨hq.1, ?_, hs, ?_⟩
    · intro h; have hp := hq.2.1; rw [h] at hp; norm_num at hp
    · intro h; have hp := hq.2.1; rw [h] at hp; norm_num at hp
  have he := (zero_common_target q hqU hqF).2
  rw [zeroFilled.left_inv hF, fillGlue.left_inv hx] at he
  calc
    zeroUnfilled x = q := by rw [he, zeroUnfilled.right_inv hqU]
    _ = zeroFilled (fillGlue x) := rfl

private theorem zero_fill_inj (x : BundleSpace) (hx : x ∈ zeroUnfilled.source)
    (y : fillBlock) (hy : y ∈ zeroFilled.source) (h : zeroUnfilled x = zeroFilled y) :
    x ∈ fillGlue.source ∧ fillGlue x = y := by
  let q := zeroUnfilled x
  have hqU : q ∈ zeroUnfilled.target := zeroUnfilled.map_source hx
  have hqF : q ∈ zeroFilled.target := by
    change zeroUnfilled x ∈ zeroFilled.target
    rw [h]
    exact zeroFilled.map_source hy
  have he := zero_common_target q hqU hqF
  change zeroFilled.symm (zeroUnfilled x) ∈ fillGlue.target ∧
    fillGlue.symm (zeroFilled.symm (zeroUnfilled x)) = zeroUnfilled.symm (zeroUnfilled x) at he
  rw [zeroUnfilled.left_inv hx, h, zeroFilled.left_inv hy] at he
  exact ⟨he.2 ▸ fillGlue.map_target he.1, he.2 ▸ fillGlue.right_inv he.1⟩

/-- The global seam 0 collar, including its filled C leg (X l.514–523). -/
noncomputable def seamZeroFilledChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph zeroUnfilled zeroFilled zero_fill_agree zero_fill_inj

/-- The full target is an annulus times a pair of pants with base `ℂ ∖ {0,-1}`. -/
theorem seamZeroFilledChart_target : seamZeroFilledChart.target =
    {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 0 ∧ q.2 ≠ -1} := by
  rw [seamZeroFilledChart, OpenGlue.partialHomeomorph_target,
    zeroUnfilled_target, zeroFilled_target]
  ext q
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, h.2.1, h.2.2.2⟩
    · refine ⟨h.1, ?_, ?_⟩
      · intro he; have hp := h.2.1; rw [he] at hp; norm_num at hp
      · intro he; have hp := h.2.1; rw [he] at hp; norm_num at hp
  · intro h
    by_cases hs : q.2 = 1
    · exact .inr ⟨h.1, hs.symm ▸ one_mem_seamZeroFillBase⟩
    · exact .inl ⟨h.1, h.2.1, hs, h.2.2⟩

/-- Off the filled leg, the closed-up product chart has the original slot
coordinates after the explicit normal change. -/
theorem seamZeroFilledChart_symm_bundle (q : ℂ × ℂ) (hd : q.1 ∈ seamZeroAnnulus)
    (hs0 : q.2 ≠ 0) (hs1 : q.2 ≠ 1) (hsn : q.2 ≠ -1) :
    seamZeroFilledChart.symm q = seamZeroChart.symm (seamZeroOldCoordinates q) := by
  have hq : q ∈ zeroUnfilled.target := by
    rw [zeroUnfilled_target]
    exact ⟨hd, hs0, hs1, hsn⟩
  have he : seamZeroFilledChart.symm q = OpenGlue.inl fillGlue (zeroUnfilled.symm q) :=
    OpenGlue.partialHomeomorph_symm_left zeroUnfilled zeroFilled zero_fill_agree zero_fill_inj hq
  rw [he, seamZeroChart_symm_apply]
  apply congrArg (OpenGlue.inl fillGlue)
  change seamZeroBundleChart.symm (seamZeroUnfilledChange.symm q) = _
  rw [seamZeroUnfilledChange_symm_apply]

/-- The new base point is represented by the new solid-torus core (X l.514–519). -/
theorem seamZeroFilledChart_symm_core (d : ℂ) (hd : d ∈ seamZeroAnnulus) :
    ∃ y : fillBlock, (y : ℂ × ℂ) = (0, d / 4) ∧
      seamZeroFilledChart.symm (d, 1) = OpenGlue.inr fillGlue y := by
  have hq : (d, 1) ∈ zeroFilled.target := by
    rw [zeroFilled_target]
    exact ⟨hd, one_mem_seamZeroFillBase⟩
  refine ⟨zeroFilled.symm (d, 1), ?_, ?_⟩
  · rw [zeroFilled_symm _ hq]
    norm_num [seamZeroFillCoordinates, seamZeroCornerScale, seamZeroScale]
  · exact OpenGlue.partialHomeomorph_symm_right zeroUnfilled zeroFilled zero_fill_agree
      zero_fill_inj hq

private theorem zeroUnfilled_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroUnfilled zeroUnfilled.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroUnfilled.symm zeroUnfilled.target :=
  ⟨seamZeroUnfilledChange_smooth.1.contMDiffOn.comp' seamZeroBundleChart_smooth.1,
    seamZeroBundleChart_smooth.2.comp' seamZeroUnfilledChange_smooth.2.contMDiffOn⟩

private theorem zeroFilled_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroFilled zeroFilled.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroFilled.symm zeroFilled.target :=
  ⟨seamZeroFillChange.contMDiffOn_subtypeRestr inferInstance
    seamZeroFillChange_smooth.1.contMDiffOn,
    seamZeroFillChange.contMDiffOn_subtypeRestr_symm inferInstance
      seamZeroFillChange_smooth.2.contMDiffOn⟩

/-- The seam 0 chart is smooth in both directions across the actual corner filling. -/
theorem seamZeroFilledChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilledChart seamZeroFilledChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroFilledChart.symm seamZeroFilledChart.target :=
  ⟨OpenGlue.contMDiffOn_partialHomeomorph OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm _ _ _ _ zeroUnfilled_smooth.1 zeroFilled_smooth.1,
    OpenGlue.contMDiffOn_partialHomeomorph_symm OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm _ _ _ _ zeroUnfilled_smooth.2 zeroFilled_smooth.2⟩

end ExoticS4.KnotBar
