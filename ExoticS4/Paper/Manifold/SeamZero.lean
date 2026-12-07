/-
The exchanged-hole collar before the corner filling.
-/
module

public import ExoticS4.Paper.Manifold.ExchangedHoleCoordinates
public import ExoticS4.Paper.Manifold.BundleLoops

/-!
# Seam 0 over the slit bundle

In the normal coordinate `a=f²-1`, the two holes over a base point are the
sheets `s²=w`. The sign change of the square root on the lower-left overlap
cancels the actual exchange of the holes. The C-end twist is the identity
near both holes. The exact chart range is a punctured disk times a four-holed
sphere, as in X l.500–504. The q-corner filling is handled separately.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- Reuse the corner atlas on the underlying open gluing. -/
noncomputable local instance seamZeroChartedSpace : ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

/-- The corner atlas is smooth on the underlying open gluing. -/
local instance seamZeroIsManifold : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

private def zeroBaseA : TopologicalSpace.Opens ℂ := ⟨baseA, isOpen_baseA⟩
private def zeroBaseB : TopologicalSpace.Opens ℂ := ⟨baseB, isOpen_baseB⟩

private noncomputable def zeroRootB (w : ℂ) : ℂ :=
  if w.re < 1 / 2 then halfTurnRootB w else Complex.sqrt w

private theorem zeroRootB_sq (w : ℂ) (_ : w ∈ zeroBaseB) : zeroRootB w ^ 2 = w := by
  simp [zeroRootB, halfTurnRootB_sq, halfTurnRoot_sq]

private theorem zeroBaseB_ne_zero (w : ℂ) (hw : w ∈ zeroBaseB) : w ≠ 0 :=
  ((Set.ext_iff.mp baseA_union_baseB w).mp (.inr hw)).1

private theorem zeroBaseB_left_slit {w : ℂ} (hw : w ∈ baseB) (hl : w.re < 1 / 2) :
    w ∈ halfTurnSlitB := by
  rcases hw.2 with hi | hr | hr
  · exact Complex.mem_slitPlane_iff.mpr (Or.inr (neg_ne_zero.mpr hi))
  · exact Complex.mem_slitPlane_iff.mpr (Or.inl (neg_pos.mpr hr))
  · linarith

private theorem contDiffOn_zeroRootB : ContDiffOn ℝ ∞ zeroRootB zeroBaseB := by
  intro w hw
  rcases lt_or_gt_of_ne (show w.re ≠ 1 / 2 from hw.1) with hl | hr
  · have h : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.I * Complex.sqrt (-z)) w :=
      contDiffAt_const.mul ((contDiffAt_halfTurnRoot
        (zeroBaseB_left_slit hw hl)).comp w contDiffAt_id.neg)
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hl] with z hz
    rw [zeroRootB, ite_eq_left hz, halfTurnRootB]
  · have hw' : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl (by linarith))
    refine ((contDiffAt_halfTurnRoot hw').congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr] with z hz
    rw [zeroRootB, ite_eq_right (not_lt_of_gt hz)]

private theorem zeroBaseA_ne_zero (w : ℂ) (hw : w ∈ zeroBaseA) : w ≠ 0 :=
  Complex.slitPlane_ne_zero (baseA_mem_halfTurnSlit hw)

private theorem zeroRootA_sq (w : ℂ) (_ : w ∈ zeroBaseA) : Complex.sqrt w ^ 2 = w :=
  halfTurnRoot_sq w

private theorem contDiffOn_zeroRootA : ContDiffOn ℝ ∞ Complex.sqrt zeroBaseA :=
  fun _ hw ↦ (contDiffAt_halfTurnRoot (baseA_mem_halfTurnSlit hw)).contDiffWithinAt

private noncomputable def zeroAmbientA : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  exchangedChart zeroBaseA Complex.sqrt zeroBaseA_ne_zero zeroRootA_sq contDiffOn_zeroRootA

private noncomputable def zeroAmbientB : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  exchangedChart zeroBaseB zeroRootB zeroBaseB_ne_zero zeroRootB_sq contDiffOn_zeroRootB

private noncomputable def zeroBlockA : OpenPartialHomeomorph blockA (ℂ × ℂ) :=
  zeroAmbientA.subtypeRestr inferInstance

private noncomputable def zeroBlockB : OpenPartialHomeomorph blockB (ℂ × ℂ) :=
  zeroAmbientB.subtypeRestr inferInstance

private theorem zeroBlockA_apply (x : blockA) :
    zeroBlockA x = exchangedCoordinates Complex.sqrt x := by
  change zeroAmbientA x = _
  simp [zeroAmbientA, exchangedChart_apply]

private theorem zeroBlockB_apply (x : blockB) :
    zeroBlockB x = exchangedCoordinates zeroRootB x := by
  change zeroAmbientB x = _
  simp [zeroAmbientB, exchangedChart_apply]

private theorem zeroBlockA_source (x : blockA) : x ∈ zeroBlockA.source ↔
    (x : ℂ × ℂ).1 ^ 2 - 1 ∈ exchangedDisk := by
  simp [zeroBlockA, zeroAmbientA, exchangedChart_source, zeroBaseA, x.property.2]

private theorem zeroBlockB_source (x : blockB) : x ∈ zeroBlockB.source ↔
    (x : ℂ × ℂ).1 ^ 2 - 1 ∈ exchangedDisk := by
  simp [zeroBlockB, zeroAmbientB, exchangedChart_source, zeroBaseB, x.property.2]

private theorem exchanged_proximity {f : ℂ} (hf : f ^ 2 - 1 ∈ exchangedDisk) :
    ‖f - 1‖ < 1 / 2 ∨ ‖f + 1‖ < 1 / 2 := by
  by_contra! h
  have hm := mul_le_mul h.1 h.2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg (f - 1))
  rw [← norm_mul, show (f - 1) * (f + 1) = f ^ 2 - 1 by ring] at hm
  have hn : ‖f ^ 2 - 1‖ < 1 / 4 := by simpa [exchangedDisk, baseEndAnnulus] using hf.2
  linarith

private theorem exchanged_norm_lt {f : ℂ} (hf : f ^ 2 - 1 ∈ exchangedDisk) : ‖f‖ < 3 / 2 := by
  rcases exchanged_proximity hf with h | h
  · have hn := norm_add_le (f - 1) (1 : ℂ)
    simp only [sub_add_cancel, norm_one] at hn
    linarith
  · have hn := norm_add_le (f + 1) (-1 : ℂ)
    simp only [add_neg_cancel_right, norm_neg, norm_one] at hn
    linarith

private theorem exchanged_fullTwist {f : ℂ} (hf : f ^ 2 - 1 ∈ exchangedDisk) :
    fullTwist 1 f = f := by
  rcases exchanged_proximity hf with h | h
  · apply fullTwist_one_eq_self
    have hn := norm_add_le (f - 1) (-1 : ℂ)
    rw [show f - 1 + -1 = f - 2 by ring, norm_neg, norm_one] at hn
    linarith
  · apply fullTwist_eq_self_of_norm
    have hn := norm_sub_le (f + 1) (f - 2)
    rw [show f + 1 - (f - 2) = 3 by ring] at hn
    norm_num at hn
    linarith

private theorem zero_overlap {w f : ℂ} (hf : f ^ 2 - 1 ∈ exchangedDisk)
    (hre : w.re ≠ 1 / 2) (him : w.im ≠ 0) :
    exchangedCoordinates Complex.sqrt (f, w) =
      exchangedCoordinates zeroRootB (pw (-1) w f, w) := by
  rcases lt_or_gt_of_ne hre with hl | hr
  · rcases lt_or_gt_of_ne him with hi | hi
    · rw [pw_of_lowerLeft (-1) hi hl, halfTwist_minus_one_inner (exchanged_norm_lt hf).le]
      simp only [exchangedCoordinates, zeroRootB, ite_eq_left hl, halfTurnRootB,
        halfTurnRoot_switch him, ite_eq_right hi.not_gt, neg_sq, neg_mul_neg]
    · rw [pw_of_im_pos (-1) hi]
      simp only [exchangedCoordinates, zeroRootB, ite_eq_left hl, halfTurnRootB,
        halfTurnRoot_switch him, ite_eq_left hi]
  · rcases lt_or_gt_of_ne him with hi | hi
    · rw [pw_of_lowerRight (-1) hi hr, neg_neg, exchanged_fullTwist hf]
      simp only [exchangedCoordinates, zeroRootB, ite_eq_right hr.not_gt]
    · rw [pw_of_im_pos (-1) hi]
      simp only [exchangedCoordinates, zeroRootB, ite_eq_right hr.not_gt]

private theorem zero_agree (x : blockA) (hx : x ∈ bundleGlue.source)
    (ha : x ∈ zeroBlockA.source) (_hb : bundleGlue x ∈ zeroBlockB.source) :
    zeroBlockA x = zeroBlockB (bundleGlue x) := by
  rw [zeroBlockA_apply, zeroBlockB_apply, bundleGlue_apply hx]
  exact zero_overlap ((zeroBlockA_source x).1 ha) hx.2.1 hx.2.2

private theorem zero_inj (x : blockA) (hx : x ∈ zeroBlockA.source) (y : blockB)
    (hy : y ∈ zeroBlockB.source) (h : zeroBlockA x = zeroBlockB y) :
    x ∈ bundleGlue.source ∧ bundleGlue x = y := by
  have hcoord := h
  rw [zeroBlockA_apply, zeroBlockB_apply] at hcoord
  have ha := (zeroBlockA_source x).1 hx
  have hb := (zeroBlockB_source y).1 hy
  have hw := (exchangedCoordinates_base_sq _ x ha (halfTurnRoot_sq _)).symm.trans
    ((congrArg (fun q : ℂ × ℂ ↦ q.2 ^ 2) hcoord).trans
      (exchangedCoordinates_base_sq _ y hb (zeroRootB_sq _ y.property.2)))
  have hx' : x ∈ bundleGlue.source := ⟨x.property.1,
    mem_baseA_and_baseB.1 ⟨x.property.2, hw ▸ y.property.2⟩⟩
  have hagree := zero_overlap ha hx'.2.1 hx'.2.2
  have hg : bundleGlue x ∈ zeroBlockB.source := by
    apply (zeroBlockB_source (bundleGlue x)).2
    rw [bundleGlue_apply hx']
    have hnormal : (x : ℂ × ℂ).1 ^ 2 - 1 =
        (pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1) ^ 2 - 1 := congrArg Prod.fst hagree
    rw [← hnormal]
    exact ha
  exact ⟨hx', zeroBlockB.injOn hg hy ((zero_agree x hx' hx hg).symm.trans h)⟩

/-- The seam 0 product chart in the actual slit bundle (X l.500–504). -/
noncomputable def seamZeroBundleChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph zeroBlockA zeroBlockB zero_agree zero_inj

/-- The part of the seam 0 collar in `OSpace` away from the filling core (X l.500–519). -/
noncomputable def seamZeroChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans seamZeroBundleChart

/-- The seam 0 inverse uses the open inclusion into the corner-filled space. -/
theorem seamZeroChart_symm_apply (q : ℂ × ℂ) :
    seamZeroChart.symm q = bundleOpenInclusion (seamZeroBundleChart.symm q) := by
  rw [seamZeroChart]
  rfl

private theorem zero_subtype_target (e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    {B : TopologicalSpace.Opens (ℂ × ℂ)} [Nonempty B] (h : e.source ⊆ B) :
    (e.subtypeRestr (inferInstance : Nonempty B)).target = e.target := by
  apply subset_antisymm (e.subtypeRestr_target_subset _) ?_
  intro q hq
  exact (e.right_inv hq) ▸ e.map_subtype_source (inferInstance : Nonempty B)
    (x := ⟨e.symm q, h (e.map_target hq)⟩) (e.map_target hq)

private theorem zeroBlockA_target : zeroBlockA.target =
    {q | q.1 ∈ exchangedDisk ∧ q.2 ^ 2 ∈ baseA} := by
  have h : zeroAmbientA.source ⊆ blockA := by
    intro q hq
    rw [zeroAmbientA, exchangedChart_source] at hq
    exact ⟨exchangedFiber_notMem hq.1, hq.2⟩
  rw [zeroBlockA, zero_subtype_target _ h, zeroAmbientA, exchangedChart_target]
  rfl

private theorem zeroBlockB_target : zeroBlockB.target =
    {q | q.1 ∈ exchangedDisk ∧ q.2 ^ 2 ∈ baseB} := by
  have h : zeroAmbientB.source ⊆ blockB := by
    intro q hq
    rw [zeroAmbientB, exchangedChart_source] at hq
    exact ⟨exchangedFiber_notMem hq.1, hq.2⟩
  rw [zeroBlockB, zero_subtype_target _ h, zeroAmbientB, exchangedChart_target]
  rfl

/-- The exact range of the product chart on the unfilled exchanged-hole collar.
The base is `ℂ ∖ {0, 1, -1}`, with projection `s ↦ s²` (X l.502–503). -/
theorem seamZeroBundleChart_target : seamZeroBundleChart.target =
    {q | q.1 ∈ exchangedDisk ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ q.2 ≠ -1} := by
  rw [seamZeroBundleChart, OpenGlue.partialHomeomorph_target, zeroBlockA_target, zeroBlockB_target]
  ext q
  have hbase := Set.ext_iff.mp baseA_union_baseB (q.2 ^ 2)
  simp only [mem_union, mem_ofPred_eq] at hbase ⊢
  have hs : q.2 ^ 2 ≠ 1 ↔ q.2 ≠ 1 ∧ q.2 ≠ -1 := by
    simpa only [one_pow, not_or] using
      not_congr (sq_eq_sq_iff_eq_or_eq_neg (a := q.2) (b := (1 : ℂ)))
  simp only [← and_or_left, hbase, pow_ne_zero_iff two_ne_zero, hs]

/-- Composition with the open bundle inclusion retains the exact range. -/
theorem seamZeroChart_target : seamZeroChart.target = seamZeroBundleChart.target := by
  simp only [seamZeroChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ]

private theorem zeroBlockA_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroBlockA zeroBlockA.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroBlockA.symm zeroBlockA.target :=
  let h := exchangedChart_smooth zeroBaseA Complex.sqrt zeroBaseA_ne_zero zeroRootA_sq
    contDiffOn_zeroRootA
  ⟨zeroAmbientA.contMDiffOn_subtypeRestr inferInstance h.1.contMDiffOn,
    zeroAmbientA.contMDiffOn_subtypeRestr_symm inferInstance h.2.contMDiffOn⟩

private theorem zeroBlockB_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroBlockB zeroBlockB.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ zeroBlockB.symm zeroBlockB.target :=
  let h := exchangedChart_smooth zeroBaseB zeroRootB zeroBaseB_ne_zero zeroRootB_sq
    contDiffOn_zeroRootB
  ⟨zeroAmbientB.contMDiffOn_subtypeRestr inferInstance h.1.contMDiffOn,
    zeroAmbientB.contMDiffOn_subtypeRestr_symm inferInstance h.2.contMDiffOn⟩

/-- Both maps of the seam 0 chart are smooth across all four slit overlaps. -/
theorem seamZeroBundleChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroBundleChart seamZeroBundleChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroBundleChart.symm
      seamZeroBundleChart.target :=
  ⟨OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _ zeroBlockA_smooth.1 zeroBlockB_smooth.1,
    OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _ zeroBlockA_smooth.2 zeroBlockB_smooth.2⟩

/-- Both maps are smooth in the corner-filled manifold on the unfilled region. -/
theorem seamZeroChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroChart seamZeroChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroChart.symm seamZeroChart.target :=
  ⟨seamZeroBundleChart_smooth.1.comp' contMDiffOn_bundleInclusion_symm,
    by
      rw [seamZeroChart_target]
      exact (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
        OSpace.contMDiffOn_fillGlue_symm).contMDiff.comp_contMDiffOn
          seamZeroBundleChart_smooth.2⟩

private theorem zero_symm_left {q : ℂ × ℂ} (hq : q ∈ zeroBlockA.target) :
    seamZeroBundleChart.symm q = OpenGlue.inl bundleGlue (zeroBlockA.symm q) :=
  OpenGlue.partialHomeomorph_symm_left zeroBlockA zeroBlockB zero_agree zero_inj hq

private theorem zero_symm_right {q : ℂ × ℂ} (hq : q ∈ zeroBlockB.target) :
    seamZeroBundleChart.symm q = OpenGlue.inr bundleGlue (zeroBlockB.symm q) :=
  OpenGlue.partialHomeomorph_symm_right zeroBlockA zeroBlockB zero_agree zero_inj hq

/-- Read the inverse seam 0 coordinates in the actual first slit (X l.500–504). -/
theorem seamZeroBundleChart_symm_baseA (q : ℂ × ℂ) (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseA) :
    seamZeroBundleChart.symm q = ptA (exchangedCoordinatesInv Complex.sqrt q) := by
  have hq : q ∈ zeroBlockA.target := by rw [zeroBlockA_target]; exact ⟨ha, hw⟩
  have hc : ((zeroBlockA.symm q : blockA) : ℂ × ℂ) = exchangedCoordinatesInv Complex.sqrt q :=
    (zeroAmbientA.subtypeRestr_symm_apply (inferInstance : Nonempty blockA) hq).trans
      (exchangedChart_symm_apply zeroBaseA _ zeroBaseA_ne_zero zeroRootA_sq contDiffOn_zeroRootA q)
  rw [zero_symm_left hq, ← hc,
    ptA_of_mem (zeroBlockA.symm q).property]

/-- The sheet root used by seam zero in the second slit block. -/
noncomputable def seamZeroRootB : ℂ → ℂ := zeroRootB

theorem seamZeroRootB_sq (w : ℂ) (hw : w ∈ baseB) : seamZeroRootB w ^ 2 = w :=
  zeroRootB_sq w hw

theorem continuousOn_seamZeroRootB : ContinuousOn seamZeroRootB baseB :=
  contDiffOn_zeroRootB.continuousOn

theorem seamZeroRootB_right {w : ℂ} (h : 1 / 2 < w.re) : seamZeroRootB w = Complex.sqrt w :=
  ite_eq_right h.not_gt

/-- Read the inverse seam zero coordinates throughout the second slit block. -/
theorem seamZeroBundleChart_symm_baseB (q : ℂ × ℂ) (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseB) :
    seamZeroBundleChart.symm q = ptB (exchangedCoordinatesInv seamZeroRootB q) := by
  have hq : q ∈ zeroBlockB.target := by rw [zeroBlockB_target]; exact ⟨ha, hw⟩
  have hc : ((zeroBlockB.symm q : blockB) : ℂ × ℂ) = exchangedCoordinatesInv zeroRootB q :=
    (zeroAmbientB.subtypeRestr_symm_apply (inferInstance : Nonempty blockB) hq).trans
      (exchangedChart_symm_apply zeroBaseB _ zeroBaseB_ne_zero zeroRootB_sq contDiffOn_zeroRootB q)
  change seamZeroBundleChart.symm q = ptB (exchangedCoordinatesInv zeroRootB q)
  rw [zero_symm_right hq, ← hc, ptB_of_mem (zeroBlockB.symm q).property]

/-- Read the inverse seam 0 coordinates in the right second slit, including the C end. -/
theorem seamZeroBundleChart_symm_baseB_right (q : ℂ × ℂ) (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseB) (hr : 1 / 2 < (q.2 ^ 2).re) :
    seamZeroBundleChart.symm q = ptB (exchangedCoordinatesInv Complex.sqrt q) := by
  rw [seamZeroBundleChart_symm_baseB q ha hw]
  simp only [exchangedCoordinatesInv, seamZeroRootB_right hr]

private theorem exchanged_to_six (r : ℂ → ℂ) (p : ℂ × ℂ) (ha : p.1 ^ 2 - 1 ∈ exchangedDisk)
    (hr : r p.2 ^ 2 = p.2) :
    let q := exchangedCoordinates r p
    (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) = (p.1 * r p.2, p.2) :=
  Prod.ext (div_mul_cancel₀ _ (halfTurnRoot_ne_zero
    (Complex.slitPlane_ne_zero <| Complex.mem_slitPlane_of_norm_lt_one <|
      lt_trans (by simpa [exchangedDisk, baseEndAnnulus] using ha.2)
        (by norm_num : (1 / 4 : ℝ) < 1))))
    (exchangedCoordinates_base_sq r p ha hr)

/-- The actual slot `0|6` identifies the seam 0 coordinates `(a,s)` with
`(s√(1+a), s²)` in the half-turn chart (X l.500–511, 535–536). -/
theorem slotZeroSix_symm (q : ℂ × ℂ) (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseEndAnnulus 0) :
    seamSixChart.symm (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) = seamZeroChart.symm q := by
  apply congrArg bundleOpenInclusion
  change seamSixBundleChart.symm (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) =
    seamZeroBundleChart.symm q
  rcases (Set.ext_iff.mp baseA_union_baseB (q.2 ^ 2)).2 (baseEndAnnulus_zero_avoids hw) with hA | hB
  · have hq : q ∈ zeroBlockA.target := by rw [zeroBlockA_target]; exact ⟨ha, hA⟩
    let x := zeroBlockA.symm q
    have hx : x ∈ zeroBlockA.source := zeroBlockA.map_target hq
    have hax := (zeroBlockA_source x).1 hx
    have hxq : exchangedCoordinates Complex.sqrt x = q :=
      (zeroBlockA_apply x).symm.trans (zeroBlockA.right_inv hq)
    have he := exchanged_to_six Complex.sqrt x hax (halfTurnRoot_sq _)
    rw [hxq] at he
    have hx6 : x ∈ seamSixBlockAChart.source := (seamSixBlockAChart_source x).2
      ⟨exchanged_norm_lt hax, (congrArg Prod.snd he).symm ▸ hw⟩
    have h6 : seamSixBundleChart.symm (seamSixBlockAChart x) =
        OpenGlue.inl bundleGlue (seamSixBlockAChart.symm (seamSixBlockAChart x)) :=
      OpenGlue.partialHomeomorph_symm_left _ _ _ _ (seamSixBlockAChart.map_source hx6)
    rw [zero_symm_left hq, show (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) =
      seamSixBlockAChart x from he, h6, seamSixBlockAChart.left_inv hx6]
  · have hq : q ∈ zeroBlockB.target := by rw [zeroBlockB_target]; exact ⟨ha, hB⟩
    let x := zeroBlockB.symm q
    have hx : x ∈ zeroBlockB.source := zeroBlockB.map_target hq
    have hax := (zeroBlockB_source x).1 hx
    have hxq : exchangedCoordinates zeroRootB x = q :=
      (zeroBlockB_apply x).symm.trans (zeroBlockB.right_inv hq)
    have he := exchanged_to_six zeroRootB x hax (zeroRootB_sq _ x.property.2)
    rw [hxq] at he
    have hxw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus 0 := (congrArg Prod.snd he).symm ▸ hw
    have hx6 : x ∈ seamSixBlockBChart.source := (seamSixBlockBChart_source x).2
      ⟨exchanged_norm_lt hax, hxw⟩
    have hcoord : (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) = seamSixBlockBChart x := by
      rw [seamSixBlockBChart_apply, he, zeroRootB, ite_eq_left (baseEndAnnulus_zero_re hxw)]
    have h6 : seamSixBundleChart.symm (seamSixBlockBChart x) =
        OpenGlue.inr bundleGlue (seamSixBlockBChart.symm (seamSixBlockBChart x)) :=
      OpenGlue.partialHomeomorph_symm_right _ _ _ _ (seamSixBlockBChart.map_source hx6)
    rw [zero_symm_right hq, hcoord, h6, seamSixBlockBChart.left_inv hx6]

end ExoticS4.KnotBar
