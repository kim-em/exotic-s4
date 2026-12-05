/-
The stationary slots at the outer fiber hole.
-/
module

public import ExoticS4.Paper.Manifold.StationarySlots

/-!
# Outer slot coordinates

The slots `2|4` and `2|5` (paper X l.500–543, Table 1 l.586, 588–589) are stationary
products over the B and C ends. The positive meridian at the outer fiber hole is the
argument of `1/f`, so the slot coordinates are `(1/f,w-d)` with `d=0,1`.
We construct smooth charts across both bundle blocks and in `OSpace`, with exact inverse
agreement with the incident seam collars. No global Table 1 homology identification is
assumed or inferred from these local charts.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- Invert the fiber coordinate at infinity and translate the selected base end. -/
noncomputable def outerSlotMap (d : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1⁻¹, p.2 - d)

/-- The coordinate inversion is smooth away from the deleted outer hole. -/
theorem contDiffOn_outerSlotMap (d : ℂ) :
    ContDiffOn ℝ ∞ (outerSlotMap d) {p | p.1 ≠ 0} :=
  (contDiff_fst.contDiffOn.inv (fun _ hp ↦ hp)).prodMk
    (contDiff_snd.sub contDiff_const).contDiffOn

/-- The ambient coordinate change used at an outer slot. -/
noncomputable def outerSlotCoordinates (d : ℂ) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := outerSlotMap d
  invFun := outerSlotMap (-d)
  source := {p | p.1 ≠ 0}
  target := {p | p.1 ≠ 0}
  map_source' _ hp := inv_ne_zero hp
  map_target' _ hp := inv_ne_zero hp
  left_inv' _ _ := by simp [outerSlotMap]
  right_inv' _ _ := by simp [outerSlotMap]
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := (contDiffOn_outerSlotMap d).continuousOn
  continuousOn_invFun := (contDiffOn_outerSlotMap (-d)).continuousOn

@[simp] theorem outerSlotCoordinates_symm_apply (d : ℂ) (p : ℂ × ℂ) :
    (outerSlotCoordinates d).symm p = outerSlotMap (-d) p := rfl

@[simp] theorem outerSlotCoordinates_target (d : ℂ) :
    (outerSlotCoordinates d).target = {p | p.1 ≠ 0} := rfl

/-- The outer stationary region above the selected base end. -/
def outerSlotRegion (d : ℂ) : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | 8 < ‖p.1‖ ∧ p.2 ∈ baseEndAnnulus d},
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((baseEndAnnulus d).isOpen.preimage continuous_snd)⟩

/-- The whole outer slot region is fixed by the transition over either slit. -/
theorem outerSlotRegion_fixed (d w f : ℂ) (h : (f, w) ∈ outerSlotRegion d) :
    pw (-1) w f = f :=
  seamTwoFiber_fixed w f (lt_trans (by norm_num) h.1)

variable (d : ℂ)

/-- The outer-slot chart in the actual corner-filled manifold. -/
noncomputable def outerSlotChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  (stationaryRegionOSpaceChart (outerSlotRegion d) (outerSlotRegion_fixed d)).trans
    (outerSlotCoordinates d)

/-- The raw range is the full stationary outer annulus times the end annulus. -/
theorem outerSlotRaw_target
    (hbase : ∀ w ∈ baseEndAnnulus d, w ≠ 0 ∧ w ≠ 1) :
    (stationaryRegionOSpaceChart (outerSlotRegion d) (outerSlotRegion_fixed d)).target =
      (outerSlotRegion d : Set (ℂ × ℂ)) := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
  exact Set.ext fun p ↦ ⟨fun h ↦ h.2.1, fun h ↦
    ⟨seamTwoFiber_notMem_punctures p.1 (lt_trans (by norm_num) h.1), h, hbase _ h.2⟩⟩

/-- Reciprocal coordinates turn the outer collar into a small punctured disk. -/
theorem outerSlotNorm_iff {u : ℂ} (hu : u ≠ 0) :
    8 < ‖u⁻¹‖ ↔ ‖u‖ < 1 / 8 := by
  simpa only [norm_inv, one_div] using
    (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 8) (norm_pos_iff.mpr hu))

/-- The exact target is a product of punctured disks, including both angular circles. -/
theorem outerSlotChart_target
    (hbase : ∀ w ∈ baseEndAnnulus d, w ≠ 0 ∧ w ≠ 1) :
    (outerSlotChart d).target =
      {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
  rw [outerSlotChart, OpenPartialHomeomorph.trans_target, outerSlotRaw_target d hbase]
  ext p
  by_cases hu : p.1 = 0
  · simp [outerSlotRegion, outerSlotMap, baseEndAnnulus, hu]
  · simp [outerSlotRegion, outerSlotMap, baseEndAnnulus, hu,
      -norm_inv, outerSlotNorm_iff hu]

/-- Both directions of an outer slot chart are smooth in `OSpace`. -/
theorem outerSlotChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (outerSlotChart d)
      (outerSlotChart d).source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (outerSlotChart d).symm
      (outerSlotChart d).target :=
  ⟨(contDiffOn_outerSlotMap d).contMDiffOn.comp'
      (contMDiffOn_stationaryRegionOSpaceChart _ _),
    (contMDiffOn_stationaryRegionOSpaceChart_symm _ _).comp'
      (contDiffOn_outerSlotMap (-d)).contMDiffOn⟩

/-- Inverse coordinate values lie in the declared raw outer region. -/
theorem outerSlotCoordinates_symm_mem {p : ℂ × ℂ}
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    (outerSlotCoordinates d).symm p ∈ outerSlotRegion d := by
  exact ⟨(outerSlotNorm_iff (norm_pos_iff.mp hp.1.1)).mpr hp.1.2,
    by simpa [outerSlotMap, baseEndAnnulus] using hp.2⟩

/-- Outer-slot inverse coordinates agree exactly with the outer seam 2 collar. -/
theorem outerSlotChart_symm_eq_seamTwo
    (hbase : ∀ w ∈ baseEndAnnulus d, w ≠ 0 ∧ w ≠ 1) (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    (outerSlotChart d).symm p = seamTwoChart.symm ((outerSlotCoordinates d).symm p) :=
  let hU := outerSlotCoordinates_symm_mem d hp
  stationaryRegionOSpaceChart_symm_eq_fiber (outerSlotRegion d) (outerSlotRegion_fixed d)
    seamTwoFiber seamTwoFiber_fixed ((outerSlotCoordinates d).symm p)
    (seamTwoFiber_notMem_punctures _ (lt_trans (by norm_num) hU.1))
    (hbase _ hU.2) hU (lt_trans (by norm_num) hU.1)

/-- The inverse outer-slot coordinates agree with any stationary base-end seam on their
common region, as actual points of `OSpace`. -/
theorem outerSlotChart_symm_eq_region
    (hbase : ∀ w ∈ baseEndAnnulus d, w ≠ 0 ∧ w ≠ 1)
    (V : TopologicalSpace.Opens (ℂ × ℂ))
    (hfixV : ∀ w f, (f, w) ∈ V → pw (-1) w f = f) (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ))
    (hV : (outerSlotCoordinates d).symm p ∈ V) :
    (outerSlotChart d).symm p =
      (stationaryRegionOSpaceChart V hfixV).symm ((outerSlotCoordinates d).symm p) :=
  let hU := outerSlotCoordinates_symm_mem d hp
  stationaryRegionOSpaceChart_symm_eq (outerSlotRegion d) (outerSlotRegion_fixed d) V hfixV
    ((outerSlotCoordinates d).symm p)
    (seamTwoFiber_notMem_punctures _ (lt_trans (by norm_num) hU.1))
    (hbase _ hU.2) hU hV

/-- Slot `2|4` in positively oriented outer-hole coordinates `(1/f,w)`. -/
noncomputable def slotTwoFourChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  outerSlotChart 0

/-- Slot `2|5` in positively oriented outer-hole coordinates `(1/f,w-1)`. -/
noncomputable def slotTwoFiveChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  outerSlotChart 1

/-- Exact punctured-disk product for slot `2|4`. -/
theorem slotTwoFourChart_target : slotTwoFourChart.target =
    {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ) :=
  outerSlotChart_target 0 (fun _ hw ↦ baseEndAnnulus_zero_avoids hw)

/-- Exact punctured-disk product for slot `2|5`. -/
theorem slotTwoFiveChart_target : slotTwoFiveChart.target =
    {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ) :=
  outerSlotChart_target 1 (fun _ hw ↦ baseEndAnnulus_one_avoids hw)

/-- Smoothness in both directions at slot `2|4`. -/
theorem slotTwoFourChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoFourChart slotTwoFourChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoFourChart.symm slotTwoFourChart.target :=
  outerSlotChart_smooth 0

/-- Smoothness in both directions at slot `2|5`. -/
theorem slotTwoFiveChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoFiveChart slotTwoFiveChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoFiveChart.symm slotTwoFiveChart.target :=
  outerSlotChart_smooth 1

/-- The outer slot is outside the full-twist support centered at 2. -/
theorem outerSlotFiber_fullTwist_norm {f : ℂ} (hf : 8 < ‖f‖) : 2 < ‖f - 2‖ := by
  linarith [show ‖f‖ - 2 ≤ ‖f - 2‖ from by simpa using norm_sub_norm_le f (2 : ℂ)]

/-- The inverse coordinates at `2|4` agree exactly with the seam 2 collar. -/
theorem slotTwoFourChart_symm_eq_seamTwo (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotTwoFourChart.symm p = seamTwoChart.symm ((outerSlotCoordinates 0).symm p) :=
  outerSlotChart_symm_eq_seamTwo 0 (fun _ hw ↦ baseEndAnnulus_zero_avoids hw) p hp

/-- The inverse coordinates at `2|5` agree exactly with the seam 2 collar. -/
theorem slotTwoFiveChart_symm_eq_seamTwo (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotTwoFiveChart.symm p = seamTwoChart.symm ((outerSlotCoordinates 1).symm p) :=
  outerSlotChart_symm_eq_seamTwo 1 (fun _ hw ↦ baseEndAnnulus_one_avoids hw) p hp

/-- The inverse coordinates at `2|4` also agree exactly with the seam 4 collar. -/
theorem slotTwoFourChart_symm_eq_seamFour (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotTwoFourChart.symm p = seamFourChart.symm ((outerSlotCoordinates 0).symm p) :=
  outerSlotChart_symm_eq_region 0 (fun _ hw ↦ baseEndAnnulus_zero_avoids hw)
    seamFourRegion seamFourRegion_fixed p hp
    ⟨lt_trans (by norm_num) (outerSlotCoordinates_symm_mem 0 hp).1,
      (outerSlotCoordinates_symm_mem 0 hp).2⟩

/-- The inverse coordinates at `2|5` also agree exactly with the seam 5 collar. -/
theorem slotTwoFiveChart_symm_eq_seamFive (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotTwoFiveChart.symm p = seamFiveChart.symm ((outerSlotCoordinates 1).symm p) :=
  outerSlotChart_symm_eq_region 1 (fun _ hw ↦ baseEndAnnulus_one_avoids hw)
    seamFiveRegion seamFiveRegion_fixed p hp
    ⟨outerSlotFiber_fullTwist_norm (outerSlotCoordinates_symm_mem 1 hp).1,
      (outerSlotCoordinates_symm_mem 1 hp).2⟩

end ExoticS4.KnotBar
