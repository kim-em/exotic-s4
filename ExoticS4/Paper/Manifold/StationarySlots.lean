/-
Punctured-disc coordinates for stationary slots.
-/
module

public import ExoticS4.Paper.Manifold.SlotCompatibility

/-!
# Stationary slot coordinates

At a slot between fiber and base ends, `(u,v) = (f-c,w-d)` are coordinates on two punctured
discs (X l.519–550). We construct these as actual smooth charts in `OSpace`, across both
bundle blocks. The statements do not assign homology classes to the coordinate circles.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- The product of two radius-`1/4` punctured discs about the selected ends. -/
noncomputable def smallSlotRegion (c d : ℂ) : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨(baseEndAnnulus c : Set ℂ) ×ˢ (baseEndAnnulus d : Set ℂ),
    (baseEndAnnulus c).isOpen.prod (baseEndAnnulus d).isOpen⟩

/-- Translate the two end coordinates to the origin. -/
noncomputable def slotTranslation (c d : ℂ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun p := (p.1 - c, p.2 - d)
  invFun p := (p.1 + c, p.2 + d)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_snd.sub continuous_const)
  continuous_invFun := (continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const)

/-- The coordinate translation is smooth. -/
theorem contDiff_slotTranslation (c d : ℂ) : ContDiff ℝ ∞ (slotTranslation c d) :=
  (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)

/-- The inverse coordinate translation is smooth. -/
theorem contDiff_slotTranslation_symm (c d : ℂ) : ContDiff ℝ ∞ (slotTranslation c d).symm :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const)

variable (c d : ℂ)
  (hfix : ∀ w f, (f, w) ∈ smallSlotRegion c d → pw (-1) w f = f)

/-- A stationary slot with vanishing coordinates at its two ends. -/
noncomputable def smallSlotChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  (stationaryRegionOSpaceChart (smallSlotRegion c d) hfix).trans
    (slotTranslation c d).toOpenPartialHomeomorph

/-- Before translating, the range is exactly the chosen pair of punctured discs. -/
theorem smallSlotRaw_target
    (hfree : ∀ p ∈ smallSlotRegion c d, p.1 ∉ punctures ∧ p.2 ≠ 0 ∧ p.2 ≠ 1) :
    (stationaryRegionOSpaceChart (smallSlotRegion c d) hfix).target =
      (smallSlotRegion c d : Set (ℂ × ℂ)) := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]
  exact Set.ext fun p ↦ ⟨fun h ↦ h.2.1, fun h ↦ ⟨(hfree p h).1, h, (hfree p h).2⟩⟩

/-- Slot coordinates cover a full product of punctured discs, with no base slit. -/
theorem smallSlotChart_target
    (hfree : ∀ p ∈ smallSlotRegion c d, p.1 ∉ punctures ∧ p.2 ≠ 0 ∧ p.2 ≠ 1) :
    (smallSlotChart c d hfix).target =
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
  rw [smallSlotChart, OpenPartialHomeomorph.trans_target, smallSlotRaw_target c d hfix hfree]
  ext p
  simp [slotTranslation, smallSlotRegion, baseEndAnnulus]

/-- Both directions of the slot chart are smooth. -/
theorem smallSlotChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (smallSlotChart c d hfix)
      (smallSlotChart c d hfix).source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (smallSlotChart c d hfix).symm
      (smallSlotChart c d hfix).target :=
  ⟨(contDiff_slotTranslation c d).contMDiff.contMDiffOn.comp'
      (contMDiffOn_stationaryRegionOSpaceChart _ _),
    (contMDiffOn_stationaryRegionOSpaceChart_symm _ _).comp'
      (contDiff_slotTranslation_symm c d).contMDiff.contMDiffOn⟩

/-- Translating back takes every point of the standard slot into the raw slot region. -/
theorem slotTranslation_symm_mem {p : ℂ × ℂ}
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    (slotTranslation c d).symm p ∈ smallSlotRegion c d := by
  simpa [slotTranslation, smallSlotRegion, baseEndAnnulus] using hp

/-- Slot inverse coordinates agree exactly with a fiber-hole chart on the overlap. -/
theorem smallSlotChart_symm_eq_fiber
    (hfree : ∀ q ∈ smallSlotRegion c d, q.1 ∉ punctures ∧ q.2 ≠ 0 ∧ q.2 ≠ 1)
    (V : TopologicalSpace.Opens ℂ) (hfixV : ∀ w f, f ∈ V → pw (-1) w f = f)
    (p : ℂ × ℂ) (hq : (slotTranslation c d).symm p ∈ smallSlotRegion c d)
    (hV : ((slotTranslation c d).symm p).1 ∈ V) :
    (smallSlotChart c d hfix).symm p =
      (stationaryOSpaceChart V hfixV).symm ((slotTranslation c d).symm p) :=
  stationaryRegionOSpaceChart_symm_eq_fiber (smallSlotRegion c d) hfix V hfixV
    ((slotTranslation c d).symm p) (hfree _ hq).1 (hfree _ hq).2 hq hV

/-- The slot near `y` over B is stationary in both bundle blocks. -/
theorem slotOneFour_fixed (w f : ℂ) (h : (f, w) ∈ smallSlotRegion 3 0) :
    pw (-1) w f = f :=
  seamOneFiber_fixed w f h.1

/-- The slot near `y` over C is stationary in both bundle blocks. -/
theorem slotOneSeven_fixed (w f : ℂ) (h : (f, w) ∈ smallSlotRegion 3 1) :
    pw (-1) w f = f :=
  seamOneFiber_fixed w f h.1

/-- Both coordinates at slot `1|4` avoid the omitted fiber and base points. -/
theorem slotOneFour_free (p : ℂ × ℂ) (h : p ∈ smallSlotRegion 3 0) :
    p.1 ∉ punctures ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 :=
  ⟨seamOneFiber_notMem_punctures p.1 h.1, baseEndAnnulus_zero_avoids h.2⟩

/-- Both coordinates at slot `1|7` avoid the omitted fiber and base points. -/
theorem slotOneSeven_free (p : ℂ × ℂ) (h : p ∈ smallSlotRegion 3 1) :
    p.1 ∉ punctures ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 :=
  ⟨seamOneFiber_notMem_punctures p.1 h.1, baseEndAnnulus_one_avoids h.2⟩

/-- Slot `1|4`, in vanishing coordinates `(f-3,w)` (X l.519–550). -/
noncomputable def slotOneFourChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  smallSlotChart 3 0 slotOneFour_fixed

/-- Slot `1|7`, in vanishing coordinates `(f-3,w-1)` (X l.519–550). -/
noncomputable def slotOneSevenChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  smallSlotChart 3 1 slotOneSeven_fixed

/-- The full standard punctured-disc product is the range of slot `1|4`. -/
theorem slotOneFourChart_target : slotOneFourChart.target =
    (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) :=
  smallSlotChart_target 3 0 slotOneFour_fixed slotOneFour_free

/-- The full standard punctured-disc product is the range of slot `1|7`. -/
theorem slotOneSevenChart_target : slotOneSevenChart.target =
    (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) :=
  smallSlotChart_target 3 1 slotOneSeven_fixed slotOneSeven_free

/-- Slot `1|4` is smooth in both directions. -/
theorem slotOneFourChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneFourChart slotOneFourChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneFourChart.symm slotOneFourChart.target :=
  smallSlotChart_smooth 3 0 slotOneFour_fixed

/-- Slot `1|7` is smooth in both directions. -/
theorem slotOneSevenChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneSevenChart slotOneSevenChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneSevenChart.symm slotOneSevenChart.target :=
  smallSlotChart_smooth 3 1 slotOneSeven_fixed

/-- The `1|4` slot and seam 1 have exactly the same inverse coordinates. -/
theorem slotOneFourChart_symm_eq_seamOne (p : ℂ × ℂ)
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotOneFourChart.symm p = seamOneChart.symm ((slotTranslation 3 0).symm p) :=
  smallSlotChart_symm_eq_fiber 3 0 slotOneFour_fixed slotOneFour_free
    seamOneFiber seamOneFiber_fixed p (slotTranslation_symm_mem 3 0 hp)
    (slotTranslation_symm_mem 3 0 hp).1

/-- The `1|7` slot and seam 1 have exactly the same inverse coordinates. -/
theorem slotOneSevenChart_symm_eq_seamOne (p : ℂ × ℂ)
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotOneSevenChart.symm p = seamOneChart.symm ((slotTranslation 3 1).symm p) :=
  smallSlotChart_symm_eq_fiber 3 1 slotOneSeven_fixed slotOneSeven_free
    seamOneFiber seamOneFiber_fixed p (slotTranslation_symm_mem 3 1 hp)
    (slotTranslation_symm_mem 3 1 hp).1

/-- Slot coordinates agree with any stationary-region chart containing the raw point. -/
theorem smallSlotChart_symm_eq_region
    (hfree : ∀ q ∈ smallSlotRegion c d, q.1 ∉ punctures ∧ q.2 ≠ 0 ∧ q.2 ≠ 1)
    (V : TopologicalSpace.Opens (ℂ × ℂ))
    (hfixV : ∀ w f, (f, w) ∈ V → pw (-1) w f = f)
    (p : ℂ × ℂ) (hq : (slotTranslation c d).symm p ∈ smallSlotRegion c d)
    (hV : (slotTranslation c d).symm p ∈ V) :
    (smallSlotChart c d hfix).symm p =
      (stationaryRegionOSpaceChart V hfixV).symm ((slotTranslation c d).symm p) :=
  stationaryRegionOSpaceChart_symm_eq (smallSlotRegion c d) hfix V hfixV
    ((slotTranslation c d).symm p) (hfree _ hq).1 (hfree _ hq).2 hq hV

/-- The chosen collar at `y` is strictly outside the half-turn disc. -/
theorem seamOneFiber_two_lt_norm {f : ℂ} (hf : f ∈ seamOneFiber) : 2 < ‖f‖ := by
  have h : (3 : ℝ) ≤ ‖f‖ + ‖f - 3‖ := by
    simpa using norm_le_norm_add_norm_sub f (3 : ℂ)
  linarith [show ‖f - 3‖ < 1 / 4 from hf.2]

/-- The `1|4` slot also agrees exactly with the seam 4 collar. -/
theorem slotOneFourChart_symm_eq_seamFour (p : ℂ × ℂ)
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotOneFourChart.symm p = seamFourChart.symm ((slotTranslation 3 0).symm p) :=
  smallSlotChart_symm_eq_region 3 0 slotOneFour_fixed slotOneFour_free
    seamFourRegion seamFourRegion_fixed p (slotTranslation_symm_mem 3 0 hp)
    ⟨seamOneFiber_two_lt_norm (slotTranslation_symm_mem 3 0 hp).1,
      (slotTranslation_symm_mem 3 0 hp).2⟩

end ExoticS4.KnotBar
