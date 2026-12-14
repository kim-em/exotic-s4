import ExoticS4.Paper.Manifold.PolygonThreePhaseRealization
import ExoticS4.Paper.Manifold.PolygonThreeNativeStripEscape

/-!
# Smooth parametrizations of the two interface sectors of polygon 3

The logarithmic moduli have an explicit inverse to the truncated polar
map. Changing its torus phases by the two overlap corrections gives
smooth, injective sector parametrizations of the printed exterior with
disjoint images (X l.658–669 and l.692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PolygonThree

open PolygonCap PantsShear

attribute [local instance] finrank_real_complex_fact'

private abbrev phaseSectorModel :=
  ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
    (ModelWithCorners.prod (𝓡 1) (𝓡 1))

private abbrev complexPairModel := 𝓘(ℝ, ℂ × ℂ)

/-- The punctured-disk coordinate pairs with logarithmic depth greater than
four, common to both outer interfaces (X Figure 3). -/
def outerPolarTarget : Opens (ℂ × ℂ) :=
  ⟨{q | (q.1 ≠ 0 ∧ q.2 ≠ 0) ∧ 4 < truncationDepth q},
    truncationDepth_smooth.continuousOn.isOpen_inter_preimage
      ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const)) (isOpen_Ioi (a := (4 : ℝ)))⟩

private def polarRatio (q : ℂ × ℂ) : ℝ := Real.log ‖q.2‖ - Real.log ‖q.1‖

private theorem polarRatio_smooth :
    ContDiffOn ℝ ∞ polarRatio {q | q.1 ≠ 0 ∧ q.2 ≠ 0} := by
  intro q hq
  have h₁ : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ ↦ Real.log ‖z.1‖) q :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hq.1)).comp q
    (contDiff_fst.contDiffAt.norm ℝ hq.1)
  have h₂ : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ ↦ Real.log ‖z.2‖) q :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hq.2)).comp q
    (contDiff_snd.contDiffAt.norm ℝ hq.2)
  exact (h₂.sub h₁).contDiffWithinAt

private def polarEncode (p : SlotDepths × Torus) : outerPolarTarget :=
  ⟨truncatedPolar p.2 p.1.1.val p.1.2, by
    have h₁ := (truncatedPolar_norm_fst p.2 p.1.1.val p.1.2).symm ▸ Real.exp_pos _
    have h₂ := (truncatedPolar_norm_snd p.2 p.1.1.val p.1.2).symm ▸ Real.exp_pos _
    exact ⟨⟨norm_pos_iff.mp h₁, norm_pos_iff.mp h₂⟩,
      (truncationDepth_polar p.2 p.1.1.val p.1.2).symm ▸ p.1.1.property⟩⟩

private def polarDecode (q : outerPolarTarget) : SlotDepths × Torus :=
  ((⟨truncationDepth q.val, q.property.2⟩, polarRatio q.val),
    circlePhase q.val.1 q.property.1.1, circlePhase q.val.2 q.property.1.2)

private theorem polarEncode_polarDecode (q : outerPolarTarget) :
    polarEncode (polarDecode q) = q := by
  apply Subtype.ext
  have h₁ : 0 < ‖q.val.1‖ := norm_pos_iff.mpr q.property.1.1
  have h₂ : 0 < ‖q.val.2‖ := norm_pos_iff.mpr q.property.1.2
  let r := polarRatio q.val
  have he₁ : -truncationDepth q.val - logarithmicShift r = Real.log ‖q.val.1‖ := by
    unfold truncationDepth
    change -(-Real.log ‖q.val.1‖ - logarithmicShift r) - logarithmicShift r = _
    ring
  have he₂ : -truncationDepth q.val - logarithmicShift r + r = Real.log ‖q.val.2‖ := by
    rw [he₁]
    dsimp only [r, polarRatio]
    ring
  change (((Real.exp (-truncationDepth q.val - logarithmicShift r) : ℝ) : ℂ) * phase q.val.1,
    ((Real.exp (-truncationDepth q.val - logarithmicShift r + r) : ℝ) : ℂ) * phase q.val.2) = q.val
  rw [he₂, he₁, Real.exp_log h₁, Real.exp_log h₂]
  apply Prod.ext
  · change (‖q.val.1‖ : ℂ) * phase q.val.1 = q.val.1
    rw [phase, ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h₁.ne')]
  · change (‖q.val.2‖ : ℂ) * phase q.val.2 = q.val.2
    rw [phase, ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h₂.ne')]

private theorem polarDecode_polarEncode (p : SlotDepths × Torus) :
    polarDecode (polarEncode p) = p := by
  refine Prod.ext (Prod.ext (Subtype.ext (truncationDepth_polar _ _ _)) ?_) (Prod.ext ?_ ?_)
  · change polarRatio (truncatedPolar p.2 p.1.1.val p.1.2) = p.1.2
    rw [polarRatio, truncatedPolar_norm_fst, truncatedPolar_norm_snd, Real.log_exp,
      Real.log_exp, add_sub_cancel_left]
  · exact Circle.ext (phase_pos_mul (Real.exp_pos _) p.2.1)
  · exact Circle.ext (phase_pos_mul (Real.exp_pos _) p.2.2)

private theorem polarEncode_smooth :
    ContMDiff phaseSectorModel complexPairModel ∞ polarEncode := by
  intro p
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := outerPolarTarget) _ univ _).mp
  have hs : ContMDiff phaseSectorModel 𝓘(ℝ, ℝ) ∞ (fun q : SlotDepths × Torus ↦ q.1.1.val) :=
    contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_fst)
  have hv : ContMDiff phaseSectorModel 𝓘(ℝ, ℝ) ∞ (fun q : SlotDepths × Torus ↦ q.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have h := hs.neg.sub (contDiff_logarithmicShift.contMDiff.comp hv)
  have h₁ : ContMDiff phaseSectorModel 𝓘(ℝ, ℂ) ∞ (fun q : SlotDepths × Torus ↦ (q.2.1 : ℂ)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd)
  have h₂ : ContMDiff phaseSectorModel 𝓘(ℝ, ℂ) ∞ (fun q : SlotDepths × Torus ↦ (q.2.2 : ℂ)) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd)
  have hfst := (Complex.ofRealCLM.contDiff.contMDiff.comp
    (Real.contDiff_exp.contMDiff.comp h)).mul h₁
  have hsnd := (Complex.ofRealCLM.contDiff.contMDiff.comp
    (Real.contDiff_exp.contMDiff.comp (h.add hv))).mul h₂
  exact (hfst.prodMk_space hsnd) p

private theorem polarDecode_smooth : ContMDiff complexPairModel phaseSectorModel ∞ polarDecode := by
  have h := (truncationDepth_smooth.contMDiffOn.comp_contMDiff
    contMDiff_subtypeVal (fun q : outerPolarTarget ↦ q.property.1))
  have hs : ContMDiff complexPairModel 𝓘(ℝ, ℝ) ∞
      (fun q : outerPolarTarget ↦ (polarDecode q).1.1) := fun q ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := outwardDepth) _ univ _).mp (h q)
  have hr := polarRatio_smooth.contMDiffOn.comp_contMDiff
    contMDiff_subtypeVal (fun q : outerPolarTarget ↦ q.property.1)
  have h₁ : ContMDiff complexPairModel (𝓡 1) ∞
      (fun q : outerPolarTarget ↦ (polarDecode q).2.1) := by
    apply ContMDiff.codRestrict_sphere
    exact contDiffOn_phase.contMDiffOn.comp_contMDiff
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp contMDiff_subtypeVal)
      (fun q ↦ q.property.1.1)
  have h₂ : ContMDiff complexPairModel (𝓡 1) ∞
      (fun q : outerPolarTarget ↦ (polarDecode q).2.2) := by
    apply ContMDiff.codRestrict_sphere
    exact contDiffOn_phase.contMDiffOn.comp_contMDiff
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.comp contMDiff_subtypeVal)
      (fun q ↦ q.property.1.2)
  exact (hs.prodMk hr).prodMk (h₁.prodMk h₂)

/-- The two phases, logarithmic depth and logarithmic modulus ratio are
joint smooth coordinates, with smooth inverse (X Figure 3). -/
def outerPolarDiffeomorph :
    (SlotDepths × Torus) ≃ₘ⟮phaseSectorModel, complexPairModel⟯ outerPolarTarget where
  toFun := polarEncode
  invFun := polarDecode
  left_inv := polarDecode_polarEncode
  right_inv := polarEncode_polarDecode
  contMDiff_toFun := polarEncode_smooth
  contMDiff_invFun := polarDecode_smooth

private theorem outerPolar_mem_targets (q : outerPolarTarget) :
    q.val ∈ slotTwoFourChart.target ∧ q.val ∈ slotTwoFiveChart.target := by
  obtain ⟨p, rfl⟩ := outerPolarDiffeomorph.surjective q
  have h := truncatedPolar_mem_target p.2 p.1.1.property p.1.2
  exact ⟨h, slotTwoFiveChart_target.symm ▸ (slotTwoFourChart_target ▸ h)⟩

/-- An interface-sector parametrization in the core, using the cumulative
phase on 2|4 (X Figure 3). -/
def slotTwoFourSectorPoint (b d : ℤ) (p : SlotDepths × Torus) : OSpace :=
  slotTwoFourChart.symm (outerPolarDiffeomorph ((slotTwoFourReturnDiffeomorph b d).symm p)).val

/-- An interface-sector parametrization in the core, using the cumulative
phase on 2|5 (X Figure 3). -/
def slotTwoFiveSectorPoint (a b d : ℤ) (p : SlotDepths × Torus) : OSpace :=
  slotTwoFiveChart.symm (outerPolarDiffeomorph ((slotTwoFiveFrameDiffeomorph a b d).symm p)).val

private theorem slotSector_isOpenEmbedding (e : OpenPartialHomeomorph OSpace (ℂ × ℂ))
    (he : (outerPolarTarget : Set (ℂ × ℂ)) ⊆ e.target) :
    IsOpenEmbedding (fun q : outerPolarTarget ↦ e.symm q.val) :=
  e.symm.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion he (outerPolarTarget.isOpen.preimage continuous_subtypeVal))

/-- The corrected 2|4 sector is an open embedding (X Figure 3). -/
theorem slotTwoFourSectorPoint_isOpenEmbedding (b d : ℤ) :
    IsOpenEmbedding (slotTwoFourSectorPoint b d) :=
  (slotSector_isOpenEmbedding _ (fun q hq ↦ (outerPolar_mem_targets ⟨q, hq⟩).1)).comp
    (outerPolarDiffeomorph.toHomeomorph.isOpenEmbedding.comp
      (slotTwoFourReturnDiffeomorph b d).symm.toHomeomorph.isOpenEmbedding)

/-- The corrected 2|5 sector is an open embedding (X Figure 3). -/
theorem slotTwoFiveSectorPoint_isOpenEmbedding (a b d : ℤ) :
    IsOpenEmbedding (slotTwoFiveSectorPoint a b d) :=
  (slotSector_isOpenEmbedding _ (fun q hq ↦ (outerPolar_mem_targets ⟨q, hq⟩).2)).comp
    (outerPolarDiffeomorph.toHomeomorph.isOpenEmbedding.comp
      (slotTwoFiveFrameDiffeomorph a b d).symm.toHomeomorph.isOpenEmbedding)

/-- The 2|4 sector is smooth jointly in both phases, depth and the
transverse coordinate (X Figure 3). -/
theorem slotTwoFourSectorPoint_smooth (b d : ℤ) :
    ContMDiff phaseSectorModel complexPairModel ∞ (slotTwoFourSectorPoint b d) :=
  slotTwoFourChart_smooth.2.comp_contMDiff
    (contMDiff_subtypeVal.comp (outerPolarDiffeomorph.contMDiff.comp
      (slotTwoFourReturnDiffeomorph b d).symm.contMDiff))
    (fun _ ↦ (outerPolar_mem_targets _).1)

/-- The 2|5 sector is smooth jointly in both phases, depth and the
transverse coordinate (X Figure 3). -/
theorem slotTwoFiveSectorPoint_smooth (a b d : ℤ) :
    ContMDiff phaseSectorModel complexPairModel ∞ (slotTwoFiveSectorPoint a b d) :=
  slotTwoFiveChart_smooth.2.comp_contMDiff
    (contMDiff_subtypeVal.comp (outerPolarDiffeomorph.contMDiff.comp
      (slotTwoFiveFrameDiffeomorph a b d).symm.contMDiff))
    (fun _ ↦ (outerPolar_mem_targets _).2)

/-- The two corrected interface sectors have disjoint images in the core
(X Figure 3). -/
theorem slotSectorImages_disjoint (a b d e : ℤ) :
    Disjoint (range (slotTwoFourSectorPoint b d)) (range (slotTwoFiveSectorPoint a b e)) := by
  apply disjoint_left.mpr
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  have hp : slotTwoFourSectorPoint b d p ∈ slotTwoFourChart.source :=
    slotTwoFourChart.map_target (outerPolar_mem_targets _).1
  have hq : slotTwoFiveSectorPoint a b e q ∈ slotTwoFiveChart.source :=
    slotTwoFiveChart.map_target (outerPolar_mem_targets _).2
  exact disjoint_left.mp disjoint_slotTwoFourChart_slotTwoFiveChart hp (h ▸ hq)

/-- The 2|4 sector restricts to the original positive-height truncation
after expressing the phases in its cumulative frame (X Figure 3). -/
theorem slotTwoFourSectorPoint_truncation (b d : ℤ) (s : outwardDepth) (u : Torus) (t : ℝ) :
    slotTwoFourSectorPoint b d
        (slotTwoFourReturnDiffeomorph b d ((s, truncationLogRatio u s.val s.property t), u)) =
      truncatedSlotTwoFourPoint u s.val s.property t := by
  rw [slotTwoFourSectorPoint, Diffeomorph.symm_apply_apply]
  rfl

/-- The 2|5 sector restricts to the original positive-height truncation
after expressing the phases in its cumulative frame (X Figure 3). -/
theorem slotTwoFiveSectorPoint_truncation (a b d : ℤ) (s : outwardDepth) (u : Torus) (t : ℝ) :
    slotTwoFiveSectorPoint a b d
        (slotTwoFiveFrameDiffeomorph a b d
          ((s, truncationFiveTwoLogRatio u s.val s.property t), u)) =
      truncatedSlotTwoFivePoint u s.val s.property t := by
  rw [slotTwoFiveSectorPoint, Diffeomorph.symm_apply_apply]
  rfl

end ExoticS4.KnotBar.PolygonThree

namespace ExoticS4.KnotBar.PrintedFourBar

open PolygonThree PolygonCap

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "k" => PrintedFourBar.coreMap H J a b c d i j

/-- The corrected 2|4 sector embeds in the printed exterior (X Figure 3). -/
theorem slotTwoFourSector_isOpenEmbedding :
    IsOpenEmbedding (k ∘ slotTwoFourSectorPoint (b 1) (d 0)) :=
  (printedCore_isOpenEmbedding H J a b c d i j).comp (slotTwoFourSectorPoint_isOpenEmbedding _ _)

/-- The corrected 2|5 sector embeds in the printed exterior (X Figure 3). -/
theorem slotTwoFiveSector_isOpenEmbedding :
    IsOpenEmbedding (k ∘ slotTwoFiveSectorPoint (a 1) (b 1) (d 1)) :=
  (printedCore_isOpenEmbedding H J a b c d i j).comp (slotTwoFiveSectorPoint_isOpenEmbedding _ _ _)

/-- The corrected 2|4 sector is jointly smooth in the printed atlas (X Figure 3). -/
theorem slotTwoFourSector_smooth :
    letI := PrintedFourBar.chartedSpace H J a b c d i j
    ContMDiff phaseSectorModel (𝓡 4) ∞ (k ∘ slotTwoFourSectorPoint (b 1) (d 0)) := by
  let := PrintedFourBar.chartedSpace H J a b c d i j
  let := BarFourModel.coreChartedSpace
  have hs := BarFourModel.coreBridge.symm.contMDiff.comp (slotTwoFourSectorPoint_smooth (b 1) (d 0))
  apply (core_isLocalDiffeomorph H J a b c d i j).contMDiff.comp
  simpa only [BarFourModel.coreBridge, Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm,
    Function.id_comp] using hs

/-- The corrected 2|5 sector is jointly smooth in the printed atlas (X Figure 3). -/
theorem slotTwoFiveSector_smooth :
    letI := PrintedFourBar.chartedSpace H J a b c d i j
    ContMDiff phaseSectorModel (𝓡 4) ∞ (k ∘ slotTwoFiveSectorPoint (a 1) (b 1) (d 1)) := by
  let := PrintedFourBar.chartedSpace H J a b c d i j
  let := BarFourModel.coreChartedSpace
  have hs := BarFourModel.coreBridge.symm.contMDiff.comp
    (slotTwoFiveSectorPoint_smooth (a 1) (b 1) (d 1))
  apply (core_isLocalDiffeomorph H J a b c d i j).contMDiff.comp
  simpa only [BarFourModel.coreBridge, Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm,
    Function.id_comp] using hs

/-- The two corrected interface sectors remain disjoint in the printed
exterior (X Figure 3). -/
theorem slotSectors_disjoint :
    Disjoint (range (k ∘ slotTwoFourSectorPoint (b 1) (d 0)))
      (range (k ∘ slotTwoFiveSectorPoint (a 1) (b 1) (d 1))) := by
  apply Set.disjoint_range_iff.mpr
  intro p q hpq
  have he := (printedCore_isOpenEmbedding H J a b c d i j).injective hpq
  exact (Set.disjoint_range_iff.mp (slotSectorImages_disjoint _ _ _ _)) p q he

end ExoticS4.KnotBar.PrintedFourBar

namespace ExoticS4.KnotBar.PrintedFourBar

open PolygonThree PolygonCap BarPantsCollar ProductBar

local notation "M₄₅" => roundedProductBarPiece.space.boundary

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "k" => PrintedFourBar.coreMap H J a b c d i j

/-- Cutting the native self strip at height at most the outward depth
makes its intersection with 2|4 occur only at the seam-2 endpoint
(X Figure 3). -/
theorem truncatedSlotTwoFour_eq_selfStrip_only_at_endpoint
    (u : Torus) (s : outwardDepth) (t : unitInterval) (f : Circle) (q : Circle × ℝ)
    {r h : ℝ} (hh : h ≤ r)
    (hr : H.space.boundary.selfStripRadius 1 (q, h) = Real.exp (-r))
    (he : k (truncatedSlotTwoFourPoint u s.val s.property t) =
      rowThreeSelfStripPoint H J a b c d i j f q h) :
    r = s.val ∧ h = s.val ∧ (t : ℝ) = 1 := by
  obtain ⟨p, hp, _, hq, hpheight⟩ :=
    (core_eq_rowThreeSelfStripPoint_iff H J a b c d i j _ _ _ _).mp he
  obtain ⟨q', hq', hr'⟩ := selfStripRadius_slotTwoFour H u s.val s.property t p hp
  have hqq := (H.space.boundary.cuffCollar 1).isOpenEmbedding
    (H.space.boundary.cuffCollar_source 1) |>.injective (hq.trans hq'.symm)
  have hdepth : r = s.val := by
    rw [← hpheight, ← hqq, hr] at hr'
    exact neg_injective (Real.exp_injective hr')
  obtain ⟨h₁, h₂, h₃, _⟩ :=
    truncatedSlotTwoFourPoint_seamTwo_coordinates u s.val s.property t.property.2 hp
  have hheight : h = s.val := le_antisymm (hh.trans_eq hdepth) (h₃.trans_eq hpheight.symm)
  have hp' : p = truncationSeamTwo u s.val s.property :=
    Prod.ext h₁ (Prod.ext h₂ (hpheight.symm.trans hheight))
  have hhit := (hp.trans (congrArg seamTwoCollar hp')).trans
    (truncatedSlotTwoFourPoint_one u s.val s.property).symm
  exact ⟨hdepth, hheight, (truncatedSlotTwoFourPoint_inj s.property s.property hhit).2.2⟩

/-- Cutting the native self strip at height at most the outward depth
makes its intersection with 2|5 occur only at the seam-2 endpoint
(X Figure 3). -/
theorem truncatedSlotTwoFive_eq_selfStrip_only_at_endpoint
    (u : Torus) (s : outwardDepth) (t : unitInterval) (f : Circle) (q : Circle × ℝ)
    {r h : ℝ} (hh : h ≤ r)
    (hr : H.space.boundary.selfStripRadius 1 (q, h) = Real.exp (-r))
    (he : k (truncatedSlotTwoFivePoint u s.val s.property t) =
      rowThreeSelfStripPoint H J a b c d i j f q h) :
    r = s.val ∧ h = s.val ∧ (t : ℝ) = 1 := by
  obtain ⟨p, hp, _, hq, hpheight⟩ :=
    (core_eq_rowThreeSelfStripPoint_iff H J a b c d i j _ _ _ _).mp he
  obtain ⟨q', hq', hr'⟩ := selfStripRadius_slotTwoFive H u s.val s.property t p hp
  have hqq := (H.space.boundary.cuffCollar 1).isOpenEmbedding
    (H.space.boundary.cuffCollar_source 1) |>.injective (hq.trans hq'.symm)
  have hdepth : r = s.val := by
    rw [← hpheight, ← hqq, hr] at hr'
    exact neg_injective (Real.exp_injective hr')
  obtain ⟨h₁, h₂, h₃, _⟩ :=
    truncatedSlotTwoFivePoint_seamTwo_coordinates u s.val s.property t.property.2 hp
  have hheight : h = s.val := le_antisymm (hh.trans_eq hdepth) (h₃.trans_eq hpheight.symm)
  have hp' : p = truncationSeamTwoAtOne u s.val s.property :=
    Prod.ext h₁ (Prod.ext h₂ (hpheight.symm.trans hheight))
  have hhit := (hp.trans (congrArg seamTwoCollar hp')).trans
    (truncatedSlotTwoFivePoint_one u s.val s.property).symm
  exact ⟨hdepth, hheight, (truncatedSlotTwoFivePoint_inj s.property s.property hhit).2.2⟩

/-- With one cutoff for the two external sides, cutting the native strip at
height at most the outward depth makes both intersections with the truncated
interfaces occur only at their respective endpoints (X Figure 3). -/
theorem exists_truncatedSlots_eq_externalStrip_only_at_endpoints :
    ∃ S : ℝ, 4 ≤ S ∧
      (∀ (u : Torus) (s : outwardDepth) (t : unitInterval) (f : Circle) (q : Circle × ℝ)
        (r h : ℝ), S < s.val → h ≤ r → (M₄₅).externalStripRadius (q, h) = Real.exp (-r) →
        k (truncatedSlotTwoFourPoint u s.val s.property t) =
          rowThreeExternalStripPoint H J a b c d i j f q h →
        r = s.val ∧ h = s.val ∧ (t : ℝ) = 0) ∧
      (∀ (u : Torus) (s : outwardDepth) (t : unitInterval) (f : Circle) (q : Circle × ℝ)
        (r h : ℝ), S < s.val → h ≤ r → (M₄₅).externalStripRadius (q, h) = Real.exp (-r) →
        k (truncatedSlotTwoFivePoint u s.val s.property t) =
          rowThreeExternalStripPoint H J a b c d i j f q h →
        r = s.val ∧ h = s.val ∧ (t : ℝ) = 0) := by
  obtain ⟨S, hS, hFour, hFive⟩ := exists_externalStripRadius_slotTwoFour_and_slotTwoFive
  refine ⟨S, hS, ?_, ?_⟩
  · intro u s t f q r h hcut hh hr he
    obtain ⟨w, p, hp, _, hq, hpheight⟩ :=
      (core_eq_rowThreeExternalStripPoint_iff H J a b c d i j _ _ _ _).mp he
    fin_cases w
    · change truncatedSlotTwoFourPoint u s.val s.property t =
        seamFourCollar (barFortyFiveReverse p) at hp
      obtain ⟨q', hq', hr'⟩ := hFour u s.val s.property hcut t p hp
      have hqq := (M₄₅).cuffCollar 2 |>.isOpenEmbedding ((M₄₅).cuffCollar_source 2)
        |>.injective (hq.trans hq'.symm)
      have hdepth : r = s.val := by
        rw [← hpheight, ← hqq, hr] at hr'
        exact neg_injective (Real.exp_injective hr')
      obtain ⟨h₁, h₂, h₃, _⟩ :=
        truncatedSlotTwoFourPoint_seamFour_coordinates u s.val s.property t.property.1 hp
      have hheight : h = s.val := le_antisymm (hh.trans_eq hdepth) (h₃.trans_eq hpheight.symm)
      have hp' : barFortyFiveReverse p = truncationSeamFour u s.val s.property :=
        Prod.ext h₁ (Prod.ext h₂ (hpheight.symm.trans hheight))
      have hhit := (hp.trans (congrArg seamFourCollar hp')).trans
        (truncatedSlotTwoFourPoint_zero u s.val s.property).symm
      exact ⟨hdepth, hheight, (truncatedSlotTwoFourPoint_inj s.property s.property hhit).2.2⟩
    · change truncatedSlotTwoFourPoint u s.val s.property t = seamFiveCollar p at hp
      have hs : truncatedSlotTwoFourPoint u s.val s.property t ∈ slotTwoFourChart.source :=
        slotTwoFourChart.map_target (truncatedPolar_mem_target u s.property _)
      exact (disjoint_left.mp disjoint_slotTwoFourChart_seamFive hs ⟨p, hp.symm⟩).elim
  · intro u s t f q r h hcut hh hr he
    obtain ⟨w, p, hp, _, hq, hpheight⟩ :=
      (core_eq_rowThreeExternalStripPoint_iff H J a b c d i j _ _ _ _).mp he
    fin_cases w
    · change truncatedSlotTwoFivePoint u s.val s.property t =
        seamFourCollar (barFortyFiveReverse p) at hp
      exact (disjoint_left.mp disjoint_slotTwoFiveChart_seamFour
        (truncatedSlotTwoFivePoint_mem_source u s.val s.property t)
        ⟨barFortyFiveReverse p, hp.symm⟩).elim
    · change truncatedSlotTwoFivePoint u s.val s.property t = seamFiveCollar p at hp
      obtain ⟨q', hq', hr'⟩ := hFive u s.val s.property hcut t p hp
      have hqq := (M₄₅).cuffCollar 2 |>.isOpenEmbedding ((M₄₅).cuffCollar_source 2)
        |>.injective (hq.trans hq'.symm)
      have hdepth : r = s.val := by
        rw [← hpheight, ← hqq, hr] at hr'
        exact neg_injective (Real.exp_injective hr')
      obtain ⟨h₁, h₂, h₃, _⟩ :=
        truncatedSlotTwoFivePoint_seamFive_coordinates u s.val s.property t.property.1 hp
      have hheight : h = s.val := le_antisymm (hh.trans_eq hdepth) (h₃.trans_eq hpheight.symm)
      have hp' : p = truncationSeamFive u s.val s.property :=
        Prod.ext h₁ (Prod.ext h₂ (hpheight.symm.trans hheight))
      have hhit := (hp.trans (congrArg seamFiveCollar hp')).trans
        (truncatedSlotTwoFivePoint_zero u s.val s.property).symm
      exact ⟨hdepth, hheight, (truncatedSlotTwoFivePoint_inj s.property s.property hhit).2.2⟩

end ExoticS4.KnotBar.PrintedFourBar
