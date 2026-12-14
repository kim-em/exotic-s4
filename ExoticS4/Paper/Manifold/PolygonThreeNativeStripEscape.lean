import ExoticS4.Paper.Manifold.PrintedPolygonThreeTruncation
import ExoticS4.Paper.Manifold.PolygonThreeStripOverlap
import ExoticS4.Paper.Manifold.SeamFiveStripRadialEscape

/-!
# Escape along the self and external strips of polygon 3

At the inner cap radius the native height diverges. On each attaching
overlap the physical core point approaches a base puncture, and the
overlaps approaching the filled base miss the filling (X l.658–669, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace ExoticS4.KnotBar.PrintedFourBar

open BarAttachment BarPantsCollar ProductBar CableBar PolygonThree PolygonCap

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "K" => roundedProductBarPiece
local notation "M₄₅" => roundedProductBarPiece.space.boundary
local notation "S₁₂" => barTwelveSeamPair
local notation "S₄₅" => barFortyFiveSeamPair.liftToAttachment S₁₂ H a b
local notation "S₀₃" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "e₁" => BarAttachment.attachment S₁₂ H a b
local notation "e₂" => BarAttachment.attachment S₄₅ K c d
local notation "e₃" => CableHandleAttachment.attachment H K a b c d taperedEndCollars
local notation "e₄" => BarAttachment.attachment S₀₃ J i j

private def externalNativePoint (u : Circle) (q : Circle × ℝ) (h : ℝ) :
    roundedProductBarPiece.Bar :=
  (u, roundedProductBarPiece.space.collar ((M₄₅).cuffCollar 2 q, h))

/-- The actual external-strip point in the printed exterior, in its native
bar coordinates (X Figure 3). -/
def rowThreeExternalStripPoint (u : Circle) (q : Circle × ℝ) (h : ℝ) : Y :=
  OpenGlue.inl e₄ (OpenGlue.inl e₃ (OpenGlue.inr e₂ (externalNativePoint u q h)))

private theorem baseSeamRadius_le_inv (p : Domain) {f : ℂ} (hf : f ≠ 0)
    (hbound : ‖f‖ ≤ ‖(p.2.1 : ℂ)‖ + 4) :
    baseSeamRadius p.2.1 p.2.2 ≤ ‖f‖⁻¹ := by
  let r := ‖(p.2.1 : ℂ)‖
  have hP := pantsTaper_pos p.2.1.property
  have hPr : pantsTaper p.2.1 * r ^ 2 ≤ 1 := pantsTaper_mul_norm_sq_le_one _
  have hmul : pantsTaper p.2.1 * ‖f‖ ≤ 64 := by
    refine (mul_le_mul_of_nonneg_left hbound hP.le).trans ?_
    change pantsTaper p.2.1 * (r + 4) ≤ 64
    by_cases hr : r ≤ 8
    · exact (mul_le_mul_of_nonneg_right (pantsTaper_lt_one p.2.1).le
        (by positivity : 0 ≤ r + 4)).trans (by linarith)
    · exact (mul_le_mul_of_nonneg_left (by
        nlinarith [mul_nonneg (show 0 ≤ r - 8 by linarith) (show 0 ≤ r by positivity)]) hP.le).trans
          (hPr.trans (by norm_num))
  refine (baseSeamRadius_lt_bound p.2.1.property p.2.2).le.trans ?_
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hf)]
  linarith only [hmul]

private theorem baseDist_barFortyFive (p : Parameters) :
    min ‖filledBase (barFortyFiveSeamPair.chart p)‖
      ‖filledBase (barFortyFiveSeamPair.chart p) - 1‖ ≤
      Sum.elim (fun d : Domain ↦ (‖(d.2.1 : ℂ)‖ + 2)⁻¹)
        (fun d : Domain ↦ ‖seamFiveFiberMap d.2.1‖⁻¹) p := by
  rcases p with p | p
  · let q := barFortyFiveReverse p
    have hq := filledBase_stationary_symm _ _ (seamFourImage_subset_target (seamFourCoord_mem q))
    change filledBase (seamFourChart.symm (seamFourCoord q)) = _ at hq
    rw [← seamFourParam_apply] at hq
    change filledBase (seamFourCollar q) = _ at hq
    rw [seamFourParam_apply] at hq
    change min ‖filledBase (seamFourCollar q)‖ ‖filledBase (seamFourCollar q) - 1‖ ≤ _
    refine (min_le_left _ _).trans ?_
    rw [hq, show ‖(seamFourCoord q).2‖ = baseSeamRadius q.2.1 q.2.2 by
      simp [seamFourCoord, Real.norm_of_nonneg (baseSeamRadius_pos q.2.1.property _).le]]
    have hf : ‖outerFiberMap (q.2.1 : ℂ)‖ = ‖(p.2.1 : ℂ)‖ + 2 := by
      rw [norm_outerFiberMap q.2.1.property.1]
      change ‖star (p.2.1 : ℂ)‖ + 2 = _
      rw [norm_star]
    change baseSeamRadius q.2.1 q.2.2 ≤ (‖(p.2.1 : ℂ)‖ + 2)⁻¹
    rw [← hf]
    exact baseSeamRadius_le_inv q (norm_pos_iff.mp (by rw [hf]; positivity))
      (by rw [norm_outerFiberMap q.2.1.property.1]; linarith)
  · have hp := filledBase_stationary_symm _ _ (seamFiveImage_subset_target (seamFiveCoord_mem p))
    change filledBase (seamFiveChart.symm (seamFiveCoord p)) = _ at hp
    rw [← seamFiveParam_apply] at hp
    change filledBase (seamFiveCollar p) = _ at hp
    rw [seamFiveParam_apply] at hp
    change min ‖filledBase (seamFiveCollar p)‖ ‖filledBase (seamFiveCollar p) - 1‖ ≤ _
    refine (min_le_right _ _).trans ?_
    rw [hp, show ‖(seamFiveCoord p).2 - 1‖ = baseSeamRadius p.2.1 p.2.2 by
      simp [seamFiveCoord, Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property _).le]]
    have hb : ‖seamFiveFiberMap (p.2.1 : ℂ)‖ ≤ ‖(p.2.1 : ℂ)‖ + 4 := by
      have hb := norm_sub_le (2 : ℂ) (outerFiberMap p.2.1)
      rw [norm_outerFiberMap p.2.1.property.1, show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
      exact hb.trans (by linarith)
    have hf : seamFiveFiberMap (p.2.1 : ℂ) ≠ 0 := by
      intro he
      have h := (seamFiveFiberMap_mem p.2.1.property).2
      rw [he, zero_sub, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
      exact lt_irrefl _ h
    exact baseSeamRadius_le_inv p hf hb

private theorem externalModulus_of_native_eq (u : Circle) (q : Circle × ℝ) (h : ℝ)
    (p : Parameters) (he : paired K c d p = externalNativePoint u q h) :
    (M₄₅).externalCuffPunctureModulus q =
      Sum.elim (fun d : Domain ↦ (‖(d.2.1 : ℂ)‖ + 2)⁻¹)
        (fun d : Domain ↦ ‖seamFiveFiberMap d.2.1‖⁻¹) p := by
  rcases p with p | p
  · have he' := congrArg Prod.snd he
    change roundedProductBarPiece.space.collar (((M₄₅).pantsChart 0).symm p.2.1, p.2.2) =
      roundedProductBarPiece.space.collar ((M₄₅).cuffCollar 2 q, h) at he'
    have hl := roundedProductBarPiece.space.collar.injOn
      (roundedProductBarPiece.space.collar_source.symm ▸ mem_univ _)
      (roundedProductBarPiece.space.collar_source.symm ▸ mem_univ _) he'
    exact (M₄₅).externalCuffPunctureModulus_of_first p.2.1.property (congrArg Prod.fst hl).symm
  · have he' := congrArg Prod.snd he
    change roundedProductBarPiece.space.collar (((M₄₅).pantsChart 1).symm p.2.1, p.2.2) =
      roundedProductBarPiece.space.collar ((M₄₅).cuffCollar 2 q, h) at he'
    have hl := roundedProductBarPiece.space.collar.injOn
      (roundedProductBarPiece.space.collar_source.symm ▸ mem_univ _)
      (roundedProductBarPiece.space.collar_source.symm ▸ mem_univ _) he'
    exact (M₄₅).externalCuffPunctureModulus_of_second p.2.1.property (congrArg Prod.fst hl).symm

private theorem core_no_limit_of_base_punctures {ι : Type*} {l : Filter ι} [NeBot l]
    (f : ι → OSpace)
    (hz : Tendsto (fun n ↦ min ‖filledBase (f n)‖ ‖filledBase (f n) - 1‖) l (𝓝 0))
    (hf : ∀ n, (1 : ℝ) / 2 < ‖filledBase (f n)‖ → f n ∉ range (OpenGlue.inr fillGlue))
    (x : OSpace) (hx : Tendsto f l (𝓝 x)) : False := by
  let g (x : OSpace) := min ‖filledBase x‖ ‖filledBase x - 1‖
  have hg : Continuous g := filledBase.continuous.norm.min
    ((filledBase.continuous.sub continuous_const).norm)
  have he : g x = 0 := tendsto_nhds_unique (hg.continuousAt.tendsto.comp hx) hz
  have h1 : filledBase x = 1 := by
    rcases min_choice ‖filledBase x‖ ‖filledBase x - 1‖ with hm | hm
    · exact (filledBase_ne_zero x (norm_eq_zero.mp (hm.symm.trans he))).elim
    · exact sub_eq_zero.mp (norm_eq_zero.mp (hm.symm.trans he))
  have hnear : ∀ᶠ n in l, (1 : ℝ) / 2 < ‖filledBase (f n)‖ := by
    have ht := filledBase.continuous.norm.continuousAt.tendsto.comp hx
    rw [show ‖filledBase x‖ = 1 by rw [h1, norm_one]] at ht
    exact ht.eventually_const_lt (by norm_num)
  have hb : Tendsto (fun n ↦ filledBase (f n)) l (𝓝 1) :=
    h1 ▸ filledBase.continuous.continuousAt.tendsto.comp hx
  exact no_limit_at_missing_base_one f (hnear.mono hf) hb x hx

private theorem externalNativeCore_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Circle) (q : ι → Circle × ℝ) (h : ι → ℝ) (p : ι → Parameters)
    (hp : ∀ᶠ n in l, paired K c d (p n) = externalNativePoint (u n) (q n) (h n))
    (hr : Tendsto (fun n ↦ (M₄₅).externalCuffPunctureModulus (q n)) l (𝓝 0))
    (x : OSpace) (hx : Tendsto (fun n ↦ barFortyFiveSeamPair.chart (p n)) l (𝓝 x)) : False := by
  apply core_no_limit_of_base_punctures _ _ _ x hx
  · exact squeeze_zero' (.of_forall fun _ ↦ le_min (norm_nonneg _) (norm_nonneg _))
      (hp.mono fun n hn ↦ (externalModulus_of_native_eq c d _ _ _ _ hn).symm ▸
        baseDist_barFortyFive (p n)) hr
  · intro n hn
    rcases hpn : p n with d | d
    · rw [hpn] at hn
      change (1 : ℝ) / 2 < ‖filledBase (seamFourCollar (barFortyFiveReverse d))‖ at hn
      exact (by linarith [seamFourCollar_base_bound (barFortyFiveReverse d)] : False).elim
    · change seamFiveCollar d ∉ _
      have ht := seamFiveChart_symm_notMem_fill _
        (seamFiveImage_subset_target (seamFiveCoord_mem d))
      rw [← seamFiveParam_apply] at ht
      exact ht

/-- The external strip escapes in the full printed exterior at the inner
cap radius, uniformly in both circle coordinates (X l.692–711). -/
theorem rowThreeExternalStrip_no_printed_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Circle) (q : ι → Circle × ℝ) (h : ι → ℝ)
    (hr : Tendsto (fun n ↦ (M₄₅).externalStripRadius (q n, h n)) l (𝓝 0)) :
    ∀ x, ¬ Tendsto (fun n ↦ rowThreeExternalStripPoint H J a b c d i j
      (u n) (q n) (h n)) l (𝓝 x) := by
  let f (n : ι) := externalNativePoint (u n) (q n) (h n)
  let f₂ (n : ι) := OpenGlue.inr e₂ (f n)
  let f₃ (n : ι) := OpenGlue.inl e₃ (f₂ n)
  have hh := tendsto_atTop_of_stripRadius_tendsto_zero h _ hr
  have hp := tendsto_puncture_of_stripRadius_tendsto_zero h _
    (fun n ↦ (M₄₅).externalCuffPunctureModulus_nonneg (q n)) hr
  have h₂ : ∀ x, ¬ Tendsto f₂ l (𝓝 x) := by
    intro x hx
    obtain ⟨z | z, rfl⟩ := OpenGlue.mk_surjective x
    · have him := hx (OpenGlue.isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self z))
      have hex : ∀ᶠ n in l, ∃ p : Parameters, paired K c d p = f n := by
        filter_upwards [him] with n ⟨x, he⟩
        obtain ⟨p, _, hq⟩ := (core_eq_bar_iff S₄₅ K c d x (f n)).mp he
        exact ⟨p, hq⟩
      obtain ⟨p, hp'⟩ := FourBarAttachment.eventually_select hex
      have ho : Tendsto (fun n ↦ (S₄₅).chart (p n)) l (𝓝 z) := by
        apply (OpenGlue.isOpenEmbedding_inl (e := e₂)).isEmbedding.tendsto_nhds_iff.mpr
        exact hx.congr' (hp'.mono fun n hn ↦ ((core_eq_bar_iff S₄₅ K c d _ _).mpr
          ⟨p n, rfl, hn⟩).symm)
      apply FourBarAttachment.left_no_limit_on_overlap e₁
        (fun n ↦ barFortyFiveSeamPair.chart (p n)) _ _ z ho
      · exact fun x hx' ↦ externalNativeCore_no_limit c d u q h p hp' hp x hx'
      · intro hm
        obtain ⟨n, hn⟩ := hm.exists
        rw [attachment_source, SeamPair.target_eq_range] at hn
        exact (disjoint_left.mp disjoint_barTwelve_barFortyFive hn (mem_range_self _)).elim
    · refine no_limit_of_eventually_in_closedRays (l := l) K
        (fun R _ ↦ roundedEnd_isClosed_ray R) f ?_ z ?_
      · intro R _
        filter_upwards [tendsto_atTop.mp hh R] with n hn
        exact ⟨((M₄₅).cuffCollar 2 (q n), h n), hn, rfl⟩
      · exact (OpenGlue.isOpenEmbedding_inr (e := e₂)).isEmbedding.tendsto_nhds_iff.mpr hx
  have hmem {x : OSpace} {n : ι} (he : twoHandleCoreMap H K a b c d x = f₂ n) :
      x ∈ barFortyFiveSeamPair.chart.target := by
    obtain ⟨p, hp', _⟩ := (core_eq_bar_iff S₄₅ K c d _ _).mp he
    have hq := (isOpenEmbedding_core S₁₂ H a b).injective hp'
    rw [← hq, SeamPair.target_eq_range]
    exact mem_range_self p
  have h₃ : ∀ x, ¬ Tendsto f₃ l (𝓝 x) := by
    apply FourBarAttachment.left_no_limit_on_overlap e₃ f₂ h₂
    intro hm
    obtain ⟨n, hn⟩ := hm.exists
    rw [CableHandleAttachment.attachment_source] at hn
    obtain ⟨x, hx, he⟩ := hn
    exact (disjoint_left.mp CableHandleAttachment.disjoint_barFortyFive_taperedCable
      (hmem he) hx).elim
  apply FourBarAttachment.left_no_limit_on_overlap e₄ f₃ h₃
  intro hm
  obtain ⟨n, hn⟩ := hm.exists
  rw [attachment_source, SeamPair.withPrintedSeamZero_target, SeamPair.target_eq_range] at hn
  obtain ⟨x, hx⟩ := hn
  have he : twoHandleCoreMap H K a b c d (barZeroThreeMarkedSeamPair.chart x) = f₂ n :=
    OpenGlue.inl_injective hx
  exact (disjoint_left.mp FourBarAttachment.disjoint_barFortyFive_barZeroThree
    (hmem he) (barZeroThreeMarkedSeamPair.chart.map_source
      (barZeroThreeMarkedSeamPair.source.symm ▸ mem_univ x))).elim

private def selfNativePoint (u : Circle) (q : Circle × ℝ) (h : ℝ) : H.Bar :=
  (u, H.space.collar (H.space.boundary.cuffCollar 1 q, h))

/-- The actual self-strip point in the printed exterior, in its native
bar-12 coordinates (X Figure 3). -/
def rowThreeSelfStripPoint (u : Circle) (q : Circle × ℝ) (h : ℝ) : Y :=
  OpenGlue.inl e₄ (OpenGlue.inl e₃ (OpenGlue.inl e₂ (OpenGlue.inr e₁ (selfNativePoint H u q h))))

private theorem selfNativeParameter (u : Circle) (q : Circle × ℝ) (h : ℝ)
    (p : Parameters) (he : paired H a b p = selfNativePoint H u q h) :
    ∃ d : Domain, p = .inr d ∧ H.space.boundary.cuffCollar 1 q =
      (H.space.boundary.pantsChart 1).symm d.2.1 := by
  let M := H.space.boundary
  rcases p with p | p
  · have he' := congrArg Prod.snd he
    change H.space.collar ((M.pantsChart 0).symm p.2.1, p.2.2) =
      H.space.collar (M.cuffCollar 1 q, h) at he'
    have hl := H.space.collar.injOn (H.space.collar_source.symm ▸ mem_univ _)
      (H.space.collar_source.symm ▸ mem_univ _) he'
    have heq : (M.pantsChart 0).symm p.2.1 = M.cuffCollar 1 q :=
      congrArg Prod.fst hl
    have h₀ : M.cuffCollar 1 q ∈ (M.torusRegion 0 : Set M.carrier) := by
      rw [← heq, M.torusRegion_eq]
      exact Or.inl ((M.pantsChart 0).map_target (M.pants_target 0 ▸ p.2.1.property))
    have h₁ : M.cuffCollar 1 q ∈ (M.torusRegion 1 : Set M.carrier) := by
      rw [M.torusRegion_eq]
      rcases eq_or_ne q.2 0 with hq | hq
      · exact Or.inr ⟨q.1, (M.cuffCollar_zero 1 q.1).symm.trans
          (congrArg (M.cuffCollar 1) (Prod.ext rfl hq.symm))⟩
      · exact Or.inl (M.selfCollar_mem_pants 1 q.1 q.2 hq)
    exact (disjoint_left.mp M.disjoint_torusRegions h₀ h₁).elim
  · have he' := congrArg Prod.snd he
    change H.space.collar ((M.pantsChart 1).symm p.2.1, p.2.2) =
      H.space.collar (M.cuffCollar 1 q, h) at he'
    have hl := H.space.collar.injOn (H.space.collar_source.symm ▸ mem_univ _)
      (H.space.collar_source.symm ▸ mem_univ _) he'
    exact ⟨p, rfl, (congrArg Prod.fst hl).symm⟩

private theorem seamTwoBase (d : Domain) : filledBase (seamTwoCollar d) = d.2.1 := by
  have hq := seamTwoCoord_mem d
  have hb := filledBase_stationary_symm _ _ (mem_region_target_two hq)
  change filledBase ((stationaryRegionOSpaceChart _ _).symm (seamTwoCoord d)) = _
    at hb
  rw [← seamTwoChart_symm_eq_region _ hq, ← seamTwoParam_apply] at hb
  exact hb

private theorem seamTwo_misses_fill (d : Domain) :
    seamTwoCollar d ∉ range (OpenGlue.inr fillGlue) := by
  rintro ⟨p, hp⟩
  have hq := seamTwoCoord_mem d
  have he : seamSevenWeightedChart.symm p.val = seamTwoChart.symm (seamTwoCoord d) := by
    rw [seamSevenWeightedChart_symm_fill, hp, ← seamTwoParam_apply]
    rfl
  rw [seamTwoChart_symm_eq_region _ hq] at he
  have hs := (seamSevenWeightedChart_stationary_coordinates _ _
    (fillBlock_mem_seamSevenWeightedChart_target p) (mem_region_target_two hq) he).2
  rw [seamSevenProductChart_target] at hs
  have ht := outerSlotFiber_fullTwist_norm
    ((by norm_num : (8 : ℝ) < 16).trans (seamTwoImage_norm_gt hq))
  linarith [hs.1.2]

private theorem selfNativeCore_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (q : ι → Circle × ℝ) (d : ι → Domain)
    (hq : ∀ n, (q n).2 ∈ Ioo (-1 : ℝ) 1)
    (hd : ∀ᶠ n in l, H.space.boundary.cuffCollar 1 (q n) =
      (H.space.boundary.pantsChart 1).symm (d n).2.1)
    (hr : Tendsto (fun n ↦ H.space.boundary.selfCuffPunctureModulus 1 (q n)) l (𝓝 0))
    (x : OSpace) (hx : Tendsto (fun n ↦ seamTwoCollar (d n)) l (𝓝 x)) : False := by
  let M := H.space.boundary
  apply core_no_limit_of_base_punctures _ _ (fun n _ ↦ seamTwo_misses_fill (d n)) x hx
  apply hr.congr'
  filter_upwards [hd] with n hn
  have ht : ((d n).2.1 : ℂ) ∈ (M.pantsChart 1).target :=
    (M.pants_target 1).symm ▸ (d n).2.1.property
  have hm : (q n).2 ≠ 0 := by
    intro hz
    have hc : M.cuffCollar 1 (q n) ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source :=
      Or.inr (hn.symm ▸ (M.pantsChart 1).map_target ht)
    rw [M.pants_complement] at hc
    apply hc
    exact mem_iUnion.mpr ⟨1, (q n).1, (M.cuffCollar_zero 1 _).symm.trans
      (congrArg (M.cuffCollar 1) (Prod.ext rfl hz.symm))⟩
  have he := M.selfCuffPunctureModulus_eq_min 1 (hq n) hm
  have hc : M.pantsChart 1 (M.cuffCollar (1 : Fin 2).castSucc (q n)) = (d n).2.1 := by
    change H.space.boundary.pantsChart 1 (H.space.boundary.cuffCollar 1 (q n)) = (d n).2.1
    rw [hn, (H.space.boundary.pantsChart 1).right_inv ht]
  rw [hc] at he
  simpa only [seamTwoBase] using he

private theorem selfStrip_no_threeBar_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (hH : H.space.IsClosedRays) (u : ι → Circle) (q : ι → Circle × ℝ) (h : ι → ℝ)
    (hq : ∀ n, (q n).2 ∈ Ioo (-1 : ℝ) 1)
    (hr : Tendsto (fun n ↦ H.space.boundary.selfStripRadius 1 (q n, h n)) l (𝓝 0)) :
    ∀ x, ¬ Tendsto (fun n ↦ OpenGlue.inl e₃ (OpenGlue.inl e₂
      (OpenGlue.inr e₁ (selfNativePoint H (u n) (q n) (h n))))) l (𝓝 x) := by
  let f (n : ι) := selfNativePoint H (u n) (q n) (h n)
  let f₁ (n : ι) := OpenGlue.inr e₁ (f n)
  let f₂ (n : ι) := OpenGlue.inl e₂ (f₁ n)
  have hh := tendsto_atTop_of_stripRadius_tendsto_zero h _ hr
  have hρ := tendsto_puncture_of_stripRadius_tendsto_zero h _
    (fun n ↦ H.space.boundary.selfCuffPunctureModulus_nonneg 1 (q n)) hr
  have hparam {x : OSpace} {n : ι} (he : OpenGlue.inl e₁ x = f₁ n) :
      ∃ d : Domain, x = seamTwoCollar d ∧ H.space.boundary.cuffCollar 1 (q n) =
        (H.space.boundary.pantsChart 1).symm d.2.1 := by
    obtain ⟨p, hp, hp'⟩ := (core_eq_bar_iff S₁₂ H a b _ _).mp he
    obtain ⟨d, rfl, hd⟩ := selfNativeParameter H a b (u n) (q n) (h n) p hp'
    exact ⟨d, hp.symm, hd⟩
  have h₁ : ∀ x, ¬ Tendsto f₁ l (𝓝 x) := by
    intro x hx
    obtain ⟨z | z, rfl⟩ := OpenGlue.mk_surjective x
    · have hm := hx (OpenGlue.isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self z))
      have hex : ∀ᶠ n in l, ∃ d : Domain,
          OpenGlue.inl e₁ (seamTwoCollar d) = f₁ n ∧ H.space.boundary.cuffCollar 1 (q n) =
            (H.space.boundary.pantsChart 1).symm d.2.1 := by
        filter_upwards [hm] with n ⟨x, he⟩
        obtain ⟨d, rfl, hd⟩ := hparam he
        exact ⟨d, he, hd⟩
      obtain ⟨d, hd⟩ := FourBarAttachment.eventually_select hex
      apply selfNativeCore_no_limit H q d hq (hd.mono fun _ hn ↦ hn.2) hρ z
      exact (OpenGlue.isOpenEmbedding_inl (e := e₁)).isEmbedding.tendsto_nhds_iff.mpr
        (hx.congr' (hd.mono fun _ hn ↦ hn.1.symm))
    · refine no_limit_of_eventually_in_closedRays (l := l) H hH f ?_ z ?_
      · intro R _
        filter_upwards [tendsto_atTop.mp hh R] with n hn
        exact ⟨(H.space.boundary.cuffCollar 1 (q n), h n), hn, rfl⟩
      · exact (OpenGlue.isOpenEmbedding_inr (e := e₁)).isEmbedding.tendsto_nhds_iff.mpr hx
  have h₁mem {x : OSpace} {n : ι} (he : OpenGlue.inl e₁ x = f₁ n) :
      x ∈ barTwelveSeamPair.chart.target := by
    obtain ⟨p, hp, _⟩ := (core_eq_bar_iff S₁₂ H a b _ _).mp he
    rw [← hp, SeamPair.target_eq_range]
    exact mem_range_self p
  have h₂ : ∀ x, ¬ Tendsto f₂ l (𝓝 x) := by
    apply FourBarAttachment.left_no_limit_on_overlap e₂ f₁ h₁
    intro hm
    obtain ⟨n, hn⟩ := hm.exists
    rw [attachment_source, SeamPair.target_eq_range] at hn
    obtain ⟨p, hp⟩ := hn
    have h₀ : barFortyFiveSeamPair.chart p ∈ (S₁₂).chart.target := h₁mem hp
    rw [SeamPair.target_eq_range] at h₀
    exact (disjoint_left.mp disjoint_barTwelve_barFortyFive h₀ (mem_range_self p)).elim
  apply FourBarAttachment.left_no_limit_on_overlap e₃ f₂ h₂
  intro hm
  obtain ⟨n, hn⟩ := hm.exists
  rw [CableHandleAttachment.attachment_source] at hn
  obtain ⟨x, hx, he⟩ := hn
  have he' : OpenGlue.inl e₁ x = f₁ n := OpenGlue.inl_injective he
  have hg : (x, CableBar.attachment taperedEndCollars x) ∈
      OpenGlue.graph (CableBar.attachment taperedEndCollars) := ⟨hx, rfl⟩
  rw [CableBar.attachment_graph] at hg
  rcases hg with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact (disjoint_left.mp disjoint_barTwelve_taperedLeft
      (h₁mem he') ⟨p, congrArg Prod.fst hp⟩).elim
  · obtain ⟨d, hd, _⟩ := hparam he'
    exact (disjoint_left.mp disjoint_taperedRightCollar_seamTwoCollar
      ⟨p, congrArg Prod.fst hp⟩ ⟨d, hd.symm⟩).elim

/-- The complete native self strip of row 3 escapes at the inner radius,
including its possible overlap with the final bar in the printed
exterior (X l.692–711). -/
theorem rowThreeSelfStrip_no_printed_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (hH : H.space.IsClosedRays) (u : ι → Circle) (q : ι → Circle × ℝ) (h : ι → ℝ)
    (hq : ∀ n, (q n).2 ∈ Ioo (-1 : ℝ) 1)
    (hr : Tendsto (fun n ↦ H.space.boundary.selfStripRadius 1 (q n, h n)) l (𝓝 0)) :
    ∀ x, ¬ Tendsto (fun n ↦ rowThreeSelfStripPoint H J a b c d i j (u n) (q n) (h n))
      l (𝓝 x) := by
  let f₁ (n : ι) := OpenGlue.inr e₁ (selfNativePoint H (u n) (q n) (h n))
  let f₂ (n : ι) := OpenGlue.inl e₂ (f₁ n)
  let f₃ (n : ι) := OpenGlue.inl e₃ (f₂ n)
  apply FourBarAttachment.left_no_limit_on_overlap e₄ f₃
    (selfStrip_no_threeBar_limit H a b c d hH u q h hq hr)
  intro hm
  obtain ⟨S, hS, hsub⟩ := FourBarAttachment.exists_isCompact_barTwelve_barZeroThree
  let k₃ := CableHandleAttachment.coreMap H K a b c d taperedEndCollars
  have hk₃ : Continuous k₃ := OpenGlue.isOpenEmbedding_inl.continuous.comp
    ((isOpenEmbedding_core S₄₅ K c d).continuous.comp (isOpenEmbedding_core S₁₂ H a b).continuous)
  have hmem : ∀ᶠ n in l, f₃ n ∈ k₃ '' S := by
    filter_upwards [hm] with n hn
    rw [attachment_source, SeamPair.withPrintedSeamZero_target, SeamPair.target_eq_range] at hn
    obtain ⟨p, hp⟩ := hn
    let x := barZeroThreeMarkedSeamPair.chart p
    have he : k₃ x = f₃ n := hp
    have he' : OpenGlue.inl e₁ x = f₁ n :=
      OpenGlue.inl_injective (e := e₂) (OpenGlue.inl_injective (e := e₃) he)
    obtain ⟨d, hd, _⟩ := (core_eq_bar_iff S₁₂ H a b _ _).mp he'
    refine ⟨x, hsub ⟨?_, ?_⟩, he⟩
    · rw [← hd, SeamPair.target_eq_range]
      exact mem_range_self d
    · exact barZeroThreeMarkedSeamPair.chart.map_source
        (barZeroThreeMarkedSeamPair.source.symm ▸ mem_univ p)
  obtain ⟨x, _, hx⟩ := (hS.image hk₃).exists_mapClusterPt_of_frequently hmem.frequently
  let l' := comap f₃ (𝓝 x) ⊓ l
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hx
  exact (selfStrip_no_threeBar_limit H a b c d hH u q h hq (hr.mono_left inf_le_right) x
    (tendsto_comap.mono_left inf_le_left)).elim

private theorem nativeCuff_isOpenEmbedding (B : KnotBarPiece) (r : Fin 3) :
    IsOpenEmbedding (fun p : Circle × ((Circle × ℝ) × ℝ) ↦
      (p.1, B.space.collar (B.space.boundary.cuffCollar r p.2.1, p.2.2))) := by
  have hf := (B.space.boundary.cuffCollar r).isOpenEmbedding (B.space.boundary.cuffCollar_source r)
  have hb := B.space.collar.isOpenEmbedding B.space.collar_source
  exact (IsOpenEmbedding.id (X := Circle)).prodMap
    (hb.comp (hf.prodMap (IsOpenEmbedding.id (X := ℝ))))

/-- The native external-strip coordinates embed in the printed quotient
(X Figure 3). -/
theorem rowThreeExternalStrip_isOpenEmbedding :
    IsOpenEmbedding (fun p : Circle × ((Circle × ℝ) × ℝ) ↦
      rowThreeExternalStripPoint H J a b c d i j p.1 p.2.1 p.2.2) :=
  (OpenGlue.isOpenEmbedding_inl (e := e₄)).comp
    ((OpenGlue.isOpenEmbedding_inl (e := e₃)).comp
      ((OpenGlue.isOpenEmbedding_inr (e := e₂)).comp (nativeCuff_isOpenEmbedding K 2)))

/-- The native self-strip coordinates embed in the printed quotient
(X Figure 3). -/
theorem rowThreeSelfStrip_isOpenEmbedding :
    IsOpenEmbedding (fun p : Circle × ((Circle × ℝ) × ℝ) ↦
      rowThreeSelfStripPoint H J a b c d i j p.1 p.2.1 p.2.2) :=
  (OpenGlue.isOpenEmbedding_inl (e := e₄)).comp
    ((OpenGlue.isOpenEmbedding_inl (e := e₃)).comp
      ((OpenGlue.isOpenEmbedding_inl (e := e₂)).comp
        ((OpenGlue.isOpenEmbedding_inr (e := e₁)).comp (nativeCuff_isOpenEmbedding H 1))))

/-- The two native strips of row 3 are disjoint in the printed exterior.
Any common point would lie in both of the disjoint attaching seam pairs
of bars 12 and 45 (X Figure 3). -/
theorem rowThreeNativeStrips_disjoint :
    Disjoint (range fun p : Circle × ((Circle × ℝ) × ℝ) ↦
      rowThreeSelfStripPoint H J a b c d i j p.1 p.2.1 p.2.2)
      (range fun p : Circle × ((Circle × ℝ) × ℝ) ↦
        rowThreeExternalStripPoint H J a b c d i j p.1 p.2.1 p.2.2) := by
  apply Set.disjoint_range_iff.mpr
  intro p q he
  have he' : OpenGlue.inl e₂ (OpenGlue.inr e₁ (selfNativePoint H p.1 p.2.1 p.2.2)) =
      OpenGlue.inr e₂ (externalNativePoint q.1 q.2.1 q.2.2) :=
    OpenGlue.inl_injective (e := e₃) (OpenGlue.inl_injective (e := e₄) he)
  obtain ⟨x, hx, _⟩ := (core_eq_bar_iff S₄₅ K c d _ _).mp he'
  have hx' : OpenGlue.inl e₁ (barFortyFiveSeamPair.chart x) =
      OpenGlue.inr e₁ (selfNativePoint H p.1 p.2.1 p.2.2) := hx
  obtain ⟨z, hz, _⟩ := (core_eq_bar_iff S₁₂ H a b _ _).mp hx'
  exact (disjoint_left.mp disjoint_barTwelve_barFortyFive)
    ⟨z, hz⟩ (mem_range_self x)

/-- A core point agrees with a native self-strip point precisely by the
seam-2 gluing equations, retaining the two circle parameters and native
normal height (X Figure 3). -/
theorem core_eq_rowThreeSelfStripPoint_iff (x : OSpace) (u : Circle) (q : Circle × ℝ) (h : ℝ) :
    coreMap H J a b c d i j x = rowThreeSelfStripPoint H J a b c d i j u q h ↔
      ∃ p : Domain, x = seamTwoCollar p ∧
        u = (shear (a 1) (b 1) p).1 ∧
        H.space.boundary.cuffCollar 1 q = (H.space.boundary.pantsChart 1).symm p.2.1 ∧
        h = p.2.2 := by
  change OpenGlue.inl e₄ (OpenGlue.inl e₃ (OpenGlue.inl e₂ (OpenGlue.inl e₁ x))) = _ ↔ _
  constructor
  · intro he
    have he' : OpenGlue.inl e₁ x = OpenGlue.inr e₁ (selfNativePoint H u q h) :=
      OpenGlue.inl_injective (e := e₂)
        (OpenGlue.inl_injective (e := e₃) (OpenGlue.inl_injective (e := e₄) he))
    obtain ⟨p, hp, hu⟩ := (core_eq_bar_iff S₁₂ H a b _ _).mp he'
    obtain ⟨p, rfl, hq⟩ := selfNativeParameter H a b u q h p hu
    have hu' := congrArg Prod.fst hu
    have hh' := congrArg Prod.snd hu
    change H.space.collar ((H.space.boundary.pantsChart 1).symm p.2.1, p.2.2) =
      H.space.collar (H.space.boundary.cuffCollar 1 q, h) at hh'
    have hl := (H.space.isOpenEmbedding_collar).injective hh'
    exact ⟨p, hp.symm, hu'.symm, hq, (congrArg Prod.snd hl).symm⟩
  · rintro ⟨p, hp, hu, hq, hh⟩
    have he : OpenGlue.inl e₁ x = OpenGlue.inr e₁ (selfNativePoint H u q h) := by
      apply (core_eq_bar_iff S₁₂ H a b _ _).mpr
      refine ⟨.inr p, hp.symm, Prod.ext hu.symm ?_⟩
      change H.space.collar ((H.space.boundary.pantsChart 1).symm p.2.1, p.2.2) =
        H.space.collar (H.space.boundary.cuffCollar 1 q, h)
      rw [hq, hh]
    exact congrArg (OpenGlue.inl e₄ ∘ OpenGlue.inl e₃ ∘ OpenGlue.inl e₂) he

/-- A core point agrees with a native external-strip point precisely by the
appropriate seam-4 or seam-5 gluing equation. Seam 4 takes its indicated
reversal before the shear (X Figure 3). -/
theorem core_eq_rowThreeExternalStripPoint_iff (x : OSpace) (u : Circle)
    (q : Circle × ℝ) (h : ℝ) :
    coreMap H J a b c d i j x = rowThreeExternalStripPoint H J a b c d i j u q h ↔
      ∃ (w : Fin 2) (p : Domain),
        x = (if w = 0 then seamFourCollar (barFortyFiveReverse p) else seamFiveCollar p) ∧
        u = (shear (c w) (d w) p).1 ∧ (M₄₅).cuffCollar 2 q = ((M₄₅).pantsChart w).symm p.2.1 ∧
        h = p.2.2 := by
  change OpenGlue.inl e₄ (OpenGlue.inl e₃ (OpenGlue.inl e₂ (OpenGlue.inl e₁ x))) = _ ↔ _
  constructor
  · intro he
    have he' : OpenGlue.inl e₂ (OpenGlue.inl e₁ x) =
        OpenGlue.inr e₂ (externalNativePoint u q h) :=
      OpenGlue.inl_injective (e := e₃) (OpenGlue.inl_injective (e := e₄) he)
    obtain ⟨p, hp, hu⟩ := (core_eq_bar_iff S₄₅ K c d _ _).mp he'
    have extract (w : Fin 2) (p : Domain) (hcollar : collar K w (c w) (d w) p =
        externalNativePoint u q h) :
        u = (shear (c w) (d w) p).1 ∧ (M₄₅).cuffCollar 2 q = ((M₄₅).pantsChart w).symm p.2.1 ∧
          h = p.2.2 := by
      have hh := congrArg Prod.snd hcollar
      change roundedProductBarPiece.space.collar (((M₄₅).pantsChart w).symm p.2.1, p.2.2) =
        roundedProductBarPiece.space.collar ((M₄₅).cuffCollar 2 q, h) at hh
      have hh' := roundedProductBarPiece.space.isOpenEmbedding_collar.injective hh
      exact ⟨(congrArg Prod.fst hcollar).symm, (congrArg Prod.fst hh').symm,
        (congrArg Prod.snd hh').symm⟩
    rcases p with p | p
    · exact ⟨0, p, (OpenGlue.inl_injective hp).symm, extract 0 p hu⟩
    · exact ⟨1, p, (OpenGlue.inl_injective hp).symm, extract 1 p hu⟩
  · rintro ⟨w, p, hp, hu, hq, hh⟩
    have hcollar : collar K w (c w) (d w) p = externalNativePoint u q h := by
      refine Prod.ext hu.symm ?_
      change roundedProductBarPiece.space.collar (((M₄₅).pantsChart w).symm p.2.1, p.2.2) =
        roundedProductBarPiece.space.collar ((M₄₅).cuffCollar 2 q, h)
      rw [hq, hh]
    have he : OpenGlue.inl e₂ (OpenGlue.inl e₁ x) =
        OpenGlue.inr e₂ (externalNativePoint u q h) := by
      apply (core_eq_bar_iff S₄₅ K c d _ _).mpr
      fin_cases w
      · exact ⟨.inl p, congrArg (OpenGlue.inl e₁) hp.symm, hcollar⟩
      · exact ⟨.inr p, congrArg (OpenGlue.inl e₁) hp.symm, hcollar⟩
    exact congrArg (OpenGlue.inl e₄ ∘ OpenGlue.inl e₃) he

private theorem strip_inner_notMem_closure {P W : Type*} [TopologicalSpace W]
    (r : P → ℝ) (f : P → W) (cap : P → Cap)
    (escape : ∀ (l : Filter P), l.NeBot → Tendsto r l (𝓝 0) → ∀ x, ¬ Tendsto f l (𝓝 x))
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + r p) / 2)
    (x : W) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p ↦ (f p, cap p)) := by
  let g (p : P) := (f p, cap p)
  let l := comap g (𝓝 (x, z))
  intro h
  have hl : l.NeBot := comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨_, hm, p, rfl⟩ := mem_closure_iff_nhds.mp h U hU
    exact ⟨p, hm⟩
  have hg : Tendsto g l (𝓝 (x, z)) := tendsto_comap
  have hcont : Continuous (fun a : W × Cap ↦ ‖(a.2.2 : ℂ)‖) :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).norm
  have hn := hz ▸ hcont.continuousAt.tendsto.comp hg
  change Tendsto (fun p ↦ ‖((cap p).2 : ℂ)‖) l (𝓝 (1 / 2)) at hn
  have hlim : Tendsto r l (𝓝 0) := by
    have ht := (hn.mul_const 2).sub_const 1
    rw [show (1 / 2 : ℝ) * 2 - 1 = 0 by norm_num] at ht
    exact ht.congr fun p ↦ by rw [hr]; ring
  exact escape l hl hlim x (continuous_fst.continuousAt.tendsto.comp hg)

/-- The bar-45 strip contributes no limit over the inner cap circle,
for any assignment of cap angles with the indicated radius
(X l.692–711 and Figure 3). -/
theorem rowThreeExternalStrip_inner_notMem_closure
    (cap : Circle × ((Circle × ℝ) × ℝ) → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + (M₄₅).externalStripRadius p.2) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : Circle × ((Circle × ℝ) × ℝ) ↦
      (rowThreeExternalStripPoint H J a b c d i j p.1 p.2.1 p.2.2, cap p)) := by
  refine strip_inner_notMem_closure (P := Circle × ((Circle × ℝ) × ℝ)) (W := Y)
    (fun p ↦ (M₄₅).externalStripRadius p.2)
    (fun p ↦ rowThreeExternalStripPoint H J a b c d i j p.1 p.2.1 p.2.2) cap ?_ hr x z hz
  intro l hl hh
  exact rowThreeExternalStrip_no_printed_limit H J a b c d i j (l := l)
    Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) hh

/-- The bar-12 strip contributes no limit over the inner cap circle,
for any assignment of cap angles with the indicated radius
(X l.692–711 and Figure 3). -/
theorem rowThreeSelfStrip_inner_notMem_closure (hH : H.space.IsClosedRays)
    (cap : {p : Circle × ((Circle × ℝ) × ℝ) // p.2.1.2 ∈ Ioo (-1 : ℝ) 1} → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + H.space.boundary.selfStripRadius 1 p.val.2) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : {p : Circle × ((Circle × ℝ) × ℝ) //
      p.2.1.2 ∈ Ioo (-1 : ℝ) 1} ↦
      (rowThreeSelfStripPoint H J a b c d i j p.val.1 p.val.2.1 p.val.2.2, cap p)) := by
  refine strip_inner_notMem_closure (P := {p : Circle × ((Circle × ℝ) × ℝ) //
    p.2.1.2 ∈ Ioo (-1 : ℝ) 1}) (W := Y) (fun p ↦ H.space.boundary.selfStripRadius 1 p.val.2)
    (fun p ↦ rowThreeSelfStripPoint H J a b c d i j p.val.1 p.val.2.1 p.val.2.2) cap ?_ hr x z hz
  intro l hl hh
  exact rowThreeSelfStrip_no_printed_limit H J a b c d i j hH (l := l)
    (fun p ↦ p.val.1) (fun p ↦ p.val.2.1) (fun p ↦ p.val.2.2) (fun p ↦ p.property) hh

end ExoticS4.KnotBar.PrintedFourBar
