import ExoticS4.Paper.Manifold.PolygonThreeTwoFive
import ExoticS4.Paper.Manifold.PrintedPolygonThreeInterface

/-!
# The truncated 2|4 and 2|5 interfaces in the printed exterior

The transverse arcs reach both incident collars at positive native height.
The interfaces leave compact subsets at the inner cap radius
(X l.658–669, 692–711, and Figure 3).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen Manifold ContDiff

namespace ExoticS4.KnotBar.PrintedFourBar

open BarAttachment BarPantsCollar ProductBar CableBar PolygonThree PolygonCap

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "cl" => Path.Homotopic.Quotient.mk
local notation "K" => roundedProductBarPiece
local notation "S₁₂" => barTwelveSeamPair
local notation "S₄₅" => barFortyFiveSeamPair.liftToAttachment S₁₂ H a b
local notation "S₀₃" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "e₁" => BarAttachment.attachment S₁₂ H a b
local notation "e₂" => BarAttachment.attachment S₄₅ K c d
local notation "e₃" => CableHandleAttachment.attachment H K a b c d taperedEndCollars
local notation "e₄" => BarAttachment.attachment S₀₃ J i j

/-- The original core embeds as an open subset of the printed exterior
(X l.658–669). -/
theorem printedCore_isOpenEmbedding : IsOpenEmbedding k :=
  ((isOpenEmbedding_core S₀₃ J i j).comp OpenGlue.isOpenEmbedding_inl).comp
    ((isOpenEmbedding_core S₄₅ K c d).comp (isOpenEmbedding_core S₁₂ H a b))

/-- The truncated arc in the printed exterior, oriented from seam 4
to seam 2 (X Figure 3). -/
def truncatedSlotTwoFourArc (u : Torus) (s : ℝ) (hs : 4 < s) :
    Path (k (seamFourCollar (truncationSeamFour u s hs)))
      (k (seamTwoCollar (truncationSeamTwo u s hs))) :=
  (PolygonThree.truncatedSlotTwoFourArc u s hs).map (k).continuous

/-- With both accesses in the original core, the truncated arc contributes
the identity to the based cap meridian word (X l.658–669 and l.732–735). -/
theorem truncatedSlotTwoFourArc_toLoop_eq_one
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (u : Torus) (s : ℝ) (hs : 4 < s)
    (α : Path (k oBase) (k (seamFourCollar (truncationSeamFour u s hs))))
    (β : Path (k oBase) (k (seamTwoCollar (truncationSeamTwo u s hs))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (truncatedSlotTwoFourArc H J a b c d i j u s hs) ▷ (cl β).symm) = 1 := by
  exact FourBarAttachment.coreConnector_reading_of_map_eq_one k
    (printedCore_isOpenEmbedding H J a b c d i j).isEmbedding oBase
    (map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃) α _ β hα
    (fun t ↦ mem_range_self (PolygonThree.truncatedSlotTwoFourArc u s hs t)) hβ

/-- The seam-4 endpoints of the positive-height truncation escape every
compact subset of the printed exterior as s tends to infinity
(X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFour_seamFour_tendsto_cocompact {ι : Type*} {l : Filter ι}
    (u : ι → Torus) (s : ι → ℝ) (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop) :
    Tendsto (fun n ↦ k (seamFourCollar (truncationSeamFour (u n) (s n) (hh n)))) l
      (cocompact Y) := by
  apply seamFour_tendsto_cocompact H J a b c d i j
  · simpa only [truncationSeamFour_norm, sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right l (-2) (Real.tendsto_exp_atTop.comp hs)
  · exact hs

/-- Divergence of the outward depth excludes every graph limit on the
inner circle, independently of the cap angle (X Figure 3 and l.692–711). -/
theorem truncation_inner_notMem_closure {P W : Type*} [TopologicalSpace W]
    (s : P → ℝ) (point : P → W) (cap : P → Cap)
    (escape : ∀ (l : Filter P), l.NeBot → Tendsto s l atTop → ∀ x, ¬ Tendsto point l (𝓝 x))
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + Real.exp (-s p)) / 2)
    (x : W) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p ↦ (point p, cap p)) := by
  let f (p : P) := (point p, cap p)
  let l := comap f (𝓝 (x, z))
  intro h
  have : l.NeBot := comap_neBot_iff.mpr fun U hU ↦ by
    obtain ⟨_, hm, p, rfl⟩ := mem_closure_iff_nhds.mp h U hU
    exact ⟨p, hm⟩
  have hf : Tendsto f l (𝓝 (x, z)) := tendsto_comap
  have hcont : Continuous (fun q : W × Cap ↦ ‖(q.2.2 : ℂ)‖) :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).norm
  have hn := hz ▸ hcont.continuousAt.tendsto.comp hf
  change Tendsto (fun p ↦ ‖((cap p).2 : ℂ)‖) l (𝓝 (1 / 2)) at hn
  have he : Tendsto (fun p ↦ Real.exp (-s p)) l (𝓝 0) := by
    have h := (hn.mul_const 2).sub_const 1
    rw [show (1 / 2 : ℝ) * 2 - 1 = 0 by norm_num] at h
    exact h.congr fun p ↦ by rw [hr]; ring
  have hs : Tendsto s l atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [he.eventually_lt_const (Real.exp_pos (-M))] with p hp
    exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hp)).le
  exact escape l inferInstance hs x (continuous_fst.continuousAt.tendsto.comp hf)

/-- The seam-4 endpoint portion of the attaching graph has no limit
over the inner cap circle, independently of the cap angles
(X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFour_seamFour_inner_notMem_closure
    (cap : Torus × Ioi (4 : ℝ) → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + Real.exp (-p.2.val)) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : Torus × Ioi (4 : ℝ) ↦
      (k (seamFourCollar (truncationSeamFour p.1 p.2.val p.2.property)), cap p)) := by
  let p (q : Torus × Ioi (4 : ℝ)) := truncationSeamFour q.1 q.2.val q.2.property
  refine truncation_inner_notMem_closure (P := Torus × Ioi (4 : ℝ)) (W := Y) (fun q ↦ q.2.val)
    (fun q ↦ k (seamFourCollar (p q))) cap ?_ hr x z hz
  intro l hl hs
  have hp : Tendsto (fun q ↦ ‖((p q).2.1 : ℂ)‖) l atTop := by
    simpa only [p, truncationSeamFour_norm, sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right l (-2) (Real.tendsto_exp_atTop.comp hs)
  exact seamFour_no_printed_limit H J a b c d i j p hp hs

/-- The truncated interface is injective in the printed quotient
(X l.658–669 and Figure 3). -/
theorem truncatedSlotTwoFourPoint_inj_in_printed {u v : Torus} {s r t w : ℝ}
    (hs : 4 < s) (hr : 4 < r)
    (h : k (truncatedSlotTwoFourPoint u s hs t) = k (truncatedSlotTwoFourPoint v r hr w)) :
    u = v ∧ s = r ∧ t = w :=
  truncatedSlotTwoFourPoint_inj hs hr ((printedCore_isOpenEmbedding H J a b c d i j).injective h)

private theorem truncatedOuterSlot_no_printed_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (hH : H.space.IsClosedRays) (f : ι → OSpace) (s : ι → ℝ) (hs : Tendsto s l atTop)
    (hcore : ∀ x, ¬ Tendsto f l (𝓝 x))
    (hOne : ∀ n, f n ∉ range seamOneCollar)
    (hTwo : ∀ n (p : Domain), f n = seamTwoCollar p → s n ≤ p.2.2)
    (hFour : ∀ n (p : Domain), f n = seamFourCollar p → s n ≤ p.2.2)
    (hFive : ∀ n (p : Domain), f n = seamFiveCollar p → s n ≤ p.2.2)
    (hCable : ∀ n, f n ∉ (CableBar.attachment taperedEndCollars).source)
    (hLast : ∀ n, f n ∉ barZeroThreeMarkedSeamPair.chart.target) :
    ∀ x, ¬ Tendsto (fun n ↦ k (f n)) l (𝓝 x) := by
  let f₁ (n : ι) := OpenGlue.inl e₁ (f n)
  let f₂ (n : ι) := OpenGlue.inl e₂ (f₁ n)
  let f₃ (n : ι) := OpenGlue.inl e₃ (f₂ n)
  have h₁ : ∀ z, ¬ Tendsto f₁ l (𝓝 z) := by
    apply FourBarAttachment.left_no_limit_on_overlap e₁ f hcore
    intro hm
    apply no_limit_of_eventually_in_closedRays H hH
    intro R _
    filter_upwards [hm, tendsto_atTop.mp hs R] with n hn hR
    rw [attachment_source, SeamPair.target_eq_range] at hn
    obtain ⟨p | p, hp⟩ := hn
    · exact (hOne n ⟨p, hp⟩).elim
    · rw [← hp, attachment_chart S₁₂ H a b (.inr p)]
      exact ⟨((H.space.boundary.pantsChart 1).symm p.2.1, p.2.2),
        hR.trans (hTwo n p hp.symm), rfl⟩
  have hj₁ := isOpenEmbedding_core S₁₂ H a b
  have h₂ : ∀ z, ¬ Tendsto f₂ l (𝓝 z) := by
    apply FourBarAttachment.left_no_limit_on_overlap e₂ f₁ h₁
    intro hm
    apply no_limit_of_eventually_in_closedRays K (fun R _ ↦ roundedEnd_isClosed_ray R)
    intro R _
    filter_upwards [hm, tendsto_atTop.mp hs R] with n hn hR
    rw [attachment_source, SeamPair.target_eq_range] at hn
    obtain ⟨p | p, hp⟩ := hn
    · rw [← hp, attachment_chart S₄₅ K c d (.inl p)]
      exact ⟨(((K).space.boundary.pantsChart 0).symm p.2.1, p.2.2),
        hR.trans (hFour n (barFortyFiveReverse p) (hj₁.injective hp).symm), rfl⟩
    · rw [← hp, attachment_chart S₄₅ K c d (.inr p)]
      exact ⟨(((K).space.boundary.pantsChart 1).symm p.2.1, p.2.2),
        hR.trans (hFive n p (hj₁.injective hp).symm), rfl⟩
  have hj₂ : IsOpenEmbedding (twoHandleCoreMap H K a b c d) :=
    (isOpenEmbedding_core S₄₅ K c d).comp hj₁
  have h₃ : ∀ z, ¬ Tendsto f₃ l (𝓝 z) := by
    apply FourBarAttachment.left_no_limit_on_overlap e₃ f₂ h₂
    intro hm
    obtain ⟨n, hn⟩ := hm.exists
    rw [CableHandleAttachment.attachment_source] at hn
    obtain ⟨x, hx, he⟩ := hn
    exact (hCable n (hj₂.injective he ▸ hx)).elim
  apply FourBarAttachment.left_no_limit_on_overlap e₄ f₃ h₃
  intro hm
  obtain ⟨n, hn⟩ := hm.exists
  rw [attachment_source, SeamPair.withPrintedSeamZero_target, SeamPair.target_eq_range] at hn
  obtain ⟨x, hx⟩ := hn
  let j₃ := CableHandleAttachment.coreMap H K a b c d taperedEndCollars
  change j₃ (barZeroThreeMarkedSeamPair.chart x) = j₃ (f n) at hx
  have hj₃ : IsOpenEmbedding j₃ := OpenGlue.isOpenEmbedding_inl.comp hj₂
  exact (hLast n (hj₃.injective hx ▸ barZeroThreeMarkedSeamPair.chart.map_source
    (barZeroThreeMarkedSeamPair.source.symm ▸ mem_univ x))).elim

/-- No family of points of the truncated 2|4 arc has a limit in the printed
exterior as the outward height increases. Both adjacent bar overlaps have
native heights at least the truncation height (X l.658–669 and 692–711). -/
theorem truncatedSlotTwoFour_no_printed_limit (hH : H.space.IsClosedRays)
    {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Torus) (s : ι → ℝ) (t : ι → I)
    (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop) :
    ∀ x, ¬ Tendsto (fun n ↦ k (truncatedSlotTwoFourPoint (u n) (s n) (hh n) (t n))) l (𝓝 x) := by
  let f (n : ι) := truncatedSlotTwoFourPoint (u n) (s n) (hh n) (t n)
  have hf (n : ι) : f n ∈ slotTwoFourChart.source :=
    slotTwoFourChart.map_target (truncatedPolar_mem_target (u n) (hh n) _)
  apply truncatedOuterSlot_no_printed_limit H J a b c d i j hH f s hs
    (truncatedSlotTwoFourPoint_no_core_limit u s (fun n ↦ t n) hh hs)
  · exact fun n ↦ disjoint_left.mp disjoint_slotTwoFourChart_seamOne (hf n)
  · exact fun n _ he ↦ (truncatedSlotTwoFourPoint_seamTwo_height _ _ _
      (t n).property.2 he).2
  · exact fun n _ he ↦ (truncatedSlotTwoFourPoint_seamFour_height _ _ _
      (t n).property.1 he).2
  · exact fun n p he ↦
      (disjoint_left.mp disjoint_slotTwoFourChart_seamFive (hf n) ⟨p, he.symm⟩).elim
  · exact fun n ↦ disjoint_left.mp disjoint_slotTwoFourChart_taperedCable (hf n)
  · exact fun n ↦ disjoint_left.mp disjoint_slotTwoFourChart_barZeroThree (hf n)

/-- The 2|5 arc has no limit in the printed exterior as the outward height
increases. This includes the parts of the arc in the two incident bar overlaps
(X l.658–669 and 692–711). -/
theorem truncatedSlotTwoFive_no_printed_limit (hH : H.space.IsClosedRays)
    {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Torus) (s : ι → ℝ) (t : ι → I)
    (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop) :
    ∀ x, ¬ Tendsto (fun n ↦ k (truncatedSlotTwoFivePoint (u n) (s n) (hh n) (t n))) l (𝓝 x) := by
  let f (n : ι) := truncatedSlotTwoFivePoint (u n) (s n) (hh n) (t n)
  have hf (n : ι) : f n ∈ slotTwoFiveChart.source :=
    truncatedSlotTwoFivePoint_mem_source (u n) (s n) (hh n) (t n)
  apply truncatedOuterSlot_no_printed_limit H J a b c d i j hH f s hs
    (truncatedSlotTwoFivePoint_no_core_limit u s (fun n ↦ t n) hh hs)
  · exact fun n ↦ disjoint_left.mp disjoint_slotTwoFiveChart_seamOne (hf n)
  · exact fun n _ he ↦ (truncatedSlotTwoFivePoint_seamTwo_height _ _ _ (t n).property.2 he).2
  · exact fun n p he ↦
      (disjoint_left.mp disjoint_slotTwoFiveChart_seamFour (hf n) ⟨p, he.symm⟩).elim
  · exact fun n _ he ↦ (truncatedSlotTwoFivePoint_seamFive_height _ _ _ (t n).property.1 he).2
  · exact fun n ↦ disjoint_left.mp disjoint_slotTwoFiveChart_taperedCable (hf n)
  · exact fun n ↦ disjoint_left.mp disjoint_slotTwoFiveChart_barZeroThree (hf n)

/-- The entire truncated interface leaves every compact subset of the
printed exterior at unbounded outward height (X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFour_tendsto_cocompact (hH : H.space.IsClosedRays)
    {ι : Type*} {l : Filter ι} (u : ι → Torus) (s : ι → ℝ) (t : ι → I)
    (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop) :
    Tendsto (fun n ↦ k (truncatedSlotTwoFourPoint (u n) (s n) (hh n) (t n))) l (cocompact Y) := by
  let f (n : ι) := k (truncatedSlotTwoFourPoint (u n) (s n) (hh n) (t n))
  intro U hU
  obtain ⟨C, hC, hCU⟩ := mem_cocompact.mp hU
  apply Filter.mem_of_superset _ (preimage_mono hCU)
  by_contra h
  have hf : ∃ᶠ n in l, f n ∈ C := h
  obtain ⟨x, _, hx⟩ := hC.exists_mapClusterPt_of_frequently hf
  let l' := comap f (𝓝 x) ⊓ l
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hx
  exact truncatedSlotTwoFour_no_printed_limit H J a b c d i j hH u s t hh
    (hs.mono_left inf_le_right) x (tendsto_comap.mono_left inf_le_left)

/-- At the inner cap radius no part of the truncated 2|4 interface has
a graph limit in the printed exterior, for every assignment of cap angles
(X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFour_inner_notMem_closure (hH : H.space.IsClosedRays)
    (cap : Torus × Ioi (4 : ℝ) × I → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + Real.exp (-p.2.1.val)) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : Torus × Ioi (4 : ℝ) × I ↦
      (k (truncatedSlotTwoFourPoint p.1 p.2.1.val p.2.1.property p.2.2), cap p)) := by
  refine truncation_inner_notMem_closure (P := Torus × Ioi (4 : ℝ) × I) (W := Y) (fun p ↦ p.2.1.val)
    (fun p ↦ k (truncatedSlotTwoFourPoint p.1 p.2.1.val p.2.1.property p.2.2)) cap ?_ hr x z hz
  intro l hl hs
  exact truncatedSlotTwoFour_no_printed_limit H J a b c d i j hH
    (ι := Torus × Ioi (4 : ℝ) × I) (l := l)
    Prod.fst (fun p ↦ p.2.1.val) (fun p ↦ p.2.2) (fun p ↦ p.2.1.property) hs

/-- The entire truncated 2|5 interface leaves every compact subset of the
printed exterior at unbounded outward height (X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFive_tendsto_cocompact (hH : H.space.IsClosedRays)
    {ι : Type*} {l : Filter ι} (u : ι → Torus) (s : ι → ℝ) (t : ι → I)
    (hh : ∀ n, 4 < s n) (hs : Tendsto s l atTop) :
    Tendsto (fun n ↦ k (truncatedSlotTwoFivePoint (u n) (s n) (hh n) (t n))) l (cocompact Y) := by
  let f (n : ι) := k (truncatedSlotTwoFivePoint (u n) (s n) (hh n) (t n))
  intro U hU
  obtain ⟨C, hC, hCU⟩ := mem_cocompact.mp hU
  apply Filter.mem_of_superset _ (preimage_mono hCU)
  by_contra h
  have hf : ∃ᶠ n in l, f n ∈ C := h
  obtain ⟨x, _, hx⟩ := hC.exists_mapClusterPt_of_frequently hf
  let l' := comap f (𝓝 x) ⊓ l
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hx
  exact truncatedSlotTwoFive_no_printed_limit H J a b c d i j hH u s t hh
    (hs.mono_left inf_le_right) x (tendsto_comap.mono_left inf_le_left)

/-- At the inner cap radius no part of the truncated 2|5 interface has
a graph limit in the printed exterior, for every assignment of cap angles
(X l.692–711 and Figure 3). -/
theorem truncatedSlotTwoFive_inner_notMem_closure (hH : H.space.IsClosedRays)
    (cap : Torus × Ioi (4 : ℝ) × I → Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = (1 + Real.exp (-p.2.1.val)) / 2)
    (x : Y) (z : Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : Torus × Ioi (4 : ℝ) × I ↦
      (k (truncatedSlotTwoFivePoint p.1 p.2.1.val p.2.1.property p.2.2), cap p)) := by
  refine truncation_inner_notMem_closure (P := Torus × Ioi (4 : ℝ) × I) (W := Y) (fun p ↦ p.2.1.val)
    (fun p ↦ k (truncatedSlotTwoFivePoint p.1 p.2.1.val p.2.1.property p.2.2)) cap ?_ hr x z hz
  intro l hl hs
  exact truncatedSlotTwoFive_no_printed_limit H J a b c d i j hH
    (ι := Torus × Ioi (4 : ℝ) × I) (l := l)
    Prod.fst (fun p ↦ p.2.1.val) (fun p ↦ p.2.2) (fun p ↦ p.2.1.property) hs

/-- The truncated 2|5 interface is injective in the printed quotient
(X l.658–669 and Figure 3). -/
theorem truncatedSlotTwoFivePoint_inj_in_printed {u v : Torus} {s r t w : ℝ}
    (hs : 4 < s) (hr : 4 < r)
    (h : k (truncatedSlotTwoFivePoint u s hs t) = k (truncatedSlotTwoFivePoint v r hr w)) :
    u = v ∧ s = r ∧ t = w :=
  truncatedSlotTwoFivePoint_inj hs hr ((printedCore_isOpenEmbedding H J a b c d i j).injective h)

/-- The truncated 2|4 and 2|5 interfaces remain disjoint in the actual
printed quotient (X Figure 3). -/
theorem truncatedSlotsTwoFourTwoFive_ne (u v : Torus) {s r : ℝ}
    (hs : 4 < s) (hr : 4 < r) (t w : ℝ) :
    k (truncatedSlotTwoFourPoint u s hs t) ≠ k (truncatedSlotTwoFivePoint v r hr w) := by
  intro he
  have h := (printedCore_isOpenEmbedding H J a b c d i j).injective he
  have h₀ : truncatedSlotTwoFourPoint u s hs t ∈ slotTwoFourChart.source :=
    slotTwoFourChart.map_target (truncatedPolar_mem_target u hs _)
  have h₁ := truncatedSlotTwoFivePoint_mem_source v r hr w
  exact disjoint_left.mp disjoint_slotTwoFourChart_slotTwoFiveChart h₀ (h.symm ▸ h₁)

/-- The truncated 2|5 arc in the printed exterior, oriented from seam 5
to seam 2 (X Figure 3). -/
def truncatedSlotTwoFiveArc (u : Torus) (s : ℝ) (hs : 4 < s) :
    Path (k (seamFiveCollar (truncationSeamFive u s hs)))
      (k (seamTwoCollar (truncationSeamTwoAtOne u s hs))) :=
  (PolygonThree.truncatedSlotTwoFiveArc u s hs).map (k).continuous

/-- With both accesses in the original core, the 2|5 arc contributes the
identity to the based cap meridian word (X l.658–669 and l.732–735). -/
theorem truncatedSlotTwoFiveArc_toLoop_eq_one
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0)
    (u : Torus) (s : ℝ) (hs : 4 < s)
    (α : Path (k oBase) (k (seamFiveCollar (truncationSeamFive u s hs))))
    (β : Path (k oBase) (k (seamTwoCollar (truncationSeamTwoAtOne u s hs))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (truncatedSlotTwoFiveArc H J a b c d i j u s hs) ▷ (cl β).symm) = 1 := by
  exact FourBarAttachment.coreConnector_reading_of_map_eq_one k
    (printedCore_isOpenEmbedding H J a b c d i j).isEmbedding oBase
    (map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃) α _ β hα
    (fun t ↦ mem_range_self (PolygonThree.truncatedSlotTwoFiveArc u s hs t)) hβ

end ExoticS4.KnotBar.PrintedFourBar
