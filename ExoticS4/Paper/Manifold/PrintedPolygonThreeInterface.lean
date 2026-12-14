import ExoticS4.Paper.Manifold.PolygonThreeOuterSlot
import ExoticS4.Paper.Manifold.PrintedFourBarManifold
import ExoticS4.Paper.Manifold.PrintedFourBarCore
import ExoticS4.Paper.Manifold.FourBarGeometricPassages
import ExoticS4.Paper.Manifold.FourBarNodeInteriorEscape
import ExoticS4.Paper.Manifold.PolygonCapClosure

/-!
# The 2|4 interface in the printed exterior

The path across the interface runs from the bar-45 overlap to the bar-12
overlap. Its based class in the printed four-bar exterior is trivial with
the same basing as the polygon words (X l.658–669, 692–709, and 844–855).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval OAI.AlgebraicTopology.VanKampen Manifold ContDiff

namespace ExoticS4.KnotBar.PrintedFourBar

open BarAttachment BarPantsCollar ProductBar CableBar PolygonThree PolygonCap

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "K" => roundedProductBarPiece
local notation "S₁₂" => barTwelveSeamPair
local notation "S₄₅" => barFortyFiveSeamPair.liftToAttachment S₁₂ H a b
local notation "S₀₃" => SeamPair.withPrintedSeamZero (FourBarAttachment.seamPair H a b c d)
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "F" => ContinuousMap.comp (BarAttachment.coreMap S₀₃ J i j)
  (CableHandleAttachment.handlesMap H K a b c d taperedEndCollars)
local notation "B₄₅" => ContinuousMap.comp F (barMap S₄₅ K c d)
local notation "cl" => Path.Homotopic.Quotient.mk

private theorem slotCore_openEmbedding : IsOpenEmbedding k :=
  ((isOpenEmbedding_core S₀₃ J i j).comp OpenGlue.isOpenEmbedding_inl).comp
    ((isOpenEmbedding_core S₄₅ K c d).comp (isOpenEmbedding_core S₁₂ H a b))

/-- The 2|4 parametrization is injective in the actual printed quotient
(X l.658–669 and Figure 3). -/
theorem slotTwoFourPoint_inj_in_printed {u v : Torus} {s t s' t' : ℝ}
    (hs : 4 * Real.log 1024 < s) (hs' : 4 * Real.log 1024 < s')
    (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) (ht' : t' ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (h : k (slotTwoFourPoint u s t) = k (slotTwoFourPoint v s' t')) :
    u = v ∧ s = s' ∧ t = t' := by
  have he := (slotCore_openEmbedding H J a b c d i j).injective h
  have hq := congrArg slotTwoFourChart he
  change slotTwoFourChart (slotTwoFourChart.symm (slotPolar u s t)) =
    slotTwoFourChart (slotTwoFourChart.symm (slotPolar v s' t')) at hq
  rw [slotTwoFourChart.right_inv (slotPolar_mem_target u hs ht),
    slotTwoFourChart.right_inv (slotPolar_mem_target v hs' ht')] at hq
  exact slotPolar_inj (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 1024)]) hq

/-- The arc across 2|4 as a path in the printed exterior, with the original
two phases fixed (X l.658–669 and Figure 3). -/
def slotTwoFourArc (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    Path (k (slotTwoFourPoint u s (1 / 4))) (k (slotTwoFourPoint u s (3 / 4))) :=
  (PolygonThree.slotTwoFourArc u hs).map (k).continuous

/-- The transverse parametrization of the interface is smooth in the printed atlas. -/
theorem slotTwoFourPoint_smooth_in_printed (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s) :
    letI := PrintedFourBar.chartedSpace H J a b c d i j
    ContMDiffOn 𝓘(ℝ) (𝓡 4) ∞ (fun t ↦ k (slotTwoFourPoint u s t))
      (Icc (1 / 4) (3 / 4)) := by
  let := PrintedFourBar.chartedSpace H J a b c d i j
  let := BarFourModel.coreChartedSpace
  have h := BarFourModel.coreBridge.symm.contMDiff.comp_contMDiffOn (slotTwoFourPoint_smooth u hs)
  apply (core_isLocalDiffeomorph H J a b c d i j).contMDiff.comp_contMDiffOn
  simpa only [BarFourModel.coreBridge, Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm,
    Function.id_comp] using h

/-- Under the shear identities, a traversal of 2|4 with both access paths
in the common original core contributes the identity to the based cap word. -/
theorem slotTwoFourArc_toLoop_eq_one (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1)
    (h₀₃ : i 1 + j 1 = 0) (u : Torus) {s : ℝ} (hs : 4 * Real.log 1024 < s)
    (α : Path (k oBase) (k (slotTwoFourPoint u s (1 / 4))))
    (β : Path (k oBase) (k (slotTwoFourPoint u s (3 / 4))))
    (hα : ∀ t, α t ∈ range k) (hβ : ∀ t, β t ∈ range k) :
    toLoop (cl α ▷ cl (slotTwoFourArc H J a b c d i j u hs) ▷ (cl β).symm) = 1 :=
  FourBarAttachment.coreConnector_reading_of_map_eq_one k
    (slotCore_openEmbedding H J a b c d i j).isEmbedding oBase
    (map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃) α _ β hα
    (fun t ↦ mem_range_self (PolygonThree.slotTwoFourArc u hs t)) hβ

private theorem seamFour_core_eq_bar (p : Domain) :
    k (seamFourCollar p) = B₄₅ (collar K 0 (c 0) (d 0) (barFortyFiveReverse p)) := by
  apply congrArg F
  refine (core_eq_bar_iff S₄₅ K c d _ _).mpr ⟨.inl (barFortyFiveReverse p), ?_, rfl⟩
  change BarAttachment.coreMap S₁₂ H a b (barFortyFiveFirstCollar (barFortyFiveReverse p)) = _
  rw [barFortyFiveFirstCollar_apply, barFortyFiveReverse_involutive p]

/-- One compact subset of the printed bar-45 image contains the seam-4
endpoints of all the fixed-fraction arcs, even as the slot radius tends to
one half (X Figure 3 and l.692–711). -/
theorem exists_compact_slotTwoFour_seamFour_endpoints :
    ∃ C : Set Y, IsCompact C ∧ ∀ (u : Torus) (s : ℝ), 4 * Real.log 1024 < s →
      k (slotTwoFourPoint u s (1 / 4)) ∈ C := by
  let C := B₄₅ '' ((univ : Set Circle) ×ˢ (K).space.core)
  refine ⟨C, (isCompact_univ.prod (K).space.compact_core).image (B₄₅).continuous, ?_⟩
  intro u s hs
  obtain ⟨p, hp, hcoords⟩ := slotTwoFourPoint_seamFour_coordinates u hs
  let q := barFortyFiveReverse p
  let x := ((K).space.boundary.pantsChart 0).symm (q.2.1 : ℂ)
  have hn : q.2.2 < 0 := slotTwoFourPoint_seamFour_height_neg u hs (p := p) hcoords
  rw [← hp, seamFour_core_eq_bar]
  refine ⟨collar K 0 (c 0) (d 0) q, ⟨trivial, ?_⟩, rfl⟩
  change (K).space.collar (x, q.2.2) ∈ (K).space.core
  have hm : (K).space.collar (x, q.2.2) ∈
      (K).space.core ∪ (K).space.collar '' {z | 0 ≤ z.2} :=
    (K).space.core_cover ▸ mem_univ _
  rcases hm with hm | ⟨z, hz, h⟩
  · exact hm
  · exact (hn.not_ge ((congrArg Prod.snd
      ((K).space.isOpenEmbedding_collar.injective h)) ▸ hz)).elim

/-- The seam-4 endpoints of the fixed-fraction arcs fail the inner-radius
escape condition in the actual printed exterior (X l.692–711). -/
theorem slotTwoFour_seamFour_not_tendsto_cocompact {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Torus) (s : ι → ℝ) (hs : Tendsto s l atTop) :
    ¬ Tendsto (fun n ↦ k (slotTwoFourPoint (u n) (s n) (1 / 4))) l (cocompact Y) := by
  obtain ⟨C, hC, hm⟩ := exists_compact_slotTwoFour_seamFour_endpoints H J a b c d i j
  intro h
  obtain ⟨n, hn, hnot⟩ := ((tendsto_atTop.mp hs (4 * Real.log 1024 + 1)).and
    (h (hC.compl_mem_cocompact))).exists
  exact hnot (hm _ _ (by linarith))

/-- Given a cap collar carrying the fixed-fraction seam-4 endpoints to their
slot radii, its attaching graph accumulates over the inner circle, regardless
of the cap angles assigned to the endpoints (X l.692–711). -/
theorem slotTwoFour_fixed_endpoints_not_isClosed_graph (E : Collar Y)
    (he : ∀ s : ℝ, 4 * Real.log 1024 < s →
      let x := k (slotTwoFourPoint (1, 1) s (1 / 4))
      x ∈ E.chart.source ∧ ‖((E.chart x).2 : ℂ)‖ =
        slotCapRadius (slotPolar (1, 1) s (1 / 4))) :
    ¬ IsClosed (OpenGlue.graph E.chart) := by
  obtain ⟨C, hC, hCmem⟩ := exists_compact_slotTwoFour_seamFour_endpoints H J a b c d i j
  let s (n : ℕ) := 4 * Real.log 1024 + 1 + (n : ℝ)
  have hs (n : ℕ) : 4 * Real.log 1024 < s n := by
    dsimp only [s]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let x (n : ℕ) := k (slotTwoFourPoint (1, 1) (s n) (1 / 4))
  let f (n : ℕ) : Y × Cap := (x n, E.chart (x n))
  have htop : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n ↦ ‖((f n).2.2 : ℂ)‖) atTop (𝓝 (1 / 2)) :=
    (slotCapRadius_tendsto (fun _ ↦ (1, 1)) s (fun _ ↦ 1 / 4) htop).congr
      (fun n ↦ (he (s n) (hs n)).2.symm)
  have hm : ∀ᶠ n in atTop, f n ∈ C ×ˢ capTruncation (3 / 4) :=
    (hr.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 3 / 4)).mono
      (fun n hn ↦ ⟨hCmem _ _ (hs n), hn.le⟩)
  have hcompact := hC.prod (isCompact_capTruncation (r := 3 / 4) (by norm_num))
  obtain ⟨z, _, hz⟩ := hcompact.exists_mapClusterPt_of_frequently hm.frequently
  let l := comap f (𝓝 z) ⊓ atTop
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr hz
  have ht : Tendsto f l (𝓝 z) := tendsto_comap.mono_left inf_le_left
  have hcont : Continuous (fun p : Y × Cap ↦ ‖(p.2.2 : ℂ)‖) :=
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).norm
  have hnorm : ‖(z.2.2 : ℂ)‖ = 1 / 2 := tendsto_nhds_unique
    (hcont.continuousAt.tendsto.comp ht) (hr.mono_left inf_le_right)
  have hgraph : z ∈ closure (OpenGlue.graph E.chart) :=
    isClosed_closure.mem_of_tendsto ht
      (.of_forall fun n ↦ subset_closure ⟨(he (s n) (hs n)).1, rfl⟩)
  intro hc
  have hg := hc.closure_eq ▸ hgraph
  have hz' : z.2 ∈ annulus := E.chart_target ▸ hg.2 ▸ E.chart.map_source hg.1
  exact (ne_of_gt hz') hnorm

/-- The untruncated seam-4 overlap at any fixed native height is carried by a
compact subset of the printed exterior, including as its pants parameter
approaches a puncture (X l.649–656 and 692–711). -/
theorem exists_compact_seamFour_at_height (height : ℝ) :
    ∃ C : Set Y, IsCompact C ∧ ∀ p : Domain, p.2.2 = height → k (seamFourCollar p) ∈ C := by
  let f : Circle × (K).space.boundary.carrier → Y := fun p ↦
    B₄₅ (p.1, (K).space.collar (p.2, height))
  have hf : Continuous f := (B₄₅).continuous.comp (continuous_fst.prodMk
    ((K).space.continuous_collar.comp (continuous_snd.prodMk continuous_const)))
  refine ⟨range f, isCompact_range hf, ?_⟩
  intro p hp
  rw [seamFour_core_eq_bar]
  refine ⟨((shear (c 0) (d 0) (barFortyFiveReverse p)).1,
    ((K).space.boundary.pantsChart 0).symm ((barFortyFiveReverse p).2.1 : ℂ)), ?_⟩
  change B₄₅ ((shear (c 0) (d 0) (barFortyFiveReverse p)).1,
    (K).space.collar (((K).space.boundary.pantsChart 0).symm
      ((barFortyFiveReverse p).2.1 : ℂ), height)) =
    B₄₅ (collar K 0 (c 0) (d 0) (barFortyFiveReverse p))
  apply congrArg B₄₅
  exact Prod.ext rfl (congrArg (fun h ↦ (K).space.collar
    (((K).space.boundary.pantsChart 0).symm ((barFortyFiveReverse p).2.1 : ℂ), h)) hp.symm)

private def seamFourOuterRay (height : ℝ) (n : ℕ) : Domain :=
  (1, ⟨(((n : ℝ) + 9 : ℝ) : ℂ), by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor
    · intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith
    · intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith⟩, height)

/-- The entire, untruncated outer seam-4 overlap cannot carry the radial
coordinate as an escaping cap end. There are points in a single compact
subset of the printed exterior with slot radii tending to one half. -/
theorem exists_compact_seamFour_innerRadius_sequence :
    ∃ (C : Set Y) (p : ℕ → Domain), IsCompact C ∧
      (∀ n, k (seamFourCollar (p n)) ∈ C) ∧
      Tendsto (fun n ↦ slotCapRadius (slotTwoFourChart (seamFourCollar (p n)))) atTop
        (𝓝 (1 / 2)) := by
  obtain ⟨C, hC, hc⟩ := exists_compact_seamFour_at_height H J a b c d i j 0
  refine ⟨C, seamFourOuterRay 0, hC, fun n ↦ hc _ rfl, slotCapRadius_seamFour_tendsto _ ?_⟩
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun R ↦ ?_
  filter_upwards [tendsto_atTop.mp hn R] with n hR
  change R ≤ ‖(((n : ℝ) + 9 : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

private theorem no_limit_if_disjoint {ι : Type*} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    {l : Filter ι} [NeBot l] (e : OpenPartialHomeomorph M N) (f : ι → M)
    (hf : ∀ x, ¬ Tendsto f l (𝓝 x)) (hd : ∀ t, f t ∉ e.source) (y : OpenGlue e) :
    ¬ Tendsto (fun t ↦ OpenGlue.inl e (f t)) l (𝓝 y) := by
  refine FourBarAttachment.left_no_limit_on_overlap e f hf ?_ y
  intro h
  obtain ⟨t, ht⟩ := h.exists
  exact (hd t ht).elim

local notation "e₁" => BarAttachment.attachment S₁₂ H a b
local notation "e₂" => BarAttachment.attachment S₄₅ K c d
local notation "e₃" => CableHandleAttachment.attachment H K a b c d taperedEndCollars
local notation "e₄" => BarAttachment.attachment S₀₃ J i j

/-- A seam-4 family approaching the outer puncture and going out along the
native bar collar has no limit in the full printed exterior (X l.658–669). -/
theorem seamFour_no_printed_limit {ι : Type*} {l : Filter ι} [NeBot l] (p : ι → Domain)
    (hp : Tendsto (fun t ↦ ‖((p t).2.1 : ℂ)‖) l atTop)
    (hh : Tendsto (fun t ↦ (p t).2.2) l atTop) (y : Y) :
    ¬ Tendsto (fun t ↦ k (seamFourCollar (p t))) l (𝓝 y) := by
  let f (t : ι) := seamFourCollar (p t)
  let f₁ (t : ι) := OpenGlue.inl e₁ (f t)
  let f₂ (t : ι) := OpenGlue.inl e₂ (f₁ t)
  let f₃ (t : ι) := OpenGlue.inl e₃ (f₂ t)
  have hm (t : ι) : f t ∈ barFortyFiveSeamPair.chart.target := by
    rw [SeamPair.target_eq_range]
    exact ⟨.inl (barFortyFiveReverse (p t)), by
      change barFortyFiveFirstCollar (barFortyFiveReverse (p t)) = _
      rw [barFortyFiveFirstCollar_apply, barFortyFiveReverse_involutive]⟩
  have h₁ : ∀ z, ¬ Tendsto f₁ l (𝓝 z) := by
    apply no_limit_if_disjoint e₁ f (seamFour_no_core_limit_at_outer_puncture p hp)
    intro t ht
    rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at ht
    have hm' := hm t
    rw [SeamPair.target_eq_range] at hm'
    exact disjoint_left.mp disjoint_barTwelve_barFortyFive ht hm'
  have h₂ : ∀ z, ¬ Tendsto f₂ l (𝓝 z) := by
    apply FourBarAttachment.left_no_limit_on_overlap e₂ f₁ h₁
    intro _ z hz
    have he (t : ι) : e₂ (f₁ t) = collar K 0 (c 0) (d 0) (barFortyFiveReverse (p t)) := by
      rw [show f₁ t = (S₄₅).chart (.inl (barFortyFiveReverse (p t))) by
        change _ = BarAttachment.coreMap S₁₂ H a b
          (barFortyFiveFirstCollar (barFortyFiveReverse (p t)))
        rw [barFortyFiveFirstCollar_apply, barFortyFiveReverse_involutive]
        rfl]
      exact BarAttachment.attachment_chart S₄₅ K c d (.inl _)
    exact (escape_of_height K (fun r _ ↦ roundedEnd_isClosed_ray r) 0
      (fun t ↦ barFortyFiveReverse (p t)) (c 0) (d 0) hh).2 z (hz.congr' (.of_forall he))
  have hj₂ : IsOpenEmbedding (twoHandleCoreMap H K a b c d) :=
    (isOpenEmbedding_core S₄₅ K c d).comp (isOpenEmbedding_core S₁₂ H a b)
  have h₃ : ∀ z, ¬ Tendsto f₃ l (𝓝 z) := by
    apply no_limit_if_disjoint e₃ f₂ h₂
    intro t ht
    rw [CableHandleAttachment.attachment_source] at ht
    obtain ⟨x, hx, he⟩ := ht
    exact disjoint_left.mp CableHandleAttachment.disjoint_barFortyFive_taperedCable
      (hm t) (hj₂.injective he ▸ hx)
  apply no_limit_if_disjoint e₄ f₃ h₃
  intro t ht
  rw [BarAttachment.attachment_source, SeamPair.withPrintedSeamZero_target,
    SeamPair.target_eq_range] at ht
  obtain ⟨x, hx⟩ := ht
  let core := CableHandleAttachment.coreMap H K a b c d taperedEndCollars
  change core (barZeroThreeMarkedSeamPair.chart x) = core (f t) at hx
  have hj₃ : IsOpenEmbedding core := OpenGlue.isOpenEmbedding_inl.comp hj₂
  have hw := barZeroThreeMarkedSeamPair.chart.map_source
    (barZeroThreeMarkedSeamPair.source.symm ▸ mem_univ x)
  exact disjoint_left.mp FourBarAttachment.disjoint_barFortyFive_barZeroThree
    (hm t) (hj₃.injective hx ▸ hw)

/-- The outward seam-4 end leaves every compact part of the printed exterior
as its slot radius tends to the inner cap circle (X l.692–711). -/
theorem seamFour_tendsto_cocompact {ι : Type*} {l : Filter ι} (p : ι → Domain)
    (hp : Tendsto (fun t ↦ ‖((p t).2.1 : ℂ)‖) l atTop)
    (hh : Tendsto (fun t ↦ (p t).2.2) l atTop) :
    Tendsto (fun t ↦ k (seamFourCollar (p t))) l (cocompact Y) := by
  let f (t : ι) := k (seamFourCollar (p t))
  intro U hU
  obtain ⟨C, hC, hCU⟩ := mem_cocompact.mp hU
  apply Filter.mem_of_superset _ (preimage_mono hCU)
  by_contra h
  have hf : ∃ᶠ t in l, f t ∈ C := h
  obtain ⟨z, _, hz⟩ := hC.exists_mapClusterPt_of_frequently hf
  let l' := comap f (𝓝 z) ⊓ l
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hz
  exact seamFour_no_printed_limit H J a b c d i j p
    (hp.mono_left inf_le_right) (hh.mono_left inf_le_right) z
    (tendsto_comap.mono_left inf_le_left)

end ExoticS4.KnotBar.PrintedFourBar
