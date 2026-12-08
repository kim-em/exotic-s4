import ExoticS4.Paper.Manifold.StripSevenTwoCoreEscape
import ExoticS4.Paper.Manifold.StripSevenTwoSeamFiveHeight
import ExoticS4.Paper.Manifold.FourBarNodeInteriorEscape
import ExoticS4.Paper.Manifold.StationaryCableC

/-!
# Escape of the complete polygon-zero 5|0 crossing

The stationary crossing misses bar 12, the B half of bar 45, both
cable attaching regions and the A half of bar 03. On the remaining 45
overlap its native height diverges as the incoming depth tends to zero.
On the seam-zero overlap the native height is bounded below by the chosen
receiving level. This gives escape in the full four-bar space when the
receiving levels diverge (X l.618–623, 640–648, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open CableBar BarPantsCollar BarAttachment

private theorem misses_barTwelve {q : ℂ × ℂ} (ht : q ∈ seamFiveChart.target) (hn : ‖q.1 + 1‖ < 1 / 20) :
    seamFiveChart.symm q ∉ barTwelveSeamPair.chart.target := by
  rw [SeamPair.target_eq_range]
  rintro ⟨d | d,he⟩
  · change seamOneChart.symm (seamOneCoord d) = _ at he
    have hm := seamOneCoord_mem d
    rw [seamOneChart_symm_eq_region _ hm] at he
    have eq := stationaryRegionOSpaceChart_symm_inj _ _ _ _ (mem_region_target_one hm) ht he
    rw [← eq] at hn
    let f := (seamOneCoord d).1
    have h := norm_sub_le (f+1) (f-3)
    rw [show f+1-(f-3)=4 by ring] at h
    norm_num at h
    have hb : ‖f-3‖ < (1/16 : ℝ)*pantsTaper (seamOneCoord d).2 := hm.2.2
    change ‖f+1‖ < 1/20 at hn
    linarith [pantsTaper_lt_one (seamOneCoord d).2]
  · change seamTwoChart.symm (seamTwoParam d) = _ at he
    rw [seamTwoParam_apply,seamTwoChart_symm_eq_region _ (seamTwoCoord_mem d)] at he
    have hm := seamTwoCoord_mem d
    have eq := stationaryRegionOSpaceChart_symm_inj _ _ _ _ (mem_region_target_two hm) ht he
    rw [← eq] at hn
    let f := (seamTwoCoord d).1
    have hh := norm_sub_le (f+1) (1 : ℂ)
    rw [add_sub_cancel_right,norm_one] at hh
    change ‖f+1‖ < 1/20 at hn
    have hb : 16 < ‖f‖ := seamTwoImage_norm_gt hm
    linarith

/-- Only the 45 seam-five and the 03 seam-zero attaching charts can
contain a point of the physical crossing. -/
theorem path_other_charts (d : Entry) (level : ℝ) (t : I) :
    let x := path d level t
    x ∉ barTwelveSeamPair.chart.target ∧ (∀ p, x ≠ seamFourCollar p) ∧
      x ∉ (CableBar.attachment taperedEndCollars).source ∧ ∀ p, x ≠ seamThreeBarCollar p := by
  let f := stationaryFiber d level t
  let q := (f,(seamFiveCoord d.val).2)
  obtain ⟨hn,ht,he⟩ := path_stationary_coordinates d level t
  change path d level t = seamFiveChart.symm q at he
  have hb : filledBase (path d level t) = q.2 := (path_base_and_notMem_fill d level t).1
  have htarget := seamFiveChart_target ▸ ht
  have hw : ‖q.2-1‖ < 1/4 := htarget.2.2
  have hl := norm_sub_norm_le (1 : ℂ) q.2
  rw [norm_one,norm_sub_rev] at hl
  have hu := norm_sub_norm_le q.2 (1 : ℂ)
  rw [norm_one] at hu
  refine ⟨he ▸ misses_barTwelve ht hn,?_,?_,?_⟩
  · intro p h
    have hh := seamFourCollar_base_bound p
    rw [← h,hb] at hh
    linarith
  · intro h
    have hg : (path d level t,CableBar.attachment taperedEndCollars (path d level t)) ∈
        OpenGlue.graph (CableBar.attachment taperedEndCollars) := ⟨h,rfl⟩
    rw [CableBar.attachment_graph] at hg
    rcases hg with ⟨p,hp⟩ | ⟨p,hp⟩
    · have hleft : taperedEndCollars.left p = path d level t := congrArg Prod.fst hp
      have hh := taperedLeftCollar_base_bound p
      rw [hleft,hb] at hh
      linarith
    · have hright : taperedRightCollar p = path d level t := congrArg Prod.fst hp
      have hv := (seamSevenWeightedChart_stationary_coordinates _ _
        (taperedBlock_subset (taperedProduct p)) ht (hright.trans he)).2
      rw [seamSevenProductChart_target] at hv
      have hsize : ‖q.1-2‖ < 3/2 := hv.1.2
      have hfar : 2 < ‖q.1-2‖ := htarget.1.2
      linarith
  · intro p h
    have hh := seamThreeBarCollar_base_bound p
    rw [← h,hb] at hh
    linarith

end ExoticS4.KnotBar.StripSevenTwoConnector

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar StripSevenTwoConnector

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "K" => roundedProductBarPiece
local notation "j₁" => BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "S" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "j₂" => twoHandleCoreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅
local notation "L" => taperedEndCollars
local notation "e₃" => CableHandleAttachment.attachment H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L
local notation "j₃" => CableHandleAttachment.coreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

local notation "outgoing" => polygonZeroStripSevenExit (a₄₅ 1) (b₄₅ 1)

/-- The entire crossing has no limit in the core or any of the four attached
bars at shrinking cuff depth and diverging receiving height. -/
theorem polygonZeroSevenToTwo_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (hH : H₀₃.space.IsClosedRays) (s : ι → cuffRegion fixedCuffBase) (h : ι → Band)
    (level : ι → ℝ) (t : ι → I) (he : ∀ i, ‖normal (outgoing (s i) (h i))‖ < 5)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) (hl : Tendsto level l atTop) :
    ∀ z, ¬ Tendsto (fun i ↦ j (path ⟨outgoing (s i) (h i),he i⟩ (level i) (t i))) l (𝓝 z) := by
  let d (i : ι) : Entry := ⟨outgoing (s i) (h i),he i⟩
  let f (i : ι) := path (d i) (level i) (t i)
  have hn := fun i ↦ path_other_charts (d i) (level i) (t i)
  have hj₁ := isOpenEmbedding_core barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have h₁ : ∀ z, ¬ Tendsto (fun i ↦ j₁ (f i)) l (𝓝 z) := by
    apply left_no_limit_on_overlap _ f (polygonZeroSevenToTwo_core_no_limit s h level t (a₄₅ 1) (b₄₅ 1) he hd)
    intro hm
    obtain ⟨i,hi⟩ := hm.exists
    rw [BarAttachment.attachment_source] at hi
    exact ((hn i).1 hi).elim
  have h₂ : ∀ z, ¬ Tendsto (fun i ↦ j₂ (f i)) l (𝓝 z) := by
    apply left_no_limit_on_overlap _ _ h₁
    intro hm
    have hex : ∀ᶠ i in l, ∃ p : Domain, f i = seamFiveCollar p ∧
        BarAttachment.attachment S K a₄₅ b₄₅ (j₁ (f i)) = collar K 1 (a₄₅ 1) (b₄₅ 1) p := by
      filter_upwards [hm] with i hi
      rw [BarAttachment.attachment_source,SeamPair.target_eq_range] at hi
      obtain ⟨p | p,hp⟩ := hi
      · change j₁ (seamFourCollar (barFortyFiveReverse p)) = j₁ (f i) at hp
        exact ((hn i).2.1 _ (hj₁.injective hp).symm).elim
      · have hx : j₁ (seamFiveCollar p) = j₁ (f i) := hp
        exact ⟨p,(hj₁.injective hx).symm,hp ▸ attachment_chart S K a₄₅ b₄₅ (.inr p)⟩
    obtain ⟨p,hp⟩ := eventually_select hex
    have hb := (polygonZeroSevenToTwo_seamFive_escape s h level t (a₄₅ 1) (b₄₅ 1) he hd p (hp.mono fun i hi ↦ hi.1)).2
    exact fun y hy ↦ hb y (hy.congr' (hp.mono fun i hi ↦ hi.2))
  have hj₂ : IsOpenEmbedding j₂ := (isOpenEmbedding_core S K a₄₅ b₄₅).comp hj₁
  have h₃ : ∀ z, ¬ Tendsto (fun i ↦ j₃ (f i)) l (𝓝 z) := by
    apply left_no_limit_on_overlap _ _ h₂
    intro hm
    obtain ⟨i,hi⟩ := hm.exists
    rw [CableHandleAttachment.attachment_source] at hi
    obtain ⟨x,hx,hx'⟩ := hi
    have hmem : f i ∈ (CableBar.attachment L).source := hj₂.injective hx' ▸ hx
    exact ((hn i).2.2.1 hmem).elim
  have hj₃ : IsOpenEmbedding j₃ := OpenGlue.isOpenEmbedding_inl.comp hj₂
  let S₀ := seamPair H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
  apply left_no_limit_on_overlap _ _ h₃
  intro hm
  have hex : ∀ᶠ i in l, ∃ p : Domain, f i = seamZeroBarCollar p ∧
      BarAttachment.attachment S₀ H₀₃ a₀₃ b₀₃ (j₃ (f i)) = collar H₀₃ 0 (a₀₃ 0) (b₀₃ 0) p := by
    filter_upwards [hm] with i hi
    rw [BarAttachment.attachment_source,SeamPair.target_eq_range] at hi
    obtain ⟨p | p,hp⟩ := hi
    · have hx : j₃ (seamZeroBarCollar p) = j₃ (f i) := hp
      exact ⟨p,(hj₃.injective hx).symm,hp ▸ attachment_chart S₀ H₀₃ a₀₃ b₀₃ (.inl p)⟩
    · change j₃ (barZeroThreeMarkedSeamPair.chart (.inr p)) = j₃ (f i) at hp
      rw [barZeroThreeMarkedSeamPair_inr] at hp
      exact ((hn i).2.2.2 _ (hj₃.injective hp).symm).elim
  obtain ⟨p,hp⟩ := eventually_select hex
  have hb := (seamZero_bar_escape H₀₃ hH (a₀₃ 0) (b₀₃ 0) d level t p hl (hp.mono fun i hi ↦ hi.1)).2
  exact fun y hy ↦ hb y (hy.congr' (hp.mono fun i hi ↦ hi.2))

/-- Taking the actual incoming collar height as the receiving height
excludes the inner cap circle in the full four-bar space for every family
of certified inputs, varying band and time, and every compatible cap angle. -/
theorem polygonZeroSevenToTwo_inner_notMem_closure {P : Type*} (hH : H₀₃.space.IsClosedRays)
    (s : P → cuffRegion fixedCuffBase) (h : P → Band) (t : P → I)
    (he : ∀ p, ‖normal (outgoing (s p) (h p))‖ < 5)
    (cap : P → PolygonCap.Cap) (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = 1/2 + 2*cuffDepth (s p))
    (x : Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1/2) :
    (x,z) ∉ closure (range fun p ↦
      (j (path ⟨outgoing (s p) (h p),he p⟩ (outerCableStationaryHeight (s p)) (t p)),cap p)) := by
  apply cuffDepth_inner_notMem_closure_of s _ _ cap hr x z hz
  intro l hl hd
  exact polygonZeroSevenToTwo_no_limit H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ hH s h
    (fun p ↦ outerCableStationaryHeight (s p)) t he hd (outerCableStationaryHeight_tendsto_atTop s hd)

end ExoticS4.KnotBar.FourBarAttachment
