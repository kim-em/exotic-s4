import ExoticS4.Paper.Manifold.StationaryNodeCableEscape
import ExoticS4.Paper.Manifold.StationaryNodeOtherSeams
import ExoticS4.Paper.Manifold.FourBarAttachment

/-!
# Escape of the entire 9→7 connector in the four-bar space

Each member of the connector is in the core. In the 45 overlap the
native seam height diverges, while in the 67 overlap the cable section
tends to its deleted cuff. Bars 12 and 03 miss the node altogether.
This proves escape for arbitrary varying connector times and cap angles
with the actual cap radial coordinate (X l.618–623, 692–711).
-/

set_option autoImplicit false

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar

/-- A family escaping the left piece escapes its open gluing when its representatives in the right piece also escape. -/
theorem left_no_limit_on_overlap {ι : Type*} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {l : Filter ι} (e : OpenPartialHomeomorph M N) (f : ι → M) (hl : ∀ x, ¬ Tendsto f l (𝓝 x))
    (hr : (∀ᶠ i in l, f i ∈ e.source) → ∀ y, ¬ Tendsto (fun i ↦ e (f i)) l (𝓝 y)) :
    ∀ z : OpenGlue e, ¬ Tendsto (fun i ↦ OpenGlue.inl e (f i)) l (𝓝 z) := by
  intro z hz
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective z
  · exact hl x (OpenGlue.isOpenEmbedding_inl.isEmbedding.tendsto_nhds_iff.mpr hz)
  · have him : ∀ᶠ i in l, OpenGlue.inl e (f i) ∈ range (OpenGlue.inr e) :=
      hz (OpenGlue.isOpenEmbedding_inr.isOpen_range.mem_nhds (mem_range_self y))
    have hm : ∀ᶠ i in l, f i ∈ e.source := him.mono fun i ⟨_, he⟩ ↦ (OpenGlue.inl_eq_inr_iff.mp he.symm).1
    apply hr hm y
    apply (OpenGlue.isOpenEmbedding_inr (e := e)).isEmbedding.tendsto_nhds_iff.mpr
    exact hz.congr' (hm.mono fun i hi ↦ OpenGlue.inl_eq_inr hi)

/-- Choose a family of representatives on an eventual overlap of a nontrivial filter. -/
theorem eventually_select {ι P : Type*} {l : Filter ι} [NeBot l] {R : ι → P → Prop}
    (h : ∀ᶠ i in l, ∃ d, R i d) : ∃ p : ι → P, ∀ᶠ i in l, R i (p i) := by
  classical
  obtain ⟨_, ⟨d, _⟩⟩ := h.exists
  let p i := if hi : ∃ a, R i a then hi.choose else d
  exact ⟨p, h.mono fun i hi ↦ by simpa only [p, dite_eq_left hi] using hi.choose_spec⟩

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "K" => roundedProductBarPiece
local notation "j₁" => BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "S" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "j₂" => twoHandleCoreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅
local notation "L" => taperedEndCollars
local notation "e₃" => CableHandleAttachment.attachment H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L
local notation "j₃" => CableHandleAttachment.coreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ L
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- All points of the physical 9→7 connector escape the fully attached four-bar space
as cuff depth tends to zero, with independent choices of connector time at every index. -/
theorem polygonZeroNodeConnector_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) :
    ∀ z, ¬ Tendsto (fun i ↦ j (outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i))) l (𝓝 z) := by
  let f (i : ι) := outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i)
  have hn (i : ι) : f i ∈ slotFiveSevenChart.source :=
    (outerCableCoreConnector_phases (s i) (outerCrossingBand (s i)) (t i)).1
  have hj₁ := isOpenEmbedding_core barTwelveSeamPair H₁₂ a₁₂ b₁₂
  have h₁ : ∀ z, ¬ Tendsto (fun i ↦ j₁ (f i)) l (𝓝 z) := by
    apply left_no_limit_on_overlap _ f (outerCableCoreConnector_no_limit s t hd)
    intro hm
    obtain ⟨i, hi⟩ := hm.exists
    rw [BarAttachment.attachment_source] at hi
    exact (disjoint_left.mp disjoint_slotFiveSevenChart_barTwelve (hn i) hi).elim
  have h₂ : ∀ z, ¬ Tendsto (fun i ↦ j₂ (f i)) l (𝓝 z) := by
    apply left_no_limit_on_overlap _ _ h₁
    intro hm
    have hex : ∀ᶠ i in l, ∃ d : Domain, f i = seamFiveCollar d ∧
        BarAttachment.attachment S K a₄₅ b₄₅ (j₁ (f i)) = collar K 1 (a₄₅ 1) (b₄₅ 1) d := by
      filter_upwards [hm] with i hi
      rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at hi
      obtain ⟨d | d, he⟩ := hi
      · change j₁ (seamFourCollar (barFortyFiveReverse d)) = j₁ (f i) at he
        exact (seamFourCollar_notMem_slotFiveSevenChart _ ((hj₁.injective he).symm ▸ hn i)).elim
      · have hx : j₁ (seamFiveCollar d) = j₁ (f i) := he
        exact ⟨d, (hj₁.injective hx).symm, he ▸ attachment_chart S K a₄₅ b₄₅ (.inr d)⟩
    obtain ⟨p, hp⟩ := eventually_select hex
    have hb := (outerCableCoreConnector_seamFive_bar_escape s t p (a₄₅ 1) (b₄₅ 1) hd
      (hp.mono fun i hi ↦ hi.1)).2
    exact fun y hy ↦ hb y (hy.congr' (hp.mono fun i hi ↦ hi.2))
  have hj₂ : IsOpenEmbedding j₂ := (isOpenEmbedding_core S K a₄₅ b₄₅).comp hj₁
  have h₃ : ∀ z, ¬ Tendsto (fun i ↦ j₃ (f i)) l (𝓝 z) := by
    apply left_no_limit_on_overlap _ _ h₂
    intro hm
    have hex : ∀ᶠ i in l, ∃ p : Section × Band, f i = taperedRightCollar p ∧ e₃ (j₂ (f i)) = rightEnd p := by
      filter_upwards [hm] with i hi
      rw [CableHandleAttachment.attachment_source] at hi
      obtain ⟨x, hx, he⟩ := hi
      have hmem : f i ∈ (CableBar.attachment L).source := hj₂.injective he ▸ hx
      have hg : (f i, CableBar.attachment L (f i)) ∈ OpenGlue.graph (CableBar.attachment L) := ⟨hmem, rfl⟩
      rw [CableBar.attachment_graph] at hg
      rcases hg with ⟨p, hp⟩ | ⟨p, hp⟩
      · have hx : taperedEndCollars.left p = f i := congrArg Prod.fst hp
        exact (taperedLeftCollar_notMem_slotFiveSevenChart p (hx.symm ▸ hn i)).elim
      · have hy : e₃ (j₂ (f i)) = CableBar.attachment L (f i) := by
          simp only [CableHandleAttachment.attachment, OpenPartialHomeomorph.trans_apply,
            IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
        exact ⟨p, (congrArg Prod.fst hp).symm, hy.trans (congrArg Prod.snd hp).symm⟩
    obtain ⟨p, hp⟩ := eventually_select hex
    exact fun y hy ↦ outerCableCoreConnector_rightEnd_no_limit s t p hd (hp.mono fun i hi ↦ hi.1) y
      (hy.congr' (hp.mono fun i hi ↦ hi.2))
  have hj₃ : IsOpenEmbedding j₃ := OpenGlue.isOpenEmbedding_inl.comp hj₂
  apply left_no_limit_on_overlap _ _ h₃
  intro hm
  obtain ⟨i, hi⟩ := hm.exists
  rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at hi
  obtain ⟨p, hp⟩ := hi
  change j₃ (barZeroThreeMarkedSeamPair.chart p) = j₃ (f i) at hp
  have hsrc := barZeroThreeMarkedSeamPair.chart.map_source (barZeroThreeMarkedSeamPair.source.symm ▸ mem_univ p)
  exact (disjoint_left.mp disjoint_slotFiveSevenChart_barZeroThree (hn i) (hj₃.injective hp ▸ hsrc)).elim

/-- The portion of the cap attachment parametrized by this connector has
no graph limit at inner radius 1/2 in the full four-bar space, for every
normal angle choice with the marked radial coordinate. -/
theorem polygonZeroNodeConnector_inner_notMem_closure
    (cap : cuffRegion fixedCuffBase × I → PolygonCap.Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = 1 / 2 + 2 * cuffDepth p.1)
    (x : Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃)
    (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : cuffRegion fixedCuffBase × I ↦
      (j (outerCableCoreConnector p.1 (outerCrossingBand p.1) p.2), cap p)) := by
  apply cuffDepth_inner_notMem_closure _ _ cap hr x z hz
  intro l hl hd
  exact polygonZeroNodeConnector_no_limit H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ Prod.fst Prod.snd hd

end ExoticS4.KnotBar.FourBarAttachment
