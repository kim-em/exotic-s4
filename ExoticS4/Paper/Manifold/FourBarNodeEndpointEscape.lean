import ExoticS4.Paper.Manifold.StationaryNodeConnectorEscape
import ExoticS4.Paper.Manifold.FourBarStationaryClosure

/-!
# Escape of the actual seam-five endpoint in the four-bar space

The endpoint lies in the core and the rounded bar. Their native escape
estimates suffice in the final space because the 45 attaching regions are
disjoint from the other three attachments (X l.618–623, 692–711).
-/

set_option autoImplicit false

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar

private theorem left_no_limit {ι : Type*} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {l : Filter ι} [NeBot l] (e : OpenPartialHomeomorph M N) (f : ι → M)
    (hl : ∀ x, ¬ Tendsto f l (𝓝 x)) (ho : ∀ᶠ i in l, f i ∉ e.source) :
    ∀ z : OpenGlue e, ¬ Tendsto (fun i ↦ OpenGlue.inl e (f i)) l (𝓝 z) := by
  intro z hz
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective z
  · exact hl x (OpenGlue.isOpenEmbedding_inl.isEmbedding.tendsto_nhds_iff.mpr hz)
  · have hm := hz (OpenGlue.isOpenEmbedding_inr.isOpen_range.mem_nhds (mem_range_self y))
    obtain ⟨i, hi, p, he⟩ := (ho.and hm).exists
    exact hi (OpenGlue.inl_eq_inr_iff.mp he.symm).1

private theorem matched_no_limit {ι : Type*} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {l : Filter ι} (e : OpenPartialHomeomorph M N) (f : ι → M) (g : ι → N)
    (hl : ∀ x, ¬ Tendsto f l (𝓝 x)) (hr : ∀ y, ¬ Tendsto g l (𝓝 y))
    (he : ∀ i, OpenGlue.inl e (f i) = OpenGlue.inr e (g i)) :
    ∀ z : OpenGlue e, ¬ Tendsto (fun i ↦ OpenGlue.inl e (f i)) l (𝓝 z) := by
  intro z hz
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective z
  · exact hl x (OpenGlue.isOpenEmbedding_inl.isEmbedding.tendsto_nhds_iff.mpr hz)
  · exact hr y (OpenGlue.isOpenEmbedding_inr.isEmbedding.tendsto_nhds_iff.mpr (hz.congr' (.of_forall he)))

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "K" => roundedProductBarPiece
local notation "j₁" => BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "S" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "j₂" => twoHandleCoreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅
local notation "j₃" => CableHandleAttachment.coreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- To rule out a limit of seam-five points in the full four-bar space, it
suffices to do so in the original core and in their native rounded bar. -/
theorem seamFive_no_fourBar_limit {ι : Type*} {l : Filter ι} [NeBot l] (p : ι → Domain)
    (ho : ∀ x, ¬ Tendsto (fun i ↦ seamFiveCollar (p i)) l (𝓝 x))
    (hb : ∀ y, ¬ Tendsto (fun i ↦ collar K 1 (a₄₅ 1) (b₄₅ 1) (p i)) l (𝓝 y)) :
    ∀ z, ¬ Tendsto (fun i ↦ j (seamFiveCollar (p i))) l (𝓝 z) := by
  let f (i : ι) := seamFiveCollar (p i)
  have h45 (i : ι) : f i ∈ range barFortyFiveSeamPair.chart := ⟨.inr (p i), rfl⟩
  have ht45 (i : ι) : f i ∈ barFortyFiveSeamPair.chart.target := by
    rw [SeamPair.target_eq_range]
    exact h45 i
  have h₁ : ∀ z, ¬ Tendsto (fun i ↦ j₁ (f i)) l (𝓝 z) := by
    apply left_no_limit _ f ho
    refine .of_forall fun i h ↦ ?_
    rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at h
    exact disjoint_left.mp disjoint_barTwelve_barFortyFive h (h45 i)
  have h₂ : ∀ z, ¬ Tendsto (fun i ↦ j₂ (f i)) l (𝓝 z) := by
    apply matched_no_limit _ _ _ h₁ hb
    intro i
    exact (core_eq_bar_iff S K a₄₅ b₄₅ _ _).mpr ⟨.inr (p i), rfl, rfl⟩
  have hj₂ : IsOpenEmbedding j₂ :=
    (isOpenEmbedding_core S K a₄₅ b₄₅).comp (isOpenEmbedding_core barTwelveSeamPair H₁₂ a₁₂ b₁₂)
  have h₃ : ∀ z, ¬ Tendsto (fun i ↦ j₃ (f i)) l (𝓝 z) := by
    apply left_no_limit _ _ h₂
    refine .of_forall fun i h ↦ ?_
    rw [CableHandleAttachment.attachment_source] at h
    obtain ⟨x, hx, he⟩ := h
    exact disjoint_left.mp CableHandleAttachment.disjoint_barFortyFive_taperedCable
      (ht45 i) (hj₂.injective he ▸ hx)
  have hj₃ : IsOpenEmbedding j₃ := OpenGlue.isOpenEmbedding_inl.comp hj₂
  apply left_no_limit _ _ h₃
  refine .of_forall fun i h ↦ ?_
  rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at h
  obtain ⟨a, ha⟩ := h
  change j₃ (barZeroThreeMarkedSeamPair.chart a) = j₃ (f i) at ha
  have hm := barZeroThreeMarkedSeamPair.chart.map_source (barZeroThreeMarkedSeamPair.source.symm ▸ mem_univ a)
  exact disjoint_left.mp disjoint_barFortyFive_barZeroThree (ht45 i) (hj₃.injective ha ▸ hm)

/-- The positive seam-five endpoint of the actual inter-strip connector
escapes in the four-bar manifold at the inner cap radius. -/
theorem polygonZeroNodeConnector_endpoint_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) :
    ∀ z, ¬ Tendsto (fun i ↦ j (seamFiveCollar (outerCableSeamFiveParameter (s i) (outerCrossingBand (s i)))))
      l (𝓝 z) := by
  apply seamFive_no_fourBar_limit
  · intro x hx
    apply outerCableCoreConnector_no_limit s (fun _ ↦ 1) hd x
    exact hx.congr' (.of_forall fun i ↦ (outerCableCoreConnector (s i) (outerCrossingBand (s i))).target.symm)
  · exact (outerCableSeamFiveParameter_bar_escape s (fun i ↦ outerCrossingBand (s i)) (a₄₅ 1) (b₄₅ 1) hd).2

end ExoticS4.KnotBar.FourBarAttachment
