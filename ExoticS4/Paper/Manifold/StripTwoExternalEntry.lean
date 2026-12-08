import ExoticS4.Paper.Manifold.ExternalCuffTraversal
import ExoticS4.Paper.Manifold.SeamZeroNormalizedReceiving

/-!
# Polygon-zero strip two in the printed-order receiving chart

At sufficiently small cap depth the actual normalized 5|0 points enter
the negative half of the exterior collar in bar 03. The resulting paths
cross to its second pants for every normal phase, band, and receiving
height (X l.589–605, 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar CableBar

/-- At the actual strip-seven exit, every family whose cuff depth tends
to zero eventually lies in the negative external half-annulus for strip two. -/
theorem eventually_normalizedTarget_entry {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    let M := H.space.boundary
    let d (j : ι) := normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)
    ∀ᶠ j in l, (M.pantsChart 0).symm ((d j).2.1 : ℂ) ∈ M.cuffCollar 2 '' (univ ×ˢ Ioo (-1 : ℝ) 0) := by
  intro M d
  let C := M.cuffCollar 2
  let U := C '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  have hopen : IsOpen U := (C.isOpenEmbedding (M.cuffCollar_source 2)).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hc : range (M.cuff 2) ⊆ U := by
    rintro _ ⟨u,rfl⟩
    exact ⟨(u,0),⟨trivial,by norm_num,by norm_num⟩,M.cuffCollar_zero 2 u⟩
  have he := (normalizedTarget_approaches_external H s h level a b hd).1 U hopen hc
  filter_upwards [he] with j hj
  obtain ⟨⟨u,v⟩,hv,hx⟩ := hj
  have ht : ((d j).2.1 : ℂ) ∈ (M.pantsChart 0).target := M.pants_target 0 ▸ (d j).2.1.property
  have hm : C (u,v) ∈ (M.pantsChart 0).source := hx ▸ (M.pantsChart 0).map_target ht
  exact ⟨(u,v),⟨trivial,hv.2.1,M.externalCollar_neg_of_first hm⟩,hx⟩

/-- One positive cuff-depth bound works for every band, normal phase
and receiving level. With these inputs the exterior traversal starts at
the normalized parameter of the same physical 5|0 endpoint. -/
theorem exists_stripTwo_external_entry_depth (H : KnotBarPiece) (a b : ℤ) :
    ∃ ε > 0, ∀ (s : cuffRegion fixedCuffBase) (h : Band) (level : ℝ), cuffDepth s < ε →
      ∃ e : ExternalCuffTraversal.Entry H,
        e.val = normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b s h) level := by
  let X := cuffRegion fixedCuffBase × Band × ℝ
  let δ (x : X) := cuffDepth x.1
  let d (x : X) := normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b x.1 x.2.1) x.2.2
  have he := eventually_normalizedTarget_entry (ι := X) (l := comap δ (𝓝 0)) H
    (fun x : X ↦ x.1) (fun x : X ↦ x.2.1) (fun x : X ↦ x.2.2) a b (show Tendsto δ _ _ from tendsto_comap)
  obtain ⟨U,hU,hsub⟩ := he
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,hε,fun s h level hs ↦ ⟨⟨d (s,h,level),hsub (show (s,h,level) ∈ δ ⁻¹' U from hball ?_)⟩,rfl⟩⟩
  change dist (cuffDepth s) 0 < ε
  simpa only [Real.dist_eq,sub_zero,abs_of_pos (cuffDepth_bounds s).1] using hs

/-- The actual printed-order endpoint of the 5|0 crossing starts a path in
bar 03 to its opposite pants. At its midpoint the path meets the external
marked circle with the physical normal phase and collar height fixed. -/
theorem exists_stripTwo_external_crossing (H : KnotBarPiece) (a b : ℤ) (A B : Fin 2 → ℤ) :
    ∃ ε > 0, ∀ (s : cuffRegion fixedCuffBase) (h : Band) (level : ℝ), cuffDepth s < ε →
      let d := normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b s h) level
      ∃ (q : Domain) (γ : Path (collar H 0 (A 0) (B 0) d) (collar H 1 (A 1) (B 1) q)),
        q.2.2 = d.2.2 ∧ ∃ u : Circle, γ ⟨1/2, by norm_num, by norm_num⟩ =
          (d.1 * multiplier (A 0) (B 0) d.2.1, H.space.collar (H.space.boundary.cuff 2 u,d.2.2)) := by
  obtain ⟨ε,hε,he⟩ := exists_stripTwo_external_entry_depth H a b
  refine ⟨ε,hε,fun s h level hs ↦ ?_⟩
  obtain ⟨e,heq⟩ := he s h level hs
  dsimp only
  rw [← heq]
  exact ⟨ExternalCuffTraversal.exit H (A 0) (B 0) (A 1) (B 1) e,
    ExternalCuffTraversal.path H (A 0) (B 0) (A 1) (B 1) e, rfl,
    ExternalCuffTraversal.path_midpoint H (A 0) (B 0) (A 1) (B 1) e⟩

end ExoticS4.KnotBar.StripSevenTwoConnector
