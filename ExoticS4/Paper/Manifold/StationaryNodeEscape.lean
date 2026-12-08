import ExoticS4.Paper.Manifold.NodeSlots
import ExoticS4.Paper.Manifold.CoreWinding

/-!
# Escape of the C node at the missing base point

In either original slit the fibre of the 5|7 node has distance greater
than 5/4 from 2. A slit representative in the filling has distance less
than 1/8 from 1, so it cannot belong to this node. Consequently node
points whose base tends to 1 have no limit in the physical corner
(X l.505–509, 537–539, 692–711).
-/

set_option autoImplicit false

open Set Filter Topology

namespace ExoticS4.KnotBar

private theorem left_fill_source {p : blockA} (hp : OpenGlue.inl bundleGlue p ∈ fillGlue.source) :
    p ∈ fillA.source := by
  rw [fillGlue, OpenGlue.partialHomeomorph_source] at hp
  rcases hp with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
  · rwa [← OpenGlue.inl_injective he]
  · obtain ⟨hm, rfl⟩ := OpenGlue.inr_eq_inl_iff.mp he
    exact (fill_hsrc p hm).2 hq

private theorem right_fill_source {p : blockB} (hp : OpenGlue.inr bundleGlue p ∈ fillGlue.source) :
    p ∈ fillB.source := by
  rw [fillGlue, OpenGlue.partialHomeomorph_source] at hp
  rcases hp with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
  · obtain ⟨hm, rfl⟩ := OpenGlue.inl_eq_inr_iff.mp he
    exact (fill_hsrc q hm).1 hq
  · rwa [← OpenGlue.inr_injective he]

private theorem node_not_fill {p : ℂ × ℂ} (hn : p.1 ∈ nodeAnnulus 2) (hb : p.2 ≠ 1)
    (hf : fillMap p ∈ fillSet) : False := by
  have hs := (norm_sub_one_of_fillMap_mem hb hf).1
  have he : p.1 - 2 = (p.1 - 1) - 1 := by ring
  have hr := norm_sub_le (p.1 - 1) (1 : ℂ)
  rw [← he, norm_one] at hr
  have hlo : 5 / 4 < ‖p.1 - 2‖ := hn.1
  linarith

/-- The entire actual 5|7 node misses the open filling summand. -/
theorem disjoint_slotFiveSevenChart_fill :
    Disjoint slotFiveSevenChart.source (range (OpenGlue.inr fillGlue)) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨z, hz⟩
  rcases slotFiveSevenChart_source_cases hx with ⟨p, hp, he, _⟩ | ⟨p, hp, he, _⟩
  · have hm := left_fill_source (OpenGlue.inl_eq_inr_iff.mp (he.trans hz.symm)).1
    exact node_not_fill hp.1 hm.2.1 hm.2.2
  · have hm := right_fill_source (OpenGlue.inl_eq_inr_iff.mp (he.trans hz.symm)).1
    exact node_not_fill hp.1 hm.2.1 hm.2.2

/-- In the physical 5|7 node the second chart coordinate is the extended
base projection. -/
theorem filledBase_eq_slotFiveSevenChart {x : OSpace} (hx : x ∈ slotFiveSevenChart.source) :
    filledBase x = (slotFiveSevenChart x).2 := by
  rcases slotFiveSevenChart_source_cases hx with ⟨p, _, rfl, he⟩ | ⟨p, _, rfl, he⟩ <;> exact he.symm

/-- A family of node points with base tending to 1 has no limit in the
corner-filled manifold, for any nontrivial filter. -/
theorem slotFiveSevenChart_no_limit_at_one {ι : Type*} {l : Filter ι} [NeBot l]
    (p : ι → OSpace) (hp : ∀ᶠ i in l, p i ∈ slotFiveSevenChart.source)
    (hb : Tendsto (fun i ↦ filledBase (p i)) l (𝓝 1)) (x : OSpace) :
    ¬ Tendsto p l (𝓝 x) := by
  intro hx
  have he : filledBase x = 1 := tendsto_nhds_unique (filledBase.continuous.continuousAt.tendsto.comp hx) hb
  have hfill : x ∈ range (OpenGlue.inr fillGlue) := by
    obtain ⟨a | b, rfl⟩ := OpenGlue.mk_surjective x
    · have hbase : BundleSpace.proj a ∈ {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
        rw [← BundleSpace.range_proj]
        exact mem_range_self a
      exact (hbase.2 he).elim
    · exact mem_range_self b
  have hf := hx (OpenGlue.isOpenEmbedding_inr.isOpen_range.mem_nhds hfill)
  obtain ⟨i, hi, hi'⟩ := (hp.and hf).exists
  exact Set.disjoint_left.mp disjoint_slotFiveSevenChart_fill hi hi'

end ExoticS4.KnotBar
