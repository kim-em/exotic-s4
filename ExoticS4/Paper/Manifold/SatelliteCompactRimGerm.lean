import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Defs

/-!
# Agreement near the edges of an embedded rim rectangle

We compare the boundary markings in Paper X, §2.2, lines 652–656 and §2.4, lines 864–883.
-/

open Set Filter Topology

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

/-- Given two maps agreeing outside the image of part of a compact embedded rectangle,
agreement on a relative neighborhood of a parameter implies agreement on an ambient
neighborhood of its image, including at the edges (Paper X, §2.4, lines 864–883). -/
theorem compactRim_eventuallyEq {Q X Y : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace X] [T2Space X] {f : Q → X} {g h : X → Y} {s : Set Q} {q : Q}
    (hf : IsEmbedding f) (hfar : EqOn g h (f '' s)ᶜ)
    (hnear : ∀ᶠ v in 𝓝 q, g (f v) = h (f v)) :
    g =ᶠ[𝓝 (f q)] h := by
  obtain ⟨U, hU, hopen, hq⟩ := mem_nhds_iff.mp hnear
  have hclosed : IsClosed (f '' Uᶜ) := (hopen.isClosed_compl.isCompact.image hf.continuous).isClosed
  have havoid : f q ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨v, hv, he⟩
    exact hv (hf.injective he ▸ hq)
  filter_upwards [hclosed.isOpen_compl.mem_nhds havoid] with x hx
  by_cases h : x ∈ f '' s
  · obtain ⟨v, _, rfl⟩ := h
    exact hU (show v ∈ U from by
      by_contra hv
      exact hx ⟨v, hv, rfl⟩)
  · exact hfar h

/-- Given two homeomorphisms agreeing near a point, their inverses agree near the
common image point (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem homeomorph_symm_eventuallyEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g h : X ≃ₜ Y} {x : X} (H : g =ᶠ[𝓝 x] h) :
    g.symm =ᶠ[𝓝 (h x)] h.symm := by
  have ht : Tendsto h.symm (𝓝 (h x)) (𝓝 x) := by
    simpa using h.symm.continuous.continuousAt (x := h x) |>.tendsto
  filter_upwards [ht.eventually H] with y hy
  exact g.symm_apply_eq.mpr ((h.apply_symm_apply y).symm.trans hy.symm)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
