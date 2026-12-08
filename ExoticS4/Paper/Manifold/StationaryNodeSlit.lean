import ExoticS4.Paper.Manifold.StationaryNodeEscape
import ExoticS4.Paper.Manifold.SeamBarCollars

/-!
# Stationary coordinates on the 5|7 node

The stationary and node charts read the same underlying slit-block point.
In particular the outer seam-five chart agrees literally with the node
coordinates on its actual overlap (X l.505–509, 537–539).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar

open BarPantsCollar

/-- A stationary chart reads the physical filled base in its second coordinate. -/
theorem filledBase_stationary_symm (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) {q : ℂ × ℂ}
    (hq : q ∈ (stationaryRegionOSpaceChart U hU).target) :
    filledBase ((stationaryRegionOSpaceChart U hU).symm q) = q.2 := by
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
  change BundleSpace.proj ((stationaryRegionChart U hU).symm q) = _
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr hq.2.2 with hA | hB
  · rw [stationaryRegionChart_symm_of_mem_baseA U hU q hq.1 hA hq.2.1]
    rfl
  · rw [stationaryRegionChart_symm_of_mem_baseB U hU q hq.1 hB hq.2.1]
    rfl

/-- At every actual node/stationary intersection the underlying stationary
fibre already lies in the node's annulus in the original slit block. -/
theorem slotFiveSevenChart_stationary_mem (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hU : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) {q : ℂ × ℂ}
    (hq : q ∈ (stationaryRegionOSpaceChart U hU).target)
    (hn : (stationaryRegionOSpaceChart U hU).symm q ∈ slotFiveSevenChart.source) :
    q.1 ∈ nodeAnnulus 2 ∧ q.2 ∈ baseEndAnnulus 1 := by
  have hb := filledBase_stationary_symm U hU hq
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at hq
  rcases slotFiveSevenChart_source_cases hn with ⟨p, hp, he, _⟩ | ⟨p, hp, he, _⟩
  · have hw : p.val.2 = q.2 := (congrArg filledBase he).trans hb
    have ha : q.2 ∈ baseA := hw ▸ p.property.2
    have hr : OpenGlue.inl bundleGlue p = (stationaryRegionChart U hU).symm q := OpenGlue.inl_injective he
    rw [stationaryRegionChart_symm_of_mem_baseA U hU q hq.1 ha hq.2.1] at hr
    have heq : p.val = q := congrArg Subtype.val (OpenGlue.inl_injective hr)
    exact heq ▸ hp
  · have hw : p.val.2 = q.2 := (congrArg filledBase he).trans hb
    have ha : q.2 ∈ baseB := hw ▸ p.property.2
    have hr : OpenGlue.inr bundleGlue p = (stationaryRegionChart U hU).symm q := OpenGlue.inl_injective he
    rw [stationaryRegionChart_symm_of_mem_baseB U hU q hq.1 ha hq.2.1] at hr
    have heq : p.val = q := congrArg Subtype.val (OpenGlue.inr_injective hr)
    exact heq ▸ hp

/-- The native seam-five coordinates are the actual node coordinates
whenever the physical seam-five point lies in the node. -/
theorem slotFiveSevenChart_seamFiveCollar (d : Domain) (hn : seamFiveCollar d ∈ slotFiveSevenChart.source) :
    slotFiveSevenChart (seamFiveCollar d) = seamFiveCoord d := by
  let q := seamFiveCoord d
  have he : seamFiveChart.symm q = seamFiveCollar d := congrArg seamFiveChart.symm (seamFiveParam_apply d).symm
  have ht := seamFiveImage_subset_target (seamFiveCoord_mem d)
  have hq := slotFiveSevenChart_stationary_mem seamFiveRegion seamFiveRegion_fixed ht (he.symm ▸ hn)
  have hm := ht
  rw [seamFiveChart_target] at hm
  have hslot : q ∈ slotFiveSevenChart.target := slotFiveSevenChart_target.symm ▸ hq
  have hy : slotFiveSevenChart.symm q = seamFiveCollar d :=
    (slotFiveSevenChart_symm_outer hq.1 ⟨hm.1.2, hm.2⟩).trans he
  rw [← hy]
  exact slotFiveSevenChart.right_inv hslot

end ExoticS4.KnotBar
