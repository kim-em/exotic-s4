import ExoticS4.Paper.Manifold.StationaryNodeInteriorHeight

/-!
# Escape of connector points in the native cable cylinder

On the entire 5|7 overlap the cable section reads the node fibre radius.
Along the actual positive 9→7 connector that radius is bounded below by
its initial value, which tends to the deleted cuff (X l.537–539, 597–605).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

/-- On the physical overlap of the C end and the node, the node fibre
radius is precisely the section orbit's distance from 1. -/
theorem taperedRightCollar_node_fiberRadius (p : Section × Band)
    (hx : taperedRightCollar p ∈ slotFiveSevenChart.source) :
    ‖(slotFiveSevenChart (taperedRightCollar p)).1 - 2‖ = ‖sectionOrbit p.1.val - 1‖ := by
  let q := (taperedProduct p).val
  have ht := taperedBlock_subset (taperedProduct p)
  have hc := slotFiveSevenChart.map_source hx
  rw [slotFiveSevenChart_target] at hc
  have hb : filledBase (taperedRightCollar p) ∈ baseEndAnnulus 1 :=
    (filledBase_eq_slotFiveSevenChart hx).symm ▸ hc.2
  rw [taperedRightCollar_base] at hb
  have hα : q.1 ≠ 0 := by
    intro hz
    have hh : 0 < ‖1 + q.1 - 1‖ := hb.1
    simp [hz] at hh
  have hβ : q.2 ≠ 0 := by
    rw [seamSevenWeightedChart_target] at ht
    exact ht.2.2.2.elim And.right (fun h ↦ norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans h.1))
  have hr := seamSevenWeightedChart_symm_regular ht hα hβ
  have hm := slotFiveSevenChart_stationary_mem seamSevenRegion seamSevenRegion_fixed
    (fillInv_mem_seamSevenProductChart_target ht hα hβ) (hr ▸ hx)
  have ho : q.1 ^ 2 * q.2 = sectionOrbit p.1.val := taperedProduct_orbit p
  have hf : (fillInv q).1 - 2 = sectionOrbit p.1.val - 1 := by
    change 1 + q.1 ^ 2 * q.2 - 2 = _
    rw [ho]
    ring
  let s : cuffRegion fixedCuffBase := ⟨p.1, ⟨hf ▸ hm.1.1, p.1.property.1⟩⟩
  obtain ⟨ht', he⟩ := outerCableNode_overlap s p.2
  have he' : slotFiveSevenChart (taperedRightCollar p) = outerCableNodeParam s p.2 :=
    he ▸ slotFiveSevenChart.right_inv ht'
  rw [he', outerCableNodeParam_fiberRadius]
  simp only [cuffDepth, sub_sub_cancel]
  rfl

/-- Any cylinder representatives of a family of varying-time connector
points escape in the cable cylinder as the cap radius tends to its inner edge. -/
theorem outerCableCoreConnector_rightEnd_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (t : ι → I) (p : ι → Section × Band)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0))
    (he : ∀ᶠ i in l, outerCableCoreConnector (s i) (outerCrossingBand (s i)) (t i) = taperedRightCollar (p i))
    (y : Cylinder) : ¬ Tendsto (fun i ↦ rightEnd (p i)) l (𝓝 y) := by
  intro hy
  have hc : Continuous (fun v : Cylinder ↦ ‖sectionOrbit v.1.val - 1‖) :=
    ((continuous_sectionOrbit.comp (continuous_subtypeVal.comp continuous_fst)).sub continuous_const).norm
  have hu := hc.continuousAt.tendsto.comp hy
  have hl := (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub hd
  rw [sub_zero] at hl
  have hle : (3 / 2 : ℝ) ≤ ‖sectionOrbit y.1.val - 1‖ := by
    apply le_of_tendsto_of_tendsto hl hu
    filter_upwards [he] with i hi
    let h := outerCrossingBand (s i)
    have hn := (outerCableCoreConnector_phases (s i) h (t i)).1
    have hf := outerCableCoreConnector_fiberRadius (s i) h (t i)
    rw [hi, taperedRightCollar_node_fiberRadius (p i) (hi ▸ hn), outerCableNodeParam_fiberRadius] at hf
    change 3 / 2 - cuffDepth (s i) ≤ ‖sectionOrbit (p i).1.val - 1‖
    rw [hf]
    exact (convex_Ici (3 / 2 - cuffDepth (s i))).lineMap_mem
      (show 3 / 2 - cuffDepth (s i) ≤ 3 / 2 - cuffDepth (s i) from le_rfl)
      (show 3 / 2 - cuffDepth (s i) ≤ 2 + cuffDepth (s i) by linarith [(cuffDepth_bounds (s i)).1]) (t i).property
  exact (not_lt_of_ge hle) y.1.property.1

end ExoticS4.KnotBar.CableBar
