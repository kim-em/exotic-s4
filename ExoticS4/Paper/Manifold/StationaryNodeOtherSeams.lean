import ExoticS4.Paper.Manifold.StationaryNodeSlit
import ExoticS4.Paper.Manifold.CableSeamZeroOverlap

/-!
# Attaching regions disjoint from the 5|7 node

The actual slit representatives lie over the C annulus and their fibre lies
between radii 5/4 and 9/4 about 2 (X l.505–509, 537–539). These bounds exclude
seams 0, 1, 2, 3, 4 and the B end of the cable.
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar

open BarPantsCollar BarAttachment CableBar

private theorem node_base {x : OSpace} (hx : x ∈ slotFiveSevenChart.source) : filledBase x ∈ baseEndAnnulus 1 := by
  rw [filledBase_eq_slotFiveSevenChart hx]
  have h := slotFiveSevenChart.map_source hx
  rw [slotFiveSevenChart_target] at h
  exact h.2

private theorem node_base_not_small {x : OSpace} (hx : x ∈ slotFiveSevenChart.source) (h : ‖filledBase x‖ < 1 / 4) :
    False := by
  have hn := norm_sub_norm_le (1 : ℂ) (filledBase x)
  rw [norm_one, norm_sub_rev] at hn
  linarith [(node_base hx).2]

/-- No member of the stationary bar-12 collar lies in the actual 5|7 node. -/
theorem disjoint_slotFiveSevenChart_barTwelve : Disjoint slotFiveSevenChart.source barTwelveSeamPair.chart.target := by
  rw [SeamPair.target_eq_range, Set.disjoint_left]
  rintro _ hx ⟨d | d, rfl⟩
  · change seamOneChart.symm (seamOneCoord d) ∈ _ at hx
    have hm := seamOneCoord_mem d
    rw [seamOneChart_symm_eq_region _ hm] at hx
    have hu := (slotFiveSevenChart_stationary_mem _ _ (mem_region_target_one hm) hx).1.1
    let f := (seamOneCoord d).1
    have h := norm_add_le (f - 3) (1 : ℂ)
    rw [show f - 3 + 1 = f - 2 by ring, norm_one] at h
    change 5 / 4 < ‖f - 2‖ at hu
    have hs : ‖f - 3‖ < (1 / 16 : ℝ) * pantsTaper (seamOneCoord d).2 := hm.2.2
    linarith [pantsTaper_lt_one (seamOneCoord d).2]
  · change seamTwoChart.symm (seamTwoParam d) ∈ _ at hx
    rw [seamTwoParam_apply] at hx
    have hm := seamTwoCoord_mem d
    rw [seamTwoChart_symm_eq_region _ hm] at hx
    have hu := (slotFiveSevenChart_stationary_mem _ _ (mem_region_target_two hm) hx).1.2
    have h := norm_sub_norm_le (seamTwoCoord d).1 (2 : ℂ)
    norm_num at h
    linarith [seamTwoImage_norm_gt hm]

/-- The B seam-four collar has small physical base. -/
theorem seamFourCollar_base_bound (d : Domain) : ‖filledBase (seamFourCollar d)‖ < 1 / 4 := by
  change ‖filledBase (seamFourChart.symm (seamFourParam d))‖ < _
  rw [seamFourParam_apply]
  have hm := seamFourImage_subset_target (seamFourCoord_mem d)
  change ‖filledBase ((stationaryRegionOSpaceChart seamFourRegion seamFourRegion_fixed).symm (seamFourCoord d))‖ < _
  rw [filledBase_stationary_symm _ _ hm]
  rw [seamFourChart_target] at hm
  simpa only [sub_zero] using hm.2.2

/-- The B base collar of seam four misses the C node. -/
theorem seamFourCollar_notMem_slotFiveSevenChart (d : Domain) : seamFourCollar d ∉ slotFiveSevenChart.source :=
  fun hx ↦ node_base_not_small hx (seamFourCollar_base_bound d)

/-- All points of the B-end tapered cable collar have small physical base. -/
theorem taperedLeftCollar_base_bound (p : Section × Band) : ‖filledBase (taperedEndCollars.left p)‖ < 1 / 4 := by
  obtain ⟨v, hv⟩ := matchedEndCollars_left_subset (mem_range_self p)
  let q := seamSixProduct.symm v
  change ‖filledBase (matchedEndCollars.left p)‖ < _
  rw [← hv]
  change ‖filledBase (bundleInclusion (seamSixBundleChart.symm q.val))‖ < _
  rw [filledBase_bundle, seamSixBundleChart_symm_proj q.property]
  simpa only [sub_zero] using q.property.1.2

/-- The B end of the actual tapered cable misses the C node. -/
theorem taperedLeftCollar_notMem_slotFiveSevenChart (p : Section × Band) :
    taperedEndCollars.left p ∉ slotFiveSevenChart.source := fun hx ↦ node_base_not_small hx (taperedLeftCollar_base_bound p)

private theorem native_seamZero_not_node {q : ℂ × ℂ} (hn : q.1 ∈ nodeAnnulus 2) (hf : q.1 ∉ punctures) (p : Domain)
    (he : (q.2 ∈ baseA ∧ seamZeroBarCollar p = bundleInclusion (ptA q)) ∨
      (q.2 ∈ baseB ∧ seamZeroBarCollar p = bundleInclusion (ptB q))) : False := by
  rcases seamZeroBarCollar_native_fiber hf p he with hp | hm
  · have h := norm_sub_le (q.1 - 1) (1 : ℂ)
    rw [show q.1 - 1 - 1 = q.1 - 2 by ring, norm_one] at h
    linarith [hn.1]
  · have h := norm_sub_le (q.1 + 1) (q.1 - 2)
    rw [show q.1 + 1 - (q.1 - 2) = 3 by ring] at h
    norm_num at h
    linarith [hn.2]

/-- The actual marked bar-03 collar misses the 5|7 node on both branches. -/
theorem disjoint_slotFiveSevenChart_barZeroThree :
    Disjoint slotFiveSevenChart.source barZeroThreeMarkedSeamPair.chart.target := by
  rw [SeamPair.target_eq_range, Set.disjoint_left]
  rintro _ hx ⟨d | d, rfl⟩
  · rw [barZeroThreeMarkedSeamPair_inl] at hx
    rcases slotFiveSevenChart_source_cases hx with ⟨p, hp, he, _⟩ | ⟨p, hp, he, _⟩
    · apply native_seamZero_not_node hp.1 p.property.1 d
      exact .inl ⟨p.property.2, he.symm.trans (by rw [ptA_of_mem p.property]; rfl)⟩
    · apply native_seamZero_not_node hp.1 p.property.1 d
      exact .inr ⟨p.property.2, he.symm.trans (by rw [ptB_of_mem p.property]; rfl)⟩
  · rw [barZeroThreeMarkedSeamPair_inr] at hx
    let p := collarBelow barZeroThreeHeight (d.1, barZeroThreePantsSwap d.2.1, d.2.2)
    have h := norm_sub_norm_le (filledBase (seamThreeBarCollar p)) 1
    rw [norm_one] at h
    linarith [seamThreeBarCollar_base_bound p, (node_base hx).2]

end ExoticS4.KnotBar
