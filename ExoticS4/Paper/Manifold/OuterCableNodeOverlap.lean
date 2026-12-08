import ExoticS4.Paper.Manifold.CableBoundaryCollars
import ExoticS4.Paper.Manifold.CableTaper
import ExoticS4.Paper.Manifold.PantsDegree
import ExoticS4.Paper.Manifold.NodeSlots

/-!
# The stationary torus coordinates at the C end of the outer cable strip

On the entire tapered part of the outer cuff, the seam-seven product chart
and the 5|7 node chart give the same physical point. The base phase of the
node is the inverse regular-fibre parameter. The fibre phase of the node
is the orbit angle times this inverse (X l.505–509, 537–539, 597–605).
-/

set_option autoImplicit false

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar
namespace CableBar

/-- The two centred complex coordinates of the C node, with its centres
restored, on the tapered outer cable cuff. -/
def outerCableNodeParam (s : cuffRegion fixedCuffBase) (h : Band) : ℂ × ℂ :=
  let α := (taperedProduct (s.val, h)).val.1
  (2 + (sectionOrbit s.val.val - 1) * PantsShear.phase α, 1 + α)

private theorem cuff_orbit_ne_zero (s : cuffRegion fixedCuffBase) : sectionOrbit s.val.val ≠ 0 := by
  intro hz
  have hs : (5 / 4 : ℝ) < ‖sectionOrbit s.val.val - 1‖ := s.property.1
  norm_num [hz] at hs

private theorem outerCableNode_bounds (s : cuffRegion fixedCuffBase) (h : Band) :
    let q := (taperedProduct (s.val, h)).val
    q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ (fillInv q).1 ∈ nodeAnnulus 2 ∧ fillInv q ∈ seamSevenRegion := by
  dsimp only
  let q := (taperedProduct (s.val, h)).val
  have ho : q.1 ^ 2 * q.2 = sectionOrbit s.val.val := taperedProduct_orbit _
  have hn : q.1 ^ 2 * q.2 ≠ 0 := ho ▸ cuff_orbit_ne_zero s
  have hα : q.1 ≠ 0 := fun hz ↦ hn (by simp [hz])
  have hβ : q.2 ≠ 0 := fun hz ↦ hn (by simp [hz])
  have ht := taperedBlock_subset (taperedProduct (s.val, h))
  rw [seamSevenWeightedChart_target] at ht
  have hsize : ‖(fillInv q).1 - 2‖ = ‖sectionOrbit s.val.val - 1‖ := by
    apply congrArg norm
    change 1 + q.1 ^ 2 * q.2 - 2 = _
    rw [ho]
    ring
  have hr : (5 / 4 : ℝ) < ‖(fillInv q).1 - 2‖ ∧ ‖(fillInv q).1 - 2‖ < 3 / 2 :=
    hsize ▸ s.property
  refine ⟨hα, hβ, ⟨hr.1, by linarith [hr.2]⟩, hr.2, ?_⟩
  change 0 < ‖1 + q.1 - 1‖ ∧ ‖1 + q.1 - 1‖ < 1 / 4
  simpa only [add_sub_cancel_left] using And.intro (norm_pos_iff.mpr hα) ht.1

/-- The two physical inverse charts agree on the whole tapered outer cuff.
The displayed parameter belongs to the actual 5|7 chart target. -/
theorem outerCableNode_overlap (s : cuffRegion fixedCuffBase) (h : Band) :
    outerCableNodeParam s h ∈ slotFiveSevenChart.target ∧
      slotFiveSevenChart.symm (outerCableNodeParam s h) = taperedRightCollar (s.val, h) := by
  let q := (taperedProduct (s.val, h)).val
  have ⟨hα, hβ, ha, hp⟩ := outerCableNode_bounds s h
  have ho : q.1 ^ 2 * q.2 = sectionOrbit s.val.val := taperedProduct_orbit _
  have he : outerCableNodeParam s h =
      (2 + ((fillInv q).1 - 2) * (((fillInv q).2 - 1) / (‖(fillInv q).2 - 1‖ : ℂ)), (fillInv q).2) := by
    change (2 + (sectionOrbit s.val.val - 1) * PantsShear.phase q.1, 1 + q.1) = _
    simp only [fillInv, add_sub_cancel_left, PantsShear.phase, ho]
    congr 3
    ring
  constructor
  · rw [slotFiveSevenChart_target]
    refine ⟨?_, hp.2⟩
    change (5 / 4 : ℝ) < ‖2 + (sectionOrbit s.val.val - 1) * PantsShear.phase q.1 - 2‖ ∧
      ‖2 + (sectionOrbit s.val.val - 1) * PantsShear.phase q.1 - 2‖ < 9 / 4
    have hu : ‖PantsShear.phase q.1‖ = 1 := by
      rw [PantsShear.phase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hα)]
    rw [add_sub_cancel_left, norm_mul, hu, mul_one]
    exact ⟨s.property.1, lt_trans s.property.2 (by norm_num)⟩
  · rw [he, slotFiveSevenChart_symm_inner ha hp]
    exact (seamSevenWeightedChart_symm_regular (taperedBlock_subset _) hα hβ).symm

/-- The stationary node phases as a function of the two actual cap torus
coordinates. In the order (regular fibre, orbit direction) these are
(orbit direction / regular fibre, inverse regular fibre). -/
theorem outerCableNode_torus (s : cuffRegion fixedCuffBase) (h : Band) :
    let y := taperedRightCollar (s.val, h)
    let v := (fixedCuffTorus s).2
    let u := (fixedCuffTorus s).1.1
    (PantsShear.phase ((slotFiveSevenChart y).1 - 2),
      PantsShear.phase ((slotFiveSevenChart y).2 - 1)) = ((u : ℂ) / (v : ℂ), (v : ℂ)⁻¹) := by
  have ⟨ht, he⟩ := outerCableNode_overlap s h
  have hc : slotFiveSevenChart (taperedRightCollar (s.val, h)) = outerCableNodeParam s h :=
    he ▸ slotFiveSevenChart.right_inv ht
  dsimp only
  rw [hc]
  let α := (taperedProduct (s.val, h)).val.1
  have hs : Real.sqrt ‖sectionOrbit s.val.val‖ = ‖s.val.val.1‖ := by
    rw [show ‖sectionOrbit s.val.val‖ = ‖s.val.val.1‖ ^ 2 by simp [sectionOrbit, norm_pow], Real.sqrt_sq (norm_nonneg _)]
  have hv : PantsShear.phase α = ((fixedCuffTorus s).2 : ℂ)⁻¹ := by
    rw [taperedProduct_transverse_phase]
    change s.val.val.1 / (‖s.val.val.1‖ : ℂ) = ((Real.sqrt ‖sectionOrbit s.val.val‖ : ℂ) / s.val.val.1)⁻¹
    rw [inv_div, hs]
  change (PantsShear.phase (2 + (sectionOrbit s.val.val - 1) * PantsShear.phase α - 2),
    PantsShear.phase (1 + α - 1)) = _
  rw [add_sub_cancel_left, add_sub_cancel_left, PantsShear.phase_mul, hv]
  have hph : PantsShear.phase (((fixedCuffTorus s).2 : ℂ)⁻¹) = ((fixedCuffTorus s).2 : ℂ)⁻¹ := by
    simp [PantsShear.phase]
  rw [hph, div_eq_mul_inv ((fixedCuffTorus s).1.1 : ℂ) ((fixedCuffTorus s).2 : ℂ)]
  rfl

end CableBar
end ExoticS4.KnotBar
