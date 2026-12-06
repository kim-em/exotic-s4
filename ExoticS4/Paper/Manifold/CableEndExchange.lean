import ExoticS4.Paper.Manifold.CableOrbitInversion
import ExoticS4.Paper.Manifold.CableOrbitMatch

/-!
# The end exchange of the weighted cable sections

The two ordinary matches of bar 67 exchange the puncture end and the outside
end. The map fixes the cone point and lifts to the actual B and C sections,
with reversed regular fibers (X l.605, 619–623, 646–647).
-/

set_option autoImplicit false

open Set Metric Topology

namespace ExoticS4.KnotBar.CableBar

noncomputable section

private def leftOrbitDisk : LeftOrbit ≃ₜ ↥(ball (0 : ℂ) (9 / 4) \ {1}) :=
  Homeomorph.setCongr (by
    ext z
    change (‖z‖ < (3 / 2 : ℝ) ^ 2 ∧ z ≠ 1) ↔ z ∈ ball (0 : ℂ) (9 / 4) \ {1}
    norm_num [mem_ball_zero_iff])

private def rightOrbitDisk : RightOrbit ≃ₜ ↥(ball (1 : ℂ) (3 / 2) \ {2}) :=
  Homeomorph.setCongr (by
    ext z
    change (‖z - 1‖ < 3 / 2 ∧ z ≠ 2) ↔ z ∈ ball (1 : ℂ) (3 / 2) \ {2}
    simp [mem_ball, dist_eq_norm])

/-- The concrete orbit match that exchanges the ordinary ends and fixes the cone
point in Table 2 (X l.605, 619–623). -/
def endExchange : OrbitMatch where
  base := leftOrbitDisk.trans (swappedOrbitDisks.trans rightOrbitDisk.symm)
  factor := swappedOrbitMultiplier.comp leftOrbitDisk.toContinuousMap
  factor_ne_zero z := swappedOrbitMultiplier_ne_zero (leftOrbitDisk z)
  base_eq z := swappedOrbitDisks_eq_mul (leftOrbitDisk z)

/-- This exchange lifts without removing the cone point from either section.
The B regular action has the opposite weight convention to the C action. -/
def sectionEndExchange : LeftSection ≃ₜ Section :=
  endExchange.sectionHomeomorph

theorem endExchange_cone (z : LeftOrbit) (hz : z.val = 0) :
    (endExchange.base z).val = 0 :=
  swappedOrbitDisks_zero (leftOrbitDisk z) hz

theorem sectionEndExchange_orbit (p : LeftSection) :
    rightOrbitMap (sectionEndExchange p) = endExchange.base (leftOrbitMap p) :=
  endExchange.sectionHomeomorph_orbit p

theorem sectionEndExchange_weightedRotate (u : Circle) (p : LeftSection) :
    let q : LeftSection := ⟨OrbitMatch.weightedRotate u p.val, by
      change sectionOrbit (OrbitMatch.weightedRotate u p.val) ∈ LeftOrbit
      rw [OrbitMatch.weightedRotate_orbit]
      exact p.property⟩
    (sectionEndExchange q).val = OrbitMatch.weightedRotate u (sectionEndExchange p).val :=
  endExchange.sectionHomeomorph_weightedRotate u p

/-- The two normalized cable collars are disjoint in the filled core. A point
of the B collar lies in the bundle over the B annulus. Any point of the C
collar that lies in the bundle projects to the C annulus. -/
theorem disjoint_cableProductCollars :
    Disjoint (range leftProductCollar) (range rightCollar) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, he⟩
  let q₆ := seamSixProduct.symm p
  let x := seamSixBundleChart.symm q₆.val
  have hx : leftProductCollar p = OpenGlue.inl fillGlue x := rfl
  have hB : BundleSpace.proj x ∈ baseEndAnnulus 0 := by
    rw [show BundleSpace.proj x = q₆.val.2 from seamSixBundleChart_symm_proj q₆.property]
    exact q₆.property.left
  have hC : OpenGlue.inl fillGlue x ∈ seamSevenCableChart.source := by
    rw [← hx, ← he]
    exact seamSevenCableChart.map_target (seamSevenCableChart_target.symm ▸
      (seamSevenProduct.symm q).property)
  have hC' := seamSevenWeightedChart_inl_base hC.1
  exact (not_lt_of_ge (baseEndAnnulus_one_re hC').le) (baseEndAnnulus_zero_re hB)

private def matchRadii : Band ≃ₜ LeftBand :=
  (affineHomeomorph (1 / 6 : ℝ) (-1 / 12) (by norm_num)).subtype (by
    intro r
    change (1 / 2 < r ∧ r < 2) ↔
      0 < (1 / 6 : ℝ) * r + (-1 / 12) ∧ (1 / 6 : ℝ) * r + (-1 / 12) < 1 / 4
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩)

private def reparametrizeB : Section × Band ≃ₜ LeftSection × LeftBand :=
  sectionEndExchange.symm.prodCongr matchRadii

/-- Express the B collar coordinates in the common parameters of the bar. -/
abbrev matchedLeftParameters : LeftSection × LeftBand ≃ₜ Section × Band :=
  reparametrizeB.symm

/-- The concrete B and C collars in the common interval-product parameters.
This gives the topological open gluing of the full cable sections. -/
def matchedEndCollars : EndCollars where
  left := leftProductCollar ∘ reparametrizeB
  right := rightCollar
  left_open := isOpenEmbedding_leftProductCollar.comp reparametrizeB.isOpenEmbedding
  right_open := isOpenEmbedding_rightCollar
  disjoint := disjoint_cableProductCollars.mono_left (range_comp_subset_range _ _)

/-- The common parameters recover the given B collar point (X l.619–623). -/
theorem matchedEndCollars_left (p : LeftSection × LeftBand) :
    matchedEndCollars.left (matchedLeftParameters p) = leftProductCollar p :=
  congrArg leftProductCollar (reparametrizeB.apply_symm_apply p)

/-- The full cable product attached to the filled core using the end exchange. -/
abbrev MatchedSpace := Space matchedEndCollars

end

end ExoticS4.KnotBar.CableBar
