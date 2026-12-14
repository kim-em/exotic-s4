import ExoticS4.Paper.Manifold.PlanarHandlebodyBasedStrip
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapBasis

/-! # One crossing between successive real gaps

At height zero, the real segments on either end of a cut strip stay in the
central region. With lower basing paths, the resulting path between consecutive
gaps gives the successive difference in the cumulative basis (X 1489–1496).
-/

open Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private def realGapCoordinate {g : ℕ} (k : Fin (g + 1)) (r : I) : ℝ :=
  3 * (k.val : ℝ) + 1 + (r : ℝ)

private theorem realGapCoordinate_mem_region {g : ℕ} (k : Fin (g + 1)) (r : I) :
    (realGapCoordinate k r : ℂ) ∈ Region g := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, outerRadius]
    · unfold realGapCoordinate
      linarith [r.property.2, (show (k.val : ℝ) ≤ g by
        exact_mod_cast Nat.le_of_lt_succ k.isLt)]
    · unfold realGapCoordinate
      linarith [r.property.1, Nat.cast_nonneg (α := ℝ) k.val]
  · rw [holeCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, le_abs]
    by_cases h : k.val ≤ j.val
    · right
      unfold realGapCoordinate
      linarith [r.property.2, (show (k.val : ℝ) ≤ j.val by exact_mod_cast h)]
    · left
      unfold realGapCoordinate
      linarith [r.property.1, (show (j.val : ℝ) + 1 ≤ k.val by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge h))]

/-- The real segment at height zero with abscissae from `3k+1` to `3k+2`
lies in the central region, including for the first and last gaps
(X 1489–1496). -/
def realGapCentralSegment {g : ℕ} (k : Fin (g + 1)) :
    C(I, (cutHandleStarCover g).U) where
  toFun r := ⟨productHomeomorph g
    (⟨(realGapCoordinate k r : ℂ), realGapCoordinate_mem_region k r⟩, cutDiskCenter.2),
    (cutClosedHandles g).core_subset_center (by
      change ((productHomeomorph g).symm (productHomeomorph g _)).1 ∈ PlanarCore g
      rw [Homeomorph.symm_apply_apply]
      exact fun _ => Or.inr (by simp))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (productHomeomorph g).continuous.comp (by unfold realGapCoordinate; fun_prop)

/-- The real gap segment has its prescribed abscissa and zero height
(X 1489–1496). -/
theorem realGapCentralSegment_val {g : ℕ} (k : Fin (g + 1)) (r : I) :
    (realGapCentralSegment k r).val.val = (((3 * (k.val : ℝ) + 1 + (r : ℝ) : ℝ) : ℂ), 0) := by
  norm_num [realGapCentralSegment, realGapCoordinate, productHomeomorph_apply, cutDiskCenter]

private theorem realGapCentralSegment_left_wall {g : ℕ} (i : Fin g) :
    realGapCentralSegment i.castSucc 1 = wallCentralPoint i false := by
  apply Subtype.ext
  apply Subtype.ext
  rw [realGapCentralSegment_val]
  simp [wallCentralPoint, wallCoreCircle, closedWall, wallPoint, wallCenter, wallRadius, holeCenter]
  ring

private theorem realGapCentralSegment_right_wall {g : ℕ} (i : Fin g) :
    realGapCentralSegment i.succ 0 = wallCentralPoint i true := by
  apply Subtype.ext
  apply Subtype.ext
  rw [realGapCentralSegment_val]
  simp [wallCentralPoint, wallCoreCircle, closedWall, wallPoint, wallCenter, wallRadius, holeCenter]
  ring

private def gapToStrip {g : ℕ} (i : Fin g) (r : I) :
    Path (realGapCentralSegment i.castSucc r) (wallCentralPoint i false) :=
  ((segmentPath r 1).map (realGapCentralSegment i.castSucc).continuous).cast
    rfl (realGapCentralSegment_left_wall i).symm

private def stripToGap {g : ℕ} (i : Fin g) (r : I) :
    Path (wallCentralPoint i true) (realGapCentralSegment i.succ r) :=
  ((segmentPath 0 r).map (realGapCentralSegment i.succ).continuous).cast
    (realGapCentralSegment_right_wall i).symm rfl

/-- The path between the two real gaps adjacent to hole `i`, through the
full cut strip at height zero (X 1489–1496). -/
def adjacentGapStripPath {g : ℕ} (i : Fin g) (a b : I) :
    Path (realGapCentralSegment i.castSucc a).val (realGapCentralSegment i.succ b).val :=
  ((gapToStrip i a).map continuous_subtypeVal).trans
    ((cutStripPath i).trans ((stripToGap i b).map continuous_subtypeVal))

set_option backward.isDefEq.respectTransparency false in
/-- The based path across one hole between real gaps gives the successive
difference of the cumulative gap words, at any two positions along the
real segments (X 1493–1496). -/
theorem adjacentGapStripPath_based_class {g : ℕ} (i : Fin g) (a b : I)
    (left : Arrow (cutHandleStarCover g).center (realGapCentralSegment i.castSucc a))
    (right : Arrow (cutHandleStarCover g).center (realGapCentralSegment i.succ b)) :
    toLoop (left.map (into (cutHandleStarCover g).U) ▷ α⦃adjacentGapStripPath i a b⦄ ▷
      (right.map (into (cutHandleStarCover g).U)).symm) =
      (cumulativeSolidWord i.castSucc)⁻¹ * cumulativeSolidWord i.succ := by
  rw [cumulativeSolidWord_succ, inv_mul_cancel_left]
  simpa only [adjacentGapStripPath, Path.Homotopic.Quotient.mk_trans, map_trans, map_rev,
    rev_trans, rev_rev, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.trans_assoc]
    using cutStripPath_based_class i (left ▷ α⦃gapToStrip i a⦄)
      (right ▷ α⦃stripToGap i b⦄.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The strip crossing and its real end segments stay in the closed upper
half of the solid (X 1493–1496). -/
theorem adjacentGapStripPath_runsIn_upper {g : ℕ} (i : Fin g) (a b : I) :
    RunsIn {x : Solid g | 0 ≤ x.val.1.im} α⦃adjacentGapStripPath i a b⦄ := by
  rw [adjacentGapStripPath, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans]
  refine (RunsIn.mk (fun r => ?_)).comp
    ((RunsIn.mk (fun r => ?_)).comp (RunsIn.mk (fun r => ?_)))
  · change 0 ≤ ((realGapCentralSegment _ _).val.val.1).im
    rw [realGapCentralSegment_val, Complex.ofReal_im]
  · change 0 ≤ (closedCutHandle i ((0, ⟨1 / 2, by norm_num⟩), r)).val.1.im
    rw [closedCutHandle_upperWall]
    simp [wallCoreCircle, closedWall, wallPoint, wallCenter, wallRadius, holeCenter,
      upperWallAngle, Circle.coe_upperSemicircle]
  · change 0 ≤ ((realGapCentralSegment _ _).val.val.1).im
    rw [realGapCentralSegment_val, Complex.ofReal_im]

end ExoticS4.KnotBar.PlanarHandlebody
