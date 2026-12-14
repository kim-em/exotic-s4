import ExoticS4.Paper.Manifold.PlanarHandlebodyGapStripWords
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCircles
import ExoticS4.Paper.Manifold.PlanarHandlebodyLowerJunctionWords

/-! # Relative homotopies for the real-gap semicircles

The upper semicircle can be replaced by the ordered cut strips and intervening
real segments. The lower return lies in the contractible central region
(X 1489–1496).
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

local instance (g : ℕ) : ContractibleSpace (cutClosedHandles g).core :=
  contractible_solidCore g

private local instance {g : ℕ} : ContractibleSpace (cutHandleStarCover g).U :=
  (cutClosedHandles g).contractible_center

private def realGapPath {g : ℕ} (i : Fin (g + 1)) (a b : I) :
    Path (realGapCentralSegment i a).val (realGapCentralSegment i b).val :=
  ((segmentPath a b).map (realGapCentralSegment i).continuous).map continuous_subtypeVal

private abbrev firstHole {g : ℕ} {i j : Fin (g + 1)} (h : i < j) : Fin g :=
  ⟨i.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩

/-- Follow the cut strips from left to right, joining them at parameter zero
of each intervening real gap. The two endpoints can lie anywhere on their
real gap segments (X 1489–1496). -/
def gapStripPath {g : ℕ} (i j : Fin (g + 1)) (h : i ≤ j) (a b : I) :
    Path (realGapCentralSegment i a).val (realGapCentralSegment j b).val :=
  if hl : i < j then
    let k := firstHole hl
    (adjacentGapStripPath k a 0).trans
      (gapStripPath k.succ j (Nat.succ_le_of_lt hl) 0 b)
  else
    (realGapPath i a b).cast rfl
      (congrArg (fun m => (realGapCentralSegment m b).val) (le_antisymm h (le_of_not_gt hl))).symm
termination_by j.val - i.val
decreasing_by
  exact Nat.sub_succ_lt_self _ _ hl

/-- A basing path from the common basepoint to a real point through the
original contractible central region (X 1493–1496). -/
def gapCentralTail {g : ℕ} (i : Fin (g + 1)) (a : I) :
    Path (cutHandleStarCover g).center (realGapCentralSegment i a) :=
  PathConnectedSpace.somePath _ _

private theorem basedPath_join {X : Type*} [TopologicalSpace X] {o x y z : X}
    (a : Arrow o x) (b : Arrow o y) (c : Arrow o z) (p : Arrow x y) (q : Arrow y z) :
    toLoop (a ▷ (p ▷ q) ▷ c.symm) =
      toLoop (a ▷ p ▷ b.symm) * toLoop (b ▷ q ▷ c.symm) := by
  simp [← toLoop_trans, Path.Homotopic.Quotient.trans_assoc]

private theorem centralPath_based_class {g : ℕ} {x y : (cutHandleStarCover g).U}
    (left : Arrow (cutHandleStarCover g).center x)
    (right : Arrow (cutHandleStarCover g).center y)
    (p : Arrow x.val y.val) (hp : RunsIn (cutHandleStarCover g).U p) :
    toLoop (left.map (into (cutHandleStarCover g).U) ▷ p ▷
      (right.map (into (cutHandleStarCover g).U)).symm) = 1 := by
  rw [((RunsIn.induced left).comp (hp.comp (RunsIn.induced right).rev)).eq
    (RunsIn.refl (cutHandleStarCover g).center.property), toLoop_refl]

set_option maxHeartbeats 500000 in
-- Elaborating the recursive quotient identity requires reducing the subtype endpoints.
/-- With arbitrary central basing paths, the strips across all holes between
the gaps give the difference of the two cumulative words (X 1493–1496). -/
theorem gapStripPath_based_class {g : ℕ} (i j : Fin (g + 1)) (h : i ≤ j) (a b : I)
    (left : Arrow (cutHandleStarCover g).center (realGapCentralSegment i a))
    (right : Arrow (cutHandleStarCover g).center (realGapCentralSegment j b)) :
    toLoop (left.map (into (cutHandleStarCover g).U) ▷ α⦃gapStripPath i j h a b⦄ ▷
      (right.map (into (cutHandleStarCover g).U)).symm) =
      (cumulativeSolidWord i)⁻¹ * cumulativeSolidWord j := by
  by_cases hl : i < j
  · rw [gapStripPath, dite_eq_left hl, Path.Homotopic.Quotient.mk_trans]
    let middle := α⦃gapCentralTail (firstHole hl).succ 0⦄
    rw [basedPath_join _ (middle.map (into _))]
    have hfirst := adjacentGapStripPath_based_class (firstHole hl) a 0 left middle
    have hrest := gapStripPath_based_class (firstHole hl).succ j (Nat.succ_le_of_lt hl)
      0 b middle right
    exact (congrArg₂ (· * ·) hfirst hrest).trans (by simp)
  · obtain rfl : i = j := le_antisymm h (le_of_not_gt hl)
    rw [gapStripPath, dite_eq_right hl, Path.cast_rfl_rfl, inv_mul_cancel]
    exact centralPath_based_class left right _ (RunsIn.induced
      α⦃(segmentPath a b).map (realGapCentralSegment i).continuous⦄)
termination_by j.val - i.val
decreasing_by
  exact Nat.sub_succ_lt_self _ _ hl

private theorem gapStripPath_runsIn_upper {g : ℕ} (i j : Fin (g + 1)) (h : i ≤ j)
    (a b : I) : RunsIn {x : Solid g | 0 ≤ x.val.1.im} α⦃gapStripPath i j h a b⦄ := by
  by_cases hl : i < j
  · rw [gapStripPath, dite_eq_left hl, Path.Homotopic.Quotient.mk_trans]
    exact (adjacentGapStripPath_runsIn_upper (firstHole hl) a 0).comp
      (gapStripPath_runsIn_upper (firstHole hl).succ j (Nat.succ_le_of_lt hl) 0 b)
  · obtain rfl : i = j := le_antisymm h (le_of_not_gt hl)
    rw [gapStripPath, dite_eq_right hl, Path.cast_rfl_rfl]
    apply RunsIn.mk
    intro r
    change 0 ≤ (realGapCentralSegment i (segmentPath a b r)).val.val.1.im
    rw [realGapCentralSegment_val, Complex.ofReal_im]
termination_by j.val - i.val
decreasing_by
  exact Nat.sub_succ_lt_self _ _ hl

-- The reflection used in #2245, restricted here to the comparison of paths
-- in the two closed imaginary half-planes of the same solid.
private theorem planar_reflection (g : ℕ) (z : ℂ) :
    planar g (starRingEnd ℂ z) = planar g z := by
  have hn (i : Fin g) : ‖starRingEnd ℂ z - holeCenter i‖ = ‖z - holeCenter i‖ := by
    rw [show starRingEnd ℂ z - holeCenter i = starRingEnd ℂ (z - holeCenter i) from by
      rw [map_sub, show starRingEnd ℂ (holeCenter i) = holeCenter i from RCLike.conj_ofReal _],
      Complex.norm_conj]
  simp only [planar, polynomial, outerFactor, holeFactor, Complex.norm_conj, hn]

private def solidReflection (g : ℕ) : Solid g ≃ₜ Solid g where
  toFun x := ⟨(starRingEnd ℂ x.val.1, x.val.2), by
    simpa only [Solid, mem_ofPred_eq, equation, planar_reflection] using x.property⟩
  invFun x := ⟨(starRingEnd ℂ x.val.1, x.val.2), by
    simpa only [Solid, mem_ofPred_eq, equation, planar_reflection] using x.property⟩
  left_inv x := Subtype.ext (Prod.ext (Complex.conj_conj _) rfl)
  right_inv x := Subtype.ext (Prod.ext (Complex.conj_conj _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem upperHalf_path_homotopic {g : ℕ} {x y : Solid g} {p q : Path x y}
    (hp : RunsIn {z : Solid g | 0 ≤ z.val.1.im} α⦃p⦄)
    (hq : RunsIn {z : Solid g | 0 ≤ z.val.1.im} α⦃q⦄) : p.Homotopic q := by
  let U : Set (Solid g) := solidReflection g ⁻¹' (cutHandleStarCover g).U
  let : ContractibleSpace U :=
    ((solidReflection g).sets (s := U) (t := (cutHandleStarCover g).U) rfl).contractibleSpace
  have h : {z : Solid g | 0 ≤ z.val.1.im} ⊆ U := fun z hz =>
    (cutClosedHandles g).core_subset_center
      (solid_mem_core_of_im_nonpos (solidReflection g z) (by simpa [solidReflection] using hz))
  exact Path.Homotopic.Quotient.eq.mp ((hp.mono h).eq (hq.mono h))

/-- A shifted diameter endpoint occurs at this parameter of the real
gap segment (X 1493–1496). -/
def gapShiftParameter (s : GapShift) : I :=
  ⟨1 / 2 + (s : ℝ), by constructor <;> linarith [s.property.1, s.property.2]⟩

/-- The full diameter circle at height zero, with the same angular
parametrization as its two lifts to the caps (X 1493–1496). -/
def gapCircleAtMiddle {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    C(Circle, Solid g) :=
  ⟨fun u => productHomeomorph g (gapCircleRegion hij s t u, cutDiskCenter.2),
    (productHomeomorph g).continuous.comp ((gapCircleRegion hij s t).continuous.prodMk
      continuous_const)⟩

private theorem gapCircleAtMiddle_val {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) (u : Circle) :
    (gapCircleAtMiddle hij s t u).val =
      (realDiameterCircle (gapAbscissa i.val + s.val) (gapAbscissa j.val + t.val) u, 0) := by
  norm_num [gapCircleAtMiddle, productHomeomorph_apply, cutDiskCenter]
  rfl

private theorem gapCircleAtMiddle_left {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) :
    gapCircleAtMiddle hij s t (-1) = (realGapCentralSegment i (gapShiftParameter s)).val := by
  apply Subtype.ext
  rw [gapCircleAtMiddle_val, realDiameterCircle_neg_one, realGapCentralSegment_val]
  congr 2
  unfold gapAbscissa gapShiftParameter
  push_cast
  ring

/-- Parameter one is the right gap point at height zero (X 1493–1496). -/
theorem gapCircleAtMiddle_right {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) :
    gapCircleAtMiddle hij s t 1 = (realGapCentralSegment j (gapShiftParameter t)).val := by
  apply Subtype.ext
  rw [gapCircleAtMiddle_val, realDiameterCircle_one, realGapCentralSegment_val]
  congr 2
  unfold gapAbscissa gapShiftParameter
  push_cast
  ring

/-- The actual upper semicircle at height zero, traversed left to right
(X 1493–1496). -/
def gapUpperArc {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    Path (realGapCentralSegment i (gapShiftParameter s)).val
      (realGapCentralSegment j (gapShiftParameter t)).val :=
  (wallUpperAngle.map (gapCircleAtMiddle hij s t).continuous).cast
    (gapCircleAtMiddle_left hij s t).symm (gapCircleAtMiddle_right hij s t).symm

/-- The actual lower semicircle at height zero, traversed right to left
(X 1493–1496). -/
def gapLowerArc {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    Path (realGapCentralSegment j (gapShiftParameter t)).val
      (realGapCentralSegment i (gapShiftParameter s)).val :=
  (wallLowerAngle.map (gapCircleAtMiddle hij s t).continuous).cast
    (gapCircleAtMiddle_right hij s t).symm (gapCircleAtMiddle_left hij s t).symm

private theorem wallUpperAngle_im_nonneg (r : I) : 0 ≤ (wallUpperAngle r : ℂ).im := by
  simpa only [wallUpperAngle, Path.coe_mk_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr r.property.2))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith [r.property.1]))

private theorem wallLowerAngle_im_nonpos (r : I) : (wallLowerAngle r : ℂ).im ≤ 0 := by
  simp only [wallLowerAngle, Path.coe_mk_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simpa only [neg_mul, Real.sin_neg, neg_nonpos] using
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le r.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le r.property.2)

private theorem gapCircleAtMiddle_im {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) (u : Circle) :
    (gapCircleAtMiddle hij s t u).val.1.im =
      ((gapAbscissa j.val + t.val - (gapAbscissa i.val + s.val)) / 2) * (u : ℂ).im := by
  simp [gapCircleAtMiddle_val, realDiameterCircle]

/-- The actual upper semicircle is homotopic relative to both endpoints to
the ordered strips and real gap segments (X 1493–1496). -/
theorem gapUpperArc_homotopic_strip {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : (gapUpperArc hij s t).Homotopic
      (gapStripPath i j hij.le (gapShiftParameter s) (gapShiftParameter t)) := by
  refine upperHalf_path_homotopic (RunsIn.mk (fun r => ?_)) (gapStripPath_runsIn_upper ..)
  change 0 ≤ (gapCircleAtMiddle hij s t (wallUpperAngle r)).val.1.im
  rw [gapCircleAtMiddle_im]
  exact mul_nonneg (by linarith [gapAbscissa_shifts_lt hij s.property.2 t.property.1])
    (wallUpperAngle_im_nonneg r)

/-- The upper semicircle computes the exact cumulative difference with
arbitrary central tails (X 1493–1496). -/
theorem gapUpperArc_based_class {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift)
    (left : Arrow (cutHandleStarCover g).center (realGapCentralSegment i (gapShiftParameter s)))
    (right : Arrow (cutHandleStarCover g).center (realGapCentralSegment j (gapShiftParameter t))) :
    toLoop (left.map (into (cutHandleStarCover g).U) ▷ α⦃gapUpperArc hij s t⦄ ▷
      (right.map (into (cutHandleStarCover g).U)).symm) =
      (cumulativeSolidWord i)⁻¹ * cumulativeSolidWord j := by
  rw [Path.Homotopic.Quotient.eq.mpr (gapUpperArc_homotopic_strip hij s t)]
  exact gapStripPath_based_class i j hij.le _ _ left right

private theorem solidReflection_gapPoint {g : ℕ} (i : Fin (g + 1)) (a : I) :
    solidReflection g (realGapCentralSegment i a).val = (realGapCentralSegment i a).val := by
  apply Subtype.ext
  change (starRingEnd ℂ ((realGapCentralSegment i a).val.val.1),
    (realGapCentralSegment i a).val.val.2) = (realGapCentralSegment i a).val.val
  rw [realGapCentralSegment_val]
  exact Prod.ext (RCLike.conj_ofReal _) rfl

/-- Follow the reflected cut strips from right to left in the closed lower
half of the solid (X 1493–1496). -/
def gapLowerStripReturn {g : ℕ} (i j : Fin (g + 1)) (h : i ≤ j) (a b : I) :
    Path (realGapCentralSegment j b).val (realGapCentralSegment i a).val :=
  ((gapStripPath i j h a b).symm.map (solidReflection g).continuous).cast
    (solidReflection_gapPoint j b).symm (solidReflection_gapPoint i a).symm

private theorem gapLowerStripReturn_runsIn_center {g : ℕ} (i j : Fin (g + 1)) (h : i ≤ j)
    (a b : I) : RunsIn (cutHandleStarCover g).U α⦃gapLowerStripReturn i j h a b⦄ := by
  rw [gapLowerStripReturn, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_map _ (solidReflection g).toContinuousMap,
    Path.Homotopic.Quotient.mk_symm]
  refine RunsIn.cast _ _ ((gapStripPath_runsIn_upper i j h a b).rev.map ?_)
  intro z hz
  exact (cutClosedHandles g).core_subset_center
    (solid_mem_core_of_im_nonpos (solidReflection g z) (by simpa [solidReflection] using hz))

/-- The lower semicircle is homotopic relative to its endpoints to the
reflected strips and intervening real gap segments (X 1493–1496). -/
theorem gapLowerArc_homotopic_strip {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : (gapLowerArc hij s t).Homotopic
      (gapLowerStripReturn i j hij.le (gapShiftParameter s) (gapShiftParameter t)) := by
  apply Path.Homotopic.Quotient.eq.mp
  refine (RunsIn.mk (fun r => ?_)).eq (gapLowerStripReturn_runsIn_center ..)
  apply (cutClosedHandles g).core_subset_center
  apply solid_mem_core_of_im_nonpos
  change (gapCircleAtMiddle hij s t (wallLowerAngle r)).val.1.im ≤ 0
  rw [gapCircleAtMiddle_im]
  exact mul_nonpos_of_nonneg_of_nonpos
    (by linarith [gapAbscissa_shifts_lt hij s.property.2 t.property.1])
    (wallLowerAngle_im_nonpos r)

/-- The lower semicircle with the same central tails has trivial class
(X 1493–1496). -/
theorem gapLowerArc_based_class {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift)
    (left : Arrow (cutHandleStarCover g).center (realGapCentralSegment i (gapShiftParameter s)))
    (right : Arrow (cutHandleStarCover g).center (realGapCentralSegment j (gapShiftParameter t))) :
    toLoop (right.map (into (cutHandleStarCover g).U) ▷ α⦃gapLowerArc hij s t⦄ ▷
      (left.map (into (cutHandleStarCover g).U)).symm) = 1 := by
  rw [Path.Homotopic.Quotient.eq.mpr (gapLowerArc_homotopic_strip hij s t)]
  exact centralPath_based_class right left _ (gapLowerStripReturn_runsIn_center ..)

end ExoticS4.KnotBar.PlanarHandlebody
