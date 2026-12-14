import ExoticS4.Paper.Manifold.PlanarHandlebodyGapArcWords
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapDrawing
import ExoticS4.Paper.Manifold.PlanarPositivePantsTransport
import ExoticS4.Paper.Manifold.GenusTwoPantsEnds

/-! # The based words of the smooth real-gap cuffs

The two caps carry the same word in the common cumulative basis. The
comparison retains the vertical segment over the right diameter endpoint
and basing by the cumulative word of that gap (X 1493–1496).
-/

open TauCeti Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen Manifold ContDiff
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem based_reverse_join {X : Type*} [TopologicalSpace X] {o x y : X}
    (a : Arrow o x) (b : Arrow o y) (p : Arrow y x) (q : Arrow x y) :
    toLoop (a ▷ (p.symm ▷ q.symm) ▷ a.symm) =
      (toLoop (b ▷ p ▷ a.symm))⁻¹ * (toLoop (a ▷ q ▷ b.symm))⁻¹ := by
  apply toPathClass_injective
  simp [Path.Homotopic.Quotient.trans_assoc]

private theorem based_cast {X : Type*} [TopologicalSpace X] {x y z : X}
    (tail : Path x z) (p : Path y y) (h : y = z) :
    PathGroup.conjPath (tail.cast rfl h) (pathClass p) =
      PathGroup.conjPath tail (pathClass (p.cast h.symm h.symm)) := by
  subst h
  rfl

private def gapCircleMiddleTail {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    Path (cutBasepoint g) (gapCircleAtMiddle hij s t 1) :=
  ((gapCentralTail j (gapShiftParameter t)).map continuous_subtypeVal).cast
    rfl (gapCircleAtMiddle_right hij s t)

private theorem gapCircleMiddleLoop_eq {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) :
    ((Circle.expLoop.map (gapCircleAtMiddle hij s t).continuous).cast
      (gapCircleAtMiddle_right hij s t).symm (gapCircleAtMiddle_right hij s t).symm) =
      (gapUpperArc hij s t).symm.trans (gapLowerArc hij s t).symm := by
  apply Path.ext
  funext r
  simp only [← wallCounterclockwiseAngle, gapUpperArc, gapLowerArc, Path.cast_coe,
    Path.map_trans, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]

private theorem gapCircleMiddleTail_class {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) :
    PathGroup.conjPath (gapCircleMiddleTail hij s t)
      (pathClass (Circle.expLoop.map (gapCircleAtMiddle hij s t).continuous)) =
      (cumulativeSolidWord j)⁻¹ * cumulativeSolidWord i := by
  rw [gapCircleMiddleTail, based_cast, gapCircleMiddleLoop_eq, PathGroup.conjPath_pathClass]
  let left := α⦃gapCentralTail i (gapShiftParameter s)⦄
  let right := α⦃gapCentralTail j (gapShiftParameter t)⦄
  change toLoop ((right.map (into (cutHandleStarCover g).U) ▷
    α⦃(gapUpperArc hij s t).symm.trans (gapLowerArc hij s t).symm⦄) ▷
    (right.map (into (cutHandleStarCover g).U)).symm) = _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [based_reverse_join _ (left.map (into (cutHandleStarCover g).U)),
    gapUpperArc_based_class, gapLowerArc_based_class]
  simp

private def gapCircleMiddleToCap {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : (gapCircleAtMiddle hij s t).Homotopy (gapCircleSolid top hij s t) where
  toFun p := capDeformation g
    (segmentPath cutDiskCenter.2 (if top then 1 else 0) p.1, gapCircleRegion hij s t p.2)
  continuous_toFun := (capDeformation g).continuous.comp
    (((segmentPath _ _).continuous.comp continuous_fst).prodMk
      ((gapCircleRegion hij s t).continuous.comp continuous_snd))
  map_zero_left u := by
    change capDeformation g ((segmentPath _ _) 0, _) = _
    rw [Path.source]
    rfl
  map_one_left u := by
    change capDeformation g ((segmentPath _ _) 1, _) = _
    rw [Path.target]
    cases top
    · exact (capDeformation g).map_zero_left _
    · exact (capDeformation g).map_one_left _

private theorem gapCircleMiddleToCap_class {g : ℕ} (top : Bool) {i j : Fin (g + 1)}
    (hij : i < j) (s t : GapShift) :
    PathGroup.conjPath ((gapCircleMiddleToCap top hij s t).evalAt 1)
      (pathClass (Circle.expLoop.map (gapCircleSolid top hij s t).continuous)) =
      pathClass (Circle.expLoop.map (gapCircleAtMiddle hij s t).continuous) :=
  conjPath_eq_of_homotopic
    (Path.Homotopic.map_trans_evalAt (gapCircleMiddleToCap top hij s t) Circle.expLoop)

/-- The basing path at the right diameter endpoint on either cap. First
follow a representative of the cumulative right-gap word, then go through the
central region and along the vertical fiber above that gap (X 1493–1496). -/
def gapCircleBasedTail {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    Path (cutBasepoint g) (gapCircleSolid top hij s t 1) :=
  ((toPathClass (cumulativeSolidWord j)).out.trans (gapCircleMiddleTail hij s t)).trans
    ((gapCircleMiddleToCap top hij s t).evalAt 1)

/-- The exact based class of the positive traversal is the left cumulative
word times the inverse of the right one, on either cap (X 1493–1496). -/
theorem gapCircle_based_class {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) :
    PathGroup.conjPath (gapCircleBasedTail top hij s t)
      (pathClass (Circle.expLoop.map (gapCircleSolid top hij s t).continuous)) =
      cumulativeSolidWord i * (cumulativeSolidWord j)⁻¹ := by
  rw [gapCircleBasedTail, PathGroup.conjPath_trans, gapCircleMiddleToCap_class,
    PathGroup.conjPath_trans, gapCircleMiddleTail_class, PathGroup.conjPath_loop_apply]
  have h : pathClass (toPathClass (cumulativeSolidWord j)).out = cumulativeSolidWord j :=
    congrArg toLoop (Quotient.out_eq (toPathClass (cumulativeSolidWord j)))
  rw [h, mul_inv_cancel_left]

/-- The reverse traversal on either cap exchanges the two gap words with
the same adjusted tail (X 1493–1496). -/
theorem gapCircle_reverse_based_class {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) :
    PathGroup.conjPath (gapCircleBasedTail top hij s t)
      (pathClass (Circle.expLoop.symm.map (gapCircleSolid top hij s t).continuous)) =
      cumulativeSolidWord j * (cumulativeSolidWord i)⁻¹ := by
  rw [← Path.map_symm, pathClass_symm, map_inv, gapCircle_based_class, mul_inv_rev, inv_inv]

/-- The edge order calls for reversal precisely when its second vertex is
the left endpoint of its diameter (X 1493–1496). -/
def drawingGapCuffReversed {n : ℕ} (e : Pants.Edge n) : Bool :=
  decide (Pants.hamiltonianPosition (Pants.edge e).2 < Pants.hamiltonianPosition (Pants.edge e).1)

/-- The actual separated circle with its angular direction chosen by the
ordered edge (X 1493–1496). -/
def orientedDrawingGapCuff {n : ℕ} (e : Pants.Edge n) : C(Circle, Boundary (Pants.genus n)) :=
  ⟨fun u => drawingGapCuff e (if drawingGapCuffReversed e then u⁻¹ else u), by
    cases h : drawingGapCuffReversed e with
    | false => simpa only [h, Bool.false_eq_true, ite_false] using
        (drawingGapCuff_smooth e).continuous
    | true => exact (drawingGapCuff_smooth e).continuous.comp (continuous_inv (G := Circle))⟩

private theorem orientedDrawingGapCuff_one {n : ℕ} (e : Pants.Edge n) :
    orientedDrawingGapCuff e 1 = drawingGapCuff e 1 := by
  simp [orientedDrawingGapCuff]

/-- The cumulative basing path for an original labelled C7 cuff, ending
at its actual right diameter endpoint (X 1493–1496). -/
def orientedDrawingGapTail {n : ℕ} (e : Pants.Edge n) :
    Path (cutBasepoint (Pants.genus n)) (orientedDrawingGapCuff e 1).val :=
  (gapCircleBasedTail (Pants.edgePage e) (gapEdgePair_lt e)
    ⟨gapLeftShift (gapEdgePair e).2, gapLeftShift_mem _⟩
    ⟨gapRightShift (gapEdgePair e).1, gapRightShift_mem _⟩).cast
    rfl (congrArg Subtype.val (orientedDrawingGapCuff_one e))

private theorem orientedDrawingGapTraversal {n : ℕ} (e : Pants.Edge n) :
    (((Circle.expLoop.map (orientedDrawingGapCuff e).continuous).map
      continuous_subtypeVal).cast
      (congrArg Subtype.val (orientedDrawingGapCuff_one e)).symm
      (congrArg Subtype.val (orientedDrawingGapCuff_one e)).symm) =
      (if drawingGapCuffReversed e then Circle.expLoop.symm else Circle.expLoop).map
        (gapCircleSolid (Pants.edgePage e) (gapEdgePair_lt e)
          ⟨gapLeftShift (gapEdgePair e).2, gapLeftShift_mem _⟩
          ⟨gapRightShift (gapEdgePair e).1, gapRightShift_mem _⟩).continuous := by
  apply Path.ext
  funext r
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, orientedDrawingGapCuff,
    ContinuousMap.coe_mk, drawingGapCuff, separatedGapCircle, gapCircleSolid_eq]
  split_ifs with h
  · rw [StandardMarking.expLoop_reverse]
  · rfl

/-- The exact class of every original labelled cuff in the same gap basis,
using the original orientation of its ordered vertices (X 1493–1496). -/
theorem orientedDrawingGapCuff_word {n : ℕ} (e : Pants.Edge n) :
    PathGroup.conjPath (orientedDrawingGapTail e)
      (pathClass ((Circle.expLoop.map (orientedDrawingGapCuff e).continuous).map
        continuous_subtypeVal)) = gapFreeBasis n (Pants.cuffWord e) := by
  rw [orientedDrawingGapTail, based_cast, orientedDrawingGapTraversal, gapFreeBasis_cuffWord]
  let i := Pants.hamiltonianPosition (Pants.edge e).1
  let j := Pants.hamiltonianPosition (Pants.edge e).2
  change _ = cumulativeSolidWord i * (cumulativeSolidWord j)⁻¹
  by_cases h : i ≤ j
  · have hdir : drawingGapCuffReversed e = false := decide_eq_false (not_lt_of_ge h)
    rw [hdir, ite_eq_right Bool.false_ne_true, gapCircle_based_class]
    change cumulativeSolidWord (min i j) * (cumulativeSolidWord (max i j))⁻¹ = _
    rw [min_eq_left h, max_eq_right h]
  · have hji := (lt_of_not_ge h)
    have hdir : drawingGapCuffReversed e = true := decide_eq_true hji
    rw [hdir, ite_eq_left (rfl : true = true), gapCircle_reverse_based_class]
    change cumulativeSolidWord (max i j) * (cumulativeSolidWord (min i j))⁻¹ = _
    rw [min_eq_right hji.le, max_eq_left hji.le]

end ExoticS4.KnotBar.PlanarHandlebody
