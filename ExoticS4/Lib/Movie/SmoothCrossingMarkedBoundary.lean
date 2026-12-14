/- Marked checkerboard boundary at a physical crossing (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingBoundary

/-!
# Marking the actual clockwise crossing boundary

Choose the start immediately before a port with unshaded following sector.
Shaded means winding parity one. With the shaded region on the left, that port
is checkerboard outgoing. This orientation is independent of the original blue
arrows. The resulting word uses the existing `DiagramBoundary`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti
open scoped ContDiff Manifold Topology

/-- Shift the start by one slot exactly when the first following sector
is shaded (F l.1189–1195, 1272–1275). -/
def fourColorMark (color : Fin 4 → ZMod 2) : Fin 4 := if color 0 = 0 then 0 else 1

/-- Cyclic rotation from the marked slots to the original clockwise slots
(F l.1189–1195, 1272–1275). -/
def markedSquareOrder (color : Fin 4 → ZMod 2) : Equiv.Perm (Fin 4) :=
  Equiv.addRight (fourColorMark color)

/-- Alternation makes the marked following sectors unshaded at even
slots and shaded at odd slots (F l.1189–1195, 1272–1275). -/
theorem alternating_four_mark : ∀ color : Fin 4 → ZMod 2,
    (∀ j, color j ≠ color (j + 3)) →
      ∀ j, color (markedSquareOrder color j) = (j.val % 2 : ℕ) := by
  decide

/-- Interleave the two outgoing and two incoming labels in clockwise
marked order (F l.1189–1195, 1272–1275). -/
def fourBoundaryOrder : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun j => ![0, 2] j) (fun j => ![1, 3] j)
  invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  left_inv := by decide
  right_inv := by decide

/-- The original positive blue parameters enter at the bottom under port
and the left over port (F l.1189–1195, 1272–1275). -/
def coordinatePortBlueIn : Fin 4 → Bool := ![false, true, true, false]

/-- Cyclic rotation and reversal leave two incoming original blue ends
(F l.1189–1195, 1272–1275). -/
theorem coordinatePortBlueIn_card : ∀ (positive : Bool) (mark : Fin 4),
    (Finset.univ.filter (fun j : Fin 4 => coordinatePortBlueIn
      ((if positive then Equiv.refl _ else reverseSquarePorts) (j + mark)))).card = 2 := by
  decide

variable {L : FramedLink} {p : LinkPole L}

/-- The existing boundary word with the clockwise mark determined by the
actual following sector color. Its blue arrows retain the actual positive
over and under sheet parameters (F l.1189–1195, 1272–1275). -/
def crossingMarkedBoundary (c : Crossing L p) (color : Fin 4 → ZMod 2) :
    DiagramBoundary (Fin 2) where
  count := 2
  order := fourBoundaryOrder
  out_even := by decide
  in_odd := by decide
  blueIn := fun point => coordinatePortBlueIn
    (clockwiseCrossingPortOrder c (markedSquareOrder color (fourBoundaryOrder point)))
  blue_balanced := by
    change (Finset.univ.filter (fun j : Fin 4 => coordinatePortBlueIn
      (clockwiseCrossingPortOrder c (markedSquareOrder color j)))).card = 2
    by_cases h : 0 < physicalCrossingDet c
    · simpa only [clockwiseCrossingPortOrder, h, ↓reduceIte, markedSquareOrder,
        Equiv.coe_addRight] using
        coordinatePortBlueIn_card true (fourColorMark color)
    · simpa only [clockwiseCrossingPortOrder, h, ↓reduceIte, markedSquareOrder,
        Equiv.coe_addRight, Bool.false_eq_true] using
        coordinatePortBlueIn_card false (fourColorMark color)

/-- The marked physical boundary point of the original crossing square
(F l.1189–1195, 1272–1275). -/
def crossingMarkedPort (c : Crossing L p) (color : Fin 4 → ZMod 2) (δ : ℝ)
    (point : Fin 2 ⊕ Fin 2) : ℝ × ℝ :=
  clockwiseCrossingSide c δ (markedSquareOrder color (fourBoundaryOrder point)) 0

/-- The two colors beside every marked port, with the preceding sector
on the left of the outward direction (F l.1189–1195, 1272–1275). -/
theorem alternating_four_mark_sides : ∀ color : Fin 4 → ZMod 2,
    (∀ j, color j ≠ color (j + 3)) → ∀ j,
      color (markedSquareOrder color j + 3) = ((j.val + 1) % 2 : ℕ) := by
  decide

/-- The actual clockwise winding colors supply the boundary word
(F l.1189–1195, 1272–1275). -/
def actualCrossingBoundary (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2) :
    DiagramBoundary (Fin 2) :=
  crossingMarkedBoundary c (clockwiseCrossingSectorParity c hδ htrace)

/-- The checkerboard outgoing labels have shaded preceding sectors
and unshaded following sectors in physical clockwise order. Thus their
outward direction has the shaded region on its left
(F l.1189–1195, 1272–1275). -/
theorem actualCrossingBoundary_out_colors (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (h : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (j : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let slot := markedSquareOrder color ((actualCrossingBoundary c hδ htrace).order (Sum.inl j))
    color slot = 0 ∧ color (slot + 3) = 1 := by
  change let color := clockwiseCrossingSectorParity c hδ htrace
    let slot := markedSquareOrder color (fourBoundaryOrder (Sum.inl j))
    color slot = 0 ∧ color (slot + 3) = 1
  have hp := clockwiseCrossingSectorParity_ne c hδ htrace h
  have hf := alternating_four_mark _ hp (fourBoundaryOrder (Sum.inl j))
  have hb := alternating_four_mark_sides _ hp (fourBoundaryOrder (Sum.inl j))
  fin_cases j <;> simpa [fourBoundaryOrder]
    using And.intro hf hb

/-- Checkerboard incoming labels have an unshaded preceding sector and
a shaded following sector (F l.1189–1195, 1272–1275). -/
theorem actualCrossingBoundary_in_colors (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (h : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (j : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let slot := markedSquareOrder color ((actualCrossingBoundary c hδ htrace).order (Sum.inr j))
    color slot = 1 ∧ color (slot + 3) = 0 := by
  change let color := clockwiseCrossingSectorParity c hδ htrace
    let slot := markedSquareOrder color (fourBoundaryOrder (Sum.inr j))
    color slot = 1 ∧ color (slot + 3) = 0
  have hp := clockwiseCrossingSectorParity_ne c hδ htrace h
  have hf := alternating_four_mark _ hp (fourBoundaryOrder (Sum.inr j))
  have hb := alternating_four_mark_sides _ hp (fourBoundaryOrder (Sum.inr j))
  fin_cases j <;> simpa [fourBoundaryOrder]
    using And.intro hf hb

/-- The marked clockwise ports are four distinct physical points
(F l.1189–1195, 1272–1275). -/
theorem crossingMarkedPort_injective (c : Crossing L p) (color : Fin 4 → ZMod 2)
    {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target) :
    Injective (crossingMarkedPort c color δ) :=
  (clockwiseCrossingSide_zero_injective c hδ ht).comp
    ((markedSquareOrder color).injective.comp fourBoundaryOrder.injective)

/-- A positive angular motion at an original physical branch port.
The source component and its blue orientation are kept, even when the
physical clockwise order has been reversed (F l.1189–1195, 1272–1275). -/
def crossingPortSource (c : Crossing L p) (δ : ℝ) (j : Fin 4) (s : ℝ) : Parameter L :=
  ![⟨(overSheet c).1, Circle.exp ((crossingParameter c).1 + δ + s)⟩,
    ⟨(underSheet c).1, Circle.exp ((crossingParameter c).2 - δ + s)⟩,
    ⟨(overSheet c).1, Circle.exp ((crossingParameter c).1 - δ + s)⟩,
    ⟨(underSheet c).1, Circle.exp ((crossingParameter c).2 + δ + s)⟩] j

/-- The actual positive blue motion runs radially inward exactly at the
bottom under and left over ports (F l.1189–1195, 1272–1275). -/
theorem projected_crossingPortSource (c : Crossing L p) (δ : ℝ) (j : Fin 4) (s : ℝ) :
    projectedPoint L p (crossingPortSource c δ j s) =
      crossingParametrization c (squarePort (crossingParameter c)
        (if coordinatePortBlueIn j then δ - s else δ + s) j) := by
  fin_cases j
  all_goals simp [crossingPortSource, coordinatePortBlueIn, squarePort,
    crossingParametrization_over, crossingParametrization_under, add_assoc,
    show ∀ a b d : ℝ, a - (b - d) = a - b + d by intros; ring]

/-- The original source point at the middle of a crossing port has exactly
that physical planar image (F l.1189–1195, 1272–1275). -/
theorem projected_crossingPortSource_zero (c : Crossing L p) (δ : ℝ) (j : Fin 4) :
    projectedPoint L p (crossingPortSource c δ j 0) =
      crossingParametrization c (squarePort (crossingParameter c) δ j) := by
  simpa only [sub_zero, add_zero, ite_self] using projected_crossingPortSource c δ j 0

/-- Every marked physical port is attached to the original over or under
source with its original positive angular parameter
(F l.1189–1195, 1272–1275). -/
theorem crossingMarkedPort_eq_projected_source (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (δ : ℝ) (point : Fin 2 ⊕ Fin 2) :
    crossingMarkedPort c color δ point = projectedPoint L p
      (crossingPortSource c δ
        (clockwiseCrossingPortOrder c (markedSquareOrder color (fourBoundaryOrder point))) 0) :=
  (clockwiseCrossingSide_zero c δ _).trans (projected_crossingPortSource_zero c δ _).symm

/-- The blue arrow table is certified by the actual positive source
motion: incoming means entering the interior in positive time, while
negative time is outside, and conversely for outgoing arrows
(F l.1189–1195, 1272–1275). -/
theorem exists_crossingPortSource_sides (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (j : Fin 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      if coordinatePortBlueIn j then
        projectedPoint L p (crossingPortSource c δ j s) ∈
          interior (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∧
        projectedPoint L p (crossingPortSource c δ j (-s)) ∉
          crossingParametrization c '' Metric.closedBall (crossingParameter c) δ
      else
        projectedPoint L p (crossingPortSource c δ j (-s)) ∈
          interior (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∧
        projectedPoint L p (crossingPortSource c δ j s) ∉
          crossingParametrization c '' Metric.closedBall (crossingParameter c) δ :=
  (exists_crossing_squarePort_sides L p c hδ ht j).elim fun ε hε =>
    ⟨ε, hε.1, fun s hs => by
      cases hb : coordinatePortBlueIn j
      · simpa only [hb, Bool.false_eq_true, ↓reduceIte, projected_crossingPortSource,
          ← sub_eq_add_neg] using hε.2 s hs
      · simpa only [hb, ↓reduceIte, projected_crossingPortSource, sub_neg_eq_add] using
          hε.2 s hs⟩

/-- The `blueIn` field of the actual marked word is realized by entering
the same physical square in the original positive source direction
(F l.1189–1195, 1272–1275). -/
theorem actualCrossingBoundary_blue_sides (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (point : Fin 2 ⊕ Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let j := clockwiseCrossingPortOrder c (markedSquareOrder color (fourBoundaryOrder point))
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      if (actualCrossingBoundary c hδ htrace).blueIn point then
        projectedPoint L p (crossingPortSource c δ j s) ∈
          interior (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∧
        projectedPoint L p (crossingPortSource c δ j (-s)) ∉
          crossingParametrization c '' Metric.closedBall (crossingParameter c) δ
      else
        projectedPoint L p (crossingPortSource c δ j (-s)) ∈
          interior (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∧
        projectedPoint L p (crossingPortSource c δ j s) ∉
          crossingParametrization c '' Metric.closedBall (crossingParameter c) δ :=
  exists_crossingPortSource_sides c hδ ht _

end ExoticS4.Movie.SmoothSphericalCrossings
