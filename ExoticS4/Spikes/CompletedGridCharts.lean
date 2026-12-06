module

public import ExoticS4.Lib.Gl2.Tangle.Movie.GridEventSigns
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10LeftEvents
public import ExoticS4.Spikes.MM7CompletedCup

/-!
# Re-read the MM13 and MM7 placements from their polygonal boundaries

BHPW (5.7)–(5.11), lines 1444–1492. The coordinates below are the
contours from #422, #477 and #500. Membership, return direction and blue
distance are computed by the general signed ray reader.
-/

@[expose] public section
namespace ExoticS4.Spikes.CompletedGridCharts

open Gl2 Gl2.Tangle MovieMove Grid R1Bordered
open RightCollar (rect)

/-- A counterclockwise blue rectangle. -/
def rectangle (l r b t : ℤ) : Outline := ⟨(l,b), [(r,b), (r,t), (l,t)]⟩

open Classical in
/-- The eastward test ray meets a counterclockwise rectangle with signed
intersection +1 precisely at its interior cells. -/
theorem rectangle_inside (l r b t : ℤ) (hl : l < r) (hb : b < t) (x y : ℤ) :
    (rectangle l r b t).inside (x,y) = decide (rect l r b t x y) := by
  classical
  simp [rectangle, Outline.inside, Outline.winding, path, edge, level, rect]
  grind

/-- The same solid unit return on the east side of both MM13 disks. -/
def right : Red := ⟨(4, 1), .south, [(4,-6), (0,-6), (0,6), (4,6)]⟩

/-- The westward extension of that disk across the left curl. -/
def left : Red := ⟨(4, 1), .south,
  [(4,-6), (0,-6), (0,-3), (-6,-3), (-6,3), (0,3), (0,6), (4,6)]⟩

/-- The single clockwise C shaped disk of the nested MM7 clip. Its marked
unit edge points east along the top arm. -/
def nested : Red := ⟨(0,11), .east,
  [(6,11), (6,-6), (-4,-6), (-4,0), (3,0), (3,6), (-4,6), (-4,11)]⟩

theorem simple_disks :
    right.outline.simple = true ∧ left.outline.simple = true ∧ nested.outline.simple = true := by
  decide

open Classical in
/-- The actual contours recover the same membership tests as the three
previous coordinate charts, for every cell of the plane. -/
theorem disk_interiors (x y : ℤ) :
    right.outline.inside (x,y) = decide (rect 0 4 (-6) 6 x y) ∧
    left.outline.inside (x,y) = decide (LeftCollar.red x y) ∧
    nested.outline.inside (x,y) = decide (MM7CompletedCup.red x y) := by
  simp [right, left, nested, Red.outline, Direction.step, Outline.inside, Outline.winding,
    path, edge, level, LeftCollar.red, MM7CompletedCup.red, rect]
  grind

/-- Blue input for MM13. For the forward band the gap is unoccupied,
whereas the reverse split is read with the connecting band present. -/
def mm13 (r : Red) (circle band : Bool) : Drawing :=
  ⟨[rectangle (-8) 8 (-8) 8, rectangle 2 6 (-4) 4] ++
    (if circle then [rectangle (-4) (-1) (-2) 2] else []) ++
    (if band then [rectangle (-1) 2 (-1) 1] else []), [r]⟩

theorem left_events :
    (mm13 left true false).dotSign (-8,0) = 1 ∧ (mm13 left true false).dotSign (-3,0) = -1 ∧
    (mm13 left false false).morseSign (-3,0) = 1 ∧ (mm13 left true false).morseSign (-3,0) = -1 ∧
    (mm13 left true false).morseSign (0,0) = 1 ∧ (mm13 left true true).morseSign (0,0) = -1 := by
  decide

theorem right_events :
    (mm13 right true false).dotSign (2,0) = -1 ∧ (mm13 right true false).dotSign (-2,0) = 1 ∧
    (mm13 right false false).morseSign (-3,0) = 1 ∧ (mm13 right true false).morseSign (-3,0) = 1 ∧
    (mm13 right true false).morseSign (-6,0) = 1 := by decide

/-- Complete the smoothing finger at either curl. At the left curl the
movie saddle has a separate eastern band. At the right curl the smoothing
finger is already on the east and its movie saddle is on the west. -/
def smoothing (west : Bool) (s : RightCollar.Slice) (band : Bool) : Drawing :=
  let d := mm13 (if west then left else right) true (west && band)
  let fingers : List Outline := match west, s with
    | _, .parallel => []
    | true, .pocket => [rectangle (-7) (-4) (-1) 1]
    | true, .zipped => [rectangle (-8) (-4) (-1) 1]
    | false, .pocket => [rectangle (-1) 1 (-1) 1]
    | false, .zipped => [rectangle (-1) 2 (-1) 1]
  let westBand := if !west && band then [rectangle (-8) (-4) (-1) 1] else []
  ⟨d.blue ++ fingers ++ westBand, d.red⟩

theorem left_band (s : RightCollar.Slice) :
    (smoothing true s false).morseSign (0,0) = 1 ∧
    (smoothing true s true).morseSign (0,0) = -1 := by cases s <;> decide

/-- The right saddle is outside the red disk at every smoothing. -/
theorem right_band (s : RightCollar.Slice) :
    (smoothing false s false).morseSign (-6,0) = 1 ∧
    (smoothing false s true).morseSign (-6,0) = 1 := by cases s <;> decide

/-- Blue boundaries in the common MM7 double. On a union of adjacent
blue regions the shared edge occurs twice and cancels in the parity readout. -/
def mm7 (old new top bottom : Bool) : Drawing :=
  ⟨[rectangle (-8) 8 (-9) 9] ++ (if old then [rectangle (-2) 2 2 5] else []) ++
    (if new then [rectangle (-2) 2 (-5) (-2)] else []) ++
    (if top then [rectangle (-1) 1 5 9] else []) ++
    (if bottom then [rectangle (-1) 1 (-2) 2] else []), [nested]⟩

theorem inner_events (top : Bool) :
    (mm7 true true top false).dotSign (-2,3) = 1 ∧ (mm7 true true top false).dotSign (0,-2) = -1 ∧
      (mm7 true false top false).morseSign (0,-3) = 1 := by decide +revert

theorem remaining_events :
    (mm7 false false false false).morseSign (0,3) = 1 ∧
    (mm7 true true false false).morseSign (0,3) = 1 ∧
    (mm7 false true false false).morseSign (3,1) = 1 := by decide

/-- The two marked edges are on the clockwise disk. Reading the pocket
before each short edge gives the same zero zip and unzip exponents. -/
theorem edge_events (upper : Bool) :
    let p : Point := (0, if upper then 5 else 0)
    let blue := (mm7 true true upper (!upper)).blue
    (edgeCompletion blue nested [] p).zipExponent = 0 ∧
      (edgeCompletion blue nested [] p).unzipExponent = 0 := by decide +revert

/-- The same C-shaped loop marked on its eastern vertical boundary instead
of its upper horizontal return. In the parallel smoothing this mark is dashed. -/
def nestedDashed : Red := ⟨(6,1), .south,
  [(6,-6), (-4,-6), (-4,0), (3,0), (3,6), (-4,6), (-4,11), (6,11)]⟩

theorem two_references :
    (mm7 true true false false).solid nested = true ∧
    (Drawing.mk (mm7 true true false false).blue [nestedDashed]).solid nestedDashed = false := by
  decide

/-- Both starting edges traverse exactly the same disk. Splitting the
eastern edge at the new mark telescopes its ray contribution. -/
theorem nested_reread (p : Point) : nested.outline.inside p = nestedDashed.outline.inside p := by
  rcases p with ⟨x,y⟩
  simp [Outline.inside, Outline.winding, nested, nestedDashed, Red.outline, Direction.step,
    path, edge]
  split_ifs <;> omega

/-- The solid-to-dashed change on the bigon chart preserves both phases
at every event cell, for every incoming blue slice. -/
theorem nested_reread_signs (blue : List Outline) (p : Point) :
    (Drawing.mk blue [nested]).dotSign p = (Drawing.mk blue [nestedDashed]).dotSign p ∧
    (Drawing.mk blue [nested]).morseSign p = (Drawing.mk blue [nestedDashed]).morseSign p :=
  reread_signs blue nested nestedDashed [] p nested_reread rfl

/-- The inner counterclockwise disk is passive for an ordinary saddle,
counted for a zip and removed from the unzip exponent. The outer clockwise
disk is passive in either edge calculation. -/
def counterclockwise : Red := ⟨(-2,-2), .east, [(2,-2), (2,2), (-2,2)]⟩

/-- One complete outer clockwise loop. -/
def enclosing : Red := ⟨(-4,4), .east, [(4,4), (4,-4), (-4,-4)]⟩

theorem nested_edge_test :
    let blue := [rectangle (-1) 1 (-1) 1]
    let complete := edgeCompletion blue counterclockwise [enclosing] (0,0)
    complete.zipExponent = 1 ∧ complete.unzipExponent = 0 ∧
      (Drawing.mk blue [counterclockwise, enclosing]).morseSign (0,0) = -1 ∧
      (Drawing.mk blue [counterclockwise, enclosing]).dotSign (0,0) = 1 := by decide

/-- The dashed outer circle in BHPW Example 5.2, lines 1353–1357.
The incoming blue contour lies strictly inside it. -/
def circleChart (surround : Bool) : Drawing :=
  ⟨[rectangle (-1) 1 (-1) 1], if surround then [counterclockwise] else []⟩

theorem dashed_example :
    (circleChart true).solid counterclockwise = false ∧
    (circleChart true).dotSign (-1,0) = -1 ∧ (circleChart false).dotSign (-1,0) = 1 := by
  decide

noncomputable section
open CategoryTheory FoamCat

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The two circle charts in BHPW Table 1 have opposite dot operators
in their respective cup coordinates. -/
theorem circle_chart_dot {C : Type} (X : FoamCat P k C) (a : X.E) :
    Grid.dot (circleChart true) (-1,0) X a = -Grid.dot (circleChart false) (-1,0) X a := by
  simp only [Grid.dot, dashed_example.2.1, dashed_example.2.2, neg_one_zsmul, one_smul]

/-- The two decorated MM13 cups have opposite placements of the dots.
The general reader determines their coefficients before either saddle. -/
theorem mm13_cups {C : Type} (X : FoamCat P k C) (a : X.E) :
    decoratedCup (mm13 left false false) (mm13 left true false) (-3,0) (-3,0) (-8,0) X a =
      R10.LeftEvents.cup X a ∧
    decoratedCup (mm13 right false false) (mm13 right true false) (-3,0) (-2,0) (2,0) X a =
      R10.RightEvents.decoratedCup X a := by
  simp only [decoratedCup, R10.LeftEvents.cup, R10.RightEvents.decoratedCup, left_events.1,
    left_events.2.1, left_events.2.2.1, right_events.1, right_events.2.1, right_events.2.2.1,
    (LeftCollar.event_signs .parallel).1, (LeftCollar.event_signs .parallel).2.1,
    (LeftCollar.event_signs .parallel).2.2.1, (RightCollar.event_signs .parallel).1,
    (RightCollar.event_signs .parallel).2.1, (RightCollar.event_signs .parallel).2.2.1,
    and_self]

/-- The arbitrary-grid evaluator gives exactly the previously measured
negative of the raw nested cup, with its correct quantum endpoints. -/
theorem inner_map (top : Bool) (X : FoamCat P k Unit) (a : X.E) :
    decoratedCup (mm7 true false top false) (mm7 true true top false)
      (0,-3) (0,-2) (-2,3) X a = -R10.insert X a := by
  rw [← MM7CompletedCup.innerCup_eq top X a]
  simp only [decoratedCup, MM7CompletedCup.innerCup, (inner_events top).1,
    (inner_events top).2.1, (inner_events top).2.2, (MM7CompletedCup.inner_signs top).1,
    (MM7CompletedCup.inner_signs top).2.1, (MM7CompletedCup.inner_signs top).2.2]

end
end ExoticS4.Spikes.CompletedGridCharts
