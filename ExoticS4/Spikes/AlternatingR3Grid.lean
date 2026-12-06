module

public import ExoticS4.Lib.Gl2.Tangle.Movie.GridEventSigns

/-!
# A common closure of the six simple webs of ETW (3-7)

ETW lines 1571–1626, all labels one. The outgoing ends in order are top C,
top A and bottom B. The first surgery exchanges top C and top A; the last
exchanges top A and bottom B. In between, erasing the zero-labelled purple
edges leaves exactly the same five components. The new counterclockwise
circle sits on the west and the old clockwise circle on the east.

Blue regions are drawn as mod-two sums of rectangles. Their shared edges
cancel. The cut is at heights ±9 with the exterior return at x = 14.
The two red disks have dashed boundaries throughout the clip.
-/

@[expose] public section
namespace ExoticS4.Spikes.AlternatingR3

open Gl2.Tangle.MovieMove.Grid

/-- A closed rectangular contribution to the blue shading. -/
def box (l r b t : ℤ) : Outline := ⟨(l,b), [(r,b), (r,t), (l,t)]⟩

/-- The west dashed loop runs counterclockwise in the white exterior. -/
def west : Red := ⟨(-11,-3), .east, [(-7,-3), (-7,3), (-11,3)]⟩

/-- The east dashed loop runs clockwise in the black region past the through arc. -/
def east : Red := ⟨(7,3), .east, [(11,3), (11,-3), (7,-3)]⟩

/-- Reading the unchanged exterior from bottom to top gives the through
arc with its two horizontal turns, the southeast cap and the northwest cup.
Putting back either narrow band switches the pairing of its four ends. -/
def drawing (upper lower new old : Bool) : Drawing :=
  ⟨[box (-6) 14 (-10) (-3), box 0 14 (-3) 3, box 6 14 3 10,
    box 0 6 (-10) (-5), box (-6) 0 5 10] ++
    (if upper then [box 0 6 7 8] else []) ++
    (if lower then [box (-6) 0 (-8) (-7)] else []) ++
    (if new then [box (-10) (-8) (-1) 1] else []) ++
    (if old then [box 8 10 (-1) 1] else []), [west, east]⟩

/-- Samples inside the circle births/deaths, and in the two joining lanes. -/
def westPoint : Point := (-9,0)
/-- Probe at the eastern circle event. -/
def eastPoint : Point := (9,0)
/-- Probe in the upper attaching band. -/
def upperPoint : Point := (3,7)
/-- Probe in the lower attaching band. -/
def lowerPoint : Point := (-3,-8)

/-- Regular directions are measured on the red contours even in the
stills in which the corresponding blue circle is absent. -/
theorem dashed (u l n o : Bool) :
    west.outline.simple = true ∧ east.outline.simple = true ∧
      (drawing u l n o).solid west = false ∧ (drawing u l n o).solid east = false := by
  decide +revert

/-- In the central strip the shading to the left of the physical arrow
is white: west circle at its bottom points east, east circle at its top
points east. On the outside strand the color at its west side is white. -/
theorem arrows (u l : Bool) :
    (drawing u l true true).white (-9,-1) = true ∧
    (drawing u l true true).white (9,1) = true ∧
    (drawing u l true true).white (-1,0) = true := by decide +revert

/-- Signed incidences of both circle probes on all incoming slices. A birth
and its reverse death sample different shadings at the same point. -/
theorem disk_signs (u l n o : Bool) :
    (drawing u l n o).morseSign westPoint = (if n then 1 else -1) ∧
    (drawing u l n o).morseSign eastPoint = (if o then -1 else 1) ∧
    (drawing u l n o).dotSign westPoint = -1 ∧ (drawing u l n o).dotSign eastPoint = -1 := by
  decide +revert

/-- Both saddle bands avoid red, including after the first switch. -/
theorem band_signs (u l n o : Bool) :
    (drawing u l n o).morseSign upperPoint = 1 ∧
    (drawing u l n o).morseSign lowerPoint = 1 ∧
    (drawing u l n o).dotSign upperPoint = 1 := by decide +revert

/-- The upper surgery removes a dark band, the lower creates a white one.
The opposite sides of each lane are on the two actual incident blue arcs. -/
theorem bands (n o : Bool) :
    let middle := drawing false false n o
    middle.white (-1,7) = false ∧ middle.white upperPoint = true ∧ middle.white (6,7) = false ∧
    (drawing true false n o).white upperPoint = false ∧
    middle.white (-7,-8) = true ∧ middle.white lowerPoint = false ∧ middle.white (0,-8) = true ∧
    (drawing false true n o).white lowerPoint = true := by decide +revert

/-- Read the physical arrow along a unit edge by probing its two adjacent cells. -/
def follows (d : Drawing) (p : Point) (dir : Direction) : Bool :=
  let right : Point := match dir with
    | .east => (0,-1) | .north => (0,0) | .west => (-1,0) | .south => (-1,-1)
  d.white (p + dir.left) && !(d.white (p + right))

/-- Check every unit edge of a rectilinear arc, including both endpoint germs. -/
def followsArc (d : Drawing) : List Point → Bool
  | a :: b :: rest =>
    let dir : Direction := if a.1 = b.1 then (if a.2 < b.2 then .north else .south)
      else (if a.1 < b.1 then .east else .west)
    decide (a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)) &&
      (unitVertices a b).all (fun p => follows d p dir) && followsArc d (b :: rest)
  | _ => true

/-- Paths from the three incoming ends in the source, middle and target.
The eastern return at x = 14 lies outside the tangle window. -/
def arcs : Fin 3 → List (List Point)
  | 0 => [[(-6,-9), (-6,-3), (0,-3), (0,3), (6,3), (6,7), (0,7), (0,5), (-6,5), (-6,9)],
    [(0,9), (0,8), (6,8), (6,9)], [(6,-9), (6,-5), (0,-5), (0,-9)]]
  | 1 => [[(-6,-9), (-6,-3), (0,-3), (0,3), (6,3), (6,9)],
    [(0,9), (0,5), (-6,5), (-6,9)], [(6,-9), (6,-5), (0,-5), (0,-9)]]
  | 2 => [[(-6,-9), (-6,-8), (0,-8), (0,-9)], [(0,9), (0,5), (-6,5), (-6,9)],
    [(6,-9), (6,-5), (0,-5), (0,-7), (-6,-7), (-6,-3), (0,-3), (0,3), (6,3), (6,9)]]

/-- After deleting the purple edges in (3-7) all four middle drawings
have the middle paths, with a separate circle on either side. -/
def still (i : Fin 3) : Drawing := drawing (i == 0) (i == 2) (i != 0) (i != 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
-- Trace each unit edge of each of the nine paths against every rectangle.
/-- Trace the three pairings directly on the completed shading. -/
theorem actual_arcs (i : Fin 3) : (arcs i).all (followsArc (still i)) = true := by
  fin_cases i <;> decide

/-- The heads of the traced arcs are the actual outgoing cuts. -/
def outCut : Fin 3 → Point := ![(-6,9), (6,9), (0,-9)]

/-- Head assignments read from the grid at the six fixed physical ends.
The two switches share top A and together connect all three open arcs. -/
theorem traced_ends :
    (arcs 0).map List.getLast? = [some (outCut 0), some (outCut 1), some (outCut 2)] ∧
    (arcs 1).map List.getLast? = [some (outCut 1), some (outCut 0), some (outCut 2)] ∧
    (arcs 2).map List.getLast? = [some (outCut 2), some (outCut 0), some (outCut 1)] := by
  decide

end ExoticS4.Spikes.AlternatingR3
