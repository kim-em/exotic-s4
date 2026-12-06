/- The doubled T1 right collar in completed-cup coordinates. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R1Bordered

/-!
# The red return arc at the right MM13 curl

We use a rectilinear drawing of the doubled disk of BHPW (4.1), lines
1136–1155. The right edge of the red rectangle is in the closing disk.
Its solid part belongs to the *reversed* reference web. The opposite
edge passes between the detached circle and the right through strand.
Cells are indexed by their lower left corners. Thus integer inequalities
test whole open cells, and adjacent cell colors test an entire unit edge.
See `blueprint/spikes/R10.md` for the placements of the four ends.

The three slices are the parallel resolution, the pocket, and the
short-edge resolution of BHPW 1555–1591. Only the blue material in the
band changes. The red disk and the exterior are shared by the three slices.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.R1Bordered.RightCollar

/-- The blue slices of the zip, in time order. -/
inductive Slice | parallel | pocket | zipped
  deriving DecidableEq

/-- Open cells inside an axis-aligned rectangle with the indicated grid vertices. -/
def rect (x₀ x₁ y₀ y₁ x y : ℤ) : Prop :=
  x₀ ≤ x ∧ x < x₁ ∧ y₀ ≤ y ∧ y < y₁

/-- The region inside the inner through loop or detached circle. The finger
at the pocket stops one cell short of the right through strand at x = 2. -/
def inner (s : Slice) (x y : ℤ) : Prop :=
  rect 2 6 (-4) 4 x y ∨ rect (-4) (-1) (-2) 2 x y ∨
    match s with
    | .parallel => False
    | .pocket => rect (-1) 1 (-1) 1 x y
    | .zipped => rect (-1) 2 (-1) 1 x y

/-- Inside the outer blue rectangle, the inner blue region is white before
inserting red. The single red rectangle reverses that coloring on its interior. -/
def white (s : Slice) (x y : ℤ) : Prop :=
  ((rect (-8) 8 (-8) 8 x y ↔ inner s x y) ↔ ¬ rect 0 4 (-6) 6 x y)

/-- Along the east (closing) and west (movie) sides the white region on the
left of the given red arrow detects a surviving edge. In the closing disk the
arrow points down, so test its east neighbor. The returning arrow points up,
so test its west neighbor. This computes the whole two vertical sides, with
the collar arc fixed across the pocket and saddle (BHPW 815–822). -/
theorem vertical_edges (s : Slice) (y : ℤ) (lo : -6 ≤ y) (hi : y < 6) :
    (white s 4 y ↔ -4 ≤ y ∧ y < 4) ∧
    (white s (-1) y ↔ s ≠ .parallel ∧ -1 ≤ y ∧ y < 1) := by
  cases s <;> simp [white, rect, inner] <;> omega

/-- Neither horizontal return segment survives the shading operation. The
top runs east and the bottom west, so the two tests look into the exterior. -/
theorem horizontal_edges (s : Slice) (x : ℤ) (lo : 0 ≤ x) (hi : x < 4) :
    ¬ white s x 6 ∧ ¬ white s x (-7) := by
  cases s <;> simp [white, rect, inner] <;> omega

/-- The left neighbors of the upward through strands are white in the
parallel slice. The same holds on the east (upward) side of the detached
circle, testing its west neighbor. These are the three actual blue arrows. -/
theorem parallel_arrows :
    white .parallel (-9) 0 ∧ white .parallel 1 0 ∧ white .parallel (-2) 0 := by
  norm_num [white, inner, rect]

/-- In the pocket, go from the saddle cell (1,0) to the solid red edge at
x = 0. The ray crosses the finger boundary at x = 1 exactly once. Both
cells are inside the red rectangle, so the color change is purely blue. -/
theorem pocket_ray :
    white .pocket 1 0 ∧ ¬ white .pocket 0 0 := by
  norm_num [white, inner, rect]

open Classical in
/-- Read the winding at the surviving return arc, whose inward normal is west.
The pocket ray crosses one blue boundary iff its two cell colors differ. -/
def completion : Completion where
  surrounding := []
  edgeLoop :=
    ⟨decide (0 < normalArea (0, if white .parallel 4 0 then -1 else 1) (-1, 0)),
      decide (¬ (white .pocket 1 0 ↔ white .pocket 0 0))⟩

/-- The common collar orients the active loop clockwise. No passive red
loop occurs, and both differential exponents vanish (BHPW 1573–1591). -/
theorem completion_data :
    completion.edgeLoop = ⟨false, true⟩ ∧
      completion.zipExponent = 0 ∧ completion.unzipExponent = 0 := by
  norm_num [completion, white, rect, inner, normalArea, Completion.zipExponent,
    Completion.unzipExponent]

open Classical in
/-- The BHPW dot factor (5.7) on the middle horizontal line. The chart
has a single red rectangle, so its nesting number is zero or one. -/
def dotSign (x : ℤ) : ℤ := if rect 0 4 (-6) 6 x 0 then -1 else 1

open Classical in
/-- BHPW (5.8)–(5.11) on the middle line. A clockwise loop contributes
if it surrounds the point at even blue distance. The solid return at
(4,0) is in the inner blue region. Two cells in that region or its
blue-only color class have even blue distance from this return. -/
def morseSign (s : Slice) (x : ℤ) : ℤ :=
  if rect 0 4 (-6) 6 x 0 ∧ (rect (-8) 8 (-8) 8 x 0 ↔ inner s x 0) then -1 else 1

/-- The right through marking lies under the collar disk. The detached
circle, its birth/death point and the band to the left strip lie off it.
The band misses the disk on both resolutions of the crossing. -/
theorem event_signs (s : Slice) :
    dotSign 2 = -1 ∧ dotSign (-2) = 1 ∧ morseSign s (-3) = 1 ∧
      morseSign s (-6) = 1 := by
  norm_num [dotSign, morseSign, rect]

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- In the right doubled collar the two signed differentials are the existing
shaded differentials, with their original presentation cylinders. -/
theorem differentials :
    mergingZip (P := P) (k := k) completion = FoamCat.negCurl.d false true ∧
      splittingUnzip (P := P) (k := k) completion = FoamCat.posCurl.d false true := by
  simp only [mergingZip_eq, splittingUnzip_eq, completion_data.2.1,
    completion_data.2.2, pow_zero, one_smul, and_self]

end ExoticS4.Gl2.Tangle.MovieMove.R1Bordered.RightCollar
