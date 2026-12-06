module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R1RightCollar

/-!
# The left MM13 curl in the doubled right collar

In the disk of BHPW (4.1), lines 1136–1155, keep the outer and inner blue
closures of the right calculation. The west edge of the *same* red return
now passes between the left strip and the new circle. Its two short jogs
stay inside the movie disk. BHPW (5.7)–(5.11), lines 1444–1492, distinguish
the incoming resolutions of a birth and a death, or a merge and a split.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.R1Bordered.LeftCollar

open RightCollar (rect Slice)

/-- Extend the right collar disk across the circle, keeping its entire
return outside the movie window fixed. -/
def red (x y : ℤ) : Prop := rect 0 4 (-6) 6 x y ∨ rect (-6) 0 (-3) 3 x y

/-- Blue region inside the inner return or circle. The west finger reaches
the outer return at the zip. The east band joins the right strip in the
movie saddle. Its two ends have disjoint attachment intervals from the zip. -/
def inner (s : Slice) (circle band : Bool) (x y : ℤ) : Prop :=
  rect 2 6 (-4) 4 x y ∨ (circle ∧ rect (-4) (-1) (-2) 2 x y) ∨
    (band ∧ rect (-1) 2 (-1) 1 x y) ∨
    match s with
    | .parallel => False
    | .pocket => rect (-7) (-4) (-1) 1 x y
    | .zipped => rect (-8) (-4) (-1) 1 x y

/-- White cells in the blue closure before adding the red disk. -/
def blueWhite (s : Slice) (circle band : Bool) (x y : ℤ) : Prop :=
  rect (-8) 8 (-8) 8 x y ↔ inner s circle band x y

/-- Shading of the two-color completed slice, per BHPW 815–824. -/
def white (s : Slice) (x y : ℤ) : Prop := blueWhite s true false x y ↔ ¬red x y

/-- Across the boundary of the movie rectangle the two completed cups
give the very same coloring, including the reversed reference arc. -/
theorem exterior (s : Slice) (x y : ℤ) (h : x < -9 ∨ 3 ≤ x ∨ y < -3 ∨ 3 ≤ y) :
    white s x y ↔ RightCollar.white s x y := by
  have off {a b c d : ℤ} (ha : -9 ≤ a) (hb : b ≤ 3) (hc : -3 ≤ c) (hd : d ≤ 3) :
      ¬rect a b c d x y := fun hh => by unfold rect at hh; omega
  cases s <;> simp [white, RightCollar.white, blueWhite, inner, RightCollar.inner, red,
    off (a := -6) (b := 0) (c := -3) (d := 3) (by decide) (by decide) (by decide) (by decide),
    off (a := -7) (b := -4) (c := -1) (d := 1) (by decide) (by decide) (by decide) (by decide),
    off (a := -8) (b := -4) (c := -1) (d := 1) (by decide) (by decide) (by decide) (by decide),
    off (a := -1) (b := 1) (c := -1) (d := 1) (by decide) (by decide) (by decide) (by decide),
    off (a := -1) (b := 2) (c := -1) (d := 1) (by decide) (by decide) (by decide) (by decide)]

/-- All potentially solid vertical edges. The east return is unchanged,
and the new interior segment is solid precisely in the two zip slices. -/
theorem vertical_edges (s : Slice) (y : ℤ) (lo : -3 ≤ y) (hi : y < 3) :
    white s 4 y ∧ (white s (-7) y ↔ s ≠ .parallel ∧ -1 ≤ y ∧ y < 1) := by
  cases s <;> simp [white, blueWhite, inner, red, rect] <;> omega

/-- On the north jog the arrow faces east, on the south jog west.
Neither acquires a solid edge between the two strips. -/
theorem jogs (s : Slice) (x : ℤ) (lo : -6 ≤ x) (hi : x < 0) :
    ¬white s x 3 ∧ ¬white s x (-4) := by
  cases s <;> simp [white, blueWhite, inner, red, rect] <;> omega

/-- Both strips point up. The circle points up on its west edge and down
on its east edge. -/
theorem parallel_arrows :
    white .parallel (-9) 0 ∧ white .parallel 1 0 ∧
      white .parallel (-5) 0 ∧ white .parallel (-1) 0 := by
  norm_num [white, blueWhite, inner, red, rect]

open Classical in
/-- The single red disk dualizes exactly the dots under its projection (BHPW 1444–1460). -/
def dotSign (x : ℤ) : ℤ := if red x 0 then -1 else 1

open Classical in
/-- The sole red loop is clockwise. Its solid return is in the blue-white
region, so the critical point is at even blue distance exactly there. -/
def morseSign (s : Slice) (circle band : Bool) (x : ℤ) : ℤ :=
  if red x 0 ∧ blueWhite s circle band x 0 then -1 else 1

/-- The attaching foot is outside the band before the forward saddle and
inside after it. A circle birth and death likewise use different input
slices. The signs below are read independently in BHPW cup coordinates. -/
theorem event_signs (s : Slice) :
    dotSign (-8) = 1 ∧ dotSign (-3) = -1 ∧
      morseSign .parallel false false (-3) = 1 ∧ morseSign .parallel true false (-3) = -1 ∧
      morseSign s true false 0 = 1 ∧ morseSign s true true 0 = -1 := by
  cases s <;> norm_num [dotSign, morseSign, red, blueWhite, inner, rect]

end ExoticS4.Gl2.Tangle.MovieMove.R1Bordered.LeftCollar
