module

public import ExoticS4.Lib.Gl2.Tangle.Movie.GridWinding
public import ExoticS4.Lib.Gl2.Tangle.Movie.R1Bordered

/-!
# BHPW signs on arbitrary completed rectilinear input slices

BHPW 815–824, 1444–1492, 1555–1591. Red arcs survive when their left
cell is white. The distinguished unit edge can be dashed: it then reverses
the blue distance parity. No clockwise, nesting or distance bits are
inputs. The geometric interpretation uses simple closed red grid loops,
with regular reference arcs and the indicated incoming blue slice.
-/

@[expose] public section
namespace ExoticS4.Gl2.Tangle.MovieMove.Grid

open R1Bordered

/-- The actual blue loops and oriented red outlines in one incoming slice. -/
structure Drawing where
  /-- Blue contours, counted modulo two for the blue-only shading. -/
  blue : List Outline
  /-- Oriented red contours with reference arcs. -/
  red : List Red

/-- The full two-color shading at a cell, with the unbounded region white. -/
def Drawing.white (d : Drawing) (p : Point) : Bool :=
  !(dark d.blue p ^^ dark (d.red.map Red.outline) p)

/-- A solid red segment has a white cell immediately to its oriented left. -/
def Drawing.solid (d : Drawing) (r : Red) : Bool := d.white r.sample

/-- On a simple red loop the interior is on the left precisely when it
runs anticlockwise. A dashed reference flips the intersection parity. -/
def Drawing.measure (d : Drawing) (p : Point) (r : Red) : SurroundingLoop :=
  ⟨r.outline.inside r.sample, (dark d.blue p ^^ dark d.blue r.sample) ^^ !(d.solid r)⟩

/-- The BHPW (5.7) dualization exponent at the actual blue mark. -/
def Drawing.dotExponent (d : Drawing) (p : Point) : ℕ :=
  d.red.countP fun r => r.outline.inside p

/-- Count surrounding anticlockwise odd-distance and clockwise even-distance
loops, before the critical point, per (5.8)–(5.11). -/
def Drawing.morseExponent (d : Drawing) (p : Point) : ℕ :=
  d.red.countP fun r => r.outline.inside p && (d.measure p r).contributes

/-- Dot phase at h=0. The two red faces are distinguished before erasure. -/
def Drawing.dotSign (d : Drawing) (p : Point) : ℤ := (-1) ^ d.dotExponent p

/-- Birth, death, merge and split use the incoming slice of their own event. -/
def Drawing.morseSign (d : Drawing) (p : Point) : ℤ := (-1) ^ d.morseExponent p

/-- The active red edge has its own marked contour. All other red loops are
passive and are tested for actual containment of the pocket saddle. -/
def edgeCompletion (blue : List Outline) (active : Red) (passive : List Red) (p : Point) :
    Completion :=
  let d : Drawing := ⟨blue, active :: passive⟩
  ⟨(passive.filter (fun r => r.outline.inside p)).map (d.measure p), d.measure p active⟩

private theorem parity_rule (atEvent atEdge otherRed interiorLeft : Bool) :
    (SurroundingLoop.mk interiorLeft
      ((atEvent ^^ atEdge) ^^ (atEdge ^^ (interiorLeft ^^ otherRed)))).contributes =
        !(atEvent ^^ otherRed) := by decide +revert

/-- Solid/dashed and the color at the marked arc cancel in the plain Morse
count. A *different* enclosing red contour still changes the parity at that
arc. This accounts also for a red loop with no solid segment. -/
theorem reference_parity (blue : List Outline) (r : Red) (others : List Red) (p : Point) :
    ((Drawing.mk blue (r :: others)).measure p r).contributes =
      !(dark blue p ^^ dark (others.map Red.outline) r.sample) := by
  simp only [Drawing.measure, Drawing.solid, Drawing.white, Bool.not_not, List.map_cons, dark]
  exact parity_rule _ _ _ _

/-- Translating the slice translates the geometric event point and its marks. -/
def Drawing.translate (d : Drawing) (t : Point) : Drawing :=
  ⟨d.blue.map (·.translate t), d.red.map (·.translate t)⟩

private theorem red_translate (rs : List Red) (t p : Point) :
    dark ((rs.map (·.translate t)).map Red.outline) (p+t) = dark (rs.map Red.outline) p := by
  induction rs <;> simp only [List.map_nil, List.map_cons, dark, Red.translate_outline,
    Outline.inside_translate, *]

theorem Drawing.white_translate (d : Drawing) (t p : Point) :
    (d.translate t).white (p+t) = d.white p := by
  simp only [white, translate, dark_translate, red_translate]

theorem Drawing.measure_translate (d : Drawing) (t p : Point) (r : Red) :
    (d.translate t).measure (p+t) (r.translate t) = d.measure p r := by
  simp only [measure, solid, Red.translate_outline, Red.translate_sample, Outline.inside_translate,
    white_translate]
  simp only [translate, dark_translate]

theorem Drawing.signs_translate (d : Drawing) (t p : Point) :
    (d.translate t).dotSign (p+t) = d.dotSign p ∧
      (d.translate t).morseSign (p+t) = d.morseSign p := by
  have hm (r : Red) := d.measure_translate t p r
  simp only [dotSign, morseSign, dotExponent, morseExponent]
  change (-1 : ℤ) ^ ((d.red.map (·.translate t)).countP _) = _ ∧
    (-1 : ℤ) ^ ((d.red.map (·.translate t)).countP _) = _
  simp only [List.countP_map, Function.comp_def, Red.translate_outline, Outline.inside_translate,
    hm, and_self]

/-- Changing the marked edge does not alter a plain Morse reading if the
loop surrounds the same critical point and the other red contours enclose
its two regular boundary samples with the same parity. The two references
may have opposite solid/dashed status and opposite blue colors. -/
theorem reread_morse (blue : List Outline) (r r' : Red) (other : List Red) (p : Point)
    (h : r.outline.inside p = r'.outline.inside p)
    (h' : dark (other.map Red.outline) r.sample = dark (other.map Red.outline) r'.sample) :
    (r.outline.inside p && ((Drawing.mk blue (r :: other)).measure p r).contributes) =
      (r'.outline.inside p && ((Drawing.mk blue (r' :: other)).measure p r').contributes) := by
  rw [reference_parity, reference_parity, h, h']

/-- Replacing a distinguished arc by another mark on the same red
contour preserves the complete plain-event signs, including every
passive disk. Only the parity of other red disks at the two marks matters. -/
theorem reread_signs (blue : List Outline) (r r' : Red) (other : List Red) (p : Point)
    (same : ∀ q, r.outline.inside q = r'.outline.inside q)
    (marks : dark (other.map Red.outline) r.sample = dark (other.map Red.outline) r'.sample) :
    (Drawing.mk blue (r :: other)).dotSign p = (Drawing.mk blue (r' :: other)).dotSign p ∧
    (Drawing.mk blue (r :: other)).morseSign p = (Drawing.mk blue (r' :: other)).morseSign p := by
  have passive (a : Red) : (Drawing.mk blue (r :: other)).measure p a =
      (Drawing.mk blue (r' :: other)).measure p a := by
    simp only [Drawing.measure, Drawing.solid, Drawing.white, List.map_cons, dark, same]
  have active := reread_morse blue r r' other p (same p) marks
  constructor
  · simp only [Drawing.dotSign, Drawing.dotExponent, List.countP_cons, same]
  · simp only [Drawing.morseSign, Drawing.morseExponent, List.countP_cons]
    rw [active]
    simp only [passive]

private theorem passive_translate (d : Drawing) (t p : Point) (rs : List Red) :
    (((rs.map (·.translate t)).filter (fun r => r.outline.inside (p+t))).map
      ((d.translate t).measure (p+t))) =
      (rs.filter (fun r => r.outline.inside p)).map (d.measure p) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.outline.inside p <;>
      simp only [List.map_cons, List.filter_cons, Red.translate_outline, Outline.inside_translate,
        h, Bool.false_eq_true, ↓reduceIte, List.map_cons, Drawing.measure_translate, ih]

/-- All surrounding loops and the active edge are measured after placing
the entire zip/unzip diagram at a different origin. -/
theorem edge_translate_data (blue : List Outline) (r : Red) (other : List Red) (t p : Point) :
    edgeCompletion (blue.map (·.translate t)) (r.translate t) (other.map (·.translate t)) (p+t) =
      edgeCompletion blue r other p := by
  let d : Drawing := ⟨blue, r :: other⟩
  exact congrArg₂ Completion.mk (passive_translate d t p other) (d.measure_translate t p r)

/-- Replacing all red walks by traversals with the same cell winding leaves
their full nesting parity unchanged. -/
private theorem red_recontour (f : Red → Red)
    (hr : ∀ r p, (f r).outline.inside p = r.outline.inside p) (rs : List Red) (p : Point) :
    dark ((rs.map f).map Red.outline) p = dark (rs.map Red.outline) p := by
  induction rs <;> simp only [List.map_nil, List.map_cons, dark, *]

/-- Read all plain event signs after red subdivision or cyclic rewriting
that preserves the distinguished unit segment, and arbitrary blue changes
preserving shading. The winding subdivision and rotation lemmas supply
the pointwise hypotheses. -/
theorem recontour_signs (blue blue' : List Outline) (rs : List Red) (f : Red → Red)
    (hb : ∀ p, dark blue' p = dark blue p)
    (hr : ∀ r p, (f r).outline.inside p = r.outline.inside p)
    (hs : ∀ r, (f r).sample = r.sample) (p : Point) :
    (Drawing.mk blue' (rs.map f)).dotSign p = (Drawing.mk blue rs).dotSign p ∧
    (Drawing.mk blue' (rs.map f)).morseSign p = (Drawing.mk blue rs).morseSign p := by
  simp only [Drawing.dotSign, Drawing.morseSign, Drawing.dotExponent, Drawing.morseExponent,
    List.countP_map, Function.comp_def, Drawing.measure, Drawing.solid, Drawing.white,
    hs, hr, hb, red_recontour f hr, and_self]

noncomputable section

open CategoryTheory FoamCat
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Signed native dot on the chosen arc in the completed slice (5.7). -/
def dot (d : Drawing) (p : Point) (X : FoamCat P k C) (a : X.E) :=
  d.dotSign p • R10.dot X a

/-- Signed blue birth on the chosen input slice (5.8). -/
def cup (d : Drawing) (p : Point) (X : FoamCat P k C) := d.morseSign p • X.circleCup

/-- Signed blue death on its own incoming slice (5.9). -/
def cap (d : Drawing) (p : Point) (X : FoamCat P k C) := d.morseSign p • X.circleCap

/-- Signed blue saddle on either type of underlying surgery (5.10)–(5.11). -/
def saddle (d : Drawing) (p : Point) (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :=
  d.morseSign p • X.saddle h

/-- The complete h=0 decorated cup before taking a mirror or composition.
The birth and dot markings read their own incoming diagrams. -/
def decoratedCup (birth marking : Drawing) (atBirth circle strand : Point)
    (X : FoamCat P k C) (a : X.E) : X.shiftBy (-1) ⟶ X.circleObject :=
  birth.morseSign atBirth • (marking.dotSign circle • X.circleDotCup +
    marking.dotSign strand • (R10.dot X a ≫ X.circleCup))

end
end ExoticS4.Gl2.Tangle.MovieMove.Grid
