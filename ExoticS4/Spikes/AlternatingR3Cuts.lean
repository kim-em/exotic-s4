module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R3Inputs

/-!
# Crossing orders in the unreduced alternating R3 clip

ETW lines 1571–1584, Figure (3-6). A and C are the fixed straight strands.
The middle blue strand B points down and is the active finger. The six polygonal
stills use the endpoints, order and turns of the printed strands. The top sheet
is A, and C passes over B. Coordinates use the positive vertical direction up.
The integer determinant test reads every intersection before any smoothing.
-/

@[expose] public section
namespace ExoticS4.Spikes.AlternatingCuts

/-- Coordinates in the vertical plane of the printed tangles. -/
abbrev Pt := ℤ × ℤ

/-- Fixed bottom-to-top overstrand A and intermediate sheet C. -/
def straight (a : Bool) : Pt × Pt :=
  if a then ((-14, -24), (14, 24)) else ((14, -24), (-14, 24))

/-- The polygonal active finger, in its actual top-to-bottom orientation.
The extra bends in stills 1 and 2 are the inserted west and south bigons.
The corresponding east and north bigons leave in stills 4 and 5. -/
def coreFinger : Fin 6 → List Pt
  | 0 => [(0, 26), (11, 0), (0, -26)]
  | 1 => [(0, 26), (-12, 14), (-17, 0), (-16, -2), (-14, -3), (-11, -2),
      (-10, 0), (-8, 11), (-2, 19), (0, 20), (2, 19), (12, 11),
      (17, 0), (8, -13), (0, -26)]
  | 2 => [(0, 26), (-12, 14), (-17, 0), (-12, -12), (0, -17), (2, -13),
      (0, -10), (-7, -7), (-10, 0), (-8, 11), (-2, 19), (0, 20),
      (2, 19), (12, 11), (17, 0), (8, -13), (0, -26)]
  | 3 => [(0, 26), (-8, 13), (-17, 0), (-12, -10), (-2, -19), (0, -20),
      (2, -19), (8, -10), (10, 0), (7, 7), (0, 10), (-2, 14),
      (0, 17), (12, 12), (17, 0), (12, -14), (0, -26)]
  | 4 => [(0, 26), (-8, 13), (-17, 0), (-12, -10), (-2, -19), (0, -20),
      (2, -19), (8, -10), (10, 0), (11, 3), (14, 4), (16, 3),
      (17, 0), (12, -14), (0, -26)]
  | 5 => [(0, 26), (-11, 0), (0, -26)]

/-- Extend all six fingers by the same two vertical end collars. -/
def finger (i : Fin 6) : List Pt := (0, 29) :: (coreFinger i ++ [(0, -29)])

/-- The end germs have the same ordered physical edge at every cut. -/
theorem end_collars (i : Fin 6) :
    (finger i).take 2 = [(0, 29), (0, 26)] ∧
    (finger i).reverse.take 2 = [(0, -29), (0, -26)] := by fin_cases i <;> decide

/-- Oriented coordinate area of two physical strand tangents. -/
def det (v w : Pt) := v.1 * w.2 - v.2 * w.1

/-- Integer numerator and positive denominator of a segment parameter. -/
abbrev Param := ℤ × ℤ

/-- Compare parameters without rounding or division. -/
def paramLE (a b : Param) : Bool := a.1 * b.2 ≤ b.1 * a.2

/-- Displacement of physical lattice points. -/
def diff (a b : Pt) : Pt := (a.1 - b.1, a.2 - b.2)

/-- The two open-segment parameters of a transverse intersection and its
overstrand-first sign. Endpoints are excluded from both tests. -/
def hit (upper lower : Pt × Pt) : Option (Param × Param × Bool) :=
  let v := diff upper.2 upper.1
  let w := diff lower.2 lower.1
  let d := det v w
  let s := if d < 0 then -1 else 1
  let n := det (diff lower.1 upper.1) w * s
  let m := det (diff lower.1 upper.1) v * s
  let den := d * s
  if 0 < n ∧ n < den ∧ 0 < m ∧ m < den then some ((n, den), (m, den), 0 < d) else none

/-- Closed segment intersection, including an endpoint or a collinear overlap.
Test both coordinate intervals and the four oriented side determinants. -/
def meets (u v : Pt × Pt) : Bool :=
  let interval (a b c d : ℤ) := max (min a b) (min c d) ≤ min (max a b) (max c d)
  let sides (e f : Pt × Pt) :=
    det (diff e.2 e.1) (diff f.1 e.1) * det (diff e.2 e.1) (diff f.2 e.1) ≤ 0
  decide (interval u.1.1 u.2.1 v.1.1 v.2.1 ∧ interval u.1.2 u.2.2 v.1.2 v.2.2 ∧
    sides u v ∧ sides v u)

/-- All finger edges have positive length, no two nonconsecutive edges meet,
and every encounter with a straight sheet is transverse and inside both segments. -/
theorem ordinary (i : Fin 6) :
    let segs := (finger i).zip (finger i).tail
    segs.all (fun e => e.1 != e.2 && !meets e ((0, 0), (0, 0))) = true ∧
    (segs.zip segs.tail).all (fun (e, g) =>
      let u := diff e.2 e.1
      let v := diff g.2 g.1
      decide (det u v ≠ 0 ∨ 0 < u.1 * v.1 + u.2 * v.2)) = true ∧
    segs.zipIdx.all (fun (e, n) => (segs.drop (n + 2)).all fun g => !meets e g) = true ∧
    segs.all (fun e => [true, false].all fun a =>
      meets (straight a) e == (hit (straight a) e).isSome) = true := by
  fin_cases i <;> decide

/-- Names carried along B in each still, in order. Zero names the A/C crossing,
1 and 2 are the original finger crossings, 3 and 4 enter at the first bigon,
and 5 and 6 enter at the second. The same physical crossings may have different
positions in successive tensor presentations. -/
def fingerLabels : Fin 6 → List Nat
  | 0 => [1, 2]
  | 1 => [3, 4, 1, 2]
  | 2 => [3, 5, 6, 4, 1, 2]
  | 3 => [3, 5, 4, 6, 1, 2]
  | 4 => [3, 5, 4, 2]
  | 5 => [3, 5]

/-- A finger crossing with its physical strand, position on that strand, and sign. -/
structure Hit where
  /-- A is the fixed overstrand; the other fixed sheet is C. -/
  onA : Bool
  /-- Travel parameter measured along that fixed strand. -/
  along : Param
  /-- Sign of the overstrand-first planar determinant. -/
  positive : Bool
  deriving DecidableEq

/-- Insert a tab in physical parameter order on one strand. -/
def insertParam {α : Type} (h : Param × α) : List (Param × α) → List (Param × α)
  | [] => [h]
  | k :: ks => if paramLE h.1 k.1 then h :: k :: ks else k :: insertParam h ks

/-- Order a short list of physical crossing tabs by their travel parameters. -/
def sortParam {α : Type} (tabs : List (Param × α)) := tabs.foldr insertParam []

/-- Intersect each finger segment with both fixed strands. Sort crossings on
that one segment by distance from its start before continuing down B. -/
def traced (i : Fin 6) : List Hit :=
  ((finger i).zip (finger i).tail).flatMap fun seg =>
    let hits := [true, false].filterMap fun a => (hit (straight a) seg).map fun (t, u, s) =>
      (u, Hit.mk a t s)
    (sortParam hits).map Prod.snd

/-- List the crossing labels in physical travel order on A or C. Their
mutual crossing is independently tested at parameter one half. -/
def fixedWord (i : Fin 6) (a : Bool) : List Nat :=
  let fingerCrossings := ((fingerLabels i).zip (traced i)).filterMap fun (label, h) =>
    if h.onA = a then some (h.along, label) else none
  (sortParam (((1, 2), 0) :: fingerCrossings)).map Prod.snd

/-- Printed signs in label order, including both oppositely signed bigon pairs. -/
def positive (label : Nat) : Bool := label ∈ [0, 2, 3, 6]

/-- The A/C crossing is positive. Every finger crossing has the claimed sign
and every crossing label has exactly one transverse intersection on B. -/
theorem signed_crossings (i : Fin 6) :
    hit (straight true) (straight false) = some ((1344, 2688), (1344, 2688), true) ∧
    (traced i).length = (fingerLabels i).length ∧
    ((fingerLabels i).zip (traced i)).all (fun (n, h) => positive n == h.positive) = true := by
  fin_cases i <;> decide

/-- The two fixed-sheet words in the six stills, used as a finite lookup
after verifying the segment intersections. -/
def recorded : Fin 6 → List Nat × List Nat :=
  ![([0, 1], [2, 0]), ([0, 1], [2, 0, 4, 3]), ([5, 6, 0, 1], [2, 0, 4, 3]),
    ([5, 0, 6, 1], [2, 4, 0, 3]), ([5, 0], [2, 4, 0, 3]), ([5, 0], [0, 3])]

/-- Signed Gauss words on the two fixed strands throughout all five events. -/
theorem fixed_words (i : Fin 6) : (fixedWord i true, fixedWord i false) = recorded i := by
  fin_cases i <;> decide

/-- The printed middle grouped triangle crosses AB at 6, AC at 0 and CB at 4.
It is among the mixed grouped inputs of rmaps, in the order AB, AC, BC.
Reversing the CB overpass makes this grouped triple uniform. -/
theorem printed_middle :
    (positive 6, positive 0, positive 4) = (true, true, false) ∧
    Gl2.Tangle.MovieTool.R3Input.Compatible (positive 6) (positive 0) (positive 4) := by
  decide

/-- Sort the spectator crossings by their names, placing each active disk first.
These are the outgoing orders of events 1 through 4. The primitive bigons
have positive then negative crossing, as in both definitions of #216. -/
def outgoing : Fin 4 → List Nat
  | 0 => [3, 4, 0, 1, 2]
  | 1 => [6, 5, 0, 1, 2, 3, 4]
  | 2 => [4, 0, 6, 1, 2, 3, 5]
  | 3 => [0, 2, 3, 4, 5]

/-- Incoming tensor orders for events 2 through 5. The middle 121 and
212 primitives use opposite orders on the same three physical crossings. -/
def incoming : Fin 4 → List Nat
  | 0 => [0, 1, 2, 3, 4]
  | 1 => [6, 0, 4, 1, 2, 3, 5]
  | 2 => [6, 1, 0, 2, 3, 4, 5]
  | 3 => [2, 4, 0, 3, 5]

/-- Both tensor cuts enumerate exactly the unreduced crossings on the traced still. -/
theorem same_crossings (i : Fin 4) :
    (outgoing i).Perm (incoming i) ∧ (outgoing i).Nodup ∧
    (outgoing i).Perm (0 :: fingerLabels ⟨i.val + 1, by omega⟩) := by
  fin_cases i <;> decide

/-- Parity of the number of ordered crossings satisfying the given predicate. -/
def parity (f : Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: tail => f a ^^ parity f tail

/-- Weighted inversion parity relative to increasing crossing labels. Only
two odd leaf degrees contribute a minus sign when interchanged. -/
def inversions (odd : Nat → Bool) : List Nat → Bool
  | [] => false
  | a :: tail => (odd a && parity (fun b => decide (b < a) && odd b) tail) ^^ inversions odd tail

/-- Sign bit of the change between the two actual cut orders on a vertex. -/
def koszul (i : Fin 4) (odd : Nat → Bool) : Bool :=
  inversions odd (outgoing i) ^^ inversions odd (incoming i)

/-- The tensor differential takes the sum of the preceding leaf degrees. -/
def edgeParity (odd : Nat → Bool) (e : Nat) : List Nat → Bool
  | [] => false
  | a :: tail => if a = e then false else odd a ^^ edgeParity odd e tail

/-- Oddness of the actual positive and negative two-term leaves, on either
resolution. Flipping the resolution changes this bit once. -/
theorem leaf_odd {R k C : Type} [CommRing R] [CommRing k] [Algebra k R]
    [Invertible (2 : R)] {P : Gl2.Pigments R} (X : Gl2.Tangle.FoamCat P k C)
    {a b : X.E} (h : a ≠ b) (pos bit : Bool) :
    decide ((if pos then (X.posCrossing h).deg bit else (X.negCrossing h).deg bit) % 2 = 1) =
      (pos != bit) := by cases pos <;> cases bit <;> rfl

/-- For every resolution and each crossing edge of all four cuts, conjugation
by the computed vertex signs changes the old edge sign to the new one. -/
theorem koszul_edges (i : Fin 4) (e : Fin 7) (odd : Nat → Bool) :
    (edgeParity odd e.val (outgoing i) ^^
      koszul i (fun n => if n = e.val then !(odd n) else odd n)) =
    (koszul i odd ^^ edgeParity odd e.val (incoming i)) := by
  fin_cases i <;> fin_cases e <;>
    simp [koszul, outgoing, incoming, edgeParity, parity, inversions] <;>
    generalize odd 0 = a, odd 1 = b, odd 2 = c, odd 3 = d, odd 4 = f, odd 5 = g, odd 6 = h <;>
    decide +revert

/-- On the favorite resolution every leaf has degree zero. -/
theorem koszul_favorite (i : Fin 4) : koszul i (fun _ => false) = false := by
  fin_cases i <;> decide

/-- Each unreduced recut really uses a minus sign somewhere. The indicated
two odd leaves are in opposite orders at the two sides of their cut. -/
theorem nontrivial_recut (i : Fin 4) :
    let pair := (![ [0, 3], [0, 5], [0, 4], [0, 2] ] : Fin 4 → List Nat) i
    koszul i pair.contains = true := by fin_cases i <;> decide

end ExoticS4.Spikes.AlternatingCuts
