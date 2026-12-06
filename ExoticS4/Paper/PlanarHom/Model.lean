import Mathlib.Init
import Batteries.Data.List.Basic

/-!
# An executable model of the degree-zero cut complex

A brute-force model, independent of the proofs in `Propagation.lean`, of the degree-zero words of
the cut complex of Proposition 7.2 (paper X, lines 4035-4114) on spines with two vertices.  It is
used to test, on small examples, the statements proved in general in `Propagation.lean`:

* an end face has at most two preimages `(word, port)`, and two preimages lie on distinct edges
  (`Spine.Word.endFace_fiber`, `Spine.Word.endFace_eq_cases`);
* the end face of a word that does not respect tracks does not respect tracks
  (`Spine.Word.not_respects_endFace`);
* no nonempty set of words that do not respect tracks is closed under sharing of end faces
  (`Spine.respects_of_closed`).

The examples also show that these statements are not vacuous: there are many degree-zero words
that do not respect tracks, and end faces with two preimages do occur.

The spine has vertices `N` and `S` joined by `nE` edges.  A curve is a pair of distinct edges
(it runs `N → S` along the first and back along the second), and a multicurve on a level is a
list of curves with multiplicities.  Every foot has a label `(curve, level, copy)`; the strand
interval at either vertex joins the two feet with the same label.  Each side of an edge reads its
feet in the same order: level one, then level two reversed.
-/

namespace ExoticS4.PlanarHom.Model

/-- A foot label: curve index, level, copy. -/
abbrev Label := Nat × Nat × Nat

/-- A two-vertex spine with two multicurves. -/
structure Example where
  nE : Nat
  /-- The two edges of each curve. -/
  curves : Array (Nat × Nat)
  /-- The multicurve on level one, as (curve, multiplicity). -/
  level1 : List (Nat × Nat)
  /-- The multicurve on level two. -/
  level2 : List (Nat × Nat)

namespace Example

variable (X : Example)

def through (c e : Nat) : Bool := X.curves[c]!.1 == e || X.curves[c]!.2 == e

/-- The labels of the feet on an edge, in bent order. -/
def feet (e : Nat) : Array Label :=
  let l1 := X.level1.flatMap fun (c, mult) =>
    if X.through c e then (List.range mult).map fun j => (c, 1, j) else []
  let l2 := X.level2.flatMap fun (c, mult) =>
    if X.through c e then (List.range mult).map fun j => (c, 2, j) else []
  (l1 ++ l2.reverse).toArray

def k (e : Nat) : Nat := (X.feet e).size

/-- A port foot `(edge, side, index)`. -/
abbrev PF := Nat × Bool × Nat

/-- The strand interval. -/
def iota (x : PF) : PF :=
  let lab := (X.feet x.1)[x.2.2]!
  let c := X.curves[lab.1]!
  let e' := if c.1 == x.1 then c.2 else c.1
  (e', x.2.1, ((X.feet e').idxOf lab))

def step (x : PF) : PF := let y := X.iota x; (y.1, !y.2.1, y.2.2)

/-- Crossingless matchings of a list of points, as lists of pairs. -/
def ncPairs : Nat → List Nat → List (List (Nat × Nat))
  | 0, _ => [[]]
  | _, [] => [[]]
  | fuel + 1, a :: rest =>
    (List.range rest.length).flatMap fun j =>
      if j % 2 == 0 then
        let inside := rest.take j
        let b := rest[j]!
        let outside := rest.drop (j + 1)
        (ncPairs fuel inside).flatMap fun p => (ncPairs fuel outside).map fun q => (a, b) :: p ++ q
      else []

/-- Crossingless matchings of `n` points, as involutions. -/
def matchings (n : Nat) : List (Array Nat) :=
  if n % 2 == 1 then [] else
  (ncPairs n (List.range n)).map fun ps =>
    ps.foldl (fun m (a, b) => (m.set! a b).set! b a) (Array.replicate n 0)

def isFlip (m m' : Array Nat) : Bool :=
  ((List.range m.size).filter fun i => m[i]! != m'[i]!).length == 4

/-- Chains of `r + 1` matchings related by flips. -/
def chains (n : Nat) : Nat → List (List (Array Nat))
  | 0 => (matchings n).map fun m => [m]
  | r + 1 => (chains n r).flatMap fun l =>
    ((matchings n).filter fun m => isFlip m l.head!).map fun m => m :: l

/-- Compositions of `q` into `n` nonnegative parts. -/
def compositions : Nat → Nat → List (List Nat)
  | 0, q => if q == 0 then [[]] else []
  | n + 1, q => (List.range (q + 1)).flatMap fun a => (compositions n (q - a)).map fun l => a :: l

/-- A bar on each edge. -/
abbrev W := List (List (Array Nat))

def endM (w : W) (e : Nat) (s : Bool) : Array Nat :=
  let l := w[e]!
  if s then l.getLast! else l.head!

def endMap (w : W) (x : PF) : PF := (x.1, x.2.1, (endM w x.1 x.2.1)[x.2.2]!)

def allPF : List PF :=
  (List.range X.nE).flatMap fun e => [false, true].flatMap fun s =>
    (List.range (X.k e)).map fun i => (e, s, i)

def isDigon (w : W) : Bool :=
  X.allPF.all fun x => X.iota (endMap w (X.iota (endMap w x))) == x

/-- Degree-zero words of total bar length `q`. -/
def words (q : Nat) : List W :=
  (compositions X.nE q).flatMap fun rs =>
    let rec prod : List (Nat × Nat) → List W
      | [] => [[]]
      | (e, r) :: t => (chains (X.k e) r).flatMap fun l => (prod t).map fun w => l :: w
    (prod ((List.range X.nE).zip rs)).filter X.isDigon

/-- Agreement of the oriented edge sequences for `bound` steps. -/
def agree (bound : Nat) (x y : PF) : Bool := Id.run do
  let mut x := x
  let mut y := y
  for _ in [0:bound] do
    if (x.1, x.2.1) != (y.1, y.2.1) then return false
    x := X.step x
    y := X.step y
  return true

def respects (w : W) : Bool :=
  let bound := X.allPF.length * X.allPF.length + 1
  (List.range X.nE).all fun e => w[e]!.all fun m => [false, true].all fun s =>
    (List.range (X.k e)).all fun i => X.agree bound (e, s, i) (e, s, m[i]!)

def ports : List (Nat × Bool) := (List.range X.nE).flatMap fun e => [(e, false), (e, true)]

def positive (w : W) (P : Nat × Bool) : Bool := 2 ≤ w[P.1]!.length

def endFace (w : W) (P : Nat × Bool) : W :=
  w.modify P.1 fun l => if P.2 then l.dropLast else l.tail

/-- All pairs of a degree-zero word of total length `q` and a port where its bar is positive. -/
def faces (ws : List W) : List (W × (Nat × Bool)) :=
  ws.flatMap fun w => (X.ports.filter (positive w)).map fun P => (w, P)

/-- Remove repeatedly the words having an end face not shared with another remaining word. -/
def peel : Nat → List W → List W
  | 0, ws => ws
  | fuel + 1, ws =>
    let fs := X.faces ws
    let ws' := ws.filter fun w => (X.ports.filter (positive w)).all fun P =>
      fs.any fun (w', P') => (w', P') != (w, P) && endFace w' P' == endFace w P
    if ws'.length == ws.length then ws else peel fuel ws'

/-- Summary of the experiment at total bar length `q`: number of degree-zero words, number of
those not respecting tracks, the largest number of preimages of an end face, whether all pairs
of distinct preimages lie on distinct edges, whether every end face of a word not respecting
tracks fails to respect tracks, and the number of words not respecting tracks that survive
peeling. -/
def report (q : Nat) : Nat × Nat × Nat × Bool × Bool × Nat :=
  let ws := X.words q
  let bad := ws.filter fun w => !X.respects w
  let fs := X.faces ws
  let fiber := fun (w, P) => fs.filter fun (w', P') => endFace w' P' == endFace w P
  let maxFiber := (fs.map fun f => (fiber f).length).foldl max 0
  let edgesDiffer := fs.all fun (w, P) => (fiber (w, P)).all fun (w', P') =>
    (w', P') == (w, P) || P'.1 != P.1
  let faceBad := (X.faces bad).all fun (w, P) => !X.respects (endFace w P)
  (ws.length, bad.length, maxFiber, edgesDiffer, faceBad, (X.peel ws.length bad).length)

/-! ### The planarity data of `Spine.Planar` on the model -/

/-- The level of a foot. -/
def level (x : PF) : Nat := ((X.feet x.1)[x.2.2]!).2.1

/-- The position of a foot across its edge: the bent index on level one, reversed on level
two. -/
def pos (x : PF) : Nat := if X.level x == 1 then x.2.2 else X.k x.1 - 1 - x.2.2

/-- The feet at a port. -/
def portFeet (P : Nat × Bool) : List PF := (List.range (X.k P.1)).map fun i => (P.1, P.2, i)

def portOf (x : PF) : Nat × Bool := (x.1, x.2.1)

/-- The hypotheses `parallel` and `diverge` of `Spine.Planar`, checked at every port. -/
def planarOK : Bool :=
  X.ports.all fun P =>
    let fs := X.portFeet P
    fs.all fun x => fs.all fun y => fs.all fun x' => fs.all fun y' =>
      if x != y && x' != y' && X.level x == X.level y && X.level x' == X.level y' &&
          portOf (X.iota x') == portOf (X.iota x) then
        if portOf (X.iota x) == portOf (X.iota y) then
          if portOf (X.iota y') == portOf (X.iota x) then
            (decide (X.pos x < X.pos y) == decide (X.pos (X.iota x) < X.pos (X.iota y))) ==
              (decide (X.pos x' < X.pos y') == decide (X.pos (X.iota x') < X.pos (X.iota y')))
          else true
        else if portOf (X.iota y') == portOf (X.iota y) then
          decide (X.pos x < X.pos y) == decide (X.pos x' < X.pos y')
        else true
      else true

/-- Equality of tracks of two feet on an edge. -/
def sameTrack (e i j : Nat) : Bool :=
  let bound := X.allPF.length * X.allPF.length + 1
  X.agree bound (e, false, i) (e, false, j) && X.agree bound (e, true, i) (e, true, j)

/-- The conclusion of `Spine.Planar.nonInterleaving_track`, checked at every edge. -/
def nonInterleavingOK : Bool :=
  (List.range X.nE).all fun e =>
    let r := List.range (X.k e)
    r.all fun a => r.all fun b => r.all fun c => r.all fun d =>
      if a < b && b < c && c < d && X.sameTrack e a c && X.sameTrack e b d then
        X.sameTrack e a b
      else true

end Example

/-- Four-holed sphere, spine with four parallel edges.  Level one carries two copies each of the
curves around the holes `01` and `23`; level two two copies each of those around `12` and `30`. -/
def ex1 : Example where
  nE := 4
  curves := #[(0, 1), (2, 3), (1, 2), (3, 0)]
  level1 := [(0, 2), (1, 2)]
  level2 := [(2, 2), (3, 2)]

/-- Pair of pants, theta spine, with boundary-parallel curves `a = (0,1)`, `b = (1,2)`,
`c = (2,0)`.  Level one is `2a + 2b`, level two is `2a + 2c`. -/
def ex2 : Example where
  nE := 3
  curves := #[(0, 1), (1, 2), (2, 0)]
  level1 := [(0, 2), (1, 2)]
  level2 := [(0, 2), (2, 2)]

/-- Four-holed sphere as in `ex1`, with level one `2a + 2c` and level two `2a + 2b`, where
`a`, `b`, `c` go around the holes `01`, `12`, `23`. -/
def ex3 : Example where
  nE := 4
  curves := #[(0, 1), (1, 2), (2, 3), (3, 0)]
  level1 := [(0, 2), (2, 2)]
  level2 := [(0, 2), (1, 2)]

/-! The experiments.  Words exist only for even total bar length.  At total bar length `4`
(too slow to run in every build) the reports are `(10, 10, 1, true, true, 0)` for `ex1` and
`(111, 101, 2, true, true, 0)` for `ex2`. -/

set_option linter.hashCommand false

#guard [0, 2].map ex1.report = [(1, 0, 0, true, true, 0), (4, 4, 1, true, true, 0)]
#guard [0, 2].map ex2.report = [(2, 0, 0, true, true, 0), (14, 8, 2, true, true, 0)]
#guard [0, 2].map ex3.report = [(2, 0, 0, true, true, 0), (11, 5, 2, true, true, 0)]

/-! The local planarity hypotheses of `Spine.Planar` (`TrackOrder.lean`) and its conclusion hold
on the three examples. -/

#guard ex1.planarOK && ex2.planarOK && ex3.planarOK
#guard ex1.nonInterleavingOK && ex2.nonInterleavingOK && ex3.nonInterleavingOK

end ExoticS4.PlanarHom.Model
