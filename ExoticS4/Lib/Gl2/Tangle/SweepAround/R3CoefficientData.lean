/- Finite coefficient data for MWW (3.3)–(3.4), lines 624–694. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3EqualGrade
public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# The coloured coefficient equations of a sweep RIII passage

Use physical smoothing bits, split the circle at `101`, and express a coefficient
of quantum degree `d` in units of `(r(false)/2)^d`. In these units all elementary
coefficients are Gaussian integers. A pigment contributes `2` or `2i`; a single
dot contributes `2` or `-2`; on a circle edge, the undotted cup or cap cancels
the factor of two from the saddle. The imaginary unit represents
`r(true)/r(false)`.
-/

@[expose] public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open CategoryTheory

/-- Coefficients after removing the common quantum unit. -/
abbrev Coeff := Zsqrtd (-1)

/-- The ordinary summand, or one of the two shifts of the `101` circle. -/
inductive CircleShift
  | ordinary | high | low
  deriving DecidableEq

/-- A physical resolution together with its delooping summand. -/
structure State where
  /-- Physical smoothing bits, in crossing order. -/
  resolution : SweepResolution
  /-- The choice of summand at the circle resolution. -/
  shift : CircleShift
  deriving DecidableEq

/-- The physical smoothing that has a closed circle. -/
def circleResolution : SweepResolution := ((true, false), true)

/-- The ordinary summand with three parallel smoothings. -/
def parallel : State := ⟨((false, false), false), .ordinary⟩

/-- All eight physical smoothing triples, in lexicographic order. -/
def resolutions : List SweepResolution := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  pure ((a, b), c)

/-- The nine summands, with the high circle shift before the low shift. -/
def states : List State := resolutions.flatMap fun x =>
  if x = circleResolution then [⟨x, .high⟩, ⟨x, .low⟩] else [⟨x, .ordinary⟩]

/-- Additional quantum shift contributed by delooping the circle. -/
def CircleShift.degree : CircleShift → ℤ
  | .ordinary => 0
  | .high => 1
  | .low => -1

/-- Restrict a triple in crossing order to a coordinate. -/
def bit (x : SweepResolution) (j : Fin 3) : Bool :=
  if j = 0 then x.1.1 else if j = 1 then x.1.2 else x.2

/-- The three cut labels, in their inherited order. -/
def labels : List (Fin 3) := [0, 1, 2]

/-- Recover the outgoing label of an arc if its head is cut. -/
def cutLabel : Arcs → Option (Fin 3)
  | .inl (.inl c) => if c = 2 then none else some c
  | .inr c => if c = 2 then some c else none
  | .inl (.inr _) => none

/-- The outgoing arc with the given boundary label. -/
def cut (c : Fin 3) : Arcs := if c = 2 then .inr c else .inl (.inl c)

/-- The actual successor on the nine arcs in physical smoothing coordinates. -/
def next (w : Bool) (x : SweepResolution) : Arcs → Arcs :=
  successor w x.1.1 x.1.2 x.2

/-- Follow successors for at most the given number of steps to reach a cut. -/
def traceCut (nextArc : Arcs → Arcs) : ℕ → Arcs → Option (Fin 3)
  | 0, p => cutLabel p
  | n + 1, p => (cutLabel p).orElse fun _ => traceCut nextArc n (nextArc p)

/-- Outgoing cut reached by the chain starting immediately after an incoming cut. -/
def matching (w : Bool) (x : SweepResolution) (c : Fin 3) : Fin 3 :=
  (traceCut (next w x) 8 (next w x (cut c))).getD c

/-- Extend a boundary colouring to the open arcs, with one extra pigment on the
unique closed circle when it occurs. -/
def colour (w : Bool) (x : SweepResolution) (boundary : SweepResolution)
    (circle : Bool) (p : Arcs) : Bool :=
  ((traceCut (next w x) 8 p).map (bit boundary)).getD circle

/-- The arc in the specified crossing layer with the given local label. -/
def localArc (j : Fin 3) (c : Fin 3) : Arcs :=
  if j = 0 then .inl (.inl c) else if j = 1 then .inl (.inr c) else .inr c

/-- The local saddle leg paired with arc two at the given crossing. -/
def active (w : Bool) (j : Fin 3) : Fin 3 :=
  if w != (j == 1) then 0 else 1

/-- The pigment unit divided by the false pigment, in Gaussian coordinates. -/
def pigment (c : Bool) : Coeff := if c then ⟨0, 1⟩ else 1

/-- The inverse of the normalized pigment unit. -/
def pigmentInv (c : Bool) : Coeff := if c then ⟨0, -1⟩ else 1

/-- The edge of the signed cube goes from turnback to parallel at a positive
crossing and from parallel to turnback at a negative crossing. -/
def isEdge (signs x y : SweepResolution) (j : Fin 3) : Bool :=
  bit x j == bit signs j && bit y j != bit x j &&
    labels.all fun l => l == j || bit x l == bit y l

/-- The signed saddle weight in units of the false pigment. -/
def saddle (w : Bool) (x : SweepResolution) (j : Fin 3)
    (boundary : SweepResolution) (circle : Bool) : Coeff :=
  let σ := colour w x boundary circle
  let c := σ (localArc j (active w j))
  if c == σ (localArc j 2) then
    (-1 : Coeff) ^ ((labels.filter fun l => l < j && bit x l).length) * pigment c
  else 0

/-- The coefficient of one cube edge between two specified circle shifts. -/
def edgeCoefficient (w : Bool) (j : Fin 3) (x y : State)
    (boundary : SweepResolution) : Coeff :=
  match x.shift, y.shift with
  | .ordinary, .ordinary => 2 * saddle w x.resolution j boundary false
  | .high, .ordinary =>
      ([false, true].map fun t => saddle w x.resolution j boundary t * pigmentInv t).sum
  | .low, .ordinary =>
      ([false, true].map fun t => 2 * saddle w x.resolution j boundary t * pigment t).sum
  | .ordinary, .high =>
      ([false, true].map fun t => 2 * saddle w y.resolution j boundary t * pigment t).sum
  | .ordinary, .low =>
      ([false, true].map fun t => saddle w y.resolution j boundary t * pigmentInv t).sum
  | _, _ => 0

/-- The differential coefficient after the two circle projections. The saddle
test is symmetric in the two smoothings, including the preceding-bit sign. -/
def differential (w : Bool) (signs : SweepResolution) (x y : State)
    (boundary : SweepResolution) : Coeff :=
  ((labels.filter (isEdge signs x.resolution y.resolution)).map fun j =>
    edgeCoefficient w j x y boundary).sum

/-- Reverse the crossing order when passing to the other braid word. -/
def reverse (signs : SweepResolution) : SweepResolution :=
  ((signs.2, signs.1.2), signs.1.1)

/-- The signed cohomological degree of a physical smoothing. -/
def degree (signs x : SweepResolution) : ℤ :=
  let b := sweepResolutionBits signs.1.1 signs.1.2 signs.2 x
  crossingDegree signs.1.1 b.1.1 + crossingDegree signs.1.2 b.1.2 +
    crossingDegree signs.2 b.2

/-- MWW external homological degree in physical smoothing coordinates. -/
def external (w : Bool) (signs x : SweepResolution) : ℤ :=
  sweepResolutionExternalGrade w signs.1.1 signs.1.2 signs.2 x

/-- The target matching composed with the inverse of the source matching. -/
def relative (x y : State) (c : Fin 3) : Fin 3 :=
  matching true y.resolution
    ((labels.find? fun j => matching false x.resolution j == c).getD c)

/-- The least outgoing label in a cycle of the relative matching. -/
def representative (x y : State) (c : Fin 3) : Fin 3 :=
  let d := relative x y c
  min c (min d (relative x y d))

/-- One outgoing label for each cycle of the relative matching. -/
def cycles (x y : State) : List (Fin 3) :=
  labels.filter fun c => representative x y c == c

/-- A coefficient variable names a matching generator, with at most one dot.
The Bool label distinguishes front and back passages. -/
structure Variable where
  /-- True for the back passage. -/
  back : Bool
  /-- The source summand of the matrix component. -/
  source : State
  /-- The target summand of the matrix component. -/
  target : State
  /-- The marked relative cycle of a single dot, if present. -/
  dot : Option (Fin 3)

/-- The quantum-degree constraint is `3 - (# relative cycles) + 2 * (# dots)`.
The original quantum shifts cancel by homological degree zero. -/
def monomials (s r back : Bool) : List Variable := do
  let signs := ((if back then !s else s, if back then !s else s), r)
  let x ← states
  let y ← states
  if degree signs x.resolution != degree (reverse signs) y.resolution ||
      external false signs x.resolution > external true (reverse signs) y.resolution then
    []
  else
    let cs := cycles x y
    let q := y.shift.degree - x.shift.degree - (3 - (cs.length : ℤ))
    if q = 0 then [⟨back, x, y, none⟩]
    else if q = 2 then cs.map fun c => ⟨back, x, y, some c⟩
    else []

/-- Evaluate the matching monomial on one of the eight common boundary colourings. -/
def weight (v : Variable) (boundary : SweepResolution) : Coeff :=
  let σ := bit boundary
  let cs := cycles v.source v.target
  if labels.all (fun c => σ c == σ (representative v.source v.target c)) then
    2 ^ (3 - cs.length) *
      (labels.map fun c => pigment (σ c)).prod *
      (cs.map fun c => pigmentInv (σ c)).prod *
      (v.dot.elim 1 fun c => if σ c then -2 else 2)
  else 0

/-- The sign on the two first-external turnbacks in MWW (3.3)–(3.4). -/
def phase (x y : State) : Coeff :=
  (-1) ^ (x.resolution.1.1.toNat + y.resolution.1.2.toNat)

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
