/- Triple-box recut isomorphism identifying the R3 disk context with three placed layers. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10StackRecut

/-!
# Triple-box recut isomorphism (`MM10TripleRecut`)

Identifies the 10-arc R3 disk context `(diskContext turn).plug (triplePrimitive left p q r)`
with the 12-arc three-layer vertical stack `tripleLayers turn left p q r` via two
subdivisions on the disjoint spectator wire, a fixed computable arc bijection, and (for
`turn = true`) the 180-degree Koszul reversal sign `d₀·d₁ + d₀·d₂ + d₁·d₂`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open CategoryTheory ReidemeisterThree MovieTool.R3Input
open ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### Disk context and three-layer stack definitions -/

/-- Single straight spectator strand used beside the three-strand R3 disk. -/
def wireObj : FoamCat P k Unit :=
  ⟨Unit, ⟨1, Function.Embedding.refl _⟩, 0⟩

/-- The one-hole disk context inside `MM10.exterior` before stacking exterior layers. -/
def diskContext (turn : Bool) : DiagramContext P k (Fin 3) (Fin 4) :=
  .close (diskBoundary turn) (.left .hole (.flat wireObj))

/-- The local signed R3 primitive (`121` when `left = true`, `212` when `left = false`). -/
def triplePrimitive (left p q r : Bool) : Diagram P k (Fin 3) :=
  match left with
  | true => leftSigned p q r
  | false => rightSigned p q r

/-- Crossing signs of the local primitive in top-to-bottom order. -/
def primSigns (left p q r : Bool) : Bool × Bool × Bool :=
  match left with
  | true => (p, q, r)
  | false => (r, q, p)

/-- Physical crossing sites of the three layers represented by the disk. -/
def tripleSites (turn left : Bool) : Fin 3 × Fin 3 × Fin 3 :=
  match turn, left with
  | false, true => (0, 1, 0)
  | false, false => (1, 0, 1)
  | true, true => (2, 1, 2)
  | true, false => (1, 2, 1)

/-- Physical crossing signs of the three layers represented by the disk. -/
def tripleSigns (turn left p q r : Bool) : Bool × Bool × Bool :=
  match turn, left with
  | false, true => (p, q, r)
  | false, false => (r, q, p)
  | true, true => (r, q, p)
  | true, false => (p, q, r)

/-- The three-layer `Placed.stack` corresponding to the R3 disk presentation. -/
def tripleLayers (turn left p q r : Bool) : Diagram P k (Fin 4) :=
  match turn, left with
  | false, true =>
      Placed.stack (Placed.stack (Placed.crossing 0 p) (Placed.crossing 1 q)) (Placed.crossing 0 r)
  | false, false =>
      Placed.stack (Placed.stack (Placed.crossing 1 r) (Placed.crossing 0 q)) (Placed.crossing 1 p)
  | true, true =>
      Placed.stack (Placed.stack (Placed.crossing 2 r) (Placed.crossing 1 q)) (Placed.crossing 2 p)
  | true, false =>
      Placed.stack (Placed.stack (Placed.crossing 1 p) (Placed.crossing 2 q)) (Placed.crossing 1 r)

/-- Alternating-boundary `ThroughTest` on the three-layer stack `tripleLayers`. -/
def tripleLayersTest (turn left p q r : Bool) :
    ThroughTest (tripleLayers (P := P) (k := k) turn left p q r) :=
  match turn, left with
  | false, true => ((crossingTest 0 p).stack (crossingTest 1 q)).stack (crossingTest 0 r)
  | false, false => ((crossingTest 1 r).stack (crossingTest 0 q)).stack (crossingTest 1 p)
  | true, true => ((crossingTest 2 r).stack (crossingTest 1 q)).stack (crossingTest 2 p)
  | true, false => ((crossingTest 1 p).stack (crossingTest 2 q)).stack (crossingTest 1 r)

/-! ### Vertex index equivalences -/

/-- Canonical `Bool` index equivalence for `ReidemeisterThree.first`. -/
def firstIdx (positive : Bool) :
    Bool ≃ (first (P := P) (k := k) positive).complex.X.ι :=
  match positive with
  | true => Equiv.refl Bool
  | false => Equiv.refl Bool

/-- Canonical `Bool` index equivalence for `ReidemeisterThree.second`. -/
def secondIdx (positive : Bool) :
    Bool ≃ (second (P := P) (k := k) positive).complex.X.ι :=
  match positive with
  | true => Equiv.refl Bool
  | false => Equiv.refl Bool

/-- Canonical `((Bool × Bool) × Bool)` index equivalence for `triplePrimitive`. -/
def primIdx (left p q r : Bool) :
    ((Bool × Bool) × Bool) ≃ (triplePrimitive (P := P) (k := k) left p q r).complex.X.ι :=
  match left with
  | true => ((firstIdx p).prodCongr (secondIdx q)).prodCongr (firstIdx r)
  | false => ((secondIdx r).prodCongr (firstIdx q)).prodCongr (secondIdx p)

/-- Canonical `((Bool × Bool) × Bool)` index equivalence for the plugged disk. -/
def diskIdx (turn left p q r : Bool) :
    ((Bool × Bool) × Bool) ≃
      ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.X.ι :=
  (primIdx left p q r).trans (Equiv.prodPUnit _).symm

/-- Canonical `((Bool × Bool) × Bool)` index equivalence for `tripleLayers`. -/
def tripleLayersIdx (turn left p q r : Bool) :
    ((Bool × Bool) × Bool) ≃ (tripleLayers (P := P) (k := k) turn left p q r).complex.X.ι :=
  match turn, left with
  | false, true => ((crossingIdx 0 p).prodCongr (crossingIdx 1 q)).prodCongr (crossingIdx 0 r)
  | false, false => ((crossingIdx 1 r).prodCongr (crossingIdx 0 q)).prodCongr (crossingIdx 1 p)
  | true, true => ((crossingIdx 2 r).prodCongr (crossingIdx 1 q)).prodCongr (crossingIdx 2 p)
  | true, false => ((crossingIdx 1 p).prodCongr (crossingIdx 2 q)).prodCongr (crossingIdx 1 r)

/-- Cube vertex involution reversing the three layers when `turn = true`. -/
def tripleVertexPerm (turn : Bool) : ((Bool × Bool) × Bool) ≃ ((Bool × Bool) × Bool) where
  toFun u := if turn then ((u.2, u.1.2), u.1.1) else u
  invFun u := if turn then ((u.2, u.1.2), u.1.1) else u
  left_inv := by cases turn <;> rintro ⟨⟨_, _⟩, _⟩ <;> rfl
  right_inv := by cases turn <;> rintro ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Full vertex bijection between the plugged disk and `tripleLayers`. -/
def tripleVertexEquiv (turn left p q r : Bool) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.X.ι ≃
      (tripleLayers (P := P) (k := k) turn left p q r).complex.X.ι :=
  (diskIdx (P := P) (k := k) turn left p q r).symm.trans
    ((tripleVertexPerm turn).trans (tripleLayersIdx (P := P) (k := k) turn left p q r))

/-- Koszul reversal exponent for the triple-box recut (`0` for `turn = false`). -/
def tripleKoszul (turn left p q r : Bool) (u : (Bool × Bool) × Bool) : ℤ :=
  if turn then
    let (p0, p1, p2) := primSigns left p q r
    let d0 := crossDeg p0 u.1.1
    let d1 := crossDeg p1 u.1.2
    let d2 := crossDeg p2 u.2
    d0 * d1 + d0 * d2 + d1 * d2
  else 0

/-! ### Computable arc bijection and web identification -/

/-- Source arc type after two subdivisions on the spectator strand. -/
abbrev TripleSrcArcs := Option (Option (Arcs ⊕ Unit))

/-- Target arc type of three stacked four-strand crossings. -/
abbrev TripleDstArcs := (Fin 4 ⊕ Fin 4) ⊕ Fin 4

/-- Column embedding `Fin 3 → Fin 4` for the unturned (`turn = false`) triple-box recut. -/
def colFalse : Fin 3 → Fin 4 := ![0, 2, 1]

/-- Column embedding `Fin 3 → Fin 4` for the 180-degree turned (`turn = true`) triple-box recut. -/
def colTrue : Fin 3 → Fin 4 := ![3, 1, 2]

/-- Explicit arc bijection from the twice-subdivided disk to three stacked layers. -/
def tripleArcMap (turn : Bool) : TripleSrcArcs → TripleDstArcs
  | none => if turn then .inr 0 else .inl (.inl 3)
  | some none => .inl (.inr (if turn then 0 else 3))
  | some (some (.inr ())) => if turn then .inl (.inl 0) else .inr 3
  | some (some (.inl (.inl (.inl c)))) =>
      if turn then .inr (colTrue c) else .inl (.inl (colFalse c))
  | some (some (.inl (.inl (.inr c)))) =>
      .inl (.inr (if turn then colTrue c else colFalse c))
  | some (some (.inl (.inr c))) =>
      if turn then .inl (.inl (colTrue c)) else .inr (colFalse c)

/-- Explicit inverse of `tripleArcMap`. -/
def tripleArcInv (turn : Bool) : TripleDstArcs → TripleSrcArcs
  | .inl (.inl 0) => if turn then some (some (.inr ())) else some (some (.inl (.inl (.inl 0))))
  | .inl (.inl 1) => if turn then some (some (.inl (.inr 1)))
      else some (some (.inl (.inl (.inl 2))))
  | .inl (.inl 2) => if turn then some (some (.inl (.inr 2)))
      else some (some (.inl (.inl (.inl 1))))
  | .inl (.inl 3) => if turn then some (some (.inl (.inr 0))) else none
  | .inl (.inr 0) => if turn then some none else some (some (.inl (.inl (.inr 0))))
  | .inl (.inr 1) => if turn then some (some (.inl (.inl (.inr 1))))
      else some (some (.inl (.inl (.inr 2))))
  | .inl (.inr 2) => if turn then some (some (.inl (.inl (.inr 2))))
      else some (some (.inl (.inl (.inr 1))))
  | .inl (.inr 3) => if turn then some (some (.inl (.inl (.inr 0)))) else some none
  | .inr 0 => if turn then none else some (some (.inl (.inr 0)))
  | .inr 1 => if turn then some (some (.inl (.inl (.inl 1)))) else some (some (.inl (.inr 2)))
  | .inr 2 => if turn then some (some (.inl (.inl (.inl 2)))) else some (some (.inl (.inr 1)))
  | .inr 3 => if turn then some (some (.inl (.inl (.inl 0)))) else some (some (.inr ()))

/-- Computable arc equivalence for the triple-box recut. -/
def tripleArcEquiv (turn : Bool) : TripleSrcArcs ≃ TripleDstArcs where
  toFun := tripleArcMap turn
  invFun := tripleArcInv turn
  left_inv := by
    intro x
    cases turn <;> rcases x with _ | _ | (((c | c) | c) | ⟨⟩)
    all_goals first | (fin_cases c <;> rfl) | rfl
  right_inv := by
    intro x
    cases turn <;> rcases x with ((c | c) | c) <;> fin_cases c <;> rfl

@[simp] theorem tripleArcEquiv_apply (turn : Bool) (x : TripleSrcArcs) :
    tripleArcEquiv turn x = tripleArcMap turn x := rfl

@[simp] theorem tripleArcEquiv_symm_apply (turn : Bool) (x : TripleDstArcs) :
    (tripleArcEquiv turn).symm x = tripleArcInv turn x := rfl

/-- Resolution web of the plugged disk at turnback bits `(t0, t1, t2)`. -/
def diskWeb (turn left t0 t1 t2 : Bool) : Web (Fin 4) (Arcs ⊕ Unit) :=
  ((resolution left t0 t1 t2).tensor (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit)).reindex
    (diskBoundary turn)

/-- Twice-subdivided disk web. -/
def diskSubdiv (turn left t0 t1 t2 : Bool) : Web (Fin 4) TripleSrcArcs :=
  ((diskWeb turn left t0 t1 t2).subdivide (.inr ())).subdivide none

/-- Resolution web of three stacked four-strand crossings. -/
def tripleWeb (a b c : Fin 3) (t0 t1 t2 : Bool) : Web (Fin 4) TripleDstArcs :=
  let W0 : Web (Fin 4) (Fin 4) :=
    ⟨if t0 then Equiv.swap a.castSucc a.succ else 1, Function.Embedding.refl _⟩
  let W1 : Web (Fin 4) (Fin 4) :=
    ⟨if t1 then Equiv.swap b.castSucc b.succ else 1, Function.Embedding.refl _⟩
  let W2 : Web (Fin 4) (Fin 4) :=
    ⟨if t2 then Equiv.swap c.castSucc c.succ else 1, Function.Embedding.refl _⟩
  stackWeb (stackWeb W0 W1) W2

private def sm4 (a : Fin 3) (tb : Bool) (c : Fin 4) : Fin 4 :=
  if tb then Equiv.swap a.castSucc a.succ c else c

private def tripleWebNext (a b c : Fin 3) (t0 t1 t2 : Bool) : TripleDstArcs → TripleDstArcs
  | .inl (.inl j) =>
      if j.val % 2 = 0 then .inr (sm4 c t2 j) else .inl (.inr (sm4 b t1 j))
  | .inl (.inr j) =>
      if j.val % 2 = 0 then .inl (.inl (sm4 a t0 j)) else .inr (sm4 c t2 j)
  | .inr j =>
      if j.val % 2 = 0 then .inl (.inr (sm4 b t1 j)) else .inl (.inl (sm4 a t0 j))

private def diskSubdivNext (left t0 t1 t2 : Bool) : TripleSrcArcs → TripleSrcArcs
  | none => some none
  | some none => some (some (.inr ()))
  | some (some (.inr ())) => none
  | some (some (.inl p)) => some (some (.inl (successor left t0 t1 t2 p)))

private theorem stackWeb_next_inl_out' {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (c : Fin 4) : (stackWeb U V).next (.inl (U.out c)) = .inr (V.next (V.out c)) :=
  Web.reglue_next_out (U.tensor V) (Equiv.sumComm _ _) (.inl c)

private theorem stackWeb_next_inr_out' {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (c : Fin 4) : (stackWeb U V).next (.inr (V.out c)) = .inl (U.next (U.out c)) :=
  Web.reglue_next_out (U.tensor V) (Equiv.sumComm _ _) (.inr c)

private theorem stackWeb_next_inl_int' {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (e : E) (he : e ∉ Set.range U.out) : (stackWeb U V).next (.inl e) = .inl (U.next e) :=
  Web.reglue_next_of_notMem (U.tensor V) (Equiv.sumComm _ _)
    (by simpa [Web.tensor, Set.mem_range] using he)

private theorem tripleWeb_next_eq (a b c : Fin 3) (t0 t1 t2 : Bool) (x : TripleDstArcs) :
    (tripleWeb a b c t0 t1 t2).next x = tripleWebNext a b c t0 t1 t2 x := by
  let W0 : Web (Fin 4) (Fin 4) :=
    ⟨if t0 then Equiv.swap a.castSucc a.succ else 1, Function.Embedding.refl _⟩
  let W1 : Web (Fin 4) (Fin 4) :=
    ⟨if t1 then Equiv.swap b.castSucc b.succ else 1, Function.Embedding.refl _⟩
  let W2 : Web (Fin 4) (Fin 4) :=
    ⟨if t2 then Equiv.swap c.castSucc c.succ else 1, Function.Embedding.refl _⟩
  rcases x with ((j | j) | j) <;> fin_cases j
  · exact (stackWeb_next_inl_out' (stackWeb W0 W1) W2 0).trans (by cases t2 <;> rfl)
  · have hmem : (.inl (1 : Fin 4) : Fin 4 ⊕ Fin 4) ∉ Set.range (stackWeb W0 W1).out := by
      rintro ⟨i, hi⟩; fin_cases i <;> cases hi
    exact (stackWeb_next_inl_int' (stackWeb W0 W1) W2 (.inl 1) hmem).trans
      ((congrArg Sum.inl (stackWeb_next_inl_out' W0 W1 1)).trans (by cases t1 <;> rfl))
  · exact (stackWeb_next_inl_out' (stackWeb W0 W1) W2 2).trans (by cases t2 <;> rfl)
  · have hmem : (.inl (3 : Fin 4) : Fin 4 ⊕ Fin 4) ∉ Set.range (stackWeb W0 W1).out := by
      rintro ⟨i, hi⟩; fin_cases i <;> cases hi
    exact (stackWeb_next_inl_int' (stackWeb W0 W1) W2 (.inl 3) hmem).trans
      ((congrArg Sum.inl (stackWeb_next_inl_out' W0 W1 3)).trans (by cases t1 <;> rfl))
  · have hmem : (.inr (0 : Fin 4) : Fin 4 ⊕ Fin 4) ∉ Set.range (stackWeb W0 W1).out := by
      rintro ⟨i, hi⟩; fin_cases i <;> cases hi
    exact (stackWeb_next_inl_int' (stackWeb W0 W1) W2 (.inr 0) hmem).trans
      ((congrArg Sum.inl (stackWeb_next_inr_out' W0 W1 0)).trans (by cases t0 <;> rfl))
  · exact (stackWeb_next_inl_out' (stackWeb W0 W1) W2 1).trans (by cases t2 <;> rfl)
  · have hmem : (.inr (2 : Fin 4) : Fin 4 ⊕ Fin 4) ∉ Set.range (stackWeb W0 W1).out := by
      rintro ⟨i, hi⟩; fin_cases i <;> cases hi
    exact (stackWeb_next_inl_int' (stackWeb W0 W1) W2 (.inr 2) hmem).trans
      ((congrArg Sum.inl (stackWeb_next_inr_out' W0 W1 2)).trans (by cases t0 <;> rfl))
  · exact (stackWeb_next_inl_out' (stackWeb W0 W1) W2 3).trans (by cases t2 <;> rfl)
  · exact (stackWeb_next_inr_out' (stackWeb W0 W1) W2 0).trans
      ((congrArg Sum.inl (stackWeb_next_inl_out' W0 W1 0)).trans (by cases t1 <;> rfl))
  · exact (stackWeb_next_inr_out' (stackWeb W0 W1) W2 1).trans
      ((congrArg Sum.inl (stackWeb_next_inr_out' W0 W1 1)).trans (by cases t0 <;> rfl))
  · exact (stackWeb_next_inr_out' (stackWeb W0 W1) W2 2).trans
      ((congrArg Sum.inl (stackWeb_next_inl_out' W0 W1 2)).trans (by cases t1 <;> rfl))
  · exact (stackWeb_next_inr_out' (stackWeb W0 W1) W2 3).trans
      ((congrArg Sum.inl (stackWeb_next_inr_out' W0 W1 3)).trans (by cases t0 <;> rfl))

private theorem diskSubdiv_next_eq (turn left t0 t1 t2 : Bool) (x : TripleSrcArcs) :
    (diskSubdiv turn left t0 t1 t2).next x = diskSubdivNext left t0 t1 t2 x := by
  rcases x with _ | _ | (p | ⟨⟩)
  all_goals
    simp [diskSubdiv, diskWeb, Web.subdivide, Web.reindex, Web.tensor, resolution_next,
      diskSubdivNext, Equiv.swap_apply_of_ne_of_ne]

private theorem tripleArcMap_next_eq (turn left t0 t1 t2 : Bool) (x : TripleSrcArcs) :
    let (a, b, c) := tripleSites turn left
    let (u, v, w) := if turn then (t2, t1, t0) else (t0, t1, t2)
    tripleWebNext a b c u v w (tripleArcMap turn x) =
      tripleArcMap turn (diskSubdivNext left t0 t1 t2 x) := by
  cases turn <;> cases left <;> rcases x with _ | _ | (((c | c) | c) | ⟨⟩)
  all_goals first
    | (fin_cases c <;> cases t0 <;> cases t1 <;> cases t2 <;> rfl)
    | (cases t0 <;> cases t1 <;> cases t2 <;> rfl)

private theorem tripleArcMap_out_eq (turn left t0 t1 t2 : Bool) (j : Fin 4) :
    tripleArcMap turn ((diskSubdiv turn left t0 t1 t2).out j) =
      (tripleWeb (tripleSites turn left).1 (tripleSites turn left).2.1
        (tripleSites turn left).2.2
        (if turn then t2 else t0) t1 (if turn then t0 else t2)).out j := by
  cases turn <;> fin_cases j <;>
    simp [diskSubdiv, diskWeb, tripleWeb, Web.subdivide, Web.reindex, Web.tensor, resolution_out,
      diskBoundary, stackWeb, Placed.stackingBoundary, tripleArcMap, colFalse, colTrue]

/-- The twice-subdivided disk web relabelled by `tripleArcEquiv` equals `tripleWeb`. -/
theorem triple_web_eq (turn left t0 t1 t2 : Bool) :
    let (a, b, c) := tripleSites turn left
    let (u, v, w) := if turn then (t2, t1, t0) else (t0, t1, t2)
    (diskSubdiv turn left t0 t1 t2).relabel (tripleArcEquiv turn) =
      tripleWeb a b c u v w := by
  dsimp only
  apply Web.ext
  · apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := (tripleArcEquiv turn).surjective x
    rw [Web.relabel_next, Equiv.symm_apply_apply, tripleArcEquiv_apply, diskSubdiv_next_eq,
      tripleWeb_next_eq]
    exact (tripleArcMap_next_eq turn left t0 t1 t2 y).symm
  · apply Function.Embedding.ext
    intro j
    rw [Web.relabel_out, tripleArcEquiv_apply]
    exact tripleArcMap_out_eq turn left t0 t1 t2 j

/-! ### Objects, finite `WebRecut`, and transport -/

/-- Concrete 10-arc object at a cube vertex of the plugged disk. -/
def diskObj (turn left p q r : Bool) (u : (Bool × Bool) × Bool) : FoamCat P k (Fin 4) :=
  let (p0, p1, p2) := primSigns left p q r
  ⟨Arcs ⊕ Unit,
    diskWeb turn left (crossTurn p0 u.1.1) (crossTurn p1 u.1.2) (crossTurn p2 u.2),
    ((crossDeg p0 u.1.1 + crossDeg p1 u.1.2) + crossDeg p2 u.2) + 0⟩

/-- Concrete 12-arc object at a cube vertex of `tripleLayers`. -/
def tripleObj (turn left p q r : Bool) (u : (Bool × Bool) × Bool) : FoamCat P k (Fin 4) :=
  let (a, b, c) := tripleSites turn left
  let (s0, s1, s2) := tripleSigns turn left p q r
  ⟨TripleDstArcs,
    tripleWeb a b c (crossTurn s0 u.1.1) (crossTurn s1 u.1.2) (crossTurn s2 u.2),
    (crossDeg s0 u.1.1 + crossDeg s1 u.1.2) + crossDeg s2 u.2⟩

private theorem first_vertex_obj (positive b : Bool) :
    (first (P := P) (k := k) positive).complex.X.X (firstIdx positive b) =
      ⟨Fin 3, smoothing true (crossTurn positive b), crossDeg positive b⟩ := by
  cases positive <;> cases b
  · exact first_negative_obj (P := P) (k := k) false
  · exact first_negative_obj (P := P) (k := k) true
  · exact first_positive_obj (P := P) (k := k) false
  · exact first_positive_obj (P := P) (k := k) true

private theorem second_vertex_obj (positive b : Bool) :
    (second (P := P) (k := k) positive).complex.X.X (secondIdx positive b) =
      ⟨Fin 3, smoothing false (crossTurn positive b), crossDeg positive b⟩ := by
  cases positive <;> cases b
  · exact second_negative_obj (P := P) (k := k) false
  · exact second_negative_obj (P := P) (k := k) true
  · exact second_positive_obj (P := P) (k := k) false
  · exact second_positive_obj (P := P) (k := k) true

private theorem crossing_vertex_obj' (a : Fin 3) (positive b : Bool) :
    (Placed.crossing (P := P) (k := k) a positive).complex.X.X (crossingIdx a positive b) =
      ⟨Fin 4, ⟨if crossTurn positive b then Equiv.swap a.castSucc a.succ else 1,
        Function.Embedding.refl _⟩, crossDeg positive b⟩ := by
  cases positive <;> cases b
  all_goals simp [Placed.crossing, crossingIdx, Diagram.complex, FoamCat.posCrossing,
    FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX, FoamCat.surgery, FoamCat.shiftBy,
    Placed.smoothing, Web.surgery, crossTurn, crossDeg]

private theorem stack4_vertex_obj {A B : Diagram P k (Fin 4)}
    (i : A.complex.X.ι) (j : B.complex.X.ι) :
    (Placed.stack A B).complex.X.X (i, j) = stackObj (A.complex.X.X i) (B.complex.X.X j) := rfl

private theorem stack3_vertex_obj {A B : Diagram P k (Fin 3)}
    (i : A.complex.X.ι) (j : B.complex.X.ι) :
    (ReidemeisterThree.stack A B).complex.X.X (i, j) =
      stackObject (A.complex.X.X i) (B.complex.X.X j) := rfl

private theorem disk_plug_vertex_obj (turn : Bool) {A : Diagram P k (Fin 3)} (i : A.complex.X.ι) :
    ((diskContext (P := P) (k := k) turn).plug A).complex.X.X (i, ()) =
      (FoamCat.reindex (diskBoundary turn)).obj
        (FoamCat.tensor.obj (A.complex.X.X i) wireObj) := rfl

private theorem stack4_obj_eq {A B : Diagram P k (Fin 4)} {i : A.complex.X.ι} {j : B.complex.X.ι}
    {E₀ E₁ : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁]
    {W₀ : Web (Fin 4) E₀} {W₁ : Web (Fin 4) E₁} {n₀ n₁ : ℤ}
    (h0 : A.complex.X.X i = ⟨E₀, W₀, n₀⟩) (h1 : B.complex.X.X j = ⟨E₁, W₁, n₁⟩) :
    (Placed.stack A B).complex.X.X (i, j) = ⟨E₀ ⊕ E₁, MM10.stackWeb W₀ W₁, n₀ + n₁⟩ :=
  (stack4_vertex_obj i j).trans (congrArg₂ stackObj h0 h1)

private theorem stack3_obj_eq {A B : Diagram P k (Fin 3)} {i : A.complex.X.ι} {j : B.complex.X.ι}
    {E₀ E₁ : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁]
    {W₀ : Web (Fin 3) E₀} {W₁ : Web (Fin 3) E₁} {n₀ n₁ : ℤ}
    (h0 : A.complex.X.X i = ⟨E₀, W₀, n₀⟩) (h1 : B.complex.X.X j = ⟨E₁, W₁, n₁⟩) :
    (ReidemeisterThree.stack A B).complex.X.X (i, j) =
      ⟨E₀ ⊕ E₁, ReidemeisterThree.stackWeb W₀ W₁, n₀ + n₁⟩ :=
  (stack3_vertex_obj i j).trans (congrArg₂ stackObject h0 h1)

private theorem disk_obj_eq (turn : Bool) {A : Diagram P k (Fin 3)} {i : A.complex.X.ι}
    {E₀ : Type} [Fintype E₀] [DecidableEq E₀] {W₀ : Web (Fin 3) E₀} {n₀ : ℤ}
    (h0 : A.complex.X.X i = ⟨E₀, W₀, n₀⟩) :
    ((diskContext (P := P) (k := k) turn).plug A).complex.X.X (i, ()) =
      ⟨E₀ ⊕ Unit, (W₀.tensor (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit)).reindex
        (diskBoundary turn), n₀ + 0⟩ :=
  (disk_plug_vertex_obj turn i).trans
    (congrArg (fun Z => (FoamCat.reindex (diskBoundary turn)).obj
      (FoamCat.tensor.obj Z wireObj)) h0)

/-- Vertex object identification for the plugged disk. -/
theorem disk_vertex_obj (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.X.X
        (diskIdx turn left p q r u) =
      diskObj turn left p q r u := by
  rcases u with ⟨⟨i, j⟩, l⟩
  cases left
  · exact disk_obj_eq turn (stack3_obj_eq
      (stack3_obj_eq (second_vertex_obj (P := P) (k := k) r i)
        (first_vertex_obj (P := P) (k := k) q j))
      (second_vertex_obj (P := P) (k := k) p l))
  · exact disk_obj_eq turn (stack3_obj_eq
      (stack3_obj_eq (first_vertex_obj (P := P) (k := k) p i)
        (second_vertex_obj (P := P) (k := k) q j))
      (first_vertex_obj (P := P) (k := k) r l))

/-- Vertex object identification for `tripleLayers`. -/
theorem tripleLayers_vertex_obj (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    (tripleLayers (P := P) (k := k) turn left p q r).complex.X.X
        (tripleLayersIdx turn left p q r u) =
      tripleObj turn left p q r u := by
  rcases u with ⟨⟨i, j⟩, l⟩
  cases turn <;> cases left
  · exact stack4_obj_eq
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 r i)
        (crossing_vertex_obj' (P := P) (k := k) 0 q j))
      (crossing_vertex_obj' (P := P) (k := k) 1 p l)
  · exact stack4_obj_eq
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 0 p i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (crossing_vertex_obj' (P := P) (k := k) 0 r l)
  · exact stack4_obj_eq
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 p i)
        (crossing_vertex_obj' (P := P) (k := k) 2 q j))
      (crossing_vertex_obj' (P := P) (k := k) 1 r l)
  · exact stack4_obj_eq
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 2 r i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (crossing_vertex_obj' (P := P) (k := k) 2 p l)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem triple_shift_eq (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    (diskObj (P := P) (k := k) turn left p q r u).shift =
      (tripleObj (P := P) (k := k) turn left p q r (tripleVertexPerm turn u)).shift := by
  cases turn <;> cases left <;>
    simp [diskObj, tripleObj, primSigns, tripleSigns, tripleVertexPerm] <;> ring

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem triple_raw_web_eq (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    ((((diskObj (P := P) (k := k) turn left p q r u).subdivide (.inr ())).subdivide
      none).relabel (tripleArcEquiv turn)).web =
      (tripleObj (P := P) (k := k) turn left p q r (tripleVertexPerm turn u)).web := by
  cases turn <;> cases left
  · exact triple_web_eq false false (crossTurn r u.1.1) (crossTurn q u.1.2) (crossTurn p u.2)
  · exact triple_web_eq false true (crossTurn p u.1.1) (crossTurn q u.1.2) (crossTurn r u.2)
  · exact triple_web_eq true false (crossTurn r u.1.1) (crossTurn q u.1.2) (crossTurn p u.2)
  · exact triple_web_eq true true (crossTurn p u.1.1) (crossTurn q u.1.2) (crossTurn r u.2)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Twice-subdivided and relabelled `diskObj` equals `tripleObj` at the permuted vertex. -/
theorem triple_raw_obj_eq (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    (((diskObj (P := P) (k := k) turn left p q r u).subdivide (.inr ())).subdivide
        none).relabel (tripleArcEquiv turn) =
      tripleObj turn left p q r (tripleVertexPerm turn u) := by
  have hshift := triple_shift_eq (P := P) (k := k) turn left p q r u
  have hweb := triple_raw_web_eq (P := P) (k := k) turn left p q r u
  dsimp only [FoamCat.relabel, FoamCat.subdivide, diskObj, tripleObj] at hshift hweb ⊢
  congr 1

/-- Finite 2-subdivision recut between concrete `diskObj` and `tripleObj`. -/
def tripleRawRecut (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    FoamCat.WebRecut (diskObj (P := P) (k := k) turn left p q r u)
      (tripleObj turn left p q r (tripleVertexPerm turn u)) :=
  let X0 := diskObj (P := P) (k := k) turn left p q r u
  let X1 := X0.subdivide (.inr ())
  let X2 := X1.subdivide none
  ((FoamCat.WebRecut.subdivide X0 (.inr ())).then
    (.subdivide X1 none)).then
    ((FoamCat.WebRecut.relabel X2 (tripleArcEquiv turn)).then
      (.identify (triple_raw_obj_eq turn left p q r u)))

/-- Finite `WebRecut` at an actual cube vertex of the plugged disk. -/
def tripleRecut (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    FoamCat.WebRecut
      (((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.X.X
        (diskIdx turn left p q r u))
      ((tripleLayers turn left p q r).complex.X.X
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn u))) :=
  ((FoamCat.WebRecut.identify (disk_vertex_obj turn left p q r u)).then
    (tripleRawRecut turn left p q r u)).then
    (.identify (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn u)).symm)

private def tripleTransportFn (turn : Bool) (σ : Arcs ⊕ Unit → Bool) (x : TripleDstArcs) : Bool :=
  match tripleArcInv turn x with
  | none => σ (.inr ())
  | some none => σ (.inr ())
  | some (some e) => σ e

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem eqRec_sameE' {C E : Type} [Fintype E] [DecidableEq E]
    {W₁ W₂ : Web C E} {n₁ n₂ : ℤ} (hw : W₁ = W₂) (hn : n₁ = n₂)
    (h : (⟨E, W₁, n₁⟩ : FoamCat P k C) = ⟨E, W₂, n₂⟩) (σ : E → Bool) :
    (h ▸ σ : (⟨E, W₂, n₂⟩ : FoamCat P k C).E → Bool) = σ := by
  subst hw; subst hn; rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem tripleRawRecut_transport (turn left p q r : Bool) (u : (Bool × Bool) × Bool)
    (σ : Arcs ⊕ Unit → Bool) :
    webRecutTransport (tripleRawRecut (P := P) (k := k) turn left p q r u) σ =
      tripleTransportFn turn σ := by
  funext x
  unfold tripleRawRecut
  dsimp only [webRecutTransport, webRecutMaps, Function.comp_apply]
  rw [eqRec_sameE' (triple_raw_web_eq (P := P) (k := k) turn left p q r u)
    (triple_shift_eq (P := P) (k := k) turn left p q r u)
    (triple_raw_obj_eq (P := P) (k := k) turn left p q r u)]
  dsimp only [tripleArcEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply, tripleTransportFn]
  cases tripleArcInv turn x with
  | none => rfl
  | some y => cases y <;> rfl

/-! ### Uniform differential matrix helpers (no sign case explosion) -/

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem saddleMat_swap {C E : Type} [Fintype E]
    (W : Web C E) (a b : E) : W.saddleMat P a b = W.saddleMat P b a := by
  ext σ τ
  simp only [Web.saddleMat, Matrix.diagonal_apply]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hab : σ a = σ b
    · rw [hab]
    · have hba : σ b ≠ σ a := Ne.symm hab
      simp [hab, hba, Web.chi]
  · simp [hst]

private theorem foam_zsmul_val' {C : Type} {X Y : FoamCat P k C} (n : ℤ) (f : X ⟶ Y) :
    (n • f).val = n • f.val := rfl

private theorem comp_eqToHom_sameE' {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W₁ W₂ : Web C E} {n₁ n₂ : ℤ}
    (f : X ⟶ (⟨E, W₁, n₁⟩ : FoamCat P k C)) (hw : W₁ = W₂) (hn : n₁ = n₂)
    (h : (⟨E, W₁, n₁⟩ : FoamCat P k C) = ⟨E, W₂, n₂⟩) :
    (f ≫ eqToHom h).val = f.val := by
  subst hw; subst hn
  rw [eqToHom_refl, Category.comp_id]

private theorem first_d_val (p : Bool) :
    (eqToHom (first_vertex_obj (P := P) (k := k) p false).symm ≫
      (first p).complex.d (firstIdx p false) (firstIdx p true) ≫
      eqToHom (first_vertex_obj p true)).val =
      (smoothing true (crossTurn p false)).saddleMat P 0 2 := by
  cases p
  · have h1 : (first_vertex_obj (P := P) (k := k) false false).symm = rfl := rfl
    have h2 : first_vertex_obj (P := P) (k := k) false true = rfl := rfl
    rw [h1, h2, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · have h1 : (first_vertex_obj (P := P) (k := k) true false).symm = rfl := rfl
    rw [h1, eqToHom_refl, Category.id_comp]
    rw [comp_eqToHom_sameE' _ (by simp [FoamCat.shiftBy, firstTurnback, Web.surgery,
      smoothing, crossTurn]) (by simp [FoamCat.shiftBy, firstTurnback, crossDeg]) _]
    rfl

private theorem second_d_val (p : Bool) :
    (eqToHom (second_vertex_obj (P := P) (k := k) p false).symm ≫
      (second p).complex.d (secondIdx p false) (secondIdx p true) ≫
      eqToHom (second_vertex_obj p true)).val =
      (smoothing false (crossTurn p false)).saddleMat P 1 2 := by
  cases p
  · have h1 : (second_vertex_obj (P := P) (k := k) false false).symm = rfl := rfl
    have h2 : second_vertex_obj (P := P) (k := k) false true = rfl := rfl
    rw [h1, h2, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · have h1 : (second_vertex_obj (P := P) (k := k) true false).symm = rfl := rfl
    rw [h1, eqToHom_refl, Category.id_comp]
    rw [comp_eqToHom_sameE' _ (by simp [FoamCat.shiftBy, secondTurnback, Web.surgery,
      smoothing, crossTurn]) (by simp [FoamCat.shiftBy, secondTurnback, crossDeg]) _]
    rfl

private theorem first_d_zero (p i j : Bool) (h : ¬(i = false ∧ j = true)) :
    (first (P := P) (k := k) p).complex.d (firstIdx p i) (firstIdx p j) = 0 := by
  cases p <;> cases i <;> cases j
  all_goals first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem second_d_zero (p i j : Bool) (h : ¬(i = false ∧ j = true)) :
    (second (P := P) (k := k) p).complex.d (secondIdx p i) (secondIdx p j) = 0 := by
  cases p <;> cases i <;> cases j
  all_goals first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem first_deg (p i : Bool) :
    (first (P := P) (k := k) p).complex.deg (firstIdx p i) = crossDeg p i := by
  cases p <;> cases i <;> rfl

private theorem second_deg (p i : Bool) :
    (second (P := P) (k := k) p).complex.deg (secondIdx p i) = crossDeg p i := by
  cases p <;> cases i <;> rfl

private theorem crossing_d_val (a : Fin 3) (p : Bool) :
    (eqToHom (crossing_vertex_obj' (P := P) (k := k) a p false).symm ≫
      (Placed.crossing a p).complex.d (crossingIdx a p false) (crossingIdx a p true) ≫
      eqToHom (crossing_vertex_obj' a p true)).val =
      (⟨if crossTurn p false then Equiv.swap a.castSucc a.succ else 1,
        Function.Embedding.refl _⟩ : Web (Fin 4) (Fin 4)).saddleMat P a.castSucc a.succ := by
  cases p
  · have h1 : (crossing_vertex_obj' (P := P) (k := k) a false false).symm = rfl := rfl
    have h2 : crossing_vertex_obj' (P := P) (k := k) a false true = rfl := rfl
    rw [h1, h2, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · have h1 : (crossing_vertex_obj' (P := P) (k := k) a true false).symm = rfl := rfl
    rw [h1, eqToHom_refl, Category.id_comp]
    rw [comp_eqToHom_sameE' _ (by simp [FoamCat.shiftBy, Placed.smoothing, Web.surgery,
      crossTurn]) (by simp [FoamCat.shiftBy, Placed.smoothing, crossDeg]) _]
    rfl

private theorem crossing_d_zero (a : Fin 3) (p i j : Bool) (h : ¬(i = false ∧ j = true)) :
    (Placed.crossing (P := P) (k := k) a p).complex.d
      (crossingIdx a p i) (crossingIdx a p j) = 0 := by
  cases p <;> cases i <;> cases j
  all_goals first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem crossing_deg' (a : Fin 3) (p i : Bool) :
    (Placed.crossing (P := P) (k := k) a p).complex.deg (crossingIdx a p i) = crossDeg p i := by
  cases p <;> cases i <;> rfl

private theorem diskWeb_surgery0 (turn left t0 t1 t2 : Bool) :
    diskWeb turn left (!t0) t1 t2 =
      (diskWeb turn left t0 t1 t2).surgery
        (.inl (.inl (.inl (if left then 0 else 1)))) (.inl (.inl (.inl 2))) := by
  apply Web.ext
  · apply Equiv.ext
    intro x
    rcases x with (((c | c) | c) | ⟨⟩)
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.swap_apply_of_ne_of_ne]
  · rfl

private theorem diskWeb_surgery1 (turn left t0 t1 t2 : Bool) :
    diskWeb turn left t0 (!t1) t2 =
      (diskWeb turn left t0 t1 t2).surgery
        (.inl (.inl (.inr (if left then 1 else 0)))) (.inl (.inl (.inr 2))) := by
  apply Web.ext
  · apply Equiv.ext
    intro x
    rcases x with (((c | c) | c) | ⟨⟩)
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.swap_apply_of_ne_of_ne]
  · rfl

private theorem diskWeb_surgery2 (turn left t0 t1 t2 : Bool) :
    diskWeb turn left t0 t1 (!t2) =
      (diskWeb turn left t0 t1 t2).surgery
        (.inl (.inr (if left then 0 else 1))) (.inl (.inr 2)) := by
  apply Web.ext
  · apply Equiv.ext
    intro x
    rcases x with (((c | c) | c) | ⟨⟩)
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp only [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, resolution_next]
      cases left <;> cases t0 <;> cases t1 <;> cases t2 <;> fin_cases c <;> rfl
    · simp [diskWeb, Web.surgery_next, Web.reindex, Web.tensor, Equiv.swap_apply_of_ne_of_ne]
  · rfl

private theorem crossTurn_true (p : Bool) : crossTurn p true = !crossTurn p false := by
  cases p <;> rfl

private theorem stack3_d_eq {U V : Diagram P k (Fin 3)}
    (i₁ i₂ : U.complex.X.ι) (j₁ j₂ : V.complex.X.ι) :
    (ReidemeisterThree.stack U V).complex.d (i₁, j₁) (i₂, j₂) =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
        (FoamCat.tensor.map (U.complex.d i₁ i₂) ((𝟙 V.complex.X) j₁ j₂))) +
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
        (FoamCat.tensor.map (U.complex.sgn i₁ i₂) (V.complex.d j₁ j₂))) := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
    (FoamCat.tensor.map (U.complex.d i₁ i₂) ((𝟙 V.complex.X) j₁ j₂) +
      FoamCat.tensor.map (U.complex.sgn i₁ i₂) (V.complex.d j₁ j₂))) = _
  simp only [Functor.map_add]

private theorem stack4_d_eq {U V : Diagram P k (Fin 4)}
    (i₁ i₂ : U.complex.X.ι) (j₁ j₂ : V.complex.X.ι) :
    (Placed.stack U V).complex.d (i₁, j₁) (i₂, j₂) =
      stackHom (U.complex.d i₁ i₂) ((𝟙 V.complex.X) j₁ j₂) +
      stackHom (U.complex.sgn i₁ i₂) (V.complex.d j₁ j₂) := by
  change (FoamCat.reindex Placed.stackingBoundary).map
    ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map (U.complex.d i₁ i₂) ((𝟙 V.complex.X) j₁ j₂) +
        FoamCat.tensor.map (U.complex.sgn i₁ i₂) (V.complex.d j₁ j₂))) = _
  simp only [Functor.map_add, stackHom]

private theorem disk_d_eq (turn : Bool) (X : Diagram P k (Fin 3))
    (i₁ i₂ : X.complex.X.ι) :
    ((diskContext (P := P) (k := k) turn).plug X).complex.d (i₁, ()) (i₂, ()) =
      (FoamCat.reindex (diskBoundary turn)).map
        (FoamCat.tensor.map (X.complex.d i₁ i₂) (𝟙 wireObj)) := by
  change (FoamCat.reindex (diskBoundary turn)).map
    (FoamCat.tensor.map (X.complex.d i₁ i₂)
        ((𝟙 (Diagram.flat (wireObj (P := P) (k := k))).complex.X) () ()) +
      FoamCat.tensor.map (X.complex.sgn i₁ i₂)
        ((Diagram.flat (wireObj (P := P) (k := k))).complex.d () ())) = _
  have hzero : (Diagram.flat (wireObj (P := P) (k := k))).complex.d () () = 0 := rfl
  have hid : (𝟙 (Diagram.flat (wireObj (P := P) (k := k))).complex.X) () () = 𝟙 wireObj :=
    Mat_.id_apply_self (Diagram.flat (wireObj (P := P) (k := k))).complex.X ()
  rw [hzero, hid, Pairing.map_zero_right, add_zero]

private theorem diskWeb_adm_res {turn left t0 t1 t2 : Bool} {σ : Arcs ⊕ Unit → Bool}
    (h : (diskWeb turn left t0 t1 t2).Adm σ) :
    (resolution left t0 t1 t2).Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reindex_adm _).mp h).1).1

private theorem stack3_adm_left {E F : Type} {U : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (ReidemeisterThree.stackWeb U V).Adm σ) : U.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

private theorem stack3_adm_right {E F : Type} {U : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (ReidemeisterThree.stackWeb U V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

private theorem stack4_adm_left {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (MM10.stackWeb U V).Adm σ) : U.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

private theorem stack4_adm_right {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (MM10.stackWeb U V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

private theorem stack3Hom_zero_left {X X' Y Y' : FoamCat P k (Fin 3)} (g : Y ⟶ Y') :
    (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map (0 : X ⟶ X') g)) = 0 := by
  rw [Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem stack3Hom_zero_right {X X' Y Y' : FoamCat P k (Fin 3)} (f : X ⟶ X') :
    (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map f (0 : Y ⟶ Y'))) = 0 := by
  rw [Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem stackHom_zero_left {X X' Y Y' : FoamCat P k (Fin 4)} (g : Y ⟶ Y') :
    stackHom (0 : X ⟶ X') g = 0 := by
  rw [stackHom, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem stackHom_zero_right {X X' Y Y' : FoamCat P k (Fin 4)} (f : X ⟶ X') :
    stackHom f (0 : Y ⟶ Y') = 0 := by
  rw [stackHom, Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem stack3_hom_conj {X₀ X₁ Y₀ Y₁ : FoamCat P k (Fin 3)}
    {X₀' X₁' Y₀' Y₁' : FoamCat P k (Fin 3)}
    (hx₀ : X₀ = X₀') (hx₁ : X₁ = X₁') (hy₀ : Y₀ = Y₀') (hy₁ : Y₁ = Y₁')
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    eqToHom (congrArg₂ stackObject hx₀ hy₀).symm ≫
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
        (FoamCat.tensor.map f g)) ≫
      eqToHom (congrArg₂ stackObject hx₁ hy₁) =
    (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map (eqToHom hx₀.symm ≫ f ≫ eqToHom hx₁)
        (eqToHom hy₀.symm ≫ g ≫ eqToHom hy₁))) := by
  subst hx₀; subst hx₁; subst hy₀; subst hy₁
  simp

private theorem disk_hom_conj (turn : Bool) {X₀ X₁ X₀' X₁' : FoamCat P k (Fin 3)}
    (hx₀ : X₀ = X₀') (hx₁ : X₁ = X₁') (f : X₀ ⟶ X₁) :
    eqToHom (congrArg (fun Z => (FoamCat.reindex (diskBoundary turn)).obj
        (FoamCat.tensor.obj Z wireObj)) hx₀).symm ≫
      (FoamCat.reindex (diskBoundary turn)).map (FoamCat.tensor.map f (𝟙 wireObj)) ≫
      eqToHom (congrArg (fun Z => (FoamCat.reindex (diskBoundary turn)).obj
        (FoamCat.tensor.obj Z wireObj)) hx₁) =
    (FoamCat.reindex (diskBoundary turn)).map
      (FoamCat.tensor.map (eqToHom hx₀.symm ≫ f ≫ eqToHom hx₁) (𝟙 wireObj)) := by
  subst hx₀; subst hx₁
  simp

private theorem stack4_hom_conj {X₀ X₁ Y₀ Y₁ : FoamCat P k (Fin 4)}
    {X₀' X₁' Y₀' Y₁' : FoamCat P k (Fin 4)}
    (hx₀ : X₀ = X₀') (hx₁ : X₁ = X₁') (hy₀ : Y₀ = Y₀') (hy₁ : Y₁ = Y₁')
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    eqToHom (congrArg₂ stackObj hx₀ hy₀).symm ≫ stackHom f g ≫
      eqToHom (congrArg₂ stackObj hx₁ hy₁) =
    stackHom (eqToHom hx₀.symm ≫ f ≫ eqToHom hx₁) (eqToHom hy₀.symm ≫ g ≫ eqToHom hy₁) := by
  subst hx₀; subst hx₁; subst hy₀; subst hy₁
  simp

private theorem stack3_proj_saddle_left {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {W₀ W₀' : Web (Fin 3) E₀} {n₀ n₀' : ℤ} {X₁ : FoamCat P k (Fin 3)}
    (s : ℤ) (a b : E₀)
    (f : (⟨E₀, W₀, n₀⟩ : FoamCat P k (Fin 3)) ⟶ ⟨E₀, W₀', n₀'⟩)
    (hf : f.val = s • W₀.saddleMat P a b) :
    let X₀ : FoamCat P k (Fin 3) := ⟨E₀, W₀, n₀⟩
    ((FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map f (𝟙 X₁)))).val =
      s • (stackObject X₀ X₁).web.saddleMat P (.inl a) (.inl b) := by
  intro X₀
  change (stackObject X₀ X₁).web.proj ⬝ Web.tmul f.val X₁.web.proj = _
  rw [hf]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [zsmul_eq_mul]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : (stackObject X₀ X₁).web.Adm σ
    · have h0 : W₀.Adm (σ ∘ Sum.inl) := stack3_adm_left hA
      have h1 : X₁.web.Adm (σ ∘ Sum.inr) := stack3_adm_right hA
      simp [Web.chi, hA, h0, h1]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem stack3_proj_saddle_right {E₁ : Type} [Fintype E₁] [DecidableEq E₁]
    {X₀ : FoamCat P k (Fin 3)} {W₁ W₁' : Web (Fin 3) E₁} {n₁ n₁' : ℤ}
    (s : ℤ) (a b : E₁)
    (g : (⟨E₁, W₁, n₁⟩ : FoamCat P k (Fin 3)) ⟶ ⟨E₁, W₁', n₁'⟩)
    (hg : g.val = W₁.saddleMat P a b) :
    let X₁ : FoamCat P k (Fin 3) := ⟨E₁, W₁, n₁⟩
    ((FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map (s • 𝟙 X₀) g))).val =
      s • (stackObject X₀ X₁).web.saddleMat P (.inr a) (.inr b) := by
  intro X₁
  change (stackObject X₀ X₁).web.proj ⬝ Web.tmul (s • X₀.web.proj) g.val = _
  rw [hg]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [zsmul_eq_mul]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : (stackObject X₀ X₁).web.Adm σ
    · have h0 : X₀.web.Adm (σ ∘ Sum.inl) := stack3_adm_left hA
      have h1 : W₁.Adm (σ ∘ Sum.inr) := stack3_adm_right hA
      simp [Web.chi, hA, h0, h1]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem disk_proj_saddle (turn : Bool) {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {W₀ W₀' : Web (Fin 3) E₀} {n₀ n₀' : ℤ} (s : ℤ) (a b : E₀)
    (f : (⟨E₀, W₀, n₀⟩ : FoamCat P k (Fin 3)) ⟶ ⟨E₀, W₀', n₀'⟩)
    (hf : f.val = s • W₀.saddleMat P a b) :
    let X₀ : FoamCat P k (Fin 3) := ⟨E₀, W₀, n₀⟩
    ((FoamCat.reindex (diskBoundary turn)).map (FoamCat.tensor.map f (𝟙 wireObj))).val =
      s • ((FoamCat.reindex (diskBoundary turn)).obj
        (FoamCat.tensor.obj X₀ wireObj)).web.saddleMat P (.inl a) (.inl b) := by
  intro X₀
  change ((FoamCat.reindex (diskBoundary turn)).obj (FoamCat.tensor.obj X₀ wireObj)).web.proj ⬝
    Web.tmul f.val (wireObj (P := P) (k := k)).web.proj = _
  rw [hf]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [zsmul_eq_mul]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : ((FoamCat.reindex (diskBoundary turn)).obj
        (FoamCat.tensor.obj X₀ wireObj)).web.Adm σ
    · have h0 : W₀.Adm (σ ∘ Sum.inl) := (Web.tensor_adm.mp ((Web.reindex_adm _).mp hA).1).1
      have hWr : (wireObj (P := P) (k := k)).web.Adm (σ ∘ Sum.inr) :=
        fun x hx => (hx ⟨x, rfl⟩).elim
      simp [Web.chi, hA, h0, hWr]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem stack4_proj_saddle_left {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {W₀ W₀' : Web (Fin 4) E₀} {n₀ n₀' : ℤ} {X₁ : FoamCat P k (Fin 4)}
    (s : ℤ) (a b : E₀)
    (f : (⟨E₀, W₀, n₀⟩ : FoamCat P k (Fin 4)) ⟶ ⟨E₀, W₀', n₀'⟩)
    (hf : f.val = s • W₀.saddleMat P a b) :
    let X₀ : FoamCat P k (Fin 4) := ⟨E₀, W₀, n₀⟩
    (stackHom f (𝟙 X₁)).val =
      s • (stackObj X₀ X₁).web.saddleMat P (.inl a) (.inl b) := by
  intro X₀
  change (stackObj X₀ X₁).web.proj ⬝ Web.tmul f.val X₁.web.proj = _
  rw [hf]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [zsmul_eq_mul]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : (stackObj X₀ X₁).web.Adm σ
    · have h0 : W₀.Adm (σ ∘ Sum.inl) := stack4_adm_left hA
      have h1 : X₁.web.Adm (σ ∘ Sum.inr) := stack4_adm_right hA
      simp [Web.chi, hA, h0, h1]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem stack4_proj_saddle_right {E₁ : Type} [Fintype E₁] [DecidableEq E₁]
    {X₀ : FoamCat P k (Fin 4)} {W₁ W₁' : Web (Fin 4) E₁} {n₁ n₁' : ℤ}
    (s : ℤ) (a b : E₁)
    (g : (⟨E₁, W₁, n₁⟩ : FoamCat P k (Fin 4)) ⟶ ⟨E₁, W₁', n₁'⟩)
    (hg : g.val = W₁.saddleMat P a b) :
    let X₁ : FoamCat P k (Fin 4) := ⟨E₁, W₁, n₁⟩
    (stackHom (s • 𝟙 X₀) g).val =
      s • (stackObj X₀ X₁).web.saddleMat P (.inr a) (.inr b) := by
  intro X₁
  change (stackObj X₀ X₁).web.proj ⬝ Web.tmul (s • X₀.web.proj) g.val = _
  rw [hg]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [zsmul_eq_mul]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : (stackObj X₀ X₁).web.Adm σ
    · have h0 : X₀.web.Adm (σ ∘ Sum.inl) := stack4_adm_left hA
      have h1 : W₁.Adm (σ ∘ Sum.inr) := stack4_adm_right hA
      simp [Web.chi, hA, h0, h1]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem stack3_d_zero_of {A B C : Diagram P k (Fin 3)}
    {i₁ i₂ : A.complex.X.ι} {j₁ j₂ : B.complex.X.ι} {l₁ l₂ : C.complex.X.ι}
    (h0 : j₁ = j₂ → l₁ = l₂ → A.complex.d i₁ i₂ = 0)
    (h1 : i₁ = i₂ → l₁ = l₂ → B.complex.d j₁ j₂ = 0)
    (h2 : i₁ = i₂ → j₁ = j₂ → C.complex.d l₁ l₂ = 0) :
    (ReidemeisterThree.stack (ReidemeisterThree.stack A B) C).complex.d
      ((i₁, j₁), l₁) ((i₂, j₂), l₂) = 0 := by
  rw [stack3_d_eq, stack3_d_eq]
  by_cases hl : l₁ = l₂
  · subst l₂
    by_cases hj : j₁ = j₂
    · subst j₂
      by_cases hi : i₁ = i₂
      · subst i₂
        rw [h0 rfl rfl, h1 rfl rfl, h2 rfl rfl]
        simp only [stack3Hom_zero_left, stack3Hom_zero_right, add_zero]
      · have hsA : A.complex.sgn i₁ i₂ = 0 := by
          simp only [Cx.sgn, Mat_.id_apply_of_ne A.complex.X i₁ i₂ hi, smul_zero]
        have hsAB : (ReidemeisterThree.stack A B).complex.sgn (i₁, j₁) (i₂, j₁) = 0 := by
          have hne : ((i₁, j₁) : (ReidemeisterThree.stack A B).complex.X.ι) ≠ (i₂, j₁) :=
            fun h => hi (congrArg Prod.fst h)
          simp only [Cx.sgn, Mat_.id_apply_of_ne (ReidemeisterThree.stack A B).complex.X _ _ hne,
            smul_zero]
        rw [h0 rfl rfl, hsA, hsAB]
        simp only [stack3Hom_zero_left, add_zero]
    · have hiB : (𝟙 B.complex.X) j₁ j₂ = 0 := Mat_.id_apply_of_ne B.complex.X j₁ j₂ hj
      have hsAB : (ReidemeisterThree.stack A B).complex.sgn (i₁, j₁) (i₂, j₂) = 0 := by
        have hne : ((i₁, j₁) : (ReidemeisterThree.stack A B).complex.X.ι) ≠ (i₂, j₂) :=
          fun h => hj (congrArg Prod.snd h)
        simp only [Cx.sgn, Mat_.id_apply_of_ne (ReidemeisterThree.stack A B).complex.X _ _ hne,
          smul_zero]
      by_cases hi : i₁ = i₂
      · subst i₂
        rw [hiB, h1 rfl rfl, hsAB]
        simp only [stack3Hom_zero_left, stack3Hom_zero_right, add_zero]
      · have hsA : A.complex.sgn i₁ i₂ = 0 := by
          simp only [Cx.sgn, Mat_.id_apply_of_ne A.complex.X i₁ i₂ hi, smul_zero]
        rw [hiB, hsA, hsAB]
        simp only [stack3Hom_zero_left, stack3Hom_zero_right, add_zero]
  · have hiC : (𝟙 C.complex.X) l₁ l₂ = 0 := Mat_.id_apply_of_ne C.complex.X l₁ l₂ hl
    by_cases hij : (i₁, j₁) = (i₂, j₂)
    · cases hij
      rw [hiC, h2 rfl rfl]
      simp only [stack3Hom_zero_right, add_zero]
    · have hsAB : (ReidemeisterThree.stack A B).complex.sgn (i₁, j₁) (i₂, j₂) = 0 := by
        simp only [Cx.sgn, Mat_.id_apply_of_ne (ReidemeisterThree.stack A B).complex.X
          (i₁, j₁) (i₂, j₂) hij, smul_zero]
      rw [hiC, hsAB]
      simp only [stack3Hom_zero_left, stack3Hom_zero_right, add_zero]

private theorem stack4_d_zero_of {A B C : Diagram P k (Fin 4)}
    {i₁ i₂ : A.complex.X.ι} {j₁ j₂ : B.complex.X.ι} {l₁ l₂ : C.complex.X.ι}
    (h0 : j₁ = j₂ → l₁ = l₂ → A.complex.d i₁ i₂ = 0)
    (h1 : i₁ = i₂ → l₁ = l₂ → B.complex.d j₁ j₂ = 0)
    (h2 : i₁ = i₂ → j₁ = j₂ → C.complex.d l₁ l₂ = 0) :
    (Placed.stack (Placed.stack A B) C).complex.d ((i₁, j₁), l₁) ((i₂, j₂), l₂) = 0 := by
  rw [stack4_d_eq, stack4_d_eq]
  by_cases hl : l₁ = l₂
  · subst l₂
    by_cases hj : j₁ = j₂
    · subst j₂
      by_cases hi : i₁ = i₂
      · subst i₂
        rw [h0 rfl rfl, h1 rfl rfl, h2 rfl rfl]
        simp only [stackHom_zero_left, stackHom_zero_right, add_zero]
      · have hsA : A.complex.sgn i₁ i₂ = 0 := by
          simp only [Cx.sgn, Mat_.id_apply_of_ne A.complex.X i₁ i₂ hi, smul_zero]
        have hsAB : (Placed.stack A B).complex.sgn (i₁, j₁) (i₂, j₁) = 0 := by
          have hne : ((i₁, j₁) : (Placed.stack A B).complex.X.ι) ≠ (i₂, j₁) :=
            fun h => hi (congrArg Prod.fst h)
          simp only [Cx.sgn, Mat_.id_apply_of_ne (Placed.stack A B).complex.X _ _ hne, smul_zero]
        rw [h0 rfl rfl, hsA, hsAB]
        simp only [stackHom_zero_left, add_zero]
    · have hiB : (𝟙 B.complex.X) j₁ j₂ = 0 := Mat_.id_apply_of_ne B.complex.X j₁ j₂ hj
      have hsAB : (Placed.stack A B).complex.sgn (i₁, j₁) (i₂, j₂) = 0 := by
        have hne : ((i₁, j₁) : (Placed.stack A B).complex.X.ι) ≠ (i₂, j₂) :=
          fun h => hj (congrArg Prod.snd h)
        simp only [Cx.sgn, Mat_.id_apply_of_ne (Placed.stack A B).complex.X _ _ hne, smul_zero]
      by_cases hi : i₁ = i₂
      · subst i₂
        rw [hiB, h1 rfl rfl, hsAB]
        simp only [stackHom_zero_left, stackHom_zero_right, add_zero]
      · have hsA : A.complex.sgn i₁ i₂ = 0 := by
          simp only [Cx.sgn, Mat_.id_apply_of_ne A.complex.X i₁ i₂ hi, smul_zero]
        rw [hiB, hsA, hsAB]
        simp only [stackHom_zero_left, stackHom_zero_right, add_zero]
  · have hiC : (𝟙 C.complex.X) l₁ l₂ = 0 := Mat_.id_apply_of_ne C.complex.X l₁ l₂ hl
    by_cases hij : (i₁, j₁) = (i₂, j₂)
    · cases hij
      rw [hiC, h2 rfl rfl]
      simp only [stackHom_zero_right, add_zero]
    · have hsAB : (Placed.stack A B).complex.sgn (i₁, j₁) (i₂, j₂) = 0 := by
        simp only [Cx.sgn, Mat_.id_apply_of_ne (Placed.stack A B).complex.X
          (i₁, j₁) (i₂, j₂) hij, smul_zero]
      rw [hiC, hsAB]
      simp only [stackHom_zero_left, stackHom_zero_right, add_zero]

private theorem conj_id' {C : Type} {X X' : FoamCat P k C} (h : X = X') :
    eqToHom h.symm ≫ 𝟙 X ≫ eqToHom h = 𝟙 X' := by
  subst h; simp

private theorem conj_zsmul_id' {C : Type} {X X' : FoamCat P k C} (n : ℤ) (h : X = X') :
    eqToHom h.symm ≫ (n • 𝟙 X) ≫ eqToHom h = n • 𝟙 X' := by
  subst h; simp

private theorem stack3_d_zero_pair {A B : Diagram P k (Fin 3)}
    {i : A.complex.X.ι} {j : B.complex.X.ι}
    (hA : A.complex.d i i = 0) (hB : B.complex.d j j = 0) :
    (ReidemeisterThree.stack A B).complex.d (i, j) (i, j) = 0 := by
  rw [stack3_d_eq, hA, hB]
  simp only [stack3Hom_zero_left, stack3Hom_zero_right, add_zero]

private theorem stack4_d_zero_pair {A B : Diagram P k (Fin 4)}
    {i : A.complex.X.ι} {j : B.complex.X.ι}
    (hA : A.complex.d i i = 0) (hB : B.complex.d j j = 0) :
    (Placed.stack A B).complex.d (i, j) (i, j) = 0 := by
  rw [stack4_d_eq, hA, hB]
  simp only [stackHom_zero_left, stackHom_zero_right, add_zero]

private theorem stack3_d_conj_left {A B : Diagram P k (Fin 3)}
    {i₁ i₂ : A.complex.X.ι} {j : B.complex.X.ι}
    {E₀ E₁ : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁]
    {W₀ W₀' : Web (Fin 3) E₀} {W₁ : Web (Fin 3) E₁} {n₀ n₀' n₁ : ℤ}
    (h0 : A.complex.X.X i₁ = ⟨E₀, W₀, n₀⟩) (h0' : A.complex.X.X i₂ = ⟨E₀, W₀', n₀'⟩)
    (h1 : B.complex.X.X j = ⟨E₁, W₁, n₁⟩) (hB : B.complex.d j j = 0) (s : ℤ) (a b : E₀)
    (hf : (eqToHom h0.symm ≫ A.complex.d i₁ i₂ ≫ eqToHom h0').val = s • W₀.saddleMat P a b) :
    (eqToHom (stack3_obj_eq h0 h1).symm ≫
      (ReidemeisterThree.stack A B).complex.d (i₁, j) (i₂, j) ≫
      eqToHom (stack3_obj_eq h0' h1)).val =
      s • (ReidemeisterThree.stackWeb W₀ W₁).saddleMat P (.inl a) (.inl b) := by
  have hd : (ReidemeisterThree.stack A B).complex.d (i₁, j) (i₂, j) =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
        (FoamCat.tensor.map (A.complex.d i₁ i₂) (𝟙 (B.complex.X.X j)))) := by
    rw [stack3_d_eq, hB]
    simp only [stack3Hom_zero_right, add_zero, Mat_.id_apply_self]
  rw [hd]
  have hc := stack3_hom_conj h0 h0' h1 h1 (A.complex.d i₁ i₂) (𝟙 (B.complex.X.X j))
  rw [conj_id' h1] at hc
  change (eqToHom (congrArg₂ stackObject h0 h1).symm ≫ _ ≫
    eqToHom (congrArg₂ stackObject h0' h1)).val = _
  rw [hc]
  exact stack3_proj_saddle_left s a b _ hf

private theorem stack3_d_conj_right {A B : Diagram P k (Fin 3)}
    {i : A.complex.X.ι} {j₁ j₂ : B.complex.X.ι}
    {E₀ E₁ : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁]
    {W₀ : Web (Fin 3) E₀} {W₁ W₁' : Web (Fin 3) E₁} {n₀ n₁ n₁' : ℤ}
    (h0 : A.complex.X.X i = ⟨E₀, W₀, n₀⟩) (h1 : B.complex.X.X j₁ = ⟨E₁, W₁, n₁⟩)
    (h1' : B.complex.X.X j₂ = ⟨E₁, W₁', n₁'⟩) (hA : A.complex.d i i = 0) (a b : E₁)
    (hf : (eqToHom h1.symm ≫ B.complex.d j₁ j₂ ≫ eqToHom h1').val = W₁.saddleMat P a b) :
    (eqToHom (stack3_obj_eq h0 h1).symm ≫
      (ReidemeisterThree.stack A B).complex.d (i, j₁) (i, j₂) ≫
      eqToHom (stack3_obj_eq h0 h1')).val =
      (A.complex.deg i).negOnePow.val •
        (ReidemeisterThree.stackWeb W₀ W₁).saddleMat P (.inr a) (.inr b) := by
  have hd : (ReidemeisterThree.stack A B).complex.d (i, j₁) (i, j₂) =
      (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue (Equiv.sumComm _ _)).map
        (FoamCat.tensor.map ((A.complex.deg i).negOnePow.val • 𝟙 (A.complex.X.X i))
          (B.complex.d j₁ j₂))) := by
    rw [stack3_d_eq, hA]
    simp only [stack3Hom_zero_left, zero_add, Cx.sgn, Mat_.id_apply_self, Units.smul_def]
  rw [hd]
  have hc := stack3_hom_conj h0 h0 h1 h1'
    ((A.complex.deg i).negOnePow.val • 𝟙 (A.complex.X.X i)) (B.complex.d j₁ j₂)
  rw [conj_zsmul_id' _ h0] at hc
  change (eqToHom (congrArg₂ stackObject h0 h1).symm ≫ _ ≫
    eqToHom (congrArg₂ stackObject h0 h1')).val = _
  rw [hc]
  exact stack3_proj_saddle_right _ a b _ hf

private theorem disk_d_conj (turn : Bool) {A : Diagram P k (Fin 3)}
    {i₁ i₂ : A.complex.X.ι} {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {W₀ W₀' : Web (Fin 3) E₀} {n₀ n₀' : ℤ}
    (h0 : A.complex.X.X i₁ = ⟨E₀, W₀, n₀⟩) (h0' : A.complex.X.X i₂ = ⟨E₀, W₀', n₀'⟩)
    (s : ℤ) (a b : E₀)
    (hf : (eqToHom h0.symm ≫ A.complex.d i₁ i₂ ≫ eqToHom h0').val = s • W₀.saddleMat P a b) :
    (eqToHom (disk_obj_eq turn h0).symm ≫
      ((diskContext turn).plug A).complex.d (i₁, ()) (i₂, ()) ≫
      eqToHom (disk_obj_eq turn h0')).val =
      s • ((W₀.tensor (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit)).reindex
        (diskBoundary turn)).saddleMat P (.inl a) (.inl b) := by
  rw [disk_d_eq]
  have hc := disk_hom_conj turn h0 h0' (A.complex.d i₁ i₂)
  change (eqToHom (congrArg (fun Z => (FoamCat.reindex (diskBoundary turn)).obj
      (FoamCat.tensor.obj Z wireObj)) h0).symm ≫
    (FoamCat.reindex (diskBoundary turn)).map (FoamCat.tensor.map (A.complex.d i₁ i₂) (𝟙 wireObj)) ≫
    eqToHom (congrArg (fun Z => (FoamCat.reindex (diskBoundary turn)).obj
      (FoamCat.tensor.obj Z wireObj)) h0')).val = _
  rw [hc]
  exact disk_proj_saddle turn s a b _ hf

private theorem stack4_d_conj_left {A B : Diagram P k (Fin 4)}
    {i₁ i₂ : A.complex.X.ι} {j : B.complex.X.ι}
    {E₀ E₁ : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁]
    {W₀ W₀' : Web (Fin 4) E₀} {W₁ : Web (Fin 4) E₁} {n₀ n₀' n₁ : ℤ}
    (h0 : A.complex.X.X i₁ = ⟨E₀, W₀, n₀⟩) (h0' : A.complex.X.X i₂ = ⟨E₀, W₀', n₀'⟩)
    (h1 : B.complex.X.X j = ⟨E₁, W₁, n₁⟩) (hB : B.complex.d j j = 0) (s : ℤ) (a b : E₀)
    (hf : (eqToHom h0.symm ≫ A.complex.d i₁ i₂ ≫ eqToHom h0').val = s • W₀.saddleMat P a b) :
    (eqToHom (stack4_obj_eq h0 h1).symm ≫
      (Placed.stack A B).complex.d (i₁, j) (i₂, j) ≫
      eqToHom (stack4_obj_eq h0' h1)).val =
      s • (MM10.stackWeb W₀ W₁).saddleMat P (.inl a) (.inl b) := by
  have hd : (Placed.stack A B).complex.d (i₁, j) (i₂, j) =
      stackHom (A.complex.d i₁ i₂) (𝟙 (B.complex.X.X j)) := by
    rw [stack4_d_eq, hB]
    simp only [stackHom_zero_right, add_zero, Mat_.id_apply_self]
  rw [hd]
  have hc := stack4_hom_conj h0 h0' h1 h1 (A.complex.d i₁ i₂) (𝟙 (B.complex.X.X j))
  rw [conj_id' h1] at hc
  change (eqToHom (congrArg₂ stackObj h0 h1).symm ≫ _ ≫
    eqToHom (congrArg₂ stackObj h0' h1)).val = _
  rw [hc]
  exact stack4_proj_saddle_left s a b _ hf

private theorem stack4_d_conj_right {A B : Diagram P k (Fin 4)}
    {i : A.complex.X.ι} {j₁ j₂ : B.complex.X.ι}
    {E₀ E₁ : Type} [Fintype E₀] [DecidableEq E₀] [Fintype E₁] [DecidableEq E₁]
    {W₀ : Web (Fin 4) E₀} {W₁ W₁' : Web (Fin 4) E₁} {n₀ n₁ n₁' : ℤ}
    (h0 : A.complex.X.X i = ⟨E₀, W₀, n₀⟩) (h1 : B.complex.X.X j₁ = ⟨E₁, W₁, n₁⟩)
    (h1' : B.complex.X.X j₂ = ⟨E₁, W₁', n₁'⟩) (hA : A.complex.d i i = 0) (a b : E₁)
    (hf : (eqToHom h1.symm ≫ B.complex.d j₁ j₂ ≫ eqToHom h1').val = W₁.saddleMat P a b) :
    (eqToHom (stack4_obj_eq h0 h1).symm ≫
      (Placed.stack A B).complex.d (i, j₁) (i, j₂) ≫
      eqToHom (stack4_obj_eq h0 h1')).val =
      (A.complex.deg i).negOnePow.val •
        (MM10.stackWeb W₀ W₁).saddleMat P (.inr a) (.inr b) := by
  have hd : (Placed.stack A B).complex.d (i, j₁) (i, j₂) =
      stackHom ((A.complex.deg i).negOnePow.val • 𝟙 (A.complex.X.X i)) (B.complex.d j₁ j₂) := by
    rw [stack4_d_eq, hA]
    simp only [stackHom_zero_left, zero_add, Cx.sgn, Mat_.id_apply_self, Units.smul_def]
  rw [hd]
  have hc := stack4_hom_conj h0 h0 h1 h1'
    ((A.complex.deg i).negOnePow.val • 𝟙 (A.complex.X.X i)) (B.complex.d j₁ j₂)
  rw [conj_zsmul_id' _ h0] at hc
  change (eqToHom (congrArg₂ stackObj h0 h1).symm ≫ _ ≫
    eqToHom (congrArg₂ stackObj h0 h1')).val = _
  rw [hc]
  exact stack4_proj_saddle_right _ a b _ hf

/-! ### Instantiated differential formulas on `diskPlug` and `tripleLayers` -/

private theorem disk_d_edge0_val (turn left p q r j l : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn left p q r ((false, j), l)).symm ≫
      ((diskContext turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r ((false, j), l)) (diskIdx turn left p q r ((true, j), l)) ≫
      eqToHom (disk_vertex_obj turn left p q r ((true, j), l))).val =
      (diskObj turn left p q r ((false, j), l)).web.saddleMat P
        (.inl (.inl (.inl (if left then 0 else 1)))) (.inl (.inl (.inl 2))) := by
  cases left
  · have e0 := stack3_obj_eq (second_vertex_obj (P := P) (k := k) r false)
      (first_vertex_obj (P := P) (k := k) q j)
    have e0' := stack3_obj_eq (second_vertex_obj (P := P) (k := k) r true)
      (first_vertex_obj (P := P) (k := k) q j)
    have h1 := stack3_d_conj_left (P := P) (k := k) (A := second r) (B := first q)
      (second_vertex_obj (P := P) (k := k) r false)
      (second_vertex_obj (P := P) (k := k) r true)
      (first_vertex_obj (P := P) (k := k) q j)
      (first_d_zero q j j (by simp)) 1 1 2
      (by simpa only [one_smul] using second_d_val (P := P) (k := k) r)
    have h2 := stack3_d_conj_left (P := P) (k := k)
      (A := ReidemeisterThree.stack (second r) (first q)) (B := second p)
      e0 e0' (second_vertex_obj (P := P) (k := k) p l) (second_d_zero p l l (by simp))
      1 (Sum.inl 1) (Sum.inl 2) h1
    have h3 := disk_d_conj (P := P) (k := k) turn
      (stack3_obj_eq e0 (second_vertex_obj (P := P) (k := k) p l))
      (stack3_obj_eq e0' (second_vertex_obj (P := P) (k := k) p l))
      1 (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inl 2)) h2
    rw [one_smul] at h3
    exact h3
  · have e0 := stack3_obj_eq (first_vertex_obj (P := P) (k := k) p false)
      (second_vertex_obj (P := P) (k := k) q j)
    have e0' := stack3_obj_eq (first_vertex_obj (P := P) (k := k) p true)
      (second_vertex_obj (P := P) (k := k) q j)
    have h1 := stack3_d_conj_left (P := P) (k := k) (A := first p) (B := second q)
      (first_vertex_obj (P := P) (k := k) p false)
      (first_vertex_obj (P := P) (k := k) p true)
      (second_vertex_obj (P := P) (k := k) q j)
      (second_d_zero q j j (by simp)) 1 0 2
      (by simpa only [one_smul] using first_d_val (P := P) (k := k) p)
    have h2 := stack3_d_conj_left (P := P) (k := k)
      (A := ReidemeisterThree.stack (first p) (second q)) (B := first r)
      e0 e0' (first_vertex_obj (P := P) (k := k) r l) (first_d_zero r l l (by simp))
      1 (Sum.inl 0) (Sum.inl 2) h1
    have h3 := disk_d_conj (P := P) (k := k) turn
      (stack3_obj_eq e0 (first_vertex_obj (P := P) (k := k) r l))
      (stack3_obj_eq e0' (first_vertex_obj (P := P) (k := k) r l))
      1 (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 2)) h2
    rw [one_smul] at h3
    exact h3

private theorem disk_d_edge1_val_false (turn p q r i l : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn false p q r ((i, false), l)).symm ≫
      ((diskContext turn).plug (triplePrimitive false p q r)).complex.d
        (diskIdx turn false p q r ((i, false), l)) (diskIdx turn false p q r ((i, true), l)) ≫
      eqToHom (disk_vertex_obj turn false p q r ((i, true), l))).val =
      (crossDeg r i).negOnePow.val •
        (diskObj turn false p q r ((i, false), l)).web.saddleMat P
          (.inl (.inl (.inr 0))) (.inl (.inl (.inr 2))) := by
  rw [← second_deg (P := P) (k := k) r i]
  have e0 := stack3_obj_eq (second_vertex_obj (P := P) (k := k) r i)
    (first_vertex_obj (P := P) (k := k) q false)
  have e0' := stack3_obj_eq (second_vertex_obj (P := P) (k := k) r i)
    (first_vertex_obj (P := P) (k := k) q true)
  have h1 := stack3_d_conj_right (P := P) (k := k) (A := second r) (B := first q)
    (second_vertex_obj (P := P) (k := k) r i)
    (first_vertex_obj (P := P) (k := k) q false)
    (first_vertex_obj (P := P) (k := k) q true)
    (second_d_zero r i i (by simp)) 0 2 (first_d_val q)
  have h2 := stack3_d_conj_left (P := P) (k := k)
    (A := ReidemeisterThree.stack (second r) (first q)) (B := second p)
    e0 e0' (second_vertex_obj (P := P) (k := k) p l) (second_d_zero p l l (by simp))
    _ (Sum.inr 0) (Sum.inr 2) h1
  exact disk_d_conj (P := P) (k := k) turn
    (stack3_obj_eq e0 (second_vertex_obj (P := P) (k := k) p l))
    (stack3_obj_eq e0' (second_vertex_obj (P := P) (k := k) p l))
    _ (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 2)) h2

private theorem disk_d_edge1_val_true (turn p q r i l : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn true p q r ((i, false), l)).symm ≫
      ((diskContext turn).plug (triplePrimitive true p q r)).complex.d
        (diskIdx turn true p q r ((i, false), l)) (diskIdx turn true p q r ((i, true), l)) ≫
      eqToHom (disk_vertex_obj turn true p q r ((i, true), l))).val =
      (crossDeg p i).negOnePow.val •
        (diskObj turn true p q r ((i, false), l)).web.saddleMat P
          (.inl (.inl (.inr 1))) (.inl (.inl (.inr 2))) := by
  rw [← first_deg (P := P) (k := k) p i]
  have e0 := stack3_obj_eq (first_vertex_obj (P := P) (k := k) p i)
    (second_vertex_obj (P := P) (k := k) q false)
  have e0' := stack3_obj_eq (first_vertex_obj (P := P) (k := k) p i)
    (second_vertex_obj (P := P) (k := k) q true)
  have h1 := stack3_d_conj_right (P := P) (k := k) (A := first p) (B := second q)
    (first_vertex_obj (P := P) (k := k) p i)
    (second_vertex_obj (P := P) (k := k) q false)
    (second_vertex_obj (P := P) (k := k) q true)
    (first_d_zero p i i (by simp)) 1 2 (second_d_val q)
  have h2 := stack3_d_conj_left (P := P) (k := k)
    (A := ReidemeisterThree.stack (first p) (second q)) (B := first r)
    e0 e0' (first_vertex_obj (P := P) (k := k) r l) (first_d_zero r l l (by simp))
    _ (Sum.inr 1) (Sum.inr 2) h1
  exact disk_d_conj (P := P) (k := k) turn
    (stack3_obj_eq e0 (first_vertex_obj (P := P) (k := k) r l))
    (stack3_obj_eq e0' (first_vertex_obj (P := P) (k := k) r l))
    _ (Sum.inl (Sum.inr 1)) (Sum.inl (Sum.inr 2)) h2

private theorem disk_d_edge1_val (turn left p q r i l : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn left p q r ((i, false), l)).symm ≫
      ((diskContext turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r ((i, false), l)) (diskIdx turn left p q r ((i, true), l)) ≫
      eqToHom (disk_vertex_obj turn left p q r ((i, true), l))).val =
      (crossDeg (primSigns left p q r).1 i).negOnePow.val •
        (diskObj turn left p q r ((i, false), l)).web.saddleMat P
          (.inl (.inl (.inr (if left then 1 else 0)))) (.inl (.inl (.inr 2))) := by
  cases left
  · exact disk_d_edge1_val_false turn p q r i l
  · exact disk_d_edge1_val_true turn p q r i l

private theorem disk_d_edge2_val_false (turn p q r i j : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn false p q r ((i, j), false)).symm ≫
      ((diskContext turn).plug (triplePrimitive false p q r)).complex.d
        (diskIdx turn false p q r ((i, j), false)) (diskIdx turn false p q r ((i, j), true)) ≫
      eqToHom (disk_vertex_obj turn false p q r ((i, j), true))).val =
      (crossDeg r i + crossDeg q j).negOnePow.val •
        (diskObj turn false p q r ((i, j), false)).web.saddleMat P
          (.inl (.inr 1)) (.inl (.inr 2)) := by
  rw [← second_deg (P := P) (k := k) r i, ← first_deg (P := P) (k := k) q j]
  have e0 := stack3_obj_eq (second_vertex_obj (P := P) (k := k) r i)
    (first_vertex_obj (P := P) (k := k) q j)
  have h2 := stack3_d_conj_right (P := P) (k := k)
    (A := ReidemeisterThree.stack (second r) (first q)) (B := second p)
    (i := (secondIdx r i, firstIdx q j)) e0
    (second_vertex_obj (P := P) (k := k) p false)
    (second_vertex_obj (P := P) (k := k) p true)
    (stack3_d_zero_pair (second_d_zero r i i (by simp)) (first_d_zero q j j (by simp)))
    1 2 (second_d_val p)
  exact disk_d_conj (P := P) (k := k) turn
    (stack3_obj_eq e0 (second_vertex_obj (P := P) (k := k) p false))
    (stack3_obj_eq e0 (second_vertex_obj (P := P) (k := k) p true))
    _ (Sum.inr 1) (Sum.inr 2) h2

private theorem disk_d_edge2_val_true (turn p q r i j : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn true p q r ((i, j), false)).symm ≫
      ((diskContext turn).plug (triplePrimitive true p q r)).complex.d
        (diskIdx turn true p q r ((i, j), false)) (diskIdx turn true p q r ((i, j), true)) ≫
      eqToHom (disk_vertex_obj turn true p q r ((i, j), true))).val =
      (crossDeg p i + crossDeg q j).negOnePow.val •
        (diskObj turn true p q r ((i, j), false)).web.saddleMat P
          (.inl (.inr 0)) (.inl (.inr 2)) := by
  rw [← first_deg (P := P) (k := k) p i, ← second_deg (P := P) (k := k) q j]
  have e0 := stack3_obj_eq (first_vertex_obj (P := P) (k := k) p i)
    (second_vertex_obj (P := P) (k := k) q j)
  have h2 := stack3_d_conj_right (P := P) (k := k)
    (A := ReidemeisterThree.stack (first p) (second q)) (B := first r)
    (i := (firstIdx p i, secondIdx q j)) e0
    (first_vertex_obj (P := P) (k := k) r false)
    (first_vertex_obj (P := P) (k := k) r true)
    (stack3_d_zero_pair (first_d_zero p i i (by simp)) (second_d_zero q j j (by simp)))
    0 2 (first_d_val r)
  exact disk_d_conj (P := P) (k := k) turn
    (stack3_obj_eq e0 (first_vertex_obj (P := P) (k := k) r false))
    (stack3_obj_eq e0 (first_vertex_obj (P := P) (k := k) r true))
    _ (Sum.inr 0) (Sum.inr 2) h2

private theorem disk_d_edge2_val (turn left p q r i j : Bool) :
    (eqToHom (disk_vertex_obj (P := P) (k := k) turn left p q r ((i, j), false)).symm ≫
      ((diskContext turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r ((i, j), false)) (diskIdx turn left p q r ((i, j), true)) ≫
      eqToHom (disk_vertex_obj turn left p q r ((i, j), true))).val =
      (crossDeg (primSigns left p q r).1 i + crossDeg (primSigns left p q r).2.1 j).negOnePow.val •
        (diskObj turn left p q r ((i, j), false)).web.saddleMat P
          (.inl (.inr (if left then 0 else 1))) (.inl (.inr 2)) := by
  cases left
  · exact disk_d_edge2_val_false turn p q r i j
  · exact disk_d_edge2_val_true turn p q r i j

private theorem disk_d_zero_other (turn left p q r : Bool) (u v : (Bool × Bool) × Bool)
    (h0 : ¬(u.1.1 = false ∧ v.1.1 = true ∧ u.1.2 = v.1.2 ∧ u.2 = v.2))
    (h1 : ¬(u.1.2 = false ∧ v.1.2 = true ∧ u.1.1 = v.1.1 ∧ u.2 = v.2))
    (h2 : ¬(u.2 = false ∧ v.2 = true ∧ u.1.1 = v.1.1 ∧ u.1.2 = v.1.2)) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r u) (diskIdx turn left p q r v) = 0 := by
  rcases u with ⟨⟨i₁, j₁⟩, l₁⟩
  rcases v with ⟨⟨i₂, j₂⟩, l₂⟩
  change ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.d
    (primIdx (P := P) (k := k) left p q r ((i₁, j₁), l₁), ())
    (primIdx (P := P) (k := k) left p q r ((i₂, j₂), l₂), ()) = 0
  rw [disk_d_eq]
  have hprim : (triplePrimitive (P := P) (k := k) left p q r).complex.d
      (primIdx left p q r ((i₁, j₁), l₁)) (primIdx left p q r ((i₂, j₂), l₂)) = 0 := by
    cases left
    · exact stack3_d_zero_of
        (fun hj hl => second_d_zero r i₁ i₂ (fun ⟨ha, hb⟩ => h0 ⟨ha, hb,
          (firstIdx q).injective hj, (secondIdx p).injective hl⟩))
        (fun hi hl => first_d_zero q j₁ j₂ (fun ⟨ha, hb⟩ => h1 ⟨ha, hb,
          (secondIdx r).injective hi, (secondIdx p).injective hl⟩))
        (fun hi hj => second_d_zero p l₁ l₂ (fun ⟨ha, hb⟩ => h2 ⟨ha, hb,
          (secondIdx r).injective hi, (firstIdx q).injective hj⟩))
    · exact stack3_d_zero_of
        (fun hj hl => first_d_zero p i₁ i₂ (fun ⟨ha, hb⟩ => h0 ⟨ha, hb,
          (secondIdx q).injective hj, (firstIdx r).injective hl⟩))
        (fun hi hl => second_d_zero q j₁ j₂ (fun ⟨ha, hb⟩ => h1 ⟨ha, hb,
          (firstIdx p).injective hi, (firstIdx r).injective hl⟩))
        (fun hi hj => first_d_zero r l₁ l₂ (fun ⟨ha, hb⟩ => h2 ⟨ha, hb,
          (firstIdx p).injective hi, (secondIdx q).injective hj⟩))
  rw [hprim, Pairing.map_zero_left, Functor.map_zero]

private theorem tripleLayers_d_edge0_val (turn left p q r j l : Bool) :
    (eqToHom (tripleLayers_vertex_obj (P := P) (k := k) turn left p q r ((false, j), l)).symm ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r ((false, j), l))
        (tripleLayersIdx turn left p q r ((true, j), l)) ≫
      eqToHom (tripleLayers_vertex_obj turn left p q r ((true, j), l))).val =
      (tripleObj turn left p q r ((false, j), l)).web.saddleMat P
        (.inl (.inl (tripleSites turn left).1.castSucc))
        (.inl (.inl (tripleSites turn left).1.succ)) := by
  cases turn <;> cases left
  · have h1 := stack4_d_conj_left (P := P) (k := k) (A := Placed.crossing 1 r)
      (B := Placed.crossing 0 q)
      (crossing_vertex_obj' (P := P) (k := k) 1 r false)
      (crossing_vertex_obj' (P := P) (k := k) 1 r true)
      (crossing_vertex_obj' (P := P) (k := k) 0 q j)
      (crossing_d_zero 0 q j j (by simp)) 1 _ _
      (by simpa only [one_smul] using crossing_d_val (P := P) (k := k) 1 r)
    have h2 := stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 1 r) (Placed.crossing 0 q)) (B := Placed.crossing 1 p)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 r false)
        (crossing_vertex_obj' (P := P) (k := k) 0 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 r true)
        (crossing_vertex_obj' (P := P) (k := k) 0 q j))
      (crossing_vertex_obj' (P := P) (k := k) 1 p l) (crossing_d_zero 1 p l l (by simp)) 1 _ _ h1
    rw [one_smul] at h2
    exact h2
  · have h1 := stack4_d_conj_left (P := P) (k := k) (A := Placed.crossing 0 p)
      (B := Placed.crossing 1 q)
      (crossing_vertex_obj' (P := P) (k := k) 0 p false)
      (crossing_vertex_obj' (P := P) (k := k) 0 p true)
      (crossing_vertex_obj' (P := P) (k := k) 1 q j)
      (crossing_d_zero 1 q j j (by simp)) 1 _ _
      (by simpa only [one_smul] using crossing_d_val (P := P) (k := k) 0 p)
    have h2 := stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 0 p) (Placed.crossing 1 q)) (B := Placed.crossing 0 r)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 0 p false)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 0 p true)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (crossing_vertex_obj' (P := P) (k := k) 0 r l) (crossing_d_zero 0 r l l (by simp)) 1 _ _ h1
    rw [one_smul] at h2
    exact h2
  · have h1 := stack4_d_conj_left (P := P) (k := k) (A := Placed.crossing 1 p)
      (B := Placed.crossing 2 q)
      (crossing_vertex_obj' (P := P) (k := k) 1 p false)
      (crossing_vertex_obj' (P := P) (k := k) 1 p true)
      (crossing_vertex_obj' (P := P) (k := k) 2 q j)
      (crossing_d_zero 2 q j j (by simp)) 1 _ _
      (by simpa only [one_smul] using crossing_d_val (P := P) (k := k) 1 p)
    have h2 := stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 1 p) (Placed.crossing 2 q)) (B := Placed.crossing 1 r)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 p false)
        (crossing_vertex_obj' (P := P) (k := k) 2 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 p true)
        (crossing_vertex_obj' (P := P) (k := k) 2 q j))
      (crossing_vertex_obj' (P := P) (k := k) 1 r l) (crossing_d_zero 1 r l l (by simp)) 1 _ _ h1
    rw [one_smul] at h2
    exact h2
  · have h1 := stack4_d_conj_left (P := P) (k := k) (A := Placed.crossing 2 r)
      (B := Placed.crossing 1 q)
      (crossing_vertex_obj' (P := P) (k := k) 2 r false)
      (crossing_vertex_obj' (P := P) (k := k) 2 r true)
      (crossing_vertex_obj' (P := P) (k := k) 1 q j)
      (crossing_d_zero 1 q j j (by simp)) 1 _ _
      (by simpa only [one_smul] using crossing_d_val (P := P) (k := k) 2 r)
    have h2 := stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 2 r) (Placed.crossing 1 q)) (B := Placed.crossing 2 p)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 2 r false)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 2 r true)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (crossing_vertex_obj' (P := P) (k := k) 2 p l) (crossing_d_zero 2 p l l (by simp)) 1 _ _ h1
    rw [one_smul] at h2
    exact h2

private theorem tripleLayers_d_edge1_val (turn left p q r i l : Bool) :
    (eqToHom (tripleLayers_vertex_obj (P := P) (k := k) turn left p q r ((i, false), l)).symm ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r ((i, false), l))
        (tripleLayersIdx turn left p q r ((i, true), l)) ≫
      eqToHom (tripleLayers_vertex_obj turn left p q r ((i, true), l))).val =
      (crossDeg (tripleSigns turn left p q r).1 i).negOnePow.val •
        (tripleObj turn left p q r ((i, false), l)).web.saddleMat P
          (.inl (.inr (tripleSites turn left).2.1.castSucc))
          (.inl (.inr (tripleSites turn left).2.1.succ)) := by
  cases turn <;> cases left
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 1 r i]
    have h1 := stack4_d_conj_right (P := P) (k := k) (A := Placed.crossing 1 r)
      (B := Placed.crossing 0 q)
      (crossing_vertex_obj' (P := P) (k := k) 1 r i)
      (crossing_vertex_obj' (P := P) (k := k) 0 q false)
      (crossing_vertex_obj' (P := P) (k := k) 0 q true)
      (crossing_d_zero 1 r i i (by simp)) _ _ (crossing_d_val 0 q)
    exact stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 1 r) (Placed.crossing 0 q)) (B := Placed.crossing 1 p)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 r i)
        (crossing_vertex_obj' (P := P) (k := k) 0 q false))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 r i)
        (crossing_vertex_obj' (P := P) (k := k) 0 q true))
      (crossing_vertex_obj' (P := P) (k := k) 1 p l) (crossing_d_zero 1 p l l (by simp)) _ _ _ h1
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 0 p i]
    have h1 := stack4_d_conj_right (P := P) (k := k) (A := Placed.crossing 0 p)
      (B := Placed.crossing 1 q)
      (crossing_vertex_obj' (P := P) (k := k) 0 p i)
      (crossing_vertex_obj' (P := P) (k := k) 1 q false)
      (crossing_vertex_obj' (P := P) (k := k) 1 q true)
      (crossing_d_zero 0 p i i (by simp)) _ _ (crossing_d_val 1 q)
    exact stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 0 p) (Placed.crossing 1 q)) (B := Placed.crossing 0 r)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 0 p i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q false))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 0 p i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q true))
      (crossing_vertex_obj' (P := P) (k := k) 0 r l) (crossing_d_zero 0 r l l (by simp)) _ _ _ h1
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 1 p i]
    have h1 := stack4_d_conj_right (P := P) (k := k) (A := Placed.crossing 1 p)
      (B := Placed.crossing 2 q)
      (crossing_vertex_obj' (P := P) (k := k) 1 p i)
      (crossing_vertex_obj' (P := P) (k := k) 2 q false)
      (crossing_vertex_obj' (P := P) (k := k) 2 q true)
      (crossing_d_zero 1 p i i (by simp)) _ _ (crossing_d_val 2 q)
    exact stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 1 p) (Placed.crossing 2 q)) (B := Placed.crossing 1 r)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 p i)
        (crossing_vertex_obj' (P := P) (k := k) 2 q false))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 p i)
        (crossing_vertex_obj' (P := P) (k := k) 2 q true))
      (crossing_vertex_obj' (P := P) (k := k) 1 r l) (crossing_d_zero 1 r l l (by simp)) _ _ _ h1
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 2 r i]
    have h1 := stack4_d_conj_right (P := P) (k := k) (A := Placed.crossing 2 r)
      (B := Placed.crossing 1 q)
      (crossing_vertex_obj' (P := P) (k := k) 2 r i)
      (crossing_vertex_obj' (P := P) (k := k) 1 q false)
      (crossing_vertex_obj' (P := P) (k := k) 1 q true)
      (crossing_d_zero 2 r i i (by simp)) _ _ (crossing_d_val 1 q)
    exact stack4_d_conj_left (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 2 r) (Placed.crossing 1 q)) (B := Placed.crossing 2 p)
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 2 r i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q false))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 2 r i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q true))
      (crossing_vertex_obj' (P := P) (k := k) 2 p l) (crossing_d_zero 2 p l l (by simp)) _ _ _ h1

private theorem tripleLayers_d_edge2_val (turn left p q r i j : Bool) :
    (eqToHom (tripleLayers_vertex_obj (P := P) (k := k) turn left p q r ((i, j), false)).symm ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r ((i, j), false))
        (tripleLayersIdx turn left p q r ((i, j), true)) ≫
      eqToHom (tripleLayers_vertex_obj turn left p q r ((i, j), true))).val =
      (crossDeg (tripleSigns turn left p q r).1 i +
          crossDeg (tripleSigns turn left p q r).2.1 j).negOnePow.val •
        (tripleObj turn left p q r ((i, j), false)).web.saddleMat P
          (.inr (tripleSites turn left).2.2.castSucc)
          (.inr (tripleSites turn left).2.2.succ) := by
  cases turn <;> cases left
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 1 r i, ← crossing_deg' (P := P) (k := k) 0 q j]
    exact stack4_d_conj_right (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 1 r) (Placed.crossing 0 q)) (B := Placed.crossing 1 p)
      (i := (crossingIdx 1 r i, crossingIdx 0 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 r i)
        (crossing_vertex_obj' (P := P) (k := k) 0 q j))
      (crossing_vertex_obj' (P := P) (k := k) 1 p false)
      (crossing_vertex_obj' (P := P) (k := k) 1 p true)
      (stack4_d_zero_pair (crossing_d_zero 1 r i i (by simp))
        (crossing_d_zero 0 q j j (by simp))) _ _ (crossing_d_val 1 p)
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 0 p i, ← crossing_deg' (P := P) (k := k) 1 q j]
    exact stack4_d_conj_right (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 0 p) (Placed.crossing 1 q)) (B := Placed.crossing 0 r)
      (i := (crossingIdx 0 p i, crossingIdx 1 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 0 p i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (crossing_vertex_obj' (P := P) (k := k) 0 r false)
      (crossing_vertex_obj' (P := P) (k := k) 0 r true)
      (stack4_d_zero_pair (crossing_d_zero 0 p i i (by simp))
        (crossing_d_zero 1 q j j (by simp))) _ _ (crossing_d_val 0 r)
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 1 p i, ← crossing_deg' (P := P) (k := k) 2 q j]
    exact stack4_d_conj_right (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 1 p) (Placed.crossing 2 q)) (B := Placed.crossing 1 r)
      (i := (crossingIdx 1 p i, crossingIdx 2 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 1 p i)
        (crossing_vertex_obj' (P := P) (k := k) 2 q j))
      (crossing_vertex_obj' (P := P) (k := k) 1 r false)
      (crossing_vertex_obj' (P := P) (k := k) 1 r true)
      (stack4_d_zero_pair (crossing_d_zero 1 p i i (by simp))
        (crossing_d_zero 2 q j j (by simp))) _ _ (crossing_d_val 1 r)
  · dsimp only [tripleSigns]
    rw [← crossing_deg' (P := P) (k := k) 2 r i, ← crossing_deg' (P := P) (k := k) 1 q j]
    exact stack4_d_conj_right (P := P) (k := k)
      (A := Placed.stack (Placed.crossing 2 r) (Placed.crossing 1 q)) (B := Placed.crossing 2 p)
      (i := (crossingIdx 2 r i, crossingIdx 1 q j))
      (stack4_obj_eq (crossing_vertex_obj' (P := P) (k := k) 2 r i)
        (crossing_vertex_obj' (P := P) (k := k) 1 q j))
      (crossing_vertex_obj' (P := P) (k := k) 2 p false)
      (crossing_vertex_obj' (P := P) (k := k) 2 p true)
      (stack4_d_zero_pair (crossing_d_zero 2 r i i (by simp))
        (crossing_d_zero 1 q j j (by simp))) _ _ (crossing_d_val 2 p)

private theorem tripleLayers_d_zero_other (turn left p q r : Bool) (u v : (Bool × Bool) × Bool)
    (h0 : ¬(u.1.1 = false ∧ v.1.1 = true ∧ u.1.2 = v.1.2 ∧ u.2 = v.2))
    (h1 : ¬(u.1.2 = false ∧ v.1.2 = true ∧ u.1.1 = v.1.1 ∧ u.2 = v.2))
    (h2 : ¬(u.2 = false ∧ v.2 = true ∧ u.1.1 = v.1.1 ∧ u.1.2 = v.1.2)) :
    (tripleLayers (P := P) (k := k) turn left p q r).complex.d
      (tripleLayersIdx turn left p q r u) (tripleLayersIdx turn left p q r v) = 0 := by
  rcases u with ⟨⟨i₁, j₁⟩, l₁⟩
  rcases v with ⟨⟨i₂, j₂⟩, l₂⟩
  cases turn <;> cases left
  all_goals
    exact stack4_d_zero_of
      (fun hj hl => crossing_d_zero _ _ i₁ i₂ (fun ⟨ha, hb⟩ => h0 ⟨ha, hb,
        (crossingIdx _ _).injective hj, (crossingIdx _ _).injective hl⟩))
      (fun hi hl => crossing_d_zero _ _ j₁ j₂ (fun ⟨ha, hb⟩ => h1 ⟨ha, hb,
        (crossingIdx _ _).injective hi, (crossingIdx _ _).injective hl⟩))
      (fun hi hj => crossing_d_zero _ _ l₁ l₂ (fun ⟨ha, hb⟩ => h2 ⟨ha, hb,
        (crossingIdx _ _).injective hi, (crossingIdx _ _).injective hj⟩))

/-! ### Signed coordinate isomorphism `tripleIso` and `ThroughTest` preservation -/

private theorem crossDeg_true (s : Bool) : crossDeg s true = crossDeg s false + 1 := by
  cases s <;> rfl

private theorem triple_deg_eq (turn left p q r : Bool) (u : (Bool × Bool) × Bool) :
    (tripleLayers (P := P) (k := k) turn left p q r).complex.deg
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn u)) =
      ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.deg
        (diskIdx turn left p q r u) := by
  rcases u with ⟨⟨i, j⟩, l⟩
  cases turn <;> cases left
  · change ((Placed.crossing 1 r).complex.deg (crossingIdx 1 r i) +
        (Placed.crossing 0 q).complex.deg (crossingIdx 0 q j)) +
        (Placed.crossing 1 p).complex.deg (crossingIdx 1 p l) =
      (((second r).complex.deg (secondIdx r i) + (first q).complex.deg (firstIdx q j)) +
        (second p).complex.deg (secondIdx p l)) + 0
    simp only [crossing_deg', first_deg, second_deg]; ring
  · change ((Placed.crossing 0 p).complex.deg (crossingIdx 0 p i) +
        (Placed.crossing 1 q).complex.deg (crossingIdx 1 q j)) +
        (Placed.crossing 0 r).complex.deg (crossingIdx 0 r l) =
      (((first p).complex.deg (firstIdx p i) + (second q).complex.deg (secondIdx q j)) +
        (first r).complex.deg (firstIdx r l)) + 0
    simp only [crossing_deg', first_deg, second_deg]; ring
  · change ((Placed.crossing 1 p).complex.deg (crossingIdx 1 p l) +
        (Placed.crossing 2 q).complex.deg (crossingIdx 2 q j)) +
        (Placed.crossing 1 r).complex.deg (crossingIdx 1 r i) =
      (((second r).complex.deg (secondIdx r i) + (first q).complex.deg (firstIdx q j)) +
        (second p).complex.deg (secondIdx p l)) + 0
    simp only [crossing_deg', first_deg, second_deg]; ring
  · change ((Placed.crossing 2 r).complex.deg (crossingIdx 2 r l) +
        (Placed.crossing 1 q).complex.deg (crossingIdx 1 q j)) +
        (Placed.crossing 2 p).complex.deg (crossingIdx 2 p i) =
      (((first p).complex.deg (firstIdx p i) + (second q).complex.deg (secondIdx q j)) +
        (first r).complex.deg (firstIdx r l)) + 0
    simp only [crossing_deg', first_deg, second_deg]; ring

private theorem negOnePow_sq_cancel (a : ℤ) :
    (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _)]
  rfl

private theorem triple_comm_conj {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : FoamCat P k (Fin 4)}
    (eX₁ : X₁ = Y₁) (eX₂ : X₂ = Y₂) (eZ₁ : Z₁ = W₁) (eZ₂ : Z₂ = W₂)
    (s₁ s₂ : ℤ) (f : X₁ ⟶ X₂) (g : W₁ ⟶ W₂) (r₁ : Y₁ ⟶ Z₁) (r₂ : Y₂ ⟶ Z₂)
    (h : (eqToHom eX₁.symm ≫ f ≫ eqToHom eX₂) ≫ (s₂.negOnePow • r₂) =
      (s₁.negOnePow • r₁) ≫ (eqToHom eZ₁ ≫ g ≫ eqToHom eZ₂.symm)) :
    f ≫ (s₂.negOnePow • ((eqToHom eX₂ ≫ r₂) ≫ eqToHom eZ₂)) =
      (s₁.negOnePow • ((eqToHom eX₁ ≫ r₁) ≫ eqToHom eZ₁)) ≫ g := by
  subst eX₁; subst eX₂; subst eZ₁; subst eZ₂
  simpa using h

private theorem triple_edge0_comm (turn left p q r j l : Bool) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r ((false, j), l)) (diskIdx turn left p q r ((true, j), l)) ≫
      (signedIso (tripleKoszul turn left p q r ((true, j), l))
        (tripleRecut turn left p q r ((true, j), l)).iso).hom =
    (signedIso (tripleKoszul turn left p q r ((false, j), l))
        (tripleRecut turn left p q r ((false, j), l)).iso).hom ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((false, j), l)))
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((true, j), l))) := by
  dsimp only [signedIso, tripleRecut, FoamCat.WebRecut.iso, Iso.trans_hom, eqToIso.hom]
  refine triple_comm_conj (disk_vertex_obj turn left p q r ((false, j), l))
    (disk_vertex_obj turn left p q r ((true, j), l))
    (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((false, j), l))).symm
    (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((true, j), l))).symm
    _ _ _ _ _ _ ?_
  let f₀ := eqToHom (disk_vertex_obj (P := P) (k := k) turn left p q r ((false, j), l)).symm ≫
    ((diskContext turn).plug (triplePrimitive left p q r)).complex.d
      (diskIdx turn left p q r ((false, j), l)) (diskIdx turn left p q r ((true, j), l)) ≫
    eqToHom (disk_vertex_obj turn left p q r ((true, j), l))
  let g₀ := eqToHom (tripleLayers_vertex_obj (P := P) (k := k) turn left p q r
      (tripleVertexPerm turn ((false, j), l))).symm ≫
    (tripleLayers turn left p q r).complex.d
      (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((false, j), l)))
      (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((true, j), l))) ≫
    eqToHom (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((true, j), l)))
  change f₀ ≫ ((tripleKoszul turn left p q r ((true, j), l)).negOnePow •
      (tripleRawRecut turn left p q r ((true, j), l)).iso.hom) =
    ((tripleKoszul turn left p q r ((false, j), l)).negOnePow •
      (tripleRawRecut turn left p q r ((false, j), l)).iso.hom) ≫ g₀
  cases turn
  · simp only [tripleKoszul, Bool.false_eq_true, ite_false, Int.negOnePow_zero, one_smul]
    refine webRecut_comm_saddle (tripleRawRecut false left p q r ((false, j), l))
      (tripleRawRecut false left p q r ((true, j), l)) f₀ g₀
      (.inl (.inl (.inl (if left then 0 else 1)))) (.inl (.inl (.inl 2)))
      (.inl (.inl (if left then 0 else 2))) (.inl (.inl 1))
      (disk_d_edge0_val false left p q r j l)
      (by
        have hg : g₀.val = (tripleObj false left p q r ((false, j), l)).web.saddleMat P
            (.inl (.inl (tripleSites false left).1.castSucc))
            (.inl (.inl (tripleSites false left).1.succ)) :=
          tripleLayers_d_edge0_val false left p q r j l
        rw [hg]
        cases left
        · exact saddleMat_swap (tripleObj false false p q r ((false, j), l)).web
            (.inl (.inl 1)) (.inl (.inl 2))
        · rfl)
      (fun σ hA hEq => by
        dsimp only [diskObj] at hA ⊢
        rw [crossTurn_true, diskWeb_surgery0]
        exact (Web.surgery_adm_iff hEq).mpr hA)
      (fun σ _ => by
        rw [tripleRawRecut_transport]
        cases left <;> simp [tripleTransportFn, tripleArcInv])
      (fun σ _ _ => by rw [tripleRawRecut_transport, tripleRawRecut_transport])
  · let s := crossDeg (tripleSigns true left p q r).1 l +
        crossDeg (tripleSigns true left p q r).2.1 j
    have hcore : f₀ ≫ (tripleRawRecut true left p q r ((true, j), l)).iso.hom =
        (tripleRawRecut true left p q r ((false, j), l)).iso.hom ≫ (s.negOnePow • g₀) := by
      refine webRecut_comm_saddle (tripleRawRecut true left p q r ((false, j), l))
        (tripleRawRecut true left p q r ((true, j), l)) f₀ (s.negOnePow • g₀)
        (.inl (.inl (.inl (if left then 0 else 1)))) (.inl (.inl (.inl 2)))
        (.inr (if left then 3 else 1)) (.inr 2)
        (disk_d_edge0_val true left p q r j l)
        ?_
        (fun σ hA hEq => by
          dsimp only [diskObj] at hA ⊢
          rw [crossTurn_true, diskWeb_surgery0]
          exact (Web.surgery_adm_iff hEq).mpr hA)
        (fun σ _ => by
          rw [tripleRawRecut_transport]
          cases left <;> simp [tripleTransportFn, tripleArcInv])
        (fun σ _ _ => by rw [tripleRawRecut_transport, tripleRawRecut_transport])
      have hg : g₀.val = (crossDeg (tripleSigns true left p q r).1 l +
            crossDeg (tripleSigns true left p q r).2.1 j).negOnePow.val •
          (tripleObj true left p q r ((l, j), false)).web.saddleMat P
            (.inr (tripleSites true left).2.2.castSucc)
            (.inr (tripleSites true left).2.2.succ) :=
        tripleLayers_d_edge2_val true left p q r l j
      rw [Units.smul_def, foam_zsmul_val', hg, smul_smul, negOnePow_sq_cancel, one_smul]
      cases left
      · rfl
      · exact saddleMat_swap (tripleObj true true p q r ((l, j), false)).web (.inr 2) (.inr 3)
    have hsgn : (tripleKoszul true left p q r ((true, j), l)).negOnePow =
        (tripleKoszul true left p q r ((false, j), l)).negOnePow * s.negOnePow := by
      have hstep : crossDeg (primSigns left p q r).1 true =
          crossDeg (primSigns left p q r).1 false + 1 := crossDeg_true _
      have hs : s = crossDeg (primSigns left p q r).2.2 l +
          crossDeg (primSigns left p q r).2.1 j := by
        cases left <;> rfl
      rw [← Int.negOnePow_add]
      congr 1
      dsimp only [tripleKoszul]
      rw [ite_eq_left rfl, ite_eq_left rfl, hs, hstep]
      ring
    rw [Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, hcore,
      Units.smul_def, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, hsgn, mul_assoc,
      ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), mul_one]

private theorem triple_edge1_comm (turn left p q r i l : Bool) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r ((i, false), l)) (diskIdx turn left p q r ((i, true), l)) ≫
      (signedIso (tripleKoszul turn left p q r ((i, true), l))
        (tripleRecut turn left p q r ((i, true), l)).iso).hom =
    (signedIso (tripleKoszul turn left p q r ((i, false), l))
        (tripleRecut turn left p q r ((i, false), l)).iso).hom ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, false), l)))
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, true), l))) := by
  dsimp only [signedIso, tripleRecut, FoamCat.WebRecut.iso, Iso.trans_hom, eqToIso.hom]
  refine triple_comm_conj (disk_vertex_obj turn left p q r ((i, false), l))
    (disk_vertex_obj turn left p q r ((i, true), l))
    (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((i, false), l))).symm
    (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((i, true), l))).symm
    _ _ _ _ _ _ ?_
  let f₀ := eqToHom (disk_vertex_obj (P := P) (k := k) turn left p q r ((i, false), l)).symm ≫
    ((diskContext turn).plug (triplePrimitive left p q r)).complex.d
      (diskIdx turn left p q r ((i, false), l)) (diskIdx turn left p q r ((i, true), l)) ≫
    eqToHom (disk_vertex_obj turn left p q r ((i, true), l))
  let g₀ := eqToHom (tripleLayers_vertex_obj (P := P) (k := k) turn left p q r
      (tripleVertexPerm turn ((i, false), l))).symm ≫
    (tripleLayers turn left p q r).complex.d
      (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, false), l)))
      (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, true), l))) ≫
    eqToHom (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((i, true), l)))
  change f₀ ≫ ((tripleKoszul turn left p q r ((i, true), l)).negOnePow •
      (tripleRawRecut turn left p q r ((i, true), l)).iso.hom) =
    ((tripleKoszul turn left p q r ((i, false), l)).negOnePow •
      (tripleRawRecut turn left p q r ((i, false), l)).iso.hom) ≫ g₀
  let sL := crossDeg (primSigns left p q r).1 i
  let sR := crossDeg (tripleSigns turn left p q r).1 (if turn then l else i)
  have hcore : (sL.negOnePow • f₀) ≫ (tripleRawRecut turn left p q r ((i, true), l)).iso.hom =
      (tripleRawRecut turn left p q r ((i, false), l)).iso.hom ≫ (sR.negOnePow • g₀) := by
    refine webRecut_comm_saddle (tripleRawRecut turn left p q r ((i, false), l))
      (tripleRawRecut turn left p q r ((i, true), l)) (sL.negOnePow • f₀) (sR.negOnePow • g₀)
      (.inl (.inl (.inr (if left then 1 else 0)))) (.inl (.inl (.inr 2)))
      (.inl (.inr (if turn then (if left then 1 else 3) else (if left then 2 else 0))))
      (.inl (.inr (if turn then 2 else 1)))
      (by
        dsimp only [f₀]
        rw [Units.smul_def, foam_zsmul_val', disk_d_edge1_val, smul_smul,
          negOnePow_sq_cancel, one_smul]
        rfl)
      ?_
      (fun σ hA hEq => by
        dsimp only [diskObj] at hA ⊢
        rw [crossTurn_true, diskWeb_surgery1]
        exact (Web.surgery_adm_iff hEq).mpr hA)
      (fun σ _ => by
        rw [tripleRawRecut_transport]
        cases turn <;> cases left <;> simp [tripleTransportFn, tripleArcInv])
      (fun σ _ _ => by rw [tripleRawRecut_transport, tripleRawRecut_transport])
    cases turn
    · have hg : g₀.val = (crossDeg (tripleSigns false left p q r).1 i).negOnePow.val •
          (tripleObj false left p q r ((i, false), l)).web.saddleMat P
            (.inl (.inr (tripleSites false left).2.1.castSucc))
            (.inl (.inr (tripleSites false left).2.1.succ)) :=
        tripleLayers_d_edge1_val false left p q r i l
      simp only [sR, Bool.false_eq_true, ite_false]
      rw [Units.smul_def, foam_zsmul_val', hg, smul_smul, negOnePow_sq_cancel, one_smul]
      cases left
      · rfl
      · exact saddleMat_swap (tripleObj false true p q r ((i, false), l)).web
          (.inl (.inr 1)) (.inl (.inr 2))
    · have hg : g₀.val = (crossDeg (tripleSigns true left p q r).1 l).negOnePow.val •
          (tripleObj true left p q r ((l, false), i)).web.saddleMat P
            (.inl (.inr (tripleSites true left).2.1.castSucc))
            (.inl (.inr (tripleSites true left).2.1.succ)) :=
        tripleLayers_d_edge1_val true left p q r l i
      simp only [sR, ite_true]
      rw [Units.smul_def, foam_zsmul_val', hg, smul_smul, negOnePow_sq_cancel, one_smul]
      cases left
      · exact saddleMat_swap (tripleObj true false p q r ((l, false), i)).web
          (.inl (.inr 2)) (.inl (.inr 3))
      · rfl
  have hsgn : sL.negOnePow * (tripleKoszul turn left p q r ((i, true), l)).negOnePow =
      (tripleKoszul turn left p q r ((i, false), l)).negOnePow * sR.negOnePow := by
    cases turn
    · have hsr : sR = sL := by cases left <;> rfl
      simp [tripleKoszul, hsr]
    · have hstep : crossDeg (primSigns left p q r).2.1 true =
          crossDeg (primSigns left p q r).2.1 false + 1 := crossDeg_true _
      have hsr : sR = crossDeg (primSigns left p q r).2.2 l := by cases left <;> rfl
      rw [← Int.negOnePow_add, ← Int.negOnePow_add]
      have hdiff : sL + tripleKoszul true left p q r ((i, true), l) =
          (tripleKoszul true left p q r ((i, false), l) + sR) + (sL + sL) := by
        dsimp only [tripleKoszul, sL]
        rw [ite_eq_left rfl, ite_eq_left rfl, hsr, hstep]
        ring
      rw [hdiff, Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), mul_one]
  have h1 : f₀ ≫ ((tripleKoszul turn left p q r ((i, true), l)).negOnePow •
        (tripleRawRecut turn left p q r ((i, true), l)).iso.hom) =
      sL.negOnePow • ((tripleKoszul turn left p q r ((i, true), l)).negOnePow •
        ((sL.negOnePow • f₀) ≫ (tripleRawRecut turn left p q r ((i, true), l)).iso.hom)) := by
    rw [Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, smul_smul,
      mul_right_comm, negOnePow_sq_cancel, one_mul]
  rw [h1, hcore, Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, smul_smul, ← Units.val_mul,
    ← Units.val_mul, hsgn, mul_assoc, ← Int.negOnePow_add,
    Int.negOnePow_even _ (Even.add_self _), mul_one]

private theorem triple_edge2_comm (turn left p q r i j : Bool) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex.d
        (diskIdx turn left p q r ((i, j), false)) (diskIdx turn left p q r ((i, j), true)) ≫
      (signedIso (tripleKoszul turn left p q r ((i, j), true))
        (tripleRecut turn left p q r ((i, j), true)).iso).hom =
    (signedIso (tripleKoszul turn left p q r ((i, j), false))
        (tripleRecut turn left p q r ((i, j), false)).iso).hom ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, j), false)))
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, j), true))) := by
  dsimp only [signedIso, tripleRecut, FoamCat.WebRecut.iso, Iso.trans_hom, eqToIso.hom]
  refine triple_comm_conj (disk_vertex_obj turn left p q r ((i, j), false))
    (disk_vertex_obj turn left p q r ((i, j), true))
    (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((i, j), false))).symm
    (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((i, j), true))).symm
    _ _ _ _ _ _ ?_
  let f₀ := eqToHom (disk_vertex_obj (P := P) (k := k) turn left p q r ((i, j), false)).symm ≫
    ((diskContext turn).plug (triplePrimitive left p q r)).complex.d
      (diskIdx turn left p q r ((i, j), false)) (diskIdx turn left p q r ((i, j), true)) ≫
    eqToHom (disk_vertex_obj turn left p q r ((i, j), true))
  let g₀ := eqToHom (tripleLayers_vertex_obj (P := P) (k := k) turn left p q r
      (tripleVertexPerm turn ((i, j), false))).symm ≫
    (tripleLayers turn left p q r).complex.d
      (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, j), false)))
      (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i, j), true))) ≫
    eqToHom (tripleLayers_vertex_obj turn left p q r (tripleVertexPerm turn ((i, j), true)))
  change f₀ ≫ ((tripleKoszul turn left p q r ((i, j), true)).negOnePow •
      (tripleRawRecut turn left p q r ((i, j), true)).iso.hom) =
    ((tripleKoszul turn left p q r ((i, j), false)).negOnePow •
      (tripleRawRecut turn left p q r ((i, j), false)).iso.hom) ≫ g₀
  let sL := crossDeg (primSigns left p q r).1 i + crossDeg (primSigns left p q r).2.1 j
  cases turn
  · simp only [tripleKoszul, Bool.false_eq_true, ite_false, Int.negOnePow_zero, one_smul]
    have hcore : (sL.negOnePow • f₀) ≫ (tripleRawRecut false left p q r ((i, j), true)).iso.hom =
        (tripleRawRecut false left p q r ((i, j), false)).iso.hom ≫ (sL.negOnePow • g₀) := by
      refine webRecut_comm_saddle (tripleRawRecut false left p q r ((i, j), false))
        (tripleRawRecut false left p q r ((i, j), true)) (sL.negOnePow • f₀) (sL.negOnePow • g₀)
        (.inl (.inr (if left then 0 else 1))) (.inl (.inr 2))
        (.inr (if left then 0 else 2)) (.inr 1)
        (by
          dsimp only [f₀]
          rw [Units.smul_def, foam_zsmul_val', disk_d_edge2_val, smul_smul,
            negOnePow_sq_cancel, one_smul]
          rfl)
        (by
          have hs : sL = crossDeg (tripleSigns false left p q r).1 i +
              crossDeg (tripleSigns false left p q r).2.1 j := by cases left <;> rfl
          have hg : g₀.val = (crossDeg (tripleSigns false left p q r).1 i +
              crossDeg (tripleSigns false left p q r).2.1 j).negOnePow.val •
            (tripleObj false left p q r ((i, j), false)).web.saddleMat P
              (.inr (tripleSites false left).2.2.castSucc)
              (.inr (tripleSites false left).2.2.succ) :=
            tripleLayers_d_edge2_val false left p q r i j
          rw [Units.smul_def, foam_zsmul_val', hg, ← hs, smul_smul, negOnePow_sq_cancel, one_smul]
          cases left
          · exact saddleMat_swap (tripleObj false false p q r ((i, j), false)).web
              (.inr 1) (.inr 2)
          · rfl)
        (fun σ hA hEq => by
          dsimp only [diskObj] at hA ⊢
          rw [crossTurn_true, diskWeb_surgery2]
          exact (Web.surgery_adm_iff hEq).mpr hA)
        (fun σ _ => by
          rw [tripleRawRecut_transport]
          cases left <;> simp [tripleTransportFn, tripleArcInv])
        (fun σ _ _ => by rw [tripleRawRecut_transport, tripleRawRecut_transport])
    have h1 := congrArg (sL.negOnePow • ·) hcore
    simpa only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      negOnePow_sq_cancel, one_smul] using h1
  · have hcore : (sL.negOnePow • f₀) ≫ (tripleRawRecut true left p q r ((i, j), true)).iso.hom =
        (tripleRawRecut true left p q r ((i, j), false)).iso.hom ≫ g₀ := by
      refine webRecut_comm_saddle (tripleRawRecut true left p q r ((i, j), false))
        (tripleRawRecut true left p q r ((i, j), true)) (sL.negOnePow • f₀) g₀
        (.inl (.inr (if left then 0 else 1))) (.inl (.inr 2))
        (.inl (.inl (if left then 3 else 1))) (.inl (.inl 2))
        (by
          dsimp only [f₀]
          rw [Units.smul_def, foam_zsmul_val', disk_d_edge2_val, smul_smul,
            negOnePow_sq_cancel, one_smul]
          rfl)
        (by
          have hg : g₀.val = (tripleObj true left p q r ((false, j), i)).web.saddleMat P
              (.inl (.inl (tripleSites true left).1.castSucc))
              (.inl (.inl (tripleSites true left).1.succ)) :=
            tripleLayers_d_edge0_val true left p q r j i
          rw [hg]
          cases left
          · rfl
          · exact saddleMat_swap (tripleObj true true p q r ((false, j), i)).web
              (.inl (.inl 2)) (.inl (.inl 3)))
        (fun σ hA hEq => by
          dsimp only [diskObj] at hA ⊢
          rw [crossTurn_true, diskWeb_surgery2]
          exact (Web.surgery_adm_iff hEq).mpr hA)
        (fun σ _ => by
          rw [tripleRawRecut_transport]
          cases left <;> simp [tripleTransportFn, tripleArcInv])
        (fun σ _ _ => by rw [tripleRawRecut_transport, tripleRawRecut_transport])
    have hsgn : sL.negOnePow * (tripleKoszul true left p q r ((i, j), true)).negOnePow =
        (tripleKoszul true left p q r ((i, j), false)).negOnePow := by
      have hstep : crossDeg (primSigns left p q r).2.2 true =
          crossDeg (primSigns left p q r).2.2 false + 1 := crossDeg_true _
      rw [← Int.negOnePow_add]
      have hdiff : sL + tripleKoszul true left p q r ((i, j), true) =
          tripleKoszul true left p q r ((i, j), false) + (sL + sL) := by
        dsimp only [tripleKoszul, sL]
        rw [ite_eq_left rfl, ite_eq_left rfl, hstep]
        ring
      rw [hdiff, Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), mul_one]
    have h1 : f₀ ≫ ((tripleKoszul true left p q r ((i, j), true)).negOnePow •
          (tripleRawRecut true left p q r ((i, j), true)).iso.hom) =
        sL.negOnePow • ((tripleKoszul true left p q r ((i, j), true)).negOnePow •
          ((sL.negOnePow • f₀) ≫ (tripleRawRecut true left p q r ((i, j), true)).iso.hom)) := by
      rw [Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, smul_smul,
        mul_right_comm, negOnePow_sq_cancel, one_mul]
    rw [h1, hcore, Units.smul_def, Units.smul_def, Units.smul_def, Preadditive.zsmul_comp,
      smul_smul, ← Units.val_mul, hsgn]

/-- Componentwise differential commutation for the triple-box chain isomorphism `tripleIso`. -/
theorem triple_comm_at (turn left p q r : Bool)
    (u₁ u₂ : (Bool × Bool) × Bool)
    (v₁ v₂ : ((diskContext (P := P) (k := k) turn).plug
      (triplePrimitive left p q r)).complex.X.ι)
    (hv₁ : diskIdx turn left p q r u₁ = v₁) (hv₂ : diskIdx turn left p q r u₂ = v₂) :
    ((diskContext turn).plug (triplePrimitive left p q r)).complex.d v₁ v₂ ≫
      (signedIso (tripleKoszul turn left p q r u₂)
        ((eqToIso (congrArg _ hv₂).symm) ≪≫ (tripleRecut turn left p q r u₂).iso)).hom =
    (signedIso (tripleKoszul turn left p q r u₁)
        ((eqToIso (congrArg _ hv₁).symm) ≪≫ (tripleRecut turn left p q r u₁).iso)).hom ≫
      (tripleLayers turn left p q r).complex.d
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn u₁))
        (tripleLayersIdx turn left p q r (tripleVertexPerm turn u₂)) := by
  subst hv₁; subst hv₂
  simp only [eqToIso_refl, Iso.refl_trans]
  rcases u₁ with ⟨⟨i₁, j₁⟩, l₁⟩
  rcases u₂ with ⟨⟨i₂, j₂⟩, l₂⟩
  by_cases h0 : i₁ = false ∧ i₂ = true ∧ j₁ = j₂ ∧ l₁ = l₂
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    exact triple_edge0_comm turn left p q r j₁ l₁
  · by_cases h1 : j₁ = false ∧ j₂ = true ∧ i₁ = i₂ ∧ l₁ = l₂
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      exact triple_edge1_comm turn left p q r i₁ l₁
    · by_cases h2 : l₁ = false ∧ l₂ = true ∧ i₁ = i₂ ∧ j₁ = j₂
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        exact triple_edge2_comm turn left p q r i₁ j₁
      · rw [disk_d_zero_other turn left p q r ((i₁, j₁), l₁) ((i₂, j₂), l₂) h0 h1 h2]
        have hR : (tripleLayers (P := P) (k := k) turn left p q r).complex.d
            (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i₁, j₁), l₁)))
            (tripleLayersIdx turn left p q r (tripleVertexPerm turn ((i₂, j₂), l₂))) = 0 := by
          cases turn
          · exact tripleLayers_d_zero_other false left p q r ((i₁, j₁), l₁) ((i₂, j₂), l₂) h0 h1 h2
          · change (tripleLayers (P := P) (k := k) true left p q r).complex.d
              (tripleLayersIdx true left p q r ((l₁, j₁), i₁))
              (tripleLayersIdx true left p q r ((l₂, j₂), i₂)) = 0
            exact tripleLayers_d_zero_other true left p q r ((l₁, j₁), i₁) ((l₂, j₂), i₂)
              (fun ⟨ha, hb, hc, hd⟩ => h2 ⟨ha, hb, hd, hc⟩)
              (fun ⟨ha, hb, hc, hd⟩ => h1 ⟨ha, hb, hd, hc⟩)
              (fun ⟨ha, hb, hc, hd⟩ => h0 ⟨ha, hb, hd, hc⟩)
        rw [hR, Limits.zero_comp, Limits.comp_zero]

/-- Explicit chain isomorphism identifying the plugged R3 disk with the three-layer stack
`tripleLayers`. -/
def tripleIso (turn left p q r : Bool) :
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex ≅
      (tripleLayers turn left p q r).complex :=
  Cx.coordinateIso
    ((diskContext turn).plug (triplePrimitive left p q r)).complex
    (tripleLayers turn left p q r).complex
    (tripleVertexEquiv turn left p q r)
    (fun v =>
      let u := (diskIdx turn left p q r).symm v
      signedIso (tripleKoszul turn left p q r u)
        ((eqToIso (congrArg _ ((diskIdx turn left p q r).apply_symm_apply v)).symm) ≪≫
          (tripleRecut turn left p q r u).iso))
    (fun v => by
      have h := triple_deg_eq (P := P) (k := k) turn left p q r ((diskIdx turn left p q r).symm v)
      simpa [tripleVertexEquiv] using h)
    (fun v₁ v₂ => triple_comm_at turn left p q r
      ((diskIdx turn left p q r).symm v₁) ((diskIdx turn left p q r).symm v₂)
      v₁ v₂ ((diskIdx turn left p q r).apply_symm_apply v₁)
      ((diskIdx turn left p q r).apply_symm_apply v₂))

/-- Alternating-boundary `ThroughTest` pulled back to the plugged R3 disk. -/
def diskThroughTest (turn left p q r : Bool) :
    ThroughTest ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)) :=
  ThroughTest.ofWebRecutEquiv (tripleLayersTest turn left p q r)
    (tripleVertexEquiv turn left p q r)
    (fun v =>
      let u := (diskIdx turn left p q r).symm v
      (FoamCat.WebRecut.identify
        (congrArg _ ((diskIdx turn left p q r).apply_symm_apply v).symm)).then
        (tripleRecut turn left p q r u))

private theorem crossingIdx_symm_test (a : Fin 3) (s : Bool) :
    (crossingIdx (P := P) (k := k) a s).symm (crossingTest a s).index = s := by
  cases s <;> rfl

private theorem tripleLayersIdx_symm_test (turn left p q r : Bool) :
    (tripleLayersIdx (P := P) (k := k) turn left p q r).symm
        (tripleLayersTest turn left p q r).index =
      let (s0, s1, s2) := tripleSigns turn left p q r
      ((s0, s1), s2) := by
  cases turn <;> cases left <;>
    exact Prod.ext (Prod.ext (crossingIdx_symm_test _ _) (crossingIdx_symm_test _ _))
      (crossingIdx_symm_test _ _)

private theorem diskIdx_symm_test (turn left p q r : Bool) :
    (diskIdx (P := P) (k := k) turn left p q r).symm
        (diskThroughTest turn left p q r).index =
      let (p0, p1, p2) := primSigns left p q r
      ((p0, p1), p2) := by
  change (diskIdx (P := P) (k := k) turn left p q r).symm
      ((tripleVertexEquiv turn left p q r).symm (tripleLayersTest turn left p q r).index) = _
  simp only [tripleVertexEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, tripleLayersIdx_symm_test]
  cases turn <;> cases left <;> rfl

private theorem crossDeg_self (s : Bool) : crossDeg s s = 0 := by
  cases s <;> rfl

/-- The tested vertex of `diskThroughTest` when `left = true` is `(leftOriented p q r, ())`. -/
theorem diskThroughTest_index_true (turn p q r : Bool) :
    (diskThroughTest (P := P) (k := k) turn true p q r).index = (leftOriented p q r, ()) := by
  apply (diskIdx (P := P) (k := k) turn true p q r).symm.injective
  rw [diskIdx_symm_test]
  cases p <;> cases q <;> cases r <;> rfl

/-- The tested vertex of `diskThroughTest` when `left = false` is `(rightOriented p q r, ())`. -/
theorem diskThroughTest_index_false (turn p q r : Bool) :
    (diskThroughTest (P := P) (k := k) turn false p q r).index = (rightOriented p q r, ()) := by
  apply (diskIdx (P := P) (k := k) turn false p q r).symm.injective
  rw [diskIdx_symm_test]
  cases p <;> cases q <;> cases r <;> rfl

/-- The triple-box recut isomorphism evaluates to `+1` on `ThroughTest` in both directions. -/
theorem tripleIso_entry (turn left p q r : Bool) :
    let u := diskThroughTest (P := P) (k := k) turn left p q r
    let v := tripleLayersTest (P := P) (k := k) turn left p q r
    u.entry v (tripleIso turn left p q r).hom.f = 1 ∧
      v.entry u (tripleIso turn left p q r).inv.f = 1 := by
  intro u v
  refine ThroughTest.entry_coordinateIso u v (tripleVertexEquiv turn left p q r) _ _ _
    ((tripleVertexEquiv turn left p q r).apply_symm_apply v.index)
    (((FoamCat.WebRecut.identify
        (congrArg _ ((diskIdx turn left p q r).apply_symm_apply u.index).symm)).then
        (tripleRecut turn left p q r ((diskIdx turn left p q r).symm u.index))).then
      (.identify (congrArg _ ((tripleVertexEquiv turn left p q r).apply_symm_apply v.index))))
    ?_
  have hk : tripleKoszul turn left p q r ((diskIdx turn left p q r).symm u.index) = 0 := by
    rw [diskIdx_symm_test]
    cases turn
    · rfl
    · simp [tripleKoszul, crossDeg_self]
  simp only [hk, signedIso_zero, Iso.trans_hom, eqToIso.hom, FoamCat.WebRecut.iso, Category.assoc]

end ExoticS4.Gl2.Tangle.Movie.MM10
