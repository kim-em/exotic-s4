module

public import ExoticS4.Lib.Movie.R3Placement
public import ExoticS4.Lib.Movie.FramedVocabulary

/-!
# Decorated endpoints of the two uniform R3 height orders

F 1272–1283, ETW 1473–1483. The fixed collar identifies the physical
sheets at the six ends independently of checkerboard orientation. The
three crossing leaves retain the actual overpass and underpass.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie.R3Placement

open Gl2.Tangle MovieTool.R3Input
set_option backward.isDefEq.respectTransparency false

/-- The three checkerboard outgoing slots are top-left, top-right and bottom-middle. -/
def endOrder : (Fin 3 ⊕ Fin 3) ≃ Fin 6 where
  toFun := Sum.elim ![0, 2, 4] ![5, 3, 1]
  invFun := ![.inl 0, .inr 2, .inl 1, .inr 1, .inl 2, .inr 0]
  left_inv := by decide
  right_inv := by decide

/-- Arbitrary blue arrows in the fixed actual checkerboard boundary. -/
def boundary (up : Fin 3 → Bool) : DiagramBoundary (Fin 3) where
  count := 3
  order := endOrder
  out_even := by decide
  in_odd := by decide
  blueIn p := !(boundaryWord up (endOrder p))
  blue_balanced := by decide +revert

/-- The actual sheet hit at each labeled end, using the upper and lower
positions computed in end_positions. -/
def endSheet : Fin 3 ⊕ Fin 3 → Fin 3 := Sum.elim ![2, 0, 1] ![0, 2, 1]

/-- The two crossing words on three parallel blue strands. -/
def word {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
    (left b : Bool) : Diagram P k (Fin 3) :=
  if left then leftSigned b b b else rightSigned b b b

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

theorem crossing_count (left b : Bool) : (word (P := P) (k := k) left b).crossings = 3 := by
  cases left <;> cases b <;> rfl

/-- Top-to-bottom pair order. At negative movie parameter the upper
crossing is at −s and at positive movie parameter it is at s. -/
def pairs (left : Bool) : Fin 3 → Fin 3 × Fin 3 :=
  if left then ![(1, 2), (0, 2), (0, 1)] else ![(0, 1), (0, 2), (1, 2)]

/-- The greater of the two actual depths selects the overpass. -/
def ranked (b : Bool) (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if depth b p.2 < depth b p.1 then p else p.swap

theorem depth_ordered (left b : Bool) (i : Fin 3) :
    depth b (ranked b (pairs left i)).2 < depth b (ranked b (pairs left i)).1 := by
  cases left <;> cases b <;> fin_cases i <;> norm_num [ranked, pairs, depth, Matrix.cons_val]


/-- The full decorated diagrams on each side of a grouped R3 event,
including three separate boundary components and their framing references. -/
def framed (left b : Bool) (reference : Fin 3 → ℤ) :
    FramedDiagram P k (boundary (fun _ => true)) where
  diagram := word left b
  decoration :=
    { components := 3
      boundaryComponent := endSheet
      boundary_shape := by decide
      overComponent := fun i => (ranked b (pairs left (i.cast (crossing_count left b)))).1
      underComponent := fun i => (ranked b (pairs left (i.cast (crossing_count left b)))).2
      correction := reference }

/-- All three crossings are between distinct physical strands. -/
theorem self_writhe (l b : Bool) (ref : Fin 3 → ℤ) (i : Fin 3) :
    (framed (P := P) (k := k) l b ref).decoration.selfWrithe i = 0 := by
  unfold DiagramDecoration.selfWrithe
  apply Finset.sum_eq_zero
  intro j _
  apply DiagramDecoration.crossingContribution_of_mixed
  exact fun h => (depth_ordered l b (j.cast (crossing_count l b))).ne (congrArg (depth b) h.symm)

/-- The full framed diagrams have the same component ledger, in both directions. -/
def transport (l b : Bool) (ref : Fin 3 → ℤ) :
    BlackboardTransport (framed (P := P) (k := k) l b ref) (framed (!l) b ref) where
  component := Equiv.refl _
  boundary _ := rfl
  writhe i := (self_writhe (!l) b ref i).trans (self_writhe l b ref i).symm
  correction _ := rfl

end ExoticS4.Movie.R3Placement
