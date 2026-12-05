/-
Oriented boundary and component framing data for diagrams (F l.582–598, 1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic

/-!
# Decorations on the existing algebraic diagrams

The checkerboard orientation in `Web` is independent of the blue orientation. A boundary
therefore records both the cyclic order of the checkerboard ends and the blue arrows.
The first slot is chosen just after a marked boundary point. Display order is clockwise
in the existing rectangular templates; it is not the induced manifold boundary
orientation. Even slots are checkerboard outgoing ends.

Crossing signs refer to F's **mirrored** movie (l.1273), with exactly the positive/negative
leaves of `Gl2.Tangle.Diagram`. The over/under component assignments below are supplied
decoration data. They do not certify that an arbitrary cut permutation is planar, or
that its smoothing is the oriented smoothing of a geometric crossing.

For each component the recorded framing is self-writhe plus an integer correction.
For an arc this uses a fixed endpoint framing and a fixed reference closure in its
collar. Changing that reference is a comparison obligation, not an implicit equality.
No existence or classification of normal framings is asserted by this bookkeeping.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle

/-- Sign in the mirrored diagram convention of F l.1273, 1281–1282. -/
inductive CrossingSign
  | positive
  | negative
  deriving DecidableEq

namespace CrossingSign

/-- Contribution to writhe; this is unrelated to a quantum shift's sign. -/
def value : CrossingSign → ℤ
  | .positive => 1
  | .negative => -1

/-- A reflection reverses the crossing sign. Blue arrow reversal on both sheets does not. -/
def mirror : CrossingSign → CrossingSign
  | .positive => .negative
  | .negative => .positive

end CrossingSign

/-- A marked cyclic boundary word. `Sum.inl` and `Sum.inr` denote checkerboard
outgoing and incoming ends, respectively; `blueIn` records the independent blue arrows.
An incoming blue arrow points into the diagram disc. -/
structure DiagramBoundary (C : Type) where
  /-- Half the number of physical boundary points. -/
  count : ℕ
  /-- Cyclic order linearized at the marked boundary point. -/
  order : C ⊕ C ≃ Fin (2 * count)
  /-- Checkerboard outgoing ends occupy the even slots. -/
  out_even : ∀ c, (order (Sum.inl c)).val % 2 = 0
  /-- Checkerboard incoming ends occupy the odd slots. -/
  in_odd : ∀ c, (order (Sum.inr c)).val % 2 = 1
  /-- The blue tangent points into the disc exactly when this is true. -/
  blueIn : C ⊕ C → Bool
  /-- A compact oriented tangle has equally many incoming and outgoing blue ends. -/
  blue_balanced : (Finset.univ.filter (fun i => blueIn (order.symm i))).card = count

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*} {C : Type}

namespace Diagram

/-- Signs of actual crossing leaves, indexed in tensor order. Regluing and closing
do not create new crossings. No geometric sign is inferred from the shaded web. -/
def crossingSign {C : Type} : (D : Gl2.Tangle.Diagram P k C) → Fin D.crossings → CrossingSign
  | .flat _, i => Fin.elim0 i
  | .positive _ _ _ _, _ => .positive
  | .negative _ _ _ _, _ => .negative
  | .tensor D E, i => Fin.addCases (crossingSign D) (crossingSign E) i
  | .reglue _ D, i => crossingSign D i
  | .close _ D, i => crossingSign D i

end Diagram

/-- Decorations on an existing expression. Realization must identify these component
labels with the actual components, and these sheets with the actual crossing sheets. -/
structure DiagramDecoration (B : DiagramBoundary C) (D : Gl2.Tangle.Diagram P k C) where
  /-- Includes closed components and components meeting the boundary. -/
  components : ℕ
  /-- Actual component incident to each physical boundary point. -/
  boundaryComponent : C ⊕ C → Fin components
  /-- A component is closed or has exactly one incoming and one outgoing blue end. -/
  boundary_shape : ∀ i, (∀ p, boundaryComponent p ≠ i) ∨
    ∃ a b, B.blueIn a = true ∧ B.blueIn b = false ∧
      ∀ p, boundaryComponent p = i ↔ p = a ∨ p = b
  /-- Component of the over sheet at each crossing leaf. -/
  overComponent : Fin D.crossings → Fin components
  /-- Component of the under sheet at each crossing leaf. -/
  underComponent : Fin D.crossings → Fin components
  /-- Normal framing relative to the blackboard framing and the fixed endpoint collars. -/
  correction : Fin components → ℤ

namespace DiagramDecoration

/-- The signed contribution of one leaf to a component's self-writhe. -/
def crossingContribution {B : DiagramBoundary C} {D : Gl2.Tangle.Diagram P k C}
    (d : DiagramDecoration B D) (i : Fin d.components) (x : Fin D.crossings) : ℤ :=
  if d.overComponent x = i ∧ d.underComponent x = i then
    (Diagram.crossingSign D x).value else 0

/-- Mixed-component crossings contribute zero to this component's self-writhe. -/
def selfWrithe {B : DiagramBoundary C} {D : Gl2.Tangle.Diagram P k C}
    (d : DiagramDecoration B D) (i : Fin d.components) : ℤ :=
  ∑ x : Fin D.crossings, d.crossingContribution i x

/-- A crossing between different components cannot change any component's self-framing. -/
theorem crossingContribution_of_mixed {B : DiagramBoundary C}
    {D : Gl2.Tangle.Diagram P k C} (d : DiagramDecoration B D)
    (i : Fin d.components) (x : Fin D.crossings)
    (h : d.overComponent x ≠ d.underComponent x) : d.crossingContribution i x = 0 := by
  exact ite_eq_right (fun hi => h (hi.1.trans hi.2.symm))

end DiagramDecoration

/-- The algebraic endpoint is the existing `Diagram`; the remaining fields require
independent geometric certificates. A decorated expression is not a realized tangle. -/
structure FramedDiagram (P : Gl2.Pigments R) (k : Type*) (B : DiagramBoundary C) where
  /-- Exact input for the existing complex and movie evaluator. -/
  diagram : Gl2.Tangle.Diagram P k C
  /-- Blue components, crossing incidence and normal framing correction. -/
  decoration : DiagramDecoration B diagram

/-- Numerical bookkeeping on a fixed component labelling. It applies to a link or
to a relative tangle after its endpoint collar reference framings have been fixed. -/
structure FrameLedger (n : ℕ) where
  /-- Blackboard self-writhe. -/
  writhe : Fin n → ℤ
  /-- Integral correction to the blackboard framing. -/
  correction : Fin n → ℤ

namespace FrameLedger

variable {n : ℕ}

/-- Framing number relative to the fixed reference, component by component. -/
def total (f : FrameLedger n) (i : Fin n) : ℤ := f.writhe i + f.correction i

/-- Insert a curl of sign `s` on component `i`, compensating its self-writhe.
This operation changes a presentation of a fixed framing; it is not a full twist. -/
def insertCurl (f : FrameLedger n) (i : Fin n) (s : CrossingSign) : FrameLedger n where
  writhe j := f.writhe j + if j = i then s.value else 0
  correction j := f.correction j - if j = i then s.value else 0

/-- The compensating correction preserves every component's recorded framing. -/
theorem total_insertCurl (f : FrameLedger n) (i : Fin n) (s : CrossingSign) (j : Fin n) :
    (f.insertCurl i s).total j = f.total j := by
  simp [total, insertCurl, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

/-- A genuine change of normal framing, with the underlying projection fixed.
Realizing this integer by a normal-field homotopy is a separate geometric theorem. -/
def twist (f : FrameLedger n) (i : Fin n) (m : ℤ) : FrameLedger n where
  writhe := f.writhe
  correction j := f.correction j + if j = i then m else 0

/-- A twist changes the active framing number by its prescribed integer. -/
theorem total_twist (f : FrameLedger n) (i : Fin n) (m : ℤ) (j : Fin n) :
    (f.twist i m).total j = f.total j + if j = i then m else 0 := by
  simp [total, twist, add_assoc]

end FrameLedger

namespace FramedDiagram

/-- The component framing ledger associated with a decorated expression. -/
def ledger {B : DiagramBoundary C} (D : FramedDiagram P k B) :
    FrameLedger D.decoration.components where
  writhe := D.decoration.selfWrithe
  correction := D.decoration.correction

end FramedDiagram

end ExoticS4.Movie
