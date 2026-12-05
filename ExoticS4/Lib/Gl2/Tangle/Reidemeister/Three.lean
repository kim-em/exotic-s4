/-
Three-strand braid diagrams for Reidemeister III (paper F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Diagram

/-!
# The braid form of Reidemeister III

Around the outer rectangle list the six ends as top 1, top 2, top 3, bottom 3, bottom 2,
bottom 1. The checkerboard outgoing ends are top 1, top 3 and bottom 2, labelled `0,1,2`.
The incoming ends with these labels are bottom 1, bottom 3 and top 2. Thus the three straight
strands have `next = 1`. The other smoothing at the first crossing is `swap 0 2`; at the
second crossing it is `swap 1 2`. These are the two planar cup-cap matchings.

When stacking upper and lower rectangles, interchange their incoming labels and retain
outgoing ends `upper 0`, `upper 1`, `lower 2`. This is crucial: retaining all three outgoing
ends of one factor would use the wrong checkerboard boundary convention. The two words
are `σ₁σ₂σ₁` and `σ₂σ₁σ₂`, with one fixed parenthesization. Both uniform signs are included.

Only the homotopy-equivalence statements below are scaffolding. The diagrams and complexes
are definitions, and small finite checks verify their sizes, degrees and local smoothings.
No normalized forward/inverse R3 matrices have been constructed here, and none is selected
from these admitted existence statements. Mixed-sign variants and geometric realization of
the cut-permutation presentation remain separate obligations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace ReidemeisterThree

/-- Three parallel strands in the displayed checkerboard boundary convention. -/
def strands : FoamCat P k (Fin 3) :=
  ⟨Fin 3, ⟨1, Function.Embedding.refl (Fin 3)⟩, 0⟩

/-- The cup-cap smoothing on strands 1 and 2. -/
def firstTurnback : FoamCat P k (Fin 3) :=
  ⟨Fin 3, ⟨swap 0 2, Function.Embedding.refl (Fin 3)⟩, 0⟩

/-- The cup-cap smoothing on strands 2 and 3. -/
def secondTurnback : FoamCat P k (Fin 3) :=
  ⟨Fin 3, ⟨swap 1 2, Function.Embedding.refl (Fin 3)⟩, 0⟩

/-- The first braid crossing, positive for `true` and negative for `false`. -/
def first (positive : Bool) : Diagram P k (Fin 3) :=
  bif positive then .positive firstTurnback (0 : Fin 3) (2 : Fin 3)
    (show (0 : Fin 3) ≠ 2 from by decide)
  else .negative strands (0 : Fin 3) (2 : Fin 3) (show (0 : Fin 3) ≠ 2 from by decide)

/-- The second braid crossing, with the same sign convention. -/
def second (positive : Bool) : Diagram P k (Fin 3) :=
  bif positive then .positive secondTurnback (1 : Fin 3) (2 : Fin 3)
    (show (1 : Fin 3) ≠ 2 from by decide)
  else .negative strands (1 : Fin 3) (2 : Fin 3) (show (1 : Fin 3) ≠ 2 from by decide)

/-- Retain the upper top outgoing ends and the lower bottom outgoing end. -/
def stackingBoundary : Fin 3 ↪ Fin 3 ⊕ Fin 3 :=
  ⟨fun i => if i = 2 then Sum.inr i else Sum.inl i, by decide⟩

/-- Vertical composition of three-strand diagrams. -/
def stack (upper lower : Diagram P k (Fin 3)) : Diagram P k (Fin 3) :=
  Diagram.compose (Equiv.sumComm (Fin 3) (Fin 3)) stackingBoundary upper lower

/-- Left braid word `σ₁σ₂σ₁`, or its all-negative version. -/
def left (positive : Bool) : Diagram P k (Fin 3) :=
  stack (stack (first positive) (second positive)) (first positive)

/-- Right braid word `σ₂σ₁σ₂`, or its all-negative version. -/
def right (positive : Bool) : Diagram P k (Fin 3) :=
  stack (stack (second positive) (first positive)) (second positive)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The positive first crossing really has the straight oriented smoothing. -/
theorem first_oriented_smoothing :
    ((firstTurnback (P := P) (k := k)).surgery (0 : Fin 3) (2 : Fin 3)).web.next = 1 :=
  show (swap (0 : Fin 3) 2 * swap (0 : Fin 3) 2 : Perm (Fin 3)) = 1 from by decide

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The positive second crossing has the same straight oriented smoothing. -/
theorem second_oriented_smoothing :
    ((secondTurnback (P := P) (k := k)).surgery (1 : Fin 3) (2 : Fin 3)).web.next = 1 :=
  show (swap (1 : Fin 3) 2 * swap (1 : Fin 3) 2 : Perm (Fin 3)) = 1 from by decide

/-- The retained labels agree with the physical top/bottom convention. -/
theorem stackingBoundary_values :
    (stackingBoundary 0, stackingBoundary 1, stackingBoundary 2) =
      (Sum.inl 0, Sum.inl 1, Sum.inr 2) := rfl

/-- Each side has all eight vertices of the three-dimensional cube. -/
theorem cube_sizes (positive : Bool) :
    (Fintype.card (left (P := P) (k := k) positive).complex.X.ι,
      Fintype.card (right (P := P) (k := k) positive).complex.X.ι) = (8, 8) :=
  match positive with
  | false => show (Fintype.card ((Bool × Bool) × Bool),
      Fintype.card ((Bool × Bool) × Bool)) = (8, 8) from by decide
  | true => show (Fintype.card ((Bool × Bool) × Bool),
      Fintype.card ((Bool × Bool) × Bool)) = (8, 8) from by decide

/-- The positive all-oriented vertex is in homological degree zero (F l.1281). -/
theorem positive_oriented_degrees :
    ((left (P := P) (k := k) true).complex.deg ((true, true), true),
      (right (P := P) (k := k) true).complex.deg ((true, true), true)) = (0, 0) := rfl

/-- The negative all-oriented vertex is also in homological degree zero. -/
theorem negative_oriented_degrees :
    ((left (P := P) (k := k) false).complex.deg ((false, false), false),
      (right (P := P) (k := k) false).complex.deg ((false, false), false)) = (0, 0) := rfl

/-- The unshifted braid R3 relation, with either uniform sign, in the framed normalization
of F l.1272–1283. Scaffold only: explicit normalized maps are still required. -/
theorem reidemeisterThree (positive : Bool) :
    Nonempty (Cx.HEquiv (left (P := P) (k := k) positive).complex (right positive).complex) := by
  sorry

end ReidemeisterThree

end ExoticS4.Gl2.Tangle
