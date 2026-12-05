/-
Small exact checks of the expression evaluator and its conventions (F l.1281–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Morse

/-! # Exact small examples for diagram evaluation -/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace Diagram

/-- A two-crossing example: the tensor order is positive, then negative. -/
def twoCrossings : Diagram P k (Bool ⊕ Bool) :=
  .tensor (.positive FoamCat.twoArcs false true Bool.false_ne_true)
    (.negative FoamCat.twoArcs false true Bool.false_ne_true)

/-- The four cube degrees are `-1, 0, 0, 1`, in lexicographic vertex order. -/
theorem twoCrossings_degrees :
    let K := (twoCrossings (P := P) (k := k)).complex
    (K.deg (false, false), K.deg (false, true), K.deg (true, false), K.deg (true, true)) =
      (-1, 0, 0, 1) := rfl

/-- There are four summands, hence this is the full two-dimensional resolution cube. -/
theorem twoCrossings_vertices :
    Fintype.card (twoCrossings (P := P) (k := k)).complex.X.ι = 4 :=
  show Fintype.card (Bool × Bool) = 4 from by decide

/-- The sign controlling the right-hand differential at the bottom-left vertex is `-1`:
the positive crossing starts in degree `-1`. -/
theorem twoCrossings_koszul_sign :
    ((twoCrossings (P := P) (k := k)).complex.deg (false, false)).negOnePow = -1 :=
  show (-1 : ℤ).negOnePow = -1 from
    (Int.negOnePow_neg 1).trans Int.negOnePow_one

/-- The birth map retains the exact generator matrix on its unique chain component. -/
theorem birthMap_entry {C : Type} (X : FoamCat P k C) :
    ((X.birthMap.f () ()).val) = X.web.birthMat P := rfl

/-- The death map retains the exact generator matrix. -/
theorem deathMap_entry {C : Type} (X : FoamCat P k C) :
    ((X.deathMap.f () ()).val) = X.web.deathMat P := rfl

/-- The saddle map retains the exact generator matrix. -/
theorem saddleMap_entry {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    ((X.saddleMap h).f () ()).val = X.web.saddleMat P a b := rfl

end Diagram

end ExoticS4.Gl2.Tangle
