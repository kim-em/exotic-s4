/-
Morse chain maps in the shaded foam model (paper F, l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Diagram

/-!
# Elementary Morse maps

Births and deaths have foam degree `-1` and saddles degree `1` (F l.1279–1280). They are
degree-zero arrows after the displayed quantum shift. These are actual matrices of foams,
not maps selected from an existence theorem. `DiagramContext.map` inserts them into an
exterior with any number of crossings. Matching the shifts at successive events is the
responsibility of the movie presentation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

namespace Cx

variable {A : Type*} [Category A] [Preadditive A]

/-- Lift an arrow to complexes concentrated in the same degree. -/
def singleMap {X Y : A} (f : X ⟶ Y) (n : ℤ) : single X n ⟶ single Y n where
  f _ _ := f
  deg _ _ _ := (add_zero n).symm
  comm := (Limits.zero_comp (C := Mat_ A)).trans Limits.comp_zero.symm

end Cx

variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace FoamCat

/-- Add a circle and apply the specified total shift. -/
def withCircle (X : FoamCat P k C) (n : ℤ) : FoamCat P k C :=
  ⟨Option X.E, X.web.addCircle, X.shift + n⟩

/-- The birth matrix, with quantum shift `-1`, hence F's `q`. -/
def birth (X : FoamCat P k C) : X ⟶ X.withCircle (-1) :=
  homMk (X.web.birthMat P) ((IsFoam.birth X.web).of_eq (by
    change (-1 : ℤ) = X.shift + (-1) - X.shift
    ring))

/-- The death matrix, with quantum shift difference `-1`, hence F's `q`. -/
def death (X : FoamCat P k C) : X.withCircle 1 ⟶ X :=
  homMk (X.web.deathMat P) ((IsFoam.death X.web).of_eq (by
    change (-1 : ℤ) = X.shift - (X.shift + 1)
    ring))

/-- Birth as a chain map. -/
def birthMap (X : FoamCat P k C) :
    (Diagram.flat X).complex ⟶ (Diagram.flat (X.withCircle (-1))).complex :=
  Cx.singleMap X.birth 0

/-- Death as a chain map. -/
def deathMap (X : FoamCat P k C) :
    (Diagram.flat (X.withCircle 1)).complex ⟶ (Diagram.flat X).complex :=
  Cx.singleMap X.death 0

/-- Saddle as a chain map. -/
def saddleMap (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (Diagram.flat X).complex ⟶ (Diagram.flat (X.surgery a b)).complex :=
  Cx.singleMap (X.saddle h) 0

end FoamCat

/-- A Morse event at a crossingless input. The ambient context may contain crossings. -/
inductive Morse : {C : Type} → Diagram P k C → Diagram P k C → Type _
  | birth {C : Type} (X : FoamCat P k C) : Morse (.flat X) (.flat (X.withCircle (-1)))
  | death {C : Type} (X : FoamCat P k C) : Morse (.flat (X.withCircle 1)) (.flat X)
  | saddle {C : Type} (X : FoamCat P k C) (a b : X.E) (h : a ≠ b) :
      Morse (.flat X) (.flat (X.surgery a b))

namespace Morse

/-- Evaluation of the elementary event by its explicit foam matrix. -/
def map {X Y : Diagram P k C} : Morse X Y → (X.complex ⟶ Y.complex)
  | .birth X => X.birthMap
  | .death X => X.deathMap
  | .saddle X _ _ h => X.saddleMap h

end Morse

end ExoticS4.Gl2.Tangle
