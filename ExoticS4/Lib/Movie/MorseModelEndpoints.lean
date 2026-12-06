/-
Frozen diagram endpoints for elementary framed Morse clips (F l.582–598, 1272–1283).
-/
module

public import ExoticS4.Lib.Movie.FramedVocabulary
public import ExoticS4.Lib.Movie.MorseModel
public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse

/-! The empty and round endpoints and the two matchings of the four-port saddle. -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel

open Gl2.Tangle

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- A closed endpoint has no boundary ports. -/
def closedBoundary : DiagramBoundary Empty where
  count := 0
  order := Equiv.equivOfIsEmpty (Empty ⊕ Empty) (Fin 0)
  out_even c := nomatch c
  in_odd c := nomatch c
  blueIn := Sum.elim Empty.elim Empty.elim
  blue_balanced := rfl

/-- The flat empty or one-circle endpoint, with zero blackboard correction and
the raw quantum shift specified by the foam constructor. -/
def closedFlat (X : FoamCat P k Empty) (components : ℕ) :
    FramedDiagram P k closedBoundary :=
  ⟨.flat X,
    { components
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun p => nomatch p)
      overComponent := Fin.elim0
      underComponent := Fin.elim0
      correction := fun _ => 0 }⟩

/-- The empty cup or cap endpoint. -/
def emptyDiagram (n : ℤ) : FramedDiagram P k closedBoundary :=
  closedFlat (MovieTool.BentMorse.empty n) 0

/-- The round endpoint with the actual circle presentation of `Morse`. -/
def roundDiagram (n shift : ℤ) : FramedDiagram P k closedBoundary :=
  closedFlat ((MovieTool.BentMorse.empty n).withCircle shift) 1

/-- Actual frozen birth with its decorated endpoints. -/
def birth (n : ℤ) :
    Morse (emptyDiagram (P := P) (k := k) n).diagram (roundDiagram n (-1)).diagram :=
  .birth (MovieTool.BentMorse.empty n)

/-- Actual frozen death with its decorated endpoints. -/
def death (n : ℤ) :
    Morse (roundDiagram (P := P) (k := k) n 1).diagram (emptyDiagram n).diagram :=
  .death (MovieTool.BentMorse.empty n)

/-- Port order is (+x,-y,-x,+y). The blue tangent is inward on both
(x)-sides and outward on both (y)-sides for the ordered normal `(s-xy,z)`. -/
def saddleBoundary : DiagramBoundary (Fin 2) where
  count := 2
  order := (finSumFinEquiv.trans (Equiv.swap 1 2)).trans (Equiv.swap 1 3)
  out_even := by decide
  in_odd := by decide
  blueIn := Sum.elim (fun _ => true) (fun _ => false)
  blue_balanced := by decide

/-- The lower saddle joins opposite signs; the upper saddle joins equal signs.
The two components are indexed by their (x)-ports. -/
def saddlePairing (upper : Bool) : Equiv.Perm (Fin 2) :=
  if upper then Equiv.refl _ else Equiv.swap 0 1

/-- Both matchings use the two actual arcs cut at every junction. -/
def saddleObject (upper : Bool) (n : ℤ) : FoamCat P k (Fin 2) :=
  ⟨Fin 2, ⟨saddlePairing upper, Function.Embedding.refl _⟩, n⟩

/-- The two decorated saddle endpoints have the same physical port order,
arrows and reference collar frames. -/
def saddleDiagram (upper : Bool) (n : ℤ) : FramedDiagram P k saddleBoundary :=
  ⟨.flat (saddleObject upper n),
    { components := 2
      boundaryComponent := Sum.elim id (saddlePairing upper)
      boundary_shape := fun i =>
        Or.inr ⟨Sum.inl i, Sum.inr ((saddlePairing upper).symm i), rfl, rfl,
          fun p => by cases p <;> simp [← Equiv.eq_symm_apply]⟩
      overComponent := Fin.elim0
      underComponent := Fin.elim0
      correction := fun _ => 0 }⟩

/-- In these port coordinates the upper endpoint is precisely the existing
surgery of the two lower arcs with its shift. -/
theorem saddle_surgery (n : ℤ) :
    (saddleObject (P := P) (k := k) false n).surgery (0 : Fin 2) (1 : Fin 2) =
      saddleObject true (n + 1) := by
  simp only [FoamCat.surgery, saddleObject, saddlePairing, Bool.false_eq_true,
    ↓dreduceIte, Fin.isValue, Web.surgery, ↓reduceIte, FoamCat.mk.injEq, heq_eq_eq,
    Web.mk.injEq, and_true, true_and]
  exact Equiv.swap_swap _ _

/-- Actual frozen saddle with the two specified port matchings. -/
def saddle (n : ℤ) :
    Morse (saddleDiagram (P := P) (k := k) false n).diagram (saddleDiagram true (n + 1)).diagram :=
  Eq.ndrec (motive := fun Y => Morse (Diagram.flat (saddleObject false n)) (Diagram.flat Y))
    (.saddle (saddleObject false n) (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide))
    (saddle_surgery n)

/-- Independently specified local geometry indexed by the exact decorated
endpoints and the frozen Morse event. -/
inductive Core : {C : Type} → {B : DiagramBoundary C} →
    {D E : FramedDiagram P k B} → Morse D.diagram E.diagram → Type
  | cup (n : ℤ) :
      Core (D := emptyDiagram n) (E := roundDiagram n (-1)) (birth n)
  | cap (n : ℤ) :
      Core (D := roundDiagram n 1) (E := emptyDiagram n) (death n)
  | band (n : ℤ) :
      Core (D := saddleDiagram false n) (E := saddleDiagram true (n + 1)) (saddle n)

namespace Core

variable {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
  {m : Morse D.diagram E.diagram}

/-- Read the local trace of the named event, with the actual port square
for the saddle and the untruncated spatial plane for the round models. -/
def trace (core : Core m) (a b : ℝ) : SurfaceData Ambient :=
  match core with
  | .cup _ => MorseModel.trace .birth Set.univ a b
  | .cap _ => MorseModel.trace .death Set.univ a b
  | .band _ => MorseModel.trace .saddle (Set.Icc ((-1 : ℝ), -1) (1, 1)) a b

/-- The full germs of leaves cut from the same exact elementary trace paste
at their shared regular end. -/
theorem pastes (core : Core m) {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    SurfaceData.Pastes (core.trace a b) (core.trace a t) (core.trace t b) := by
  cases core <;> exact pastes_trace _ _ hat htb

end Core

end ExoticS4.Movie.MorseModel
