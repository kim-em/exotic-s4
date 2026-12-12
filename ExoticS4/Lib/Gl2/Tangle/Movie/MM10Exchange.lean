/- Exchanging the distant crossings of MM10 (ETW Lemma 4.16, l.2137–2142; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CrossingBeside
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalDistant

/-!
# Exchange of distant crossings on four strands

The crossings on the first two and on the last two of four strands can be stacked in either
order. Each is a two-strand crossing beside two parallel strands.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM10
open CategoryTheory MovieTool Equiv ExoticS4.Movie.ExceptionalQuadruple ReferenceWord

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The outgoing ends of the even cuts lie at the top. -/
def even {n : ℕ} (c : Fin n) : Bool := decide (c.val % 2 = 0)

/-- Split four strands into two pairs. -/
def pairs : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm

/-- The two-strand web whose surgery is the other smoothing. -/
def pairWeb (positive : Bool) : FoamCat P k (Fin 2) :=
  ⟨Fin 2, ⟨if positive then swap 0 1 else 1, Function.Embedding.refl _⟩, 0⟩

/-- The crossing of two strands. -/
def pairCrossing (positive : Bool) : Diagram P k (Fin 2) :=
  if positive then .positive (pairWeb true) (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
  else .negative (pairWeb false) (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one

/-- The four-strand stack is the vertical composition for alternating ends. -/
theorem placed_stack (D E : Diagram P k (Fin 4)) :
    Placed.stack D E = Vertical.stack (Sum.elim even even ∘ pairs) D E := by
  unfold Placed.stack Vertical.stack
  congr 1
  ext c
  fin_cases c <;> rfl

/-- The web of the crossing on the first two strands. -/
def leftBeside (positive : Bool) (n : ℤ) : FoamCat.Beside
    ((Placed.smoothing (P := P) (k := k) (if positive then swap 0 1 else 1)).shiftBy n)
    ((pairWeb positive).shiftBy n) (Vertical.strands (C := Fin 2)) pairs where
  arcs := pairs
  web := by
    refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
    · cases positive <;> rcases x with x | x <;> fin_cases x <;> rfl
    · fin_cases c <;> rfl
  shift := (add_zero _).symm

/-- The web of the crossing on the last two strands. -/
def rightBeside (positive : Bool) (n : ℤ) : FoamCat.Beside
    ((Placed.smoothing (P := P) (k := k) (if positive then swap 2 3 else 1)).shiftBy n)
    (Vertical.strands (C := Fin 2)) ((pairWeb positive).shiftBy n) pairs where
  arcs := pairs
  web := by
    refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
    · cases positive <;> rcases x with x | x <;> fin_cases x <;> rfl
    · fin_cases c <;> rfl
  shift := (zero_add _).symm

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The arcs at the first crossing are distinct. -/
theorem left_ne : (0 : Fin 4) ≠ 1 := by decide

/-- The arcs at the last crossing are distinct. -/
theorem right_ne : (2 : Fin 4) ≠ 3 := by decide

/-- The crossing on the first two strands is a crossing beside two parallel strands. -/
def leftCrossing (positive : Bool) :
    (Placed.crossing (P := P) (k := k) 0 positive).complex ≅
      (Diagram.close pairs.toEmbedding
        ((pairCrossing positive).tensor (.flat Vertical.strands))).complex :=
  match positive with
  | true => ((leftBeside true (-1)).crossingLeft (a := (0 : Fin 4)) (b := (1 : Fin 4))
      (c := (0 : Fin 2)) (d := (1 : Fin 2)) rfl rfl left_ne Fin.zero_ne_one (-1)).iso
  | false => ((leftBeside false 0).crossingLeft (a := (0 : Fin 4)) (b := (1 : Fin 4))
      (c := (0 : Fin 2)) (d := (1 : Fin 2)) rfl rfl left_ne Fin.zero_ne_one 0).iso

/-- The crossing on the last two strands is a crossing beside two parallel strands. -/
def rightCrossing (positive : Bool) :
    (Placed.crossing (P := P) (k := k) 2 positive).complex ≅
      (Diagram.close pairs.toEmbedding
        (Diagram.tensor (.flat Vertical.strands) (pairCrossing positive))).complex :=
  match positive with
  | true => ((rightBeside true (-1)).crossingRight (a := (2 : Fin 4)) (b := (3 : Fin 4))
      (c := (0 : Fin 2)) (d := (1 : Fin 2)) rfl rfl right_ne Fin.zero_ne_one (-1)).iso
  | false => ((rightBeside false 0).crossingRight (a := (2 : Fin 4)) (b := (3 : Fin 4))
      (c := (0 : Fin 2)) (d := (1 : Fin 2)) rfl rfl right_ne Fin.zero_ne_one 0).iso

/-- Vertical composition preserves isomorphisms of complexes. -/
def stackIso {C : Type} (s : C → Bool) {D D' E E' : Diagram P k C} (e : D.complex ≅ D'.complex)
    (f : E.complex ≅ E'.complex) :
    (Vertical.stack s D E).complex ≅ (Vertical.stack s D' E').complex :=
  (Cx.map (FoamCat.reindex (Vertical.boundary s))).mapIso
    ((Cx.map (FoamCat.reglue (sumComm C C))).mapIso (Vertical.tensorIso e f))

/-- The crossings on the first two and on the last two strands commute (ETW l.2137–2142). -/
def exchangeIso (p q : Bool) :
    (Placed.stack (Placed.crossing (P := P) (k := k) 0 p) (Placed.crossing 2 q)).complex ≅
      (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex :=
  eqToIso (congrArg Diagram.complex (placed_stack _ _)) ≪≫
    stackIso _ (leftCrossing p) (rightCrossing q) ≪≫
    (Vertical.reindexRecut (Sum.elim even even) pairs _ _).iso ≪≫
    (Cx.map (FoamCat.reindex pairs.toEmbedding)).mapIso
      (Vertical.distant even even (pairCrossing p) (pairCrossing q)) ≪≫
    (Vertical.reindexRecut (Sum.elim even even) pairs
      (Diagram.tensor (.flat Vertical.strands) (pairCrossing q))
      ((pairCrossing p).tensor (.flat Vertical.strands))).iso.symm ≪≫
    (stackIso _ (rightCrossing q) (leftCrossing p)).symm ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack _ _)).symm

end ExoticS4.Gl2.Tangle.Movie.MM10
