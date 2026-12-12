/- The Hom bound of MM10 (ETW Lemma 4.16, l.2137–2142; F l.1201–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Word
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Unit
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalScalar

/-!
# The two sides of MM10 agree up to a unit

Opposite four-strand crossings at the same site cancel, so every word of crossings is invertible
under vertical composition. Its endomorphisms are the multiples of the identity up to homotopy,
and the two sides of MM10 differ by a unique unit.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM10
open CategoryTheory MovieTool Equiv ExoticS4.Movie.ExceptionalQuadruple ReferenceWord

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Three parallel strands beside the fourth strand have no differential. -/
theorem placed_strands_d (turn : Bool) (i j) :
    (place (P := P) (k := k) turn (.flat ReidemeisterThree.strands)).complex.d i j = 0 := by
  change (FoamCat.reindex (diskCuts turn).toEmbedding).map
    (FoamCat.tensor.map 0 _ + FoamCat.tensor.map _ 0) = 0
  rw [Pairing.map_zero_left, Pairing.map_zero_right, add_zero, Functor.map_zero]

/-- Three parallel strands beside the fourth strand are four parallel strands. -/
def strandsRecut (turn : Bool) :
    CubeRecut (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Fin 4))).complex
      (place turn (.flat ReidemeisterThree.strands)).complex where
  vertex := (Equiv.prodPUnit Unit).symm
  term _ := (diskBeside turn 1 1 0 (one_compatible turn)).recut
  degree _ := rfl
  edge _ _ := Limits.zero_comp.trans
    ((congrArg (_ ≫ ·) (placed_strands_d turn _ _)).trans Limits.comp_zero).symm

/-- Opposite three-strand crossings cancel. -/
def localCancel (isFirst positive : Bool) :
    Cx.HEquiv (ReidemeisterThree.stack (localCrossing (P := P) (k := k) isFirst positive)
      (localCrossing isFirst (!positive))).complex
      (Diagram.flat (ReidemeisterThree.strands (P := P) (k := k))).complex :=
  match isFirst with
  | true => (ReidemeisterThree.StackInverse.crossing true positive).right
  | false => (ReidemeisterThree.StackInverse.crossing false positive).right

/-- Remove a pair of cancelling crossings from a box. -/
def placedCancel (turn isFirst positive : Bool) :
    Cx.HEquiv (place turn (ReidemeisterThree.stack
      (localCrossing (P := P) (k := k) isFirst positive)
      (localCrossing isFirst (!positive)))).complex
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Fin 4))).complex :=
  (placeHEquiv turn (E := .flat ReidemeisterThree.strands) (localCancel isFirst positive)).trans
    (.ofIso (strandsRecut turn).iso.symm)

/-- Opposite four-strand crossings in an upright box cancel. -/
def uprightCancel (isFirst positive : Bool) :
    Cx.HEquiv (Vertical.stack even
      (Placed.crossing (P := P) (k := k) (diskSite false isFirst) positive)
      (Placed.crossing (diskSite false isFirst) (!positive))).complex
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Fin 4))).complex :=
  (Cx.HEquiv.ofIso (stackIso even (layer false isFirst positive)
      (layer false isFirst (!positive)) ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack_even _ _).symm) ≪≫
      (placeUpright _ _).symm)).trans (placedCancel false isFirst positive)

/-- Opposite four-strand crossings in a turned box cancel. -/
def turnedCancel (isFirst positive : Bool) :
    Cx.HEquiv (Vertical.stack even
      (Placed.crossing (P := P) (k := k) (diskSite true isFirst) (!positive))
      (Placed.crossing (diskSite true isFirst) positive)).complex
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Fin 4))).complex :=
  (Cx.HEquiv.ofIso (stackIso even (layer true isFirst (!positive))
      (layer true isFirst positive) ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack_even _ _).symm) ≪≫
      (placeTurned _ _).symm)).trans (placedCancel true isFirst positive)

/-- Opposite four-strand crossings at the same site are inverse (F l.1272–1283). -/
def crossingInverse (a : Fin 3) (positive : Bool) : Vertical.StackInverse even
    (Placed.crossing (P := P) (k := k) a positive) (Placed.crossing a (!positive)) :=
  match a, positive with
  | 0, true => ⟨uprightCancel true true, uprightCancel true false⟩
  | 0, false => ⟨uprightCancel true false, uprightCancel true true⟩
  | 1, true => ⟨uprightCancel false true, uprightCancel false false⟩
  | 1, false => ⟨uprightCancel false false, uprightCancel false true⟩
  | 2, true => ⟨turnedCancel true false, turnedCancel true true⟩
  | 2, false => ⟨turnedCancel true true, turnedCancel true false⟩

/-- The opposite crossings in the opposite order. -/
def inverseWord : List Signed → Diagram P k (Fin 4)
  | [] => .flat Vertical.strands
  | x :: w => Vertical.stack even (inverseWord w) (Placed.crossing x.1 (!x.2))

/-- Every word of crossings is invertible. -/
def wordInverse : (w : List Signed) →
    Vertical.StackInverse even (word (P := P) (k := k) w) (inverseWord w)
  | [] => ⟨.ofIso (Vertical.unitAbove even (.flat Vertical.strands)).iso.symm,
      .ofIso (Vertical.unitAbove even (.flat Vertical.strands)).iso.symm⟩
  | x :: w => (crossingInverse x.1 x.2).stack even (wordInverse w)

/-- The two sides of MM10 are homotopic up to a unique unit of the coefficient ring
(ETW Lemma 4.16, l.2137–2142). -/
theorem positive_homotopic_negative (hinj : Function.Injective (algebraMap k R)) :
    ∃! u : kˣ, Cx.Homotopic (positiveSide (P := P) (k := k)).hom
      (Cx.smulMap (u : k) negativeSide.hom) :=
  ((wordInverse (letters (still true 4))).simple even hinj).existsUnique_unit rfl negativeSide
    positiveSide

end ExoticS4.Gl2.Tangle.Movie.MM10
