/- Words of four-strand crossings in MM10 (ETW Lemma 4.16, l.2137–2142). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Disk
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10MixedCuts

/-!
# The R3 steps of MM10 between words of crossings

A word of signed crossings is the stack of its layers. The complex of a concatenation is
isomorphic to the stack of the two complexes. Every R3 step of MM10 then becomes a homotopy
equivalence between two words, and neighbouring crossings at distant sites can be exchanged
anywhere in a word.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM10
open CategoryTheory MovieTool Equiv ExoticS4.Movie.ExceptionalQuadruple ReferenceWord
  ReidemeisterThree MovieTool.R3Input MovieTool.R3Placement

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- A signed crossing at one of the three sites. -/
abbrev Signed := Fin 3 × Bool

/-- The stack of the layers of a word, from top to bottom. -/
def word : List Signed → Diagram P k (Fin 4)
  | [] => .flat Vertical.strands
  | x :: w => Vertical.stack even (Placed.crossing x.1 x.2) (word w)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Stacking preserves homotopy equivalences. -/
def stackHEquiv {D D' E E' : Diagram P k (Fin 4)} (e : Cx.HEquiv D.complex D'.complex)
    (f : Cx.HEquiv E.complex E'.complex) :
    Cx.HEquiv (Vertical.stack even D E).complex (Vertical.stack even D' E').complex :=
  FoamCat.composeHEquiv (sumComm (Fin 4) (Fin 4)) (Vertical.boundary even) e f

/-- The complex of a concatenation is the stack of the two complexes. -/
def wordAppend : (v w : List Signed) →
    ((word (P := P) (k := k) (v ++ w)).complex ≅ (Vertical.stack even (word v) (word w)).complex)
  | [], w => (Vertical.unitAbove even (word w)).iso
  | x :: v, w => stackIso even (Iso.refl _) (wordAppend v w) ≪≫
      (Vertical.assoc even (Placed.crossing x.1 x.2) (word v) (word w)).iso.symm

/-- A word with one letter. -/
def wordSingle (x : Signed) :
    (word (P := P) (k := k) [x]).complex ≅ (Placed.crossing x.1 x.2).complex :=
  (Vertical.unitBelow even (Placed.crossing x.1 x.2)).iso.symm

/-- A map between subwords extends to the whole words. -/
def insertHEquiv (u v : List Signed) {a b : List Signed}
    (e : Cx.HEquiv (word (P := P) (k := k) a).complex (word b).complex) :
    Cx.HEquiv (word (P := P) (k := k) (u ++ (a ++ v))).complex (word (u ++ (b ++ v))).complex :=
  let f (c : List Signed) : Cx.HEquiv (word (P := P) (k := k) (u ++ (c ++ v))).complex
      (Vertical.stack even (word u) (Vertical.stack even (word c) (word v))).complex :=
    .ofIso (wordAppend u (c ++ v) ≪≫ stackIso even (Iso.refl _) (wordAppend c v))
  (f a).trans ((stackHEquiv (.refl _) (stackHEquiv e (.refl _))).trans (f b).symm)

/-- Exchange two neighbouring crossings at distant sites. -/
def exchangeWord (p q : Bool) :
    (word (P := P) (k := k) [(0, p), (2, q)]).complex ≅ (word [(2, q), (0, p)]).complex :=
  stackIso even (Iso.refl _) (wordSingle (2, q)) ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack_even _ _).symm) ≪≫ exchangeIso p q ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack_even _ _)) ≪≫
    (stackIso even (Iso.refl _) (wordSingle (0, p))).symm

/-- A three-letter word as a left-associated stack. -/
def wordTriple (x y z : Signed) : (word (P := P) (k := k) [x, y, z]).complex ≅
    (Placed.stack (Placed.stack (Placed.crossing x.1 x.2) (Placed.crossing y.1 y.2))
      (Placed.crossing z.1 z.2)).complex :=
  stackIso even (Iso.refl _) (stackIso even (Iso.refl _) (wordSingle z)) ≪≫
    (Vertical.assoc even (Placed.crossing x.1 x.2) (Placed.crossing y.1 y.2)
      (Placed.crossing z.1 z.2)).iso.symm ≪≫
    eqToIso (by rw [placed_stack_even, placed_stack_even])

/-- Placing a diagram beside the fourth strand preserves homotopy equivalences. -/
def placeHEquiv (turn : Bool) {D E : Diagram P k (Fin 3)} (e : Cx.HEquiv D.complex E.complex) :
    Cx.HEquiv (place turn D).complex (place turn E).complex :=
  (FoamCat.tensor.tensorHEquiv e (.refl (Diagram.flat Vertical.strands).complex)).map
    (FoamCat.reindex (diskCuts turn).toEmbedding)

/-- Stacking two four-strand diagrams preserves isomorphisms. -/
def placedStackIso {D D' E E' : Diagram P k (Fin 4)} (e : D.complex ≅ D'.complex)
    (f : E.complex ≅ E'.complex) :
    (Placed.stack D E).complex ≅ (Placed.stack D' E').complex :=
  eqToIso (congrArg Diagram.complex (placed_stack_even D E)) ≪≫ stackIso even e f ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack_even D' E').symm)

/-- The four-strand letter of a local crossing. -/
def letter (turn isFirst positive : Bool) : Signed := (diskSite turn isFirst, positive)

/-- The word of an upright box. -/
def uprightBox (a b c p q r : Bool) :
    (word (P := P) (k := k) [letter false a p, letter false b q, letter false c r]).complex ≅
      (place false (ReidemeisterThree.stack (ReidemeisterThree.stack (localCrossing a p)
        (localCrossing b q)) (localCrossing c r))).complex :=
  wordTriple _ _ _ ≪≫ placedStackIso (placedStackIso (layer false a p) (layer false b q) ≪≫
    (placeUpright _ _).symm) (layer false c r) ≪≫ (placeUpright _ _).symm

/-- The word of a turned box, with the layers in the opposite order. -/
def turnedBox (a b c p q r : Bool) :
    (word (P := P) (k := k) [letter true c r, letter true b q, letter true a p]).complex ≅
      (place true (ReidemeisterThree.stack (ReidemeisterThree.stack (localCrossing a p)
        (localCrossing b q)) (localCrossing c r))).complex :=
  stackIso even (layer true c r) (stackIso even (layer true b q)
      (wordSingle (letter true a p) ≪≫ layer true a p)) ≪≫
    eqToIso (by rw [placed_stack_even]) ≪≫
    placedStackIso (Iso.refl _) (eqToIso (congrArg Diagram.complex
      (placed_stack_even (place true (localCrossing b q)) (place true (localCrossing a p))).symm) ≪≫
        (placeTurned (localCrossing a p) (localCrossing b q)).symm) ≪≫
    (placeTurned _ _).symm

/-- The word `121` in a box of either orientation. -/
def leftBox (turn p q r : Bool) :
    (word (P := P) (k := k) (placedWord turn true (p, q, r))).complex ≅
      (place turn (leftSigned p q r)).complex :=
  match turn with
  | false => uprightBox true false true p q r
  | true => turnedBox true false true p q r

/-- The word `212` in a box of either orientation. -/
def rightBox (turn p q r : Bool) :
    (word (P := P) (k := k) (placedWord turn false (p, q, r))).complex ≅
      (place turn (rightSigned p q r)).complex :=
  match turn with
  | false => uprightBox false true false r q p
  | true => turnedBox false true false r q p

/-- The R3 equivalence for the signs of the box omitting the sheet `i`. -/
def primitive (i : Fin 4) : Cx.HEquiv
    (leftSigned (P := P) (k := k) (signs i).1 (signs i).2.1 (signs i).2.2).complex
    (rightSigned (signs i).1 (signs i).2.1 (signs i).2.2).complex :=
  match i with
  | 0 => mixedPrimitive true true
  | 1 => braidEquiv false
  | 2 => mixedPrimitive true false
  | 3 => mixedPrimitive true false

/-- The R3 equivalence between the words of a placed box. -/
def boxStep (turn : Bool) (i : Fin 4) : Cx.HEquiv
    (word (P := P) (k := k) (placedWord turn true (signs i))).complex
    (word (placedWord turn false (signs i))).complex :=
  (Cx.HEquiv.ofIso (leftBox turn _ _ _)).trans ((placeHEquiv turn (primitive i)).trans
    (.ofIso (rightBox turn _ _ _).symm))

/-- The R3 equivalence in the direction of the movie. -/
def boxEvent (turn left : Bool) (i : Fin 4) : Cx.HEquiv
    (word (P := P) (k := k) (placedWord turn left (signs i))).complex
    (word (placedWord turn (!left) (signs i))).complex :=
  match left with
  | true => boxStep turn i
  | false => (boxStep turn i).symm

/-- The signed letters of a list of layers. -/
def letters (w : List Layer) : List Signed := w.map fun x => (x.1, positiveSign x.2)

/-- The layers before an R3 step. -/
theorem before_letters (side : Bool) (step : Fin 4) : letters (before side step) =
    letters (above side step) ++ (placedWord (turned side step) (startsLeft step)
      (signs (omitted side step)) ++ letters (below side step)) := by
  decide +revert

/-- The layers after an R3 step. -/
theorem after_letters (side : Bool) (step : Fin 4) : letters (after side step) =
    letters (above side step) ++ (placedWord (turned side step) (!(startsLeft step))
      (signs (omitted side step)) ++ letters (below side step)) := by
  decide +revert

/-- Equal words have equal complexes. -/
def wordCongr {v w : List Signed} (h : v = w) :
    (word (P := P) (k := k) v).complex ≅ (word w).complex :=
  eqToIso (congrArg (fun u => (word u).complex) h)

/-- An R3 step of either side of MM10. -/
def r3Step (side : Bool) (step : Fin 4) : Cx.HEquiv
    (word (P := P) (k := k) (letters (before side step))).complex
    (word (letters (after side step))).complex :=
  (Cx.HEquiv.ofIso (wordCongr (before_letters side step))).trans
    ((insertHEquiv _ _ (boxEvent _ _ _)).trans (.ofIso (wordCongr (after_letters side step)).symm))

/-- Exchange the distant crossings after `u` in a word. -/
def exchangeStep (u v : List Signed) (p q : Bool) {a b : List Signed}
    (ha : a = u ++ ([(0, p), (2, q)] ++ v)) (hb : b = u ++ ([(2, q), (0, p)] ++ v)) :
    Cx.HEquiv (word (P := P) (k := k) a).complex (word b).complex :=
  (Cx.HEquiv.ofIso (wordCongr ha)).trans
    ((insertHEquiv u v (.ofIso (exchangeWord p q))).trans (.ofIso (wordCongr hb).symm))

/-- The word of a measured still. -/
def stillWord (side : Bool) (j : Fin 5) : Diagram P k (Fin 4) := word (letters (still side j))

/-- Add a crossing below a word. -/
def wordSnoc {w : List Signed} {D : Diagram P k (Fin 4)} (e : (word w).complex ≅ D.complex)
    (x : Signed) : (word (P := P) (k := k) (w ++ [x])).complex ≅
      (Placed.stack D (Placed.crossing x.1 x.2)).complex :=
  wordAppend w [x] ≪≫ stackIso even e (wordSingle x) ≪≫
    eqToIso (congrArg Diagram.complex (placed_stack_even _ _).symm)

/-- A six-letter word is isomorphic to the left-associated stack of its crossings. -/
def sixIso (a : Fin 6 → Fin 3) (b : Fin 6 → Bool) :
    (word (P := P) (k := k) ((((([(a 0, b 0)] ++ [(a 1, b 1)]) ++ [(a 2, b 2)]) ++ [(a 3, b 3)]) ++
      [(a 4, b 4)]) ++ [(a 5, b 5)])).complex ≅ (Placed.sixLayers a b).complex :=
  wordSnoc (wordSnoc (wordSnoc (wordSnoc (wordSnoc (wordSingle (a 0, b 0)) (a 1, b 1))
    (a 2, b 2)) (a 3, b 3)) (a 4, b 4)) (a 5, b 5)

/-- The letters of a still are its measured sites and signs. -/
theorem still_letters (side : Bool) (j : Fin 5) :
    let a := Placed.site side (physicalStage side j)
    let b := positiveSign ∘ Placed.label side (physicalStage side j)
    letters (still side j) = ((((([(a 0, b 0)] ++ [(a 1, b 1)]) ++ [(a 2, b 2)]) ++
      [(a 3, b 3)]) ++ [(a 4, b 4)]) ++ [(a 5, b 5)]) := by
  decide +revert

/-- The word of a still is isomorphic to the placed reference diagram at the same time. -/
def stillIso (side : Bool) (j : Fin 5) : (stillWord (P := P) (k := k) side j).complex ≅
    (Placed.diagram side (physicalStage side j)).complex :=
  wordCongr (still_letters side j) ≪≫
    sixIso (Placed.site side (physicalStage side j))
      (positiveSign ∘ Placed.label side (physicalStage side j))

/-- The exchange between a still and the layers before the next R3 step. -/
def beforeStep (side : Bool) (step : Fin 4) : Cx.HEquiv
    (stillWord (P := P) (k := k) side step.castSucc).complex
    (word (letters (before side step))).complex :=
  match side, step with
  | true, 0 => exchangeStep [(0, true), (2, false), (1, false)] [(1, false)] false true
      (by decide) (by decide)
  | true, 1 => .refl _
  | true, 2 => .refl _
  | true, 3 => .refl _
  | false, 0 => .refl _
  | false, 1 => .refl _
  | false, 2 => exchangeStep [(2, false), (1, false)] [(1, true), (2, true)] false false
      (by decide) (by decide)
  | false, 3 => .refl _

/-- The exchange between the layers after an R3 step and the next still. -/
def afterStep (side : Bool) (step : Fin 4) : Cx.HEquiv
    (word (P := P) (k := k) (letters (after side step))).complex
    (stillWord side step.succ).complex :=
  match side, step with
  | true, 0 => .refl _
  | true, 1 => (exchangeStep [(0, true), (1, true)] [(1, false), (0, false)] false false
      (by decide) (by decide)).symm
  | true, 2 => .refl _
  | true, 3 => .refl _
  | false, 0 => .refl _
  | false, 1 => .refl _
  | false, 2 => .refl _
  | false, 3 => (exchangeStep [(1, false)] [(1, false), (0, false), (2, true)] true false
      (by decide) (by decide)).symm

/-- The movie between two consecutive stills. -/
def band (side : Bool) (step : Fin 4) : Cx.HEquiv
    (stillWord (P := P) (k := k) side step.castSucc).complex (stillWord side step.succ).complex :=
  (beforeStep side step).trans ((r3Step side step).trans (afterStep side step))

/-- The four R3 steps of one side, with their exchanges. -/
def bands (side : Bool) : Cx.HEquiv (stillWord (P := P) (k := k) side 0).complex
    (stillWord side 4).complex :=
  (band side 0).trans ((band side 1).trans ((band side 2).trans (band side 3)))

/-- The first side of MM10. -/
def positiveSide : Cx.HEquiv (stillWord (P := P) (k := k) true 0).complex
    (stillWord true 4).complex := bands true

/-- The second side of MM10, with the exchanges at the common ends (ETW l.2137–2142). -/
def negativeSide : Cx.HEquiv (stillWord (P := P) (k := k) true 0).complex
    (stillWord true 4).complex :=
  (exchangeStep [] [(1, false), (0, false), (2, true), (1, false)] true false
      (by decide) (by decide)).trans ((bands false).trans
    (exchangeStep [(1, false), (0, true), (2, false), (1, false)] [] false true
      (by decide) (by decide)))

end ExoticS4.Gl2.Tangle.Movie.MM10
