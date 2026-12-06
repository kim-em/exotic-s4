/- Inverse-word cancellation in a presented exterior (F l.1257–1262, 1346–1350). -/
module

public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidHom

/-!
# Cancellation of a braid word against its reflected reading

The reflected reading reverses the crossing order and inverts each sign.
In that reading the innermost pair is adjacent, so the word induction uses
only local RII clips and their signed recuts. For exterior diagrams that
use other readings, a comparison to this reading is additional data.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

/-- A signed crossing letter records the braid site and its sign
(F l.1257–1262, 1348–1350). -/
abbrev BraidLetter (I : Type) := I × Bool

namespace BraidLetter

variable {I : Type}

/-- The inverse letter crosses at the same site with the opposite sign
(F l.1257–1262, 1348–1350). -/
def inverse (a : BraidLetter I) : BraidLetter I := (a.1, !a.2)

/-- Reflect a word by reading its inverse crossings in reverse order
(F l.1348–1350). -/
def inverseWord (w : List (BraidLetter I)) : List (BraidLetter I) :=
  w.reverse.map inverse

@[simp] theorem inverseWord_nil : inverseWord ([] : List (BraidLetter I)) = [] := rfl

@[simp] theorem inverseWord_cons (a : BraidLetter I) (w : List (BraidLetter I)) :
    inverseWord (a :: w) = inverseWord w ++ [a.inverse] := by
  simp [inverseWord]

end BraidLetter

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {P : Pigments R} {C I : Type}

/-- Diagram readings of words in one exterior. The two local recuts expose
an adjacent inverse pair as a placed RII clip and put its two surviving strands
back in the reading of the shorter word. They cover either sign order, with
the orientation of the two strands selected at the site (F l.1257–1262,
1346–1350). -/
structure BraidWordReading (P : Pigments R) (k I C : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- The actual diagram expression for the word in the exterior. -/
  diagram : List (BraidLetter I) → Diagram P k C
  /-- The RII site, with the prefix and suffix in its exterior. -/
  site : List (BraidLetter I) → BraidLetter I → List (BraidLetter I) →
    DiagramContext P k Bool C
  /-- Whether the two blue strands at this site are parallel. -/
  parallel : List (BraidLetter I) → BraidLetter I → Bool
  /-- The recut to the RII source, retaining compatibility with the signed cube. -/
  exposePair (u : List (BraidLetter I)) (a : BraidLetter I) (v : List (BraidLetter I)) :
    MovieTool.Recut (diagram (u ++ a :: a.inverse :: v))
      ((site u a v).plug (if parallel u a then ReidemeisterDiagram.parallelBigon
        else ReidemeisterDiagram.antiparallelBigon))
  /-- The recut from the two surviving strands to the shorter diagram. -/
  removePair (u : List (BraidLetter I)) (a : BraidLetter I) (v : List (BraidLetter I)) :
    MovieTool.Recut ((site u a v).plug ReidemeisterDiagram.r2Strands) (diagram (u ++ v))

namespace BraidWordReading

variable (B : BraidWordReading P k I C)

/-- Evaluate one adjacent inverse pair with its actual recuts and local RII map
(F l.1257–1262, 1348–1350). -/
def cancelPair (u : List (BraidLetter I)) (a : BraidLetter I) (v : List (BraidLetter I)) :
    BraidReduction (B.diagram (u ++ a :: a.inverse :: v)) (B.diagram (u ++ v)) :=
  .recut (B.exposePair u a v) <|
    .cancelPair (B.site u a v) (B.parallel u a) <|
    .recut (B.removePair u a v) (.nil _)

/-- Cancel the interior reflected word, preserving arbitrary words before and
after it. The induction first removes the inner word and then the outer pair
exposed by that removal (F l.1257–1262, 1346–1350). -/
def cancelInside (w u v : List (BraidLetter I)) :
    BraidReduction (B.diagram (u ++ w ++ BraidLetter.inverseWord w ++ v))
      (B.diagram (u ++ v)) :=
  match w with
  | [] => by simpa using BraidReduction.nil (B.diagram (u ++ v))
  | a :: w =>
      let outer : BraidReduction (B.diagram ((u ++ [a]) ++ a.inverse :: v))
          (B.diagram (u ++ v)) := by simpa [List.append_assoc] using B.cancelPair u a v
      by simpa [List.append_assoc] using
        (cancelInside w (u ++ [a]) (a.inverse :: v)).append outer

/-- Cancel the full exterior word followed by its inverse reading
(F l.1257–1262, 1346–1350). -/
def cancelDouble (w : List (BraidLetter I)) :
    BraidReduction (B.diagram (w ++ BraidLetter.inverseWord w)) (B.diagram []) := by
  simpa using B.cancelInside w [] []

variable (B' : BraidWordReading P k I C)

/-- A doubled exterior on each endpoint has an all-quantum Hom retraction
onto the corresponding crossingless diagrams (F l.1346–1350). -/
def homRetractDouble (w : List (BraidLetter I))
    (hB : (B.diagram []).crossings = 0) (hB' : (B'.diagram []).crossings = 0) :
    GComplex.DeformationRetract
      (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
        (B'.diagram (w ++ BraidLetter.inverseWord w)).complex)
      (FoamCat.homComplex (B.diagram []).complex (B'.diagram []).complex) :=
  (B.cancelDouble w).homRetract (B'.cancelDouble w) hB hB'

end BraidWordReading
end ExoticS4.Gl2.Tangle
