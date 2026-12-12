/- The four-crossing cuts between the R3 and R2 steps of MM6 (F l.599–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6PairRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackAssoc

/-!
# From the R3 targets to the R2 sources of MM6

In ETW Lemma 4.12 (l.1900–1924) the mixed R3 step ends at `2- 1- 2+ 2-` and the uniform step
at `1+ 1- 2- 1-`. Reassociating these words and recutting the adjacent pair of opposite
crossings to the parallel bigon gives the complexes on which `pairEquiv` acts.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.Movie.MM6
open CategoryTheory ReidemeisterThree MovieTool ReidemeisterDiagram
open MovieTool.R3Input

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The surviving pair below the first-site bigon, or above the second-site bigon. -/
def survivingExterior (front : Bool) : DiagramContext P k (Fin 3) (Fin 3) :=
  .close stackingBoundary (.reglue (Equiv.sumComm _ _)
    (if front then .left .hole survivingPair else .right survivingPair .hole))

/-- The recut of the second pair `2+ 2-` after the mixed R3 step. -/
def mixedCut : Recut
    ((tripleExterior (P := P) (k := k) true).plug (rightSigned true false false))
    ((pairExterior false).plug parallelBigon) :=
  (Recut.cube (stackAssoc survivingPair (second true) (second false))).then
    (Recut.inContext (survivingExterior false) (Recut.cube (pairRecut false)).reverse)

/-- Move the last three crossings of `1+ 1- 2- 1-` to the right parenthesization. -/
def uniformInner : Recut
    ((tripleExterior (P := P) (k := k) false).plug (leftSigned false false false))
    (stack (first true) (stack (first false) survivingPair)) :=
  Recut.inContext (tripleExterior false)
    (Recut.cube (stackAssoc (first false) (second false) (first false)))

/-- The recut of the first pair `1+ 1-` after the uniform R3 step. -/
def uniformCut : Recut
    ((tripleExterior (P := P) (k := k) false).plug (leftSigned false false false))
    ((pairExterior true).plug parallelBigon) :=
  (uniformInner.then
    (Recut.cube (stackAssoc (first true) (first false) survivingPair)).reverse).then
    (Recut.inContext (survivingExterior true) (Recut.cube (pairRecut true)).reverse)

/-- The mixed side of MM6: the mixed R3 step followed by removal of `2+ 2-`. -/
def mixedSide : Cx.HEquiv (sourceDiagram (P := P) (k := k) true).complex
    ((pairExterior false).plug r2Strands).complex :=
  (mixedStep.trans (Cx.HEquiv.ofIso mixedCut.iso)).trans (pairEquiv false)

/-- The uniform side of MM6: the uniform R3 step followed by removal of `1+ 1-`. -/
def uniformSide : Cx.HEquiv (sourceDiagram (P := P) (k := k) false).complex
    ((pairExterior true).plug r2Strands).complex :=
  (negativeStep.trans (Cx.HEquiv.ofIso uniformCut.iso)).trans (pairEquiv true)

end ExoticS4.Gl2.Tangle.Movie.MM6
