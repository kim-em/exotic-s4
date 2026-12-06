module

public import ExoticS4.Lib.Gl2.Tangle.Movie.R3PlacedBlocks
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurComparison

/-!
# Cut maps for the grouped MM6 reference

F lines 599–601, 1272–1283 and ETW Lemma 4.12 (lines 1900–1924).
Use the order of factors in the grouped sweep reading of the line,
parabola and test strand. The common four-crossing word is
`1+ 2- 1- 2-`. In one reading the uniform R3 replaces its last
three factors and the parallel R2 removes its first two. In the other
reading the mixed R3 replaces its first three and the R2 removes its
last two. In both readings the remaining factors are `2- 1-`.

Each map below uses the displayed one-hole presentation. To compose maps
across two cuts requires a chain cylinder comparing their two presentations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Movie.MM6

open CategoryTheory ReidemeisterThree ReidemeisterDiagram
open MovieTool.R3Input MovieTool.R3Placement

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- A fixed negative crossing at the back of the mixed R3 disk, or the
fixed positive crossing at the front of the negative R3 disk. -/
def tripleExterior (mixed : Bool) : DiagramContext P k (Fin 3) (Fin 3) :=
  .close stackingBoundary (.reglue (Equiv.sumComm _ _)
    (if mixed then .left .hole (second false) else .right (first true) .hole))

/-- The two crossings left after either R2 removal, in the sweep order. -/
def survivingPair : Diagram P k (Fin 3) := stack (second false) (first false)

/-- The two outgoing ends of the parallel bigon are the upper outer
column and the lower middle column. Retain the unused outer strand. -/
def pairBoundary (front : Bool) : Fin 3 ↪ Bool ⊕ Unit :=
  ⟨if front then ![.inl false, .inr (), .inl true]
    else ![.inr (), .inl false, .inl true], by decide +revert⟩

/-- Place the bigon beside the straight third strand. The incoming swap
takes the R2 matching to the straight two-strand convention of the braid. -/
def pairDisk (front : Bool) : DiagramContext P k Bool (Fin 3) :=
  let wire : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl _⟩, 0⟩
  .close (pairBoundary front) (.left (.reglue (Equiv.swap false true) .hole) (.flat wire))

/-- The surviving pair sits below the first-site removal and above the
second-site removal. These are two different four-crossing cut complexes. -/
def pairExterior (front : Bool) : DiagramContext P k Bool (Fin 3) :=
  .close stackingBoundary (.reglue (Equiv.sumComm _ _)
    (if front then .left (pairDisk true) survivingPair else .right survivingPair (pairDisk false)))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- At each of the three exposed outgoing ends the recut flat R2
matching really is a through strand, for both bigon sites. -/
theorem matching_through (front : Bool) (i : Fin 3) :
    let D := ((pairDisk (P := P) (k := k) front).plug r2Strands).complex
    let W := (D.X.X ((), ())).web
    W.next (W.out i) = W.out i := by
  have hb (b : Bool) : ((FoamCat.swapArcs (P := P) (k := k)).web.reglue
      (Equiv.swap false true)).next b = b :=
    (Web.reglue_next_out (FoamCat.swapArcs (P := P) (k := k)).web
      (Equiv.swap false true) b).trans (by cases b <;> rfl)
  cases front <;> fin_cases i <;> first | rfl | exact congrArg Sum.inl (hb _)

/-- The explicit parallel Gaussian projection and inclusion at either four-crossing cut. -/
def pairEquiv (front : Bool) :
    let H := pairExterior (P := P) (k := k) front
    Cx.HEquiv (H.plug parallelBigon).complex (H.plug r2Strands).complex :=
  (pairExterior front).mapHEquiv FoamCat.RII.Parallel.equiv

/-- Both R2 cuts retain the exact matching-side identity, including
the two other crossings. -/
theorem pair_insert_remove (front : Bool) :
    (pairEquiv (P := P) (k := k) front).inv ≫ (pairEquiv front).hom = 𝟙 _ := by
  let H := pairExterior (P := P) (k := k) front
  exact (H.map_comp (X := r2Strands) (Y := parallelBigon) (Z := r2Strands) _ _).symm.trans
    ((congrArg (H.map (X := r2Strands) (Y := r2Strands))
      FoamCat.RII.Parallel.inclusion_projection).trans (H.map_id _))

/-- The other side of the tangency uses the actual +-- mixed Gaussian
map at the front and leaves the last negative crossing fixed. The inverse
gives the opposite time direction on the same four-crossing cut. -/
def mixedStep :
    let H := tripleExterior (P := P) (k := k) true
    Cx.HEquiv (H.plug (leftSigned true false false)).complex
      (H.plug (rightSigned true false false)).complex :=
  (tripleExterior true).mapHEquiv (mixedEquiv true false)

/-- Physical forward time on the uniform side starts on 212 and goes
to 121, at the back of the four-crossing expression. -/
def negativeStep :
    let H := tripleExterior (P := P) (k := k) false
    Cx.HEquiv (H.plug (rightSigned false false false)).complex
      (H.plug (leftSigned false false false)).complex :=
  ((tripleExterior false).mapHEquiv (braidEquiv false)).symm

/-- In the actual uniform four-crossing cut, both directions give the
product cylinder at every matching choice of the front crossing resolution. -/
theorem negative_blocks (s : Spectators (tripleExterior (P := P) (k := k) false)) :
    let H := tripleExterior (P := P) (k := k) false
    let l := vertex (X := leftSigned false false false) H (leftOriented false false false) s
    let r := vertex (X := rightSigned false false false) H (rightOriented false false false) s
    ProductBlock (negativeStep.hom.f r l) ∧ ProductBlock (negativeStep.inv.f l r) :=
  (uniform_blocks false _ s).symm

end ExoticS4.Gl2.Tangle.Movie.MM6
