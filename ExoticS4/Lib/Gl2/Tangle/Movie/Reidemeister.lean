/-
Concrete Reidemeister movie events in the framed convention (paper F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.CurlMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ParallelMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Three
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurComparison
public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic

/-!
# Explicit Reidemeister movie events

The four R1 and four R2 events use the actual chain maps of `CurlMaps`,
`TwoMaps` and `ParallelMaps`, with no map-valued parameter.
The positive curl removes to shift `1` (F's `q⁻¹`) and the negative curl to shift `-1`.
Both strand-side insertion/removal clips are exact identities; both curl-side round trips
are identities up to explicit cap/cup homotopies, also in every presented exterior.
The antiparallel R2 matching-side round trip is also an exact identity. All six signed braid
R3 cases use the explicit Gaussian maps, with both inverse homotopies.

The labels refer to F's mirrored-movie convention (l.1273, 1281–1282). The cut-permutation
syntax does not itself encode oriented blue crossings, writhe, or normal framings. Geometric
realization and comparison with the ETW normalization remain obligations. The bent, rotated
and blue-orientation R3 variants and the complete Carter–Saito movie comparisons remain separate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace ReidemeisterDiagram

/-- Positive framing curl, with the circle as oriented smoothing (F l.1281–1282). -/
def positiveCurl : Diagram P k Unit :=
  .close FoamCat.curlEmb (.positive FoamCat.swapArcs false true Bool.false_ne_true)

/-- Negative framing curl, with the same oriented smoothing. -/
def negativeCurl : Diagram P k Unit :=
  .close FoamCat.curlEmb (.negative FoamCat.twoArcs false true Bool.false_ne_true)

/-- The strand remaining after positive curl removal. -/
def positiveStrand : Diagram P k Unit := .flat (FoamCat.curlStrand.shiftBy 1)

/-- The strand remaining after negative curl removal. -/
def negativeStrand : Diagram P k Unit := .flat (FoamCat.curlStrand.shiftBy (-1))

/-- The antiparallel RII bigon, in the existing signed cube convention. -/
def antiparallelBigon : Diagram P k Bool :=
  Diagram.compose FoamCat.bigonPerm FoamCat.bigonEmb
    (.positive FoamCat.twoArcs false true Bool.false_ne_true)
    (.negative FoamCat.twoArcs false true Bool.false_ne_true)

/-- The parallel RII bigon, with both crossing smoothings exchanged. -/
def parallelBigon : Diagram P k Bool :=
  Diagram.compose FoamCat.bigonPerm FoamCat.bigonEmb
    (.positive FoamCat.swapArcs false true Bool.false_ne_true)
    (.negative FoamCat.swapArcs false true Bool.false_ne_true)

/-- The exchanged matching remaining after RII removal. -/
def r2Strands : Diagram P k Bool := .flat FoamCat.swapArcs

/-- The mixed signed left braid in the shared Gaussian presentation (F l.1272–1283). -/
def mixedR3Left (p q : Bool) : Diagram P k (Fin 3) :=
  ReidemeisterThree.signedWord true p q (!p)

/-- The other mixed braid carries the reversed outer signs (F l.1272–1283). -/
def mixedR3Right (p q : Bool) : Diagram P k (Fin 3) :=
  ReidemeisterThree.signedWord false (!p) q (!!p)

/-- The antiparallel bigon has exactly four resolutions. -/
theorem antiparallel_cube_size :
    Fintype.card (antiparallelBigon (P := P) (k := k)).complex.X.ι = 4 :=
  show Fintype.card (Bool × Bool) = 4 from by decide

/-- The surviving RII matching and the crossingless target both lie in degree zero. -/
theorem antiparallel_survivor_degrees :
    ((antiparallelBigon (P := P) (k := k)).complex.deg (false, true),
      (r2Strands (P := P) (k := k)).complex.deg ()) = (0, 0) := rfl

/-- The surviving parallel matching lies in homological degree zero. -/
theorem parallel_survivor_degrees :
    ((parallelBigon (P := P) (k := k)).complex.deg (true, false),
      (r2Strands (P := P) (k := k)).complex.deg ()) = (0, 0) := rfl

/-- Both curl expressions evaluate to the existing two-vertex crossing cubes. -/
theorem cube_sizes :
    (Fintype.card (positiveCurl (P := P) (k := k)).complex.X.ι,
      Fintype.card (negativeCurl (P := P) (k := k)).complex.X.ι) = (2, 2) :=
  show (Fintype.card Bool, Fintype.card Bool) = (2, 2) from by decide

/-- The retained components have homological degree zero, including both framed shifts. -/
theorem survivor_degrees :
    ((positiveCurl (P := P) (k := k)).complex.deg true,
      (negativeCurl (P := P) (k := k)).complex.deg false,
      (positiveStrand (P := P) (k := k)).complex.deg (),
      (negativeStrand (P := P) (k := k)).complex.deg ()) = (0, 0, 0, 0) := rfl

end ReidemeisterDiagram

open ReidemeisterDiagram

/-- Concrete local events: four R1, four R2 and both directions of all six signed braid R3s. -/
inductive ReidemeisterEvent : {C : Type} → Diagram P k C → Diagram P k C → Type
  | r1PositiveRemove : ReidemeisterEvent positiveCurl positiveStrand
  | r1PositiveInsert : ReidemeisterEvent positiveStrand positiveCurl
  | r1NegativeRemove : ReidemeisterEvent negativeCurl negativeStrand
  | r1NegativeInsert : ReidemeisterEvent negativeStrand negativeCurl
  | r2AntiparallelRemove : ReidemeisterEvent antiparallelBigon r2Strands
  | r2AntiparallelInsert : ReidemeisterEvent r2Strands antiparallelBigon
  | r2ParallelRemove : ReidemeisterEvent parallelBigon r2Strands
  | r2ParallelInsert : ReidemeisterEvent r2Strands parallelBigon
  | r3NegativeForward : ReidemeisterEvent (ReidemeisterThree.left false)
      (ReidemeisterThree.right false)
  | r3NegativeBackward : ReidemeisterEvent (ReidemeisterThree.right false)
      (ReidemeisterThree.left false)
  | r3PositiveForward : ReidemeisterEvent (ReidemeisterThree.left true)
      (ReidemeisterThree.right true)
  | r3PositiveBackward : ReidemeisterEvent (ReidemeisterThree.right true)
      (ReidemeisterThree.left true)
  | r3MixedForward (p q : Bool) : ReidemeisterEvent (mixedR3Left p q) (mixedR3Right p q)
  | r3MixedBackward (p q : Bool) : ReidemeisterEvent (mixedR3Right p q) (mixedR3Left p q)

namespace ReidemeisterEvent

/-- Evaluate the event using the named explicit chain maps, never an existence witness. -/
def map {C : Type} {D E : Diagram P k C} : ReidemeisterEvent D E → (D.complex ⟶ E.complex)
  | .r1PositiveRemove => FoamCat.positiveCurlProjection
  | .r1PositiveInsert => FoamCat.positiveCurlInclusion
  | .r1NegativeRemove => FoamCat.negativeCurlProjection
  | .r1NegativeInsert => FoamCat.negativeCurlInclusion
  | .r2AntiparallelRemove => FoamCat.RII.antiparallelProjection
  | .r2AntiparallelInsert => FoamCat.RII.antiparallelInclusion
  | .r2ParallelRemove => FoamCat.RII.Parallel.projection
  | .r2ParallelInsert => FoamCat.RII.Parallel.inclusion
  | .r3NegativeForward => ReidemeisterThree.negativeHom
  | .r3NegativeBackward => ReidemeisterThree.negativeInv
  | .r3PositiveForward => ReidemeisterThree.positiveHom
  | .r3PositiveBackward => ReidemeisterThree.positiveInv
  | .r3MixedForward p q => (ReidemeisterThree.mixedEquiv p q).hom
  | .r3MixedBackward p q => (ReidemeisterThree.mixedEquiv p q).inv

/-- The actual positive-curl insertion followed by removal. -/
def positiveRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) positiveStrand
    positiveStrand := .then (.event .r1PositiveInsert) (.event .r1PositiveRemove)

/-- The actual negative-curl insertion followed by removal. -/
def negativeRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) negativeStrand
    negativeStrand := .then (.event .r1NegativeInsert) (.event .r1NegativeRemove)

/-- Positive strand-side cancellation holds exactly, with coefficient +1. -/
theorem map_positiveRoundTrip :
    (positiveRoundTrip (P := P) (k := k)).map map = 𝟙 positiveStrand.complex :=
  FoamCat.positiveCurlInclusion_projection

/-- Negative strand-side cancellation also holds exactly, with coefficient +1. -/
theorem map_negativeRoundTrip :
    (negativeRoundTrip (P := P) (k := k)).map map = 𝟙 negativeStrand.complex :=
  FoamCat.negativeCurlInclusion_projection

/-- The proved positive local cancellation extends through every presented exterior. -/
theorem positiveRoundTrip_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic (H.map ((positiveRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity positiveStrand).map map)) :=
  H.map_homotopic (.of_eq map_positiveRoundTrip)

/-- The proved negative local cancellation extends through every presented exterior. -/
theorem negativeRoundTrip_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic (H.map ((negativeRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity negativeStrand).map map)) :=
  H.map_homotopic (.of_eq map_negativeRoundTrip)

/-- Positive curl removal followed by insertion, at the actual curl endpoints (F l.1282). -/
def positiveCurlRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) positiveCurl
    positiveCurl := .then (.event .r1PositiveRemove) (.event .r1PositiveInsert)

/-- Negative curl removal followed by insertion, at the actual curl endpoints (F l.1282). -/
def negativeCurlRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) negativeCurl
    negativeCurl := .then (.event .r1NegativeRemove) (.event .r1NegativeInsert)

/-- The positive curl-side round trip is the identity up to the explicit cap homotopy. -/
theorem map_positiveCurlRoundTrip :
    Cx.Homotopic ((positiveCurlRoundTrip (P := P) (k := k)).map map)
      (𝟙 positiveCurl.complex) := FoamCat.positiveCurl_hom_inv

/-- The negative curl-side round trip is the identity up to the explicit cup homotopy. -/
theorem map_negativeCurlRoundTrip :
    Cx.Homotopic ((negativeCurlRoundTrip (P := P) (k := k)).map map)
      (𝟙 negativeCurl.complex) := FoamCat.negativeCurl_hom_inv

/-- The positive curl-side homotopy extends through every presented exterior. -/
theorem positiveCurlRoundTrip_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic (H.map ((positiveCurlRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity positiveCurl).map map)) :=
  H.map_homotopic map_positiveCurlRoundTrip

/-- The negative curl-side homotopy extends through every presented exterior. -/
theorem negativeCurlRoundTrip_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic (H.map ((negativeCurlRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity negativeCurl).map map)) :=
  H.map_homotopic map_negativeCurlRoundTrip

/-- The actual antiparallel RII insertion followed by removal. -/
def antiparallelRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands
    r2Strands := .then (.event .r2AntiparallelInsert) (.event .r2AntiparallelRemove)

/-- Antiparallel RII cancellation is exactly the matching identity, with coefficient +1. -/
theorem map_antiparallelRoundTrip :
    (antiparallelRoundTrip (P := P) (k := k)).map map = 𝟙 r2Strands.complex :=
  FoamCat.RII.antiparallelInclusion_projection

/-- The exact local RII cancellation extends through every presented exterior. -/
theorem antiparallelRoundTrip_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic (H.map ((antiparallelRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity r2Strands).map map)) :=
  H.map_homotopic (.of_eq map_antiparallelRoundTrip)

/-- The actual parallel RII insertion followed by removal. -/
def parallelRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) r2Strands
    r2Strands := .then (.event .r2ParallelInsert) (.event .r2ParallelRemove)

/-- Parallel RII cancellation is exactly the matching identity, with coefficient +1. -/
theorem map_parallelRoundTrip :
    (parallelRoundTrip (P := P) (k := k)).map map = 𝟙 r2Strands.complex :=
  FoamCat.RII.Parallel.inclusion_projection

/-- Exact parallel RII cancellation extends through every presented exterior. -/
theorem parallelRoundTrip_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic (H.map ((parallelRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity r2Strands).map map)) :=
  H.map_homotopic (.of_eq map_parallelRoundTrip)

/-- Parallel RII removal followed by insertion at the actual bigon endpoints. -/
def parallelBigonRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k)) parallelBigon
    parallelBigon := .then (.event .r2ParallelRemove) (.event .r2ParallelInsert)

/-- The parallel bigon-side round trip is the identity up to the explicit contraction. -/
theorem map_parallelBigonRoundTrip :
    Cx.Homotopic ((parallelBigonRoundTrip (P := P) (k := k)).map map)
      (𝟙 parallelBigon.complex) := FoamCat.RII.Parallel.projection_inclusion

/-- The parallel bigon-side homotopy extends through every presented exterior. -/
theorem parallelBigonRoundTrip_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic (H.map ((parallelBigonRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity parallelBigon).map map)) :=
  H.map_homotopic map_parallelBigonRoundTrip

/-- Forward then backward on the left negative braid (F l.1272–1283). -/
def negativeR3LeftRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k))
    (ReidemeisterThree.left false) (ReidemeisterThree.left false) :=
  .then (.event .r3NegativeForward) (.event .r3NegativeBackward)

/-- Backward then forward on the right negative braid (F l.1272–1283). -/
def negativeR3RightRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k))
    (ReidemeisterThree.right false) (ReidemeisterThree.right false) :=
  .then (.event .r3NegativeBackward) (.event .r3NegativeForward)

/-- The actual left negative R3 round trip is homotopic to its stationary movie. -/
theorem map_negativeR3LeftRoundTrip :
    Cx.Homotopic ((negativeR3LeftRoundTrip (P := P) (k := k)).map map)
      (𝟙 (ReidemeisterThree.left false).complex) := ReidemeisterThree.negative_hom_inv

/-- The actual right negative R3 round trip uses the other explicit homotopy. -/
theorem map_negativeR3RightRoundTrip :
    Cx.Homotopic ((negativeR3RightRoundTrip (P := P) (k := k)).map map)
      (𝟙 (ReidemeisterThree.right false).complex) := ReidemeisterThree.negative_inv_hom

/-- The left negative R3 inverse homotopy remains valid in every presented exterior. -/
theorem negativeR3LeftRoundTrip_inContext {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((negativeR3LeftRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity (ReidemeisterThree.left false)).map map)) :=
  H.map_homotopic map_negativeR3LeftRoundTrip

/-- The right negative R3 inverse homotopy also extends through every exterior. -/
theorem negativeR3RightRoundTrip_inContext {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((negativeR3RightRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity (ReidemeisterThree.right false)).map map)) :=
  H.map_homotopic map_negativeR3RightRoundTrip
/-- Forward then backward on the left positive braid (F l.1272–1283). -/
def positiveR3LeftRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k))
    (ReidemeisterThree.left true) (ReidemeisterThree.left true) :=
  .then (.event .r3PositiveForward) (.event .r3PositiveBackward)

/-- Backward then forward on the right positive braid (F l.1272–1283). -/
def positiveR3RightRoundTrip : Movie (ReidemeisterEvent (P := P) (k := k))
    (ReidemeisterThree.right true) (ReidemeisterThree.right true) :=
  .then (.event .r3PositiveBackward) (.event .r3PositiveForward)

/-- The actual left positive R3 round trip is homotopic to its stationary movie. -/
theorem map_positiveR3LeftRoundTrip :
    Cx.Homotopic ((positiveR3LeftRoundTrip (P := P) (k := k)).map map)
      (𝟙 (ReidemeisterThree.left true).complex) := ReidemeisterThree.positive_hom_inv

/-- The actual right positive R3 round trip uses the other explicit homotopy. -/
theorem map_positiveR3RightRoundTrip :
    Cx.Homotopic ((positiveR3RightRoundTrip (P := P) (k := k)).map map)
      (𝟙 (ReidemeisterThree.right true).complex) := ReidemeisterThree.positive_inv_hom

/-- The left positive R3 inverse homotopy remains valid in every presented exterior. -/
theorem positiveR3LeftRoundTrip_inContext {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((positiveR3LeftRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity (ReidemeisterThree.left true)).map map)) :=
  H.map_homotopic map_positiveR3LeftRoundTrip

/-- The right positive R3 inverse homotopy also extends through every exterior. -/
theorem positiveR3RightRoundTrip_inContext {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((positiveR3RightRoundTrip (P := P) (k := k)).map map))
      (H.map ((Movie.identity (ReidemeisterThree.right true)).map map)) :=
  H.map_homotopic map_positiveR3RightRoundTrip

/-- Forward then backward at either mixed left braid (F l.1272–1283). -/
def mixedR3LeftRoundTrip (p q : Bool) : Movie (ReidemeisterEvent (P := P) (k := k))
    (mixedR3Left p q) (mixedR3Left p q) :=
  .then (.event (.r3MixedForward p q)) (.event (.r3MixedBackward p q))

/-- Backward then forward at the corresponding right braid (F l.1272–1283). -/
def mixedR3RightRoundTrip (p q : Bool) : Movie (ReidemeisterEvent (P := P) (k := k))
    (mixedR3Right p q) (mixedR3Right p q) :=
  .then (.event (.r3MixedBackward p q)) (.event (.r3MixedForward p q))

/-- Each actual mixed left retracing is homotopic to positive identity (F l.1272–1283). -/
theorem map_mixedR3LeftRoundTrip (p q : Bool) :
    Cx.Homotopic ((mixedR3LeftRoundTrip (P := P) (k := k) p q).map map)
      (𝟙 (mixedR3Left p q).complex) := (ReidemeisterThree.mixedEquiv p q).hom_inv

/-- The right mixed retracing uses the other Gaussian homotopy (F l.1272–1283). -/
theorem map_mixedR3RightRoundTrip (p q : Bool) :
    Cx.Homotopic ((mixedR3RightRoundTrip (P := P) (k := k) p q).map map)
      (𝟙 (mixedR3Right p q).complex) := (ReidemeisterThree.mixedEquiv p q).inv_hom

/-- The mixed left inverse homotopy extends through every presented exterior
(F l.1272–1283). -/
theorem mixedR3LeftRoundTrip_inContext (p q : Bool) {C : Type}
    (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((mixedR3LeftRoundTrip (P := P) (k := k) p q).map map))
      (H.map ((Movie.identity (mixedR3Left p q)).map map)) :=
  H.map_homotopic (map_mixedR3LeftRoundTrip p q)

/-- The mixed right inverse homotopy extends through every presented exterior
(F l.1272–1283). -/
theorem mixedR3RightRoundTrip_inContext (p q : Bool) {C : Type}
    (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((mixedR3RightRoundTrip (P := P) (k := k) p q).map map))
      (H.map ((Movie.identity (mixedR3Right p q)).map map)) :=
  H.map_homotopic (map_mixedR3RightRoundTrip p q)

end ReidemeisterEvent
end ExoticS4.Gl2.Tangle
