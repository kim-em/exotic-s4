/-
Concrete curl movie events in the framed convention (paper F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.CurlMaps
public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic

/-!
# Explicit Reidemeister movie events

These four R1 events use the actual chain maps of `CurlMaps`, with no map-valued parameter.
The positive curl removes to shift `1` (F's `q⁻¹`) and the negative curl to shift `-1`.
Both strand-side insertion/removal clips are exact identities; both curl-side round trips
are identities up to explicit cap/cup homotopies, also in every presented exterior.

The labels refer to F's mirrored-movie convention (l.1273, 1281–1282). The cut-permutation
syntax does not itself encode oriented blue crossings, writhe, or normal framings. Geometric
realization and comparison with the ETW normalization remain obligations. R2/R3 events and
the complete Carter–Saito movie comparisons are not asserted here.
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

/-- Concrete local events with their actual endpoints; currently the four R1 directions. -/
inductive ReidemeisterEvent : {C : Type} → Diagram P k C → Diagram P k C → Type
  | r1PositiveRemove : ReidemeisterEvent positiveCurl positiveStrand
  | r1PositiveInsert : ReidemeisterEvent positiveStrand positiveCurl
  | r1NegativeRemove : ReidemeisterEvent negativeCurl negativeStrand
  | r1NegativeInsert : ReidemeisterEvent negativeStrand negativeCurl

namespace ReidemeisterEvent

/-- Evaluate the event using the named explicit chain maps, never an existence witness. -/
def map {C : Type} {D E : Diagram P k C} : ReidemeisterEvent D E → (D.complex ⟶ E.complex)
  | .r1PositiveRemove => FoamCat.positiveCurlProjection
  | .r1PositiveInsert => FoamCat.positiveCurlInclusion
  | .r1NegativeRemove => FoamCat.negativeCurlProjection
  | .r1NegativeInsert => FoamCat.negativeCurlInclusion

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

end ReidemeisterEvent
end ExoticS4.Gl2.Tangle
