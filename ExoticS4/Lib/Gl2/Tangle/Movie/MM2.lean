/-
Carter–Saito MM2: curl removal/insertion (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation

/-!
# MM2: the curl-side R1 round trip

Bar-Natan Figure 11 (`mmA-bn.txt` l.1695–1699, 1857–1860).
These clips use the named maps of PR #155. Unlike MM1, their comparison
needs the curl-side contracting homotopies, supplied by merged PR #177.
The targets below state the actual maps without assuming the comparison or
choosing maps from an admitted equivalence. Both signs and raw framing
shifts are retained. Geometric variants and the Hom-bound certificate remain open.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM2
open CategoryTheory ReidemeisterDiagram
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Remove and reinsert a positive curl. -/
def positive : Movie (ReidemeisterEvent (P := P) (k := k)) positiveCurl positiveCurl :=
  .then (.event .r1PositiveRemove) (.event .r1PositiveInsert)

/-- The stationary positive curl. -/
def positiveIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    positiveCurl positiveCurl := .identity positiveCurl

/-- Remove and reinsert a negative curl. -/
def negative : Movie (ReidemeisterEvent (P := P) (k := k)) negativeCurl negativeCurl :=
  .then (.event .r1NegativeRemove) (.event .r1NegativeInsert)

/-- The stationary negative curl. -/
def negativeIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    negativeCurl negativeCurl := .identity negativeCurl

/-- The precise positive MM2 target; this definition asserts no proof. -/
def PositiveComparison : Prop :=
  Cx.Homotopic ((positive (P := P) (k := k)).map ReidemeisterEvent.map)
    (positiveIdentity.map ReidemeisterEvent.map)

/-- The precise negative MM2 target; this definition asserts no proof. -/
def NegativeComparison : Prop :=
  Cx.Homotopic ((negative (P := P) (k := k)).map ReidemeisterEvent.map)
    (negativeIdentity.map ReidemeisterEvent.map)

/-- Positive MM2 uses the explicit cap contraction, with scalar positive one. -/
theorem positive_comparison : PositiveComparison (P := P) (k := k) :=
  FoamCat.positiveCurl_hom_inv

/-- Negative MM2 uses the reflected explicit cup contraction. -/
theorem negative_comparison : NegativeComparison (P := P) (k := k) :=
  FoamCat.negativeCurl_hom_inv

/-- Cancel the positive curl on both ends using the explicit R1 equivalence. -/
def positiveReduction : Cx.LocalHomReduction
    (positiveCurl (P := P) (k := k)).complex positiveCurl.complex
    (Cx.single (FoamCat.curlStrand.shiftBy 1) 0)
    (Cx.single (FoamCat.curlStrand.shiftBy 1) 0) :=
  .ofHEquivs FoamCat.reidemeisterOnePos FoamCat.reidemeisterOnePos

/-- The reflected cancellation reduction for the negative curl. -/
def negativeReduction : Cx.LocalHomReduction
    (negativeCurl (P := P) (k := k)).complex negativeCurl.complex
    (Cx.single (FoamCat.curlStrand.shiftBy (-1)) 0)
    (Cx.single (FoamCat.curlStrand.shiftBy (-1)) 0) :=
  .ofHEquivs FoamCat.reidemeisterOneNeg FoamCat.reidemeisterOneNeg

/-- The cancelled positive MM2 clip has diagonal coefficient positive one. -/
theorem positive_coefficient :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1)
      (fun _ => false) (positiveReduction.bend (positive.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_roundTrip_coefficient _ _ (fun _ _ => rfl) FoamCat.reidemeisterOnePos

/-- The cancelled negative MM2 clip also has coefficient positive one. -/
theorem negative_coefficient :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1))
      (fun _ => false) (negativeReduction.bend (negative.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_roundTrip_coefficient _ _ (fun _ _ => rfl) FoamCat.reidemeisterOneNeg

/-- The stationary positive curl has the same reduced coefficient `+1`. -/
theorem positiveIdentity_coefficient :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1)
      (fun _ => false) (positiveReduction.bend (positiveIdentity.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_identity_coefficient _ _ (fun _ _ => rfl) FoamCat.reidemeisterOnePos

/-- The stationary negative curl also tests to `+1` after cancellation. -/
theorem negativeIdentity_coefficient :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1))
      (fun _ => false) (negativeReduction.bend (negativeIdentity.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_identity_coefficient _ _ (fun _ _ => rfl) FoamCat.reidemeisterOneNeg

/-- The tested reduced MM2 coefficient is nonzero over a nontrivial ring. -/
theorem positive_coefficient_ne_zero [Nontrivial R] :
    FoamCat.singleCoefficient ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1)
      (fun _ => false) (positiveReduction.bend (positive.map ReidemeisterEvent.map)) ≠ 0 :=
  fun h => one_ne_zero (positive_coefficient.symm.trans h)

/-- The missing local Hom bounds are on the two explicitly cancelled strands. -/
def CertificateTarget : Prop :=
  FoamCat.CrossinglessCertificateTarget ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) ∧
    FoamCat.CrossinglessCertificateTarget ((FoamCat.curlStrand (P := P) (k := k)).shiftBy (-1))

/-- Positive MM2 extends through every presented exterior. -/
theorem positive_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic ((Movie.inContext H positive).map ReidemeisterEvent.map)
      ((Movie.inContext H positiveIdentity).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H positive positiveIdentity positive_comparison

/-- Negative MM2 extends through every presented exterior. -/
theorem negative_inContext {C : Type} (H : DiagramContext P k Unit C) :
    Cx.Homotopic ((Movie.inContext H negative).map ReidemeisterEvent.map)
      ((Movie.inContext H negativeIdentity).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H negative negativeIdentity negative_comparison

end ExoticS4.Gl2.Tangle.Movie.MM2
