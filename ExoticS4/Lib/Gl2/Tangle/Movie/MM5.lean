/-
Carter–Saito MM5: R3 and its inverse (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Three

/-!
# MM5: fixed braid endpoints, awaiting explicit R3 maps

Bar-Natan Figure 11 (`mmA-bn.txt` l.1695–1699, 1857–1860): MM5
performs R3 then its inverse. The clips below fix both uniform-sign braid
endpoints and both time directions. `Event` has no constructed map evaluator.
In particular the admitted `reidemeisterThree` theorem is never used to select
maps. The normalized matrices and their cancellation homotopies are awaited
from k4r3 and rmaps. PR #184 deloops individual cubes and PR #243 proves
both positive Gaussian pivots, without maps between the braid words. Mixed signs, bent/rotated templates, geometric
realization, bending and the rank-one coefficient certificate remain open.
These data alone prove no MM5 invariance statement.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM5
open CategoryTheory ReidemeisterThree
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Pending R3 events on the actual fixed braid-word diagrams; no maps are supplied. -/
inductive Event (positive : Bool) :
    {C : Type} → Diagram P k C → Diagram P k C → Type
  | forward : Event positive (left positive) (right positive)
  | backward : Event positive (right positive) (left positive)

/-- R3 followed by its inverse, starting on the left braid word. -/
def leftClip (positive : Bool) :
    Movie (Event (P := P) (k := k) positive) (left positive) (left positive) :=
  .then (.event .forward) (.event .backward)

/-- The corresponding stationary clip. -/
def leftIdentity (positive : Bool) :
    Movie (Event (P := P) (k := k) positive) (left positive) (left positive) :=
  .identity (left positive)

/-- The opposite time order, starting on the right braid word. -/
def rightClip (positive : Bool) :
    Movie (Event (P := P) (k := k) positive) (right positive) (right positive) :=
  .then (.event .backward) (.event .forward)

/-- The stationary clip for the opposite time order. -/
def rightIdentity (positive : Bool) :
    Movie (Event (P := P) (k := k) positive) (right positive) (right positive) :=
  .identity (right positive)

/-- The two uniform-sign MM5 homotopies required of a future concrete evaluator.
This is a target, not an assumed field or an assertion that an evaluator exists. -/
def Comparison (positive : Bool)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event positive D E →
      (D.complex ⟶ E.complex)) : Prop :=
  Cx.Homotopic ((leftClip positive).map eventMap) ((leftIdentity positive).map eventMap) ∧
    Cx.Homotopic ((rightClip positive).map eventMap) ((rightIdentity positive).map eventMap)

end ExoticS4.Gl2.Tangle.Movie.MM5
