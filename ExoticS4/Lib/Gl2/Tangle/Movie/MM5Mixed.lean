module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Uniform
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurComparison

/-!
# Mixed signed MM5 braid clips

Bar-Natan Figure 11, F lines 1272–1283. The 121 word has signs
`(p,q,!p)`, and the 212 word carries the reversed triple. Each of the
four choices of the two independent signs has two stationary comparisons.
Both use the homotopies on the original cubes obtained by the signed
Gaussian reductions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Movie.MM5.Mixed

open CategoryTheory ReidemeisterThree

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}

/-- The exact diagrams on which the reduced-complex comparison acts. -/
def endpoint (left p q : Bool) : Diagram P k (Fin 3) :=
  if left then signedWord true p q (!p) else signedWord false (!p) q (!!p)

/-- The two mixed R3 events on the displayed signed endpoints. -/
inductive Event (p q : Bool) : {C : Type} → Diagram P k C → Diagram P k C → Type
  | forward : Event p q (endpoint true p q) (endpoint false p q)
  | backward : Event p q (endpoint false p q) (endpoint true p q)

/-- The movie traverses the fold of the triple locus in either direction. -/
def clip (left p q : Bool) :
    Movie (Event (P := P) (k := k) p q) (endpoint left p q) (endpoint left p q) :=
  match left with
  | true => .then (.event .forward) (.event .backward)
  | false => .then (.event .backward) (.event .forward)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Evaluate each R3 by the full signed Gaussian chain map at its own endpoints. -/
def eventMap (p q : Bool) {C : Type} {D E : Diagram P k C} :
    Event p q D E → (D.complex ⟶ E.complex)
  | .forward => (mixedEquiv p q).hom
  | .backward => (mixedEquiv p q).inv

/-- All eight moving clips are homotopic to their stationary movies,
with the positive identity in both orders. -/
theorem comparison (left p q : Bool) :
    Cx.Homotopic ((clip (P := P) (k := k) left p q).map (eventMap p q))
      ((Movie.identity (endpoint left p q)).map (eventMap p q)) :=
  match left with
  | true => (mixedEquiv p q).hom_inv
  | false => (mixedEquiv p q).inv_hom

/-- Inserting either retracing in a presented exterior gives the same
stationary comparison for the actual contextual chain maps. -/
theorem placed_comparison (left p q : Bool) {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (((clip left p q).inContext H).map (eventMap p q))
      ((Movie.identity (H.plug (endpoint left p q))).map (eventMap p q)) := by
  simpa only [Movie.map, DiagramContext.map_id] using
    H.map_homotopic (comparison left p q)

end ExoticS4.Gl2.Tangle.Movie.MM5.Mixed
