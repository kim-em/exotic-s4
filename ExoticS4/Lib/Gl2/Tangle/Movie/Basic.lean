/-
Presented movies and their map evaluator (paper F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Morse

/-!
# Formal movies with specified additional local events

Morse events already have explicit matrices. `Event` is the family of additional local events
whose map formulas must be supplied separately (in particular normalized Reidemeister maps).
A `Movie` is built from these events by concatenation and insertion in a one-hole context.
Its map is a recursive definition, not a chosen representative of an existence theorem.

This syntax neither assumes movie moves nor asserts that any family `Event` presents geometric
cobordisms. There is no Reidemeister-map instance hidden here. Its purpose is to let independent
local-move files share the same concatenation and exterior-insertion operations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Additional events are an explicit parameter, until concrete Reidemeister matrices exist. -/
inductive Movie (Event : {C : Type} → Diagram P k C → Diagram P k C → Type*) :
    {C : Type} → Diagram P k C → Diagram P k C → Type _
  | identity {C : Type} (D : Diagram P k C) : Movie Event D D
  | morse {C : Type} {D E : Diagram P k C} : Morse D E → Movie Event D E
  | event {C : Type} {D E : Diagram P k C} : Event D E → Movie Event D E
  | then {C : Type} {D E F : Diagram P k C} : Movie Event D E → Movie Event E F →
      Movie Event D F
  | inContext {C C' : Type} (H : DiagramContext P k C C') {D E : Diagram P k C} :
      Movie Event D E → Movie Event (H.plug D) (H.plug E)

namespace Movie

variable {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- Evaluate a movie using the supplied formulas for additional local events. -/
def map (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {C : Type} {D E : Diagram P k C} : Movie Event D E → (D.complex ⟶ E.complex)
  | .identity D => 𝟙 D.complex
  | .morse m => m.map
  | .event e => eventMap e
  | .then m n => m.map eventMap ≫ n.map eventMap
  | .inContext H m => H.map (m.map eventMap)

/-- Movie concatenation evaluates to composition on the nose. -/
theorem map_then
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {C : Type} {D E F : Diagram P k C} (m : Movie Event D E) (n : Movie Event E F) :
    (m.then n).map eventMap = m.map eventMap ≫ n.map eventMap := rfl

/-- The identity movie evaluates to the identity chain map. -/
theorem map_identity
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {C : Type} (D : Diagram P k C) :
    (Movie.identity (Event := Event) D).map eventMap = 𝟙 D.complex := rfl

/-- A proved local movie comparison extends to every presented exterior, with no sign quotient. -/
theorem inContext_homotopic
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {C C' : Type} (H : DiagramContext P k C C') {D E : Diagram P k C}
    (m n : Movie Event D E) (h : Cx.Homotopic (m.map eventMap) (n.map eventMap)) :
    Cx.Homotopic ((Movie.inContext H m).map eventMap) ((Movie.inContext H n).map eventMap) :=
  H.map_homotopic h

end Movie

end ExoticS4.Gl2.Tangle
