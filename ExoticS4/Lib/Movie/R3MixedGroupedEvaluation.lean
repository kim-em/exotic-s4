/- Signed grouped mixed R3 charts (F l.1272–1283; ETW l.1473–1483). -/
module

public import ExoticS4.Lib.Movie.R3GroupedEvaluation
public import ExoticS4.Lib.Movie.R3MixedFramedEndpoints
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedNormalization

/-!
# Grouped mixed R3 evaluations

The framed charts read their crossing signs from the independent sheet heights.
The two movie directions evaluate the full mixed signed Gaussian equivalence.
Reading the through strips independently gives their exact oriented entries.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.R3Placement

open CategoryTheory Gl2.Tangle ReidemeisterThree MovieTool.R3Input MovieTool.R3Placement

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The four mixed sign triples with opposite outer signs have ordered heights. -/
theorem mixedCompatible (p q : Bool) : Compatible p q (!p) := by
  decide +revert

/-- A mixed grouped event carries its framed charts and both strip readings. -/
inductive MixedGrouped : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type where
  | braid (p q left : Bool) (ref : Fin 3 → ℤ) (place : Chart) (src tgt : Smoothing) :
      MixedGrouped (boundary fun _ => true) .reidemeisterThree
        (mixedFramed left p q (!p) ref) (mixedFramed (!left) p q (!p) ref)

/-- The local vocabulary for the four mixed grouped models. -/
def mixedGroupedTemplates : LocalTemplates P k Empty where
  additional := MixedGrouped
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- Use the actual framed transport in the chosen movie direction. -/
def mixedGroupedTemplate (p q left : Bool) (ref : Fin 3 → ℤ) (place : Chart)
    (src tgt : Smoothing) :
    AdditionalTemplate (mixedGroupedTemplates (P := P) (k := k)) (boundary fun _ => true)
      .reidemeisterThree (mixedFramed left p q (!p) ref) (mixedFramed (!left) p q (!p) ref) :=
  ⟨mixedFramedTransport left p q (!p) (mixedCompatible p q) ref,
    .braid p q left ref place src tgt⟩

/-- Evaluate the two geometric directions by the actual full Gaussian maps. -/
def mixedGroupedMap {C : Type} {B : DiagramBoundary C} {kind : AdditionalKind Empty}
    {D E : FramedDiagram P k B} :
    MixedGrouped B kind D E → (D.diagram.complex ⟶ E.diagram.complex)
  | .braid p q true _ _ _ _ => (mixedPrimitive p q).hom
  | .braid p q false _ _ _ _ => (mixedPrimitive p q).inv

/-- The physical strip reading gives the exact forward and reverse oriented blocks. -/
theorem mixedGrouped_primitive (place : Chart) (A B : Smoothing) (p q : Bool)
    (ref : Fin 3 → ℤ) :
    entry place.plane.toEmbedding A B =
      (forwardEntry (mixedGroupedMap
        (mixedGroupedTemplate (P := P) (k := k) p q true ref place A B).model)).val ∧
    entry place.plane.toEmbedding B A =
      (backwardEntry (mixedGroupedMap
        (mixedGroupedTemplate (P := P) (k := k) p q false ref place B A).model)).val := by
  exact ⟨(entry_eq place.plane.toEmbedding A B).trans
    (congrArg Subtype.val (mixedForward_entry_id (P := P) (k := k) p q)).symm,
    (entry_eq place.plane.toEmbedding B A).trans
      (congrArg Subtype.val (mixedBackward_entry_id (P := P) (k := k) p q)).symm⟩

private theorem product_of_transport {A : Type*} [Category A] {X Y Z : A} (hX : X = Z)
    (hY : Y = Z) (f : X ⟶ Y) (h : eqToHom hX.symm ≫ f ≫ eqToHom hY = 𝟙 Z) :
    ProductBlock f := by
  subst X
  subst Y
  exact ⟨rfl, by simpa using h⟩

/-- The through blocks remain products in every presented exterior, in both directions. -/
theorem mixed_contextual_blocks (p q : Bool) {D : Type} (H : DiagramContext P k (Fin 3) D)
    (s : Spectators H) :
    ProductBlock
      ((H.map (X := leftSigned p q (!p)) (Y := rightSigned p q (!p)) (mixedPrimitive p q).hom).f
        (vertex (X := leftSigned p q (!p)) H (leftOriented p q (!p)) s)
        (vertex (X := rightSigned p q (!p)) H (rightOriented p q (!p)) s)) ∧
    ProductBlock
      ((H.map (X := rightSigned p q (!p)) (Y := leftSigned p q (!p)) (mixedPrimitive p q).inv).f
        (vertex (X := rightSigned p q (!p)) H (rightOriented p q (!p)) s)
        (vertex (X := leftSigned p q (!p)) H (leftOriented p q (!p)) s)) :=
  ⟨contextual_block (X := leftSigned p q (!p)) (Y := rightSigned p q (!p)) (mixedPrimitive p q).hom
      (product_of_transport (left_oriented_obj p q (!p)) (right_oriented_obj p q (!p)) _
        (mixedForward_entry_id (P := P) (k := k) p q)) H s,
    contextual_block (X := rightSigned p q (!p)) (Y := leftSigned p q (!p)) (mixedPrimitive p q).inv
      (product_of_transport (right_oriented_obj p q (!p)) (left_oriented_obj p q (!p)) _
        (mixedBackward_entry_id (P := P) (k := k) p q)) H s⟩

end ExoticS4.Movie.R3Placement
