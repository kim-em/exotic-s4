/- Commuting diagrams on disjoint sets of strands (F l.1195–1196, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalUnit

/-!
# Diagrams on disjoint strands commute

A diagram beside parallel strands, composed with parallel strands beside another diagram, is
isomorphic to the two diagrams side by side. This holds for both vertical orders, so the two
orders are isomorphic.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  (s : C → Bool) (t : C' → Bool) {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Placing diagrams side by side preserves isomorphisms of their complexes. -/
def tensorIso {D D' : Diagram P k C} {E E' : Diagram P k C'} (e : D.complex ≅ D'.complex)
    (f : E.complex ≅ E'.complex) : (D.tensor E).complex ≅ (D'.tensor E').complex where
  hom := FoamCat.tensor.tensorMap e.hom f.hom
  inv := FoamCat.tensor.tensorMap e.inv f.inv
  hom_inv_id := by
    rw [← Pairing.tensorMap_comp, e.hom_inv_id, f.hom_inv_id, Pairing.tensorMap_id]
    rfl
  inv_hom_id := by
    rw [← Pairing.tensorMap_comp, e.inv_hom_id, f.inv_hom_id, Pairing.tensorMap_id]
    rfl

/-- The diagram on the left strands composed above the diagram on the right strands. -/
def leftAbove (A : Diagram P k C) (B : Diagram P k C') :
    (stack (Sum.elim s t) (A.tensor (.flat strands)) (Diagram.tensor (.flat strands) B)).complex ≅
      (A.tensor B).complex :=
  interchange s t A (.flat strands) (.flat strands) B ≪≫
    (tensorIso (unitBelow s A).iso (unitAbove t B).iso).symm

/-- The diagram on the left strands composed below the diagram on the right strands. -/
def leftBelow (A : Diagram P k C) (B : Diagram P k C') :
    (stack (Sum.elim s t) (Diagram.tensor (.flat strands) B) (A.tensor (.flat strands))).complex ≅
      (A.tensor B).complex :=
  interchange s t (.flat strands) B A (.flat strands) ≪≫
    (tensorIso (unitAbove s A).iso (unitBelow t B).iso).symm

/-- Diagrams on disjoint strands commute under vertical composition. -/
def distant (A : Diagram P k C) (B : Diagram P k C') :
    (stack (Sum.elim s t) (A.tensor (.flat strands)) (Diagram.tensor (.flat strands) B)).complex ≅
      (stack (Sum.elim s t) (Diagram.tensor (.flat strands) B)
        (A.tensor (.flat strands))).complex :=
  leftAbove s t A B ≪≫ (leftBelow s t A B).symm

end ExoticS4.Gl2.Tangle.Vertical
