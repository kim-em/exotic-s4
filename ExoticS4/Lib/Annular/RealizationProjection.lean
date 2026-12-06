module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The projection formula for a realization adjunction

The duality argument of X l.3890–3896 and 4330–4332 works for any strong
monoidal functor with a right adjoint and any object with a left dual. The
formula is natural in the other tensor factor. Taking that factor to be the
unit gives the comparison with the defect object.
-/

@[expose] public section

namespace ExoticS4.Annular

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v w u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{w} D]
  [MonoidalCategory C] [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal]

/-- The image of an exact pairing under realization, with both triangle identities
transported by the strong monoidal structure (X l.4328–4332). -/
@[instance_reducible]
def imageExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (L.obj X) (L.obj Y) where
  evaluation' := μ L Y X ≫ L.map (ε_ X Y) ≫ η L
  coevaluation' := ε L ≫ L.map (η_ X Y) ≫ δ L X Y
  evaluation_coevaluation' := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, map_associator',
      whiskerRight_δ_μ_assoc, whiskerLeft_δ_μ_assoc, μ_natural_left_assoc,
      δ_natural_right_assoc, ← L.map_comp_assoc, ExactPairing.evaluation_coevaluation]
    simp only [Functor.map_comp, Category.assoc, ← Functor.LaxMonoidal.left_unitality_assoc,
      ← Functor.OplaxMonoidal.right_unitality]
  coevaluation_evaluation' := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, map_associator_inv',
      whiskerRight_δ_μ_assoc, whiskerLeft_δ_μ_assoc, μ_natural_right_assoc,
      δ_natural_left_assoc, ← L.map_comp_assoc, ExactPairing.coevaluation_evaluation]
    simp only [Functor.map_comp, Category.assoc, ← Functor.LaxMonoidal.right_unitality_assoc,
      ← Functor.OplaxMonoidal.left_unitality]

variable {L} {R : D ⥤ C} (adj : L ⊣ R)

/-- Move a left dual through the monoidal functor and use uniqueness of right adjoints
(X l.4330–4332). The isomorphism is natural in the argument from the target category. -/
def realizationProjection (X : C) [HasLeftDual X] :
    tensorRight (L.obj X) ⋙ R ≅ R ⋙ tensorRight X := by
  letI := imageExactPairing L (ᘁX) X
  exact Adjunction.rightAdjointUniq
    ((adj.comp (tensorRightAdjunction (L.obj (ᘁX)) (L.obj X))).ofNatIsoLeft
      (commTensorRight L (ᘁX)))
    ((tensorRightAdjunction (ᘁX) X).comp adj)

/-- At the unit, the right adjoint of the realized object is the right adjoint of
the unit tensored with the original object (X l.3894–3896). -/
def realizationDefectIso (X : C) [HasLeftDual X] :
    R.obj (L.obj X) ≅ R.obj (𝟙_ D) ⊗ X :=
  R.mapIso (λ_ (L.obj X)).symm ≪≫ (realizationProjection adj X).app (𝟙_ D)

/-- The unit map to the defect is adjoint to the monoidal identification of
the realized unit with the target unit (X l.3896 and 4923–4926). -/
def realizationDefectUnit : 𝟙_ C ⟶ R.obj (𝟙_ D) :=
  adj.homEquiv _ _ (εIso L).inv

/-- After identifying the realized unit with the target unit, the adjoint of
the defect unit is its identity (X l.4342–4343 and 4923–4926). -/
@[simp] theorem realizationDefectUnit_adjoint :
    (εIso L).hom ≫ (adj.homEquiv (𝟙_ C) (𝟙_ D)).symm (realizationDefectUnit adj) =
      𝟙 (𝟙_ D) := by
  simp [realizationDefectUnit]

end ExoticS4.Annular
