module

public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import ExoticS4.Lib.Strict.LowerWidth

/-!
# The two routes across adjacent sweep passages

In Figure 3 of F (2864–2873, 2896–2905) two crossings are unresolved in
the upper corner. Totalize their square as an iterated mapping cone. The
square may commute up to a specified homotopy. The lower corner is the
doubly selected smoothing. The two remaining corners of the square of
complexes are the mixed resolutions.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra.PassageCone

open CategoryTheory Limits Pretriangulated CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {A B D E : CochainComplex C ℤ} {v : A ⟶ D} {w : B ⟶ E} {a : A ⟶ B} {b : D ⟶ E}
  (H : Homotopy (v ≫ b) (a ≫ w))

/-- Inclusion into the double crossing, followed by projection at the other
site (F 2868–2873). The minus sign of the shifted projection is part of
the cochain mapping-cone triangle. -/
def upper : mappingCone w ⟶ mappingCone (a⟦(1 : ℤ)⟧') :=
  mappingCone.inr (mappingCone.mapOfHomotopy H) ≫
    mappingCone.map _ _ (mappingCone.triangle v).mor₃ (mappingCone.triangle w).mor₃
      (mappingCone.triangleMapOfHomotopy_comm₃ H)

/-- The same map factors through the shifted doubly selected smoothing
on chains, with the homotopy correction retained at the double crossing
(F 2868–2873, 2896–2901). -/
theorem upper_eq :
    upper H = (mappingCone.triangle w).mor₃ ≫ mappingCone.inr (a⟦(1 : ℤ)⟧') :=
  (mappingCone.triangleMap _ _ _ _ (mappingCone.triangleMapOfHomotopy_comm₃ H)).comm₂

variable [HasZeroObject C]

local notation "Q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- The actual cone of either route belongs to any triangulated subcategory
containing the two mixed corners. No cone-membership hypothesis on a passage
is needed (F 2870–2873, 2920–2927). -/
theorem upper_mem (P : ObjectProperty (HomotopyCategory C (.up ℤ))) [P.IsTriangulated]
    (hA : P ((Q).obj A)) (hE : P ((Q).obj E)) : P.trW ((Q).map (upper H)) := by
  rw [upper_eq, Functor.map_comp]
  apply P.trW.comp_mem
  · exact (P.trW.cancel_right_of_respectsIso _ (((Q).commShiftIso 1).hom.app B)).mp
      (ObjectProperty.trW.mk' P (rot_of_distTriang _ (HomotopyCategory.mappingCone_triangleh_distinguished w)) hE)
  · exact ObjectProperty.trW.mk' P (HomotopyCategory.mappingCone_triangleh_distinguished (a⟦1⟧'))
      (show P ((Q).obj (A⟦(1 : ℤ)⟧)) from HomotopyCategory.shift_quotient_obj A 1 ▸ P.le_shift 1 _ hA)

end ExoticS4.SweepAlgebra.PassageCone
