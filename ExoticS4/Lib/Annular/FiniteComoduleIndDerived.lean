module

public import ExoticS4.Lib.Annular.FiniteComoduleInd
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Bounded-below derived categories of the ordinary Ind-completion

The ordinary Ind-equivalence for finite-dimensional rational comodules
(X 4345–4353) induces a triangulated equivalence on bounded-below derived
categories by applying the exact equivalence degreewise.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory

namespace TauCeti.ComoduleCat

universe w₁ w₂ u

variable (k C : Type u) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

set_option hygiene false in
set_option quotPrecheck false in
local notation "A" => Ind (SmallModel.{u} (FGComoduleCat.{u, u, u} k C))
set_option hygiene false in
set_option quotPrecheck false in
local notation "B" => ComoduleCat.{u, u, u} k C
local notation "E" => finiteComoduleIndEquivalence k C

variable [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]

private theorem isZero_homology_mapDerivedCategory_iff (X : DerivedCategory A) (i : ℤ) :
    IsZero ((homologyFunctor B i).obj ((E).functor.mapDerivedCategory.obj X)) ↔
      IsZero ((homologyFunctor A i).obj X) := by
  let e := ((E).functor.mapDerivedCategoryCompHomologyFunctorIso i).app X
  exact ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero (E).functor _ (h.of_iso e.symm),
    fun h ↦ ((E).functor.map_isZero h).of_iso e⟩

private theorem isGE_mapDerivedCategory_iff (X : DerivedCategory A) (n : ℤ) :
    ((E).functor.mapDerivedCategory.obj X).IsGE n ↔ X.IsGE n := by
  simp only [DerivedCategory.isGE_iff, isZero_homology_mapDerivedCategory_iff]

private theorem plus_inverseImage_mapDerivedCategory :
    (DerivedCategory.TStructure.t (C := B)).plus.inverseImage (E).mapDerivedCategory.functor =
      (DerivedCategory.TStructure.t (C := A)).plus := by
  ext X
  simp only [ObjectProperty.prop_inverseImage_iff, Triangulated.TStructure.plus,
    Equivalence.mapDerivedCategory_functor, isGE_mapDerivedCategory_iff]

/-- The exact equivalence for the ordinary Ind-completion of finite-dimensional rational
comodules induces an equivalence on bounded-below derived categories (X 4345–4353). -/
def finiteComoduleIndDerivedPlusEquivalence : Plus A ≌ Plus B :=
  (E).mapDerivedCategory.congrFullSubcategory (plus_inverseImage_mapDerivedCategory k C)

local notation "EPlus" => finiteComoduleIndDerivedPlusEquivalence k C

/-- The bounded-below equivalence is the restriction of the termwise derived functor
(X 4345–4353). -/
def finiteComoduleIndDerivedPlusEquivalenceCompι :
    (EPlus).functor ⋙ Plus.ι ≅ Plus.ι ⋙ (E).functor.mapDerivedCategory :=
  isoWhiskerLeft Plus.ι (eqToIso (E).mapDerivedCategory_functor)

instance finiteComoduleIndDerivedPlusEquivalenceFunctorCommShift :
    (EPlus).functor.CommShift ℤ :=
  Functor.CommShift.ofComp (finiteComoduleIndDerivedPlusEquivalenceCompι k C) ℤ

instance finiteComoduleIndDerivedPlusEquivalenceCompιCommShift :
    NatTrans.CommShift (finiteComoduleIndDerivedPlusEquivalenceCompι k C).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

instance finiteComoduleIndDerivedPlusEquivalenceFunctorIsTriangulated :
    (EPlus).functor.IsTriangulated := by
  rw [Functor.isTriangulated_iff_comp_right (finiteComoduleIndDerivedPlusEquivalenceCompι k C)]
  infer_instance

instance finiteComoduleIndDerivedPlusEquivalenceInverseCommShift :
    (EPlus).inverse.CommShift ℤ :=
  (EPlus).commShiftInverse ℤ

instance finiteComoduleIndDerivedPlusEquivalenceCommShift : (EPlus).CommShift ℤ :=
  (EPlus).commShift_of_functor ℤ

instance finiteComoduleIndDerivedPlusEquivalenceIsTriangulated : (EPlus).IsTriangulated :=
  Adjunction.IsTriangulated.mk' (EPlus).toAdjunction

/-- The equivalence preserves and reflects every standard cohomological lower bound
(X 4345–4353). -/
theorem finiteComoduleIndDerivedPlusEquivalence_isGE_iff (X : Plus A) (n : ℤ) :
    ((EPlus).functor.obj X).IsGE n ↔ X.IsGE n := by
  rw [← Plus.isGE_ι_obj_iff, ← Plus.isGE_ι_obj_iff X]
  let e := (finiteComoduleIndDerivedPlusEquivalenceCompι k C).app X
  have hGE := (DerivedCategory.TStructure.t (C := B)).ge n |>.prop_iff_of_iso e
  exact (show _ ↔ ((E).functor.mapDerivedCategory.obj X.obj).IsGE n from
    ⟨fun h ↦ ⟨hGE.mp h.ge⟩, fun h ↦ ⟨hGE.mpr h.ge⟩⟩).trans
      (isGE_mapDerivedCategory_iff k C X.obj n)

/-- The equivalence preserves and reflects every standard cohomological upper bound
(X 4345–4353). -/
theorem finiteComoduleIndDerivedPlusEquivalence_isLE_iff (X : Plus A) (n : ℤ) :
    ((EPlus).functor.obj X).IsLE n ↔ X.IsLE n := by
  rw [← Plus.isLE_ι_obj_iff, ← Plus.isLE_ι_obj_iff X]
  let e := (finiteComoduleIndDerivedPlusEquivalenceCompι k C).app X
  have hLE : ((E).functor.mapDerivedCategory.obj X.obj).IsLE n ↔ X.obj.IsLE n := by
    simp only [DerivedCategory.isLE_iff, isZero_homology_mapDerivedCategory_iff]
  have hIso := (DerivedCategory.TStructure.t (C := B)).le n |>.prop_iff_of_iso e
  exact (show _ ↔ ((E).functor.mapDerivedCategory.obj X.obj).IsLE n from
    ⟨fun h ↦ ⟨hIso.mp h.le⟩, fun h ↦ ⟨hIso.mpr h.le⟩⟩).trans hLE

private def localizationCompι :
    ((Plus.Q (C := A)) ⋙ (EPlus).functor) ⋙ (Plus.ι (C := B)) ≅
      ((E).functor.mapCochainComplexPlus ⋙ Plus.Q) ⋙ Plus.ι :=
  associator .. ≪≫
    isoWhiskerLeft _ (finiteComoduleIndDerivedPlusEquivalenceCompι k C) ≪≫
    (associator ..).symm ≪≫
    isoWhiskerRight (Plus.QCompιIso A) _ ≪≫
    associator .. ≪≫
    isoWhiskerLeft _ (E).functor.mapDerivedCategoryFactors ≪≫
    (associator ..).symm ≪≫
    isoWhiskerRight (E).functor.mapCochainComplexPlusCompι.symm _ ≪≫
    associator .. ≪≫
    isoWhiskerLeft _ (Plus.QCompιIso B).symm ≪≫
    (associator ..).symm

/-- Localizing the degreewise exact functor on bounded-below complexes gives the
bounded-below derived equivalence (X 4345–4353). -/
def finiteComoduleIndDerivedPlusEquivalenceFactors :
    (Plus.Q (C := A)) ⋙ (EPlus).functor ≅ (E).functor.mapCochainComplexPlus ⋙ Plus.Q :=
  ((DerivedCategory.TStructure.t (C := B)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (localizationCompι k C)

instance finiteComoduleIndDerivedPlusEquivalenceFactorsCommShift :
    NatTrans.CommShift (finiteComoduleIndDerivedPlusEquivalenceFactors k C).hom ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (G := Plus.ι) ?_
  have h : whiskerRight (finiteComoduleIndDerivedPlusEquivalenceFactors k C).hom Plus.ι =
      (localizationCompι k C).hom := by
    let inclusion := (DerivedCategory.TStructure.t (C := B)).plus.fullyFaithfulι
    exact (inclusion.whiskeringRight _).map_preimage _
  rw [h]
  dsimp only [localizationCompι, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom]
  infer_instance

/-- On complexes concentrated in degree `n`, the derived equivalence acts by the ordinary
Ind-equivalence. In degree zero this compares the standard heart embeddings (X 4345–4353). -/
def finiteComoduleIndDerivedPlusEquivalenceSingleFunctor (n : ℤ) :
    Plus.singleFunctor A n ⋙ (EPlus).functor ≅ (E).functor ⋙ Plus.singleFunctor B n :=
  ((DerivedCategory.TStructure.t (C := B)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (associator .. ≪≫
      isoWhiskerLeft _ (finiteComoduleIndDerivedPlusEquivalenceCompι k C) ≪≫
      (associator ..).symm ≪≫
      isoWhiskerRight (Plus.singleFunctorιIso A n) _ ≪≫
      (E).functor.mapDerivedCategorySingleFunctor n ≪≫
      isoWhiskerLeft _ (Plus.singleFunctorιIso B n).symm ≪≫
      (associator ..).symm)

end TauCeti.ComoduleCat
