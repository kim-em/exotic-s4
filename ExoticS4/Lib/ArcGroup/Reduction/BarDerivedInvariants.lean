/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.BarFixedVectorComparison
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Bar totalization computes bounded-below derived invariants

For rational comodules, the bar totalization descends to the bounded-below
derived category and computes the right derived functor of fixed vectors
(X lines 4345–4353 and 4923–4926).
-/

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

public noncomputable section

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]

local notation "C" => ComoduleCat k H
local notation "D" => ModuleCat k

attribute [local instance] barTotalShape

/-- Given a coefficient complex strictly bounded below by the integer degree
`b`, its bar totalization is strictly bounded below by `b`
(X lines 4345–4353). -/
theorem isStrictlyGE_barTotalization (K : CochainComplex C ℤ) (b : ℤ)
    [K.IsStrictlyGE b] : ((barTotalization k H).obj K).IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change (p : ℤ) + q = n at hpq
  exact (isZero_barBicomplex_below k H K b p q (by omega)).eq_of_src _ _

/-- The signed bar totalization on bounded-below cochain complexes of rational
comodules (X lines 4345–4353 and 4923–4926). -/
@[expose] def barTotalizationPlus : CochainComplex.Plus C ⥤ CochainComplex.Plus D :=
  ObjectProperty.lift _ (CochainComplex.Plus.ι C ⋙ barTotalization k H) (fun K => by
    obtain ⟨b, hb⟩ := K.property
    exact ⟨b, isStrictlyGE_barTotalization k H K.obj b⟩)

/-- The bar inclusion of fixed vectors on bounded-below cochain complexes
(X lines 4345–4353 and 4923–4926). -/
@[expose] def fixedToBarTotalizationPlus :
    (fixedFunctor k H).mapCochainComplexPlus ⟶ barTotalizationPlus k H where
  app K := ObjectProperty.homMk ((fixedToBarTotalization k H).app K.obj)
  naturality {K L} f := by
    apply ObjectProperty.hom_ext
    exact (fixedToBarTotalization k H).naturality
      ((CochainComplex.Plus.ι C).map f)

variable [HasDerivedCategory (ModuleCat.{u} k)]

private theorem barTotalizationPlus_inverts_quasiIso :
    (CochainComplex.Plus.quasiIso C).IsInvertedBy
      (barTotalizationPlus k H ⋙ DerivedCategory.Plus.Q) := by
  intro K L f hf
  have : QuasiIso f.hom := (CochainComplex.Plus.quasiIso_iff C f).mp hf
  obtain ⟨bK, hK⟩ := K.property
  obtain ⟨bL, hL⟩ := L.property
  have := K.obj.isStrictlyGE_of_ge (min bK bL) bK (min_le_left _ _)
  have := L.obj.isStrictlyGE_of_ge (min bK bL) bL (min_le_right _ _)
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
    ((barTotalizationPlus k H).map f)
    (quasiIso_barTotalization_map k H f.hom (min bK bL))

variable [HasDerivedCategory (ComoduleCat.{u, u, u} k H)]

/-- Bar totalization on the bounded-below derived category of rational comodules
(X lines 4345–4353 and 4923–4926). -/
def derivedBarTotalization : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  Localization.lift _ (barTotalizationPlus_inverts_quasiIso k H) DerivedCategory.Plus.Q

/-- On a representative cochain complex, derived bar totalization is represented
by its signed bar totalization (X lines 4345–4353 and 4923–4926). -/
def derivedBarTotalizationLocalizationIso :
    DerivedCategory.Plus.Q ⋙ derivedBarTotalization k H ≅
      barTotalizationPlus k H ⋙ DerivedCategory.Plus.Q :=
  Localization.fac _ (barTotalizationPlus_inverts_quasiIso k H) DerivedCategory.Plus.Q

/-- The fixed-vector inclusion followed by localization is the unit for bar
totalization as a right derived functor (X lines 4345–4353 and 4923–4926). -/
def derivedBarTotalizationUnit :
    (fixedFunctor k H).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ derivedBarTotalization k H :=
  Functor.whiskerRight (fixedToBarTotalizationPlus k H) DerivedCategory.Plus.Q ≫
    (derivedBarTotalizationLocalizationIso k H).inv

/-- Given a bounded-below coefficient complex with injective terms, the
derived bar unit is an isomorphism
(X lines 4345–4353 and 4923–4926). -/
theorem isIso_derivedBarTotalizationUnit_app (K : CochainComplex.Plus C)
    (hinj : ∀ n : ℤ, Injective (K.obj.X n)) :
    IsIso ((derivedBarTotalizationUnit k H).app K) := by
  obtain ⟨b, hb⟩ := K.property
  have h : CochainComplex.Plus.quasiIso D ((fixedToBarTotalizationPlus k H).app K) := by
    change QuasiIso ((fixedToBarTotalization k H).app K.obj)
    exact quasiIso_fixedToBarTotalization k H K.obj b hinj
  have := Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D)
    ((fixedToBarTotalizationPlus k H).app K) h
  change IsIso (DerivedCategory.Plus.Q.map ((fixedToBarTotalizationPlus k H).app K) ≫
    (derivedBarTotalizationLocalizationIso k H).inv.app K)
  infer_instance

instance : (derivedBarTotalization k H).IsRightDerivedFunctor
    (derivedBarTotalizationUnit k H) (CochainComplex.Plus.quasiIso C) := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
    (fixedFunctor k H)).isRightDerivedFunctor_of_isIso
  intro I
  exact isIso_derivedBarTotalizationUnit_app k H _ (fun n => inferInstanceAs
    (Injective ((InjectiveObject.ι C).obj (I.obj.X n))))

/-- Given derived categories of rational comodules and of vector spaces, the
bounded-below right derived functor of fixed vectors is naturally isomorphic
to derived bar totalization (X lines 4345–4353 and 4923–4926). -/
def derivedInvariantsIsoBar :
    (fixedFunctor k H).rightDerivedFunctorPlus ≅ derivedBarTotalization k H :=
  Functor.rightDerivedUnique _ _ (fixedFunctor k H).rightDerivedFunctorPlusUnit
    (derivedBarTotalizationUnit k H) (CochainComplex.Plus.quasiIso C)

/-- Given a bounded-below coefficient complex, the natural isomorphism
identifies the derived unit with the inclusion into bar degree zero
(X lines 4345–4353 and 4923–4926). -/
@[reassoc]
theorem derivedInvariantsIsoBar_unit (K : CochainComplex.Plus C) :
    (fixedFunctor k H).rightDerivedFunctorPlusUnit.app K ≫
        (derivedInvariantsIsoBar k H).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        (derivedBarTotalizationLocalizationIso k H).hom.app K =
      DerivedCategory.Plus.Q.map ((fixedToBarTotalizationPlus k H).app K) := by
  rw [← Category.assoc]
  change ((fixedFunctor k H).rightDerivedFunctorPlusUnit.app K ≫
      (Functor.rightDerivedNatTrans _ _ _ _ (CochainComplex.Plus.quasiIso C) (𝟙 _)).app
        (DerivedCategory.Plus.Q.obj K)) ≫ _ = _
  rw [Functor.rightDerivedNatTrans_app]
  simp [derivedBarTotalizationUnit]

end

end ExoticS4.ArcGroup.Reduction.Standard
