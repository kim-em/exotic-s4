/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.Annular.VacuumExt
public import ExoticS4.Lib.ArcGroup.Reduction.BarDerivedInvariants

/-!
# Bar totalization and derived Hom from the trivial comodule

Evaluation at one identifies the rational fixed-vector comparison with the
comparison for Hom from the trivial comodule (X lines 4345–4353 and 4923–4926).
-/

open CategoryTheory TauCeti
open ExoticS4.ArcGroup.Reduction

namespace ExoticS4.Annular

public noncomputable section

variable (k H : Type) [Field k] [Ring H] [Bialgebra k H]

/-- Linear Hom from the trivial comodule, as a functor of its target
(X lines 4923–4926). -/
abbrev vacuumHomFunctor : ComoduleCat k H ⥤ ModuleCat k :=
  (linearCoyoneda k (ComoduleCat k H)).obj (Opposite.op (vacuumScalar k H))

/-- The evaluation at one used in the vacuum cochain comparison is natural
in the coefficient comodule (X lines 4923–4926). -/
@[expose] def vacuumHomIsoFixed : vacuumHomFunctor k H ≅ fixedFunctor k H :=
  NatIso.ofComponents (fun M => (vacuumFixedEquiv M).toModuleIso) (fun {M _} f => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (x ≫ f) 1 = (f.fixedMap (vacuumFixedEquiv M x)).val
    rw [Comodule.Hom.fixedMap_apply]
    exact ComoduleCat.comp_apply k H x f 1)

variable [HasDerivedCategory (ComoduleCat k H)] [HasDerivedCategory (ModuleCat k)]

/-- Given derived categories of rational comodules and of vector spaces, the
bounded-below right derived functor of linear Hom from the trivial comodule
is the signed rational bar totalization (X lines 4345–4353 and 4923–4926). -/
def derivedVacuumHomIsoBar :
    (vacuumHomFunctor k H).rightDerivedFunctorPlus ≅ Standard.derivedBarTotalization k H :=
  (show (vacuumHomFunctor k H).rightDerivedFunctorPlus ≅
      (fixedFunctor k H).rightDerivedFunctorPlus from
    { hom := (vacuumHomIsoFixed k H).hom.rightDerivedFunctorPlus
      inv := (vacuumHomIsoFixed k H).inv.rightDerivedFunctorPlus
      hom_inv_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, Iso.hom_inv_id,
        NatTrans.rightDerivedFunctorPlus_id]
      inv_hom_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, Iso.inv_hom_id,
        NatTrans.rightDerivedFunctorPlus_id] }) ≪≫ Standard.derivedInvariantsIsoBar k H

/-- Given a bounded-below coefficient complex, the comparison unit is
evaluation at one followed by the inclusion into bar degree zero
(X lines 4923–4926). -/
@[reassoc]
theorem derivedVacuumHomIsoBar_unit (K : CochainComplex.Plus (ComoduleCat k H)) :
    (vacuumHomFunctor k H).rightDerivedFunctorPlusUnit.app K ≫
        (derivedVacuumHomIsoBar k H).hom.app (DerivedCategory.Plus.Q.obj K) ≫
        (Standard.derivedBarTotalizationLocalizationIso k H).hom.app K =
      DerivedCategory.Plus.Q.map (((vacuumHomIsoFixed k H).hom.mapCochainComplexPlus.app K) ≫
        (Standard.fixedToBarTotalizationPlus k H).app K) := by
  simp only [derivedVacuumHomIsoBar, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    NatTrans.rightDerivedFunctorPlus_fac_app_assoc, Standard.derivedInvariantsIsoBar_unit,
    Functor.map_comp]

end

end ExoticS4.Annular
