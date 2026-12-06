/-
Derived change of rings for the relative bar bound (X l.3806–3810, 8031–8038).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarModuleAssoc
public import ExoticS4.Lib.Homological.DGCat.ChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# Induction and restriction for the derived tensor

Induction is the actual left dg module obtained by taking the bar with the
functor bimodule. Reassociation followed by the representable augmentation
computes its tested tensor by restricting the right module.
-/

@[expose] public section

namespace ExoticS4.DGCat

open Strict TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Derived induction `D(F -, -) ⊗ᴸ_C X`, including the residual left `D` action
(X l.3806–3810, 8031–8038). -/
noncomputable def DGFunctor.induceLeft (F : DGFunctor C D) (X : C.LeftModule) :
    D.LeftModule :=
  (Bimodule.ofFunctor F).tensorLeft X

/-- The change-of-rings chain map
`M ⊗ᴸ_D (D ⊗ᴸ_C X) → M|_C ⊗ᴸ_C X` (X l.3806–3810, 8031–8038). -/
noncomputable def DGFunctor.derivedChangeOfRings (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) :
    GComplex.Hom (barTensor M (F.induceLeft X)) (barTensor (F.restrictRight M) X) :=
  (F.changeOfRingsAug M X).comp (barModuleAssoc M (Bimodule.ofFunctor F) X)

/-- The canonical change-of-rings comparison is a quasi-isomorphism over a field
(X l.3806–3810, 8031–8038). -/
theorem DGFunctor.derivedChangeOfRings_quasiIso {K : Type} [Field K]
    {A B : DGCat K} (F : DGFunctor A B) (M : B.RightModule) (X : A.LeftModule) :
    (F.derivedChangeOfRings M X).QuasiIso := by
  have h := barMapRight_quasiIso (F.tensorRightAug M) X (F.tensorRightAug_quasiIso M)
  have ha := barModuleAssoc_quasiIso M (Bimodule.ofFunctor F) X
  have he : (F.derivedChangeOfRings M X).mapH =
      (barMapRight (F.tensorRightAug M) X).mapH.comp
        (barModuleAssoc M (Bimodule.ofFunctor F) X).mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp _ _ ξ
  rw [GComplex.Hom.QuasiIso, he]
  exact ⟨h.1.comp ha.1, h.2.comp ha.2⟩

/-- The tested induced module and the restricted test impose the same cohomological
lower bound (X l.3806–3810). -/
theorem DGFunctor.derivedChangeOfRings_cohGE_iff {K : Type} [Field K]
    {A B : DGCat K} (F : DGFunctor A B) (M : B.RightModule) (X : A.LeftModule) (n : ℤ) :
    (barTensor M (F.induceLeft X)).CohGE n ↔ (barTensor (F.restrictRight M) X).CohGE n :=
  ⟨fun h => GComplex.CohGE.of_surjective _ (F.derivedChangeOfRings_quasiIso M X).2 h,
    fun h => GComplex.CohGE.of_injective _ (F.derivedChangeOfRings_quasiIso M X).1 h⟩

/-- The comparison on the empty words is the `D)-action on the right
coefficient (X l.8033–8036, 8147–8151). -/
theorem DGFunctor.derivedChangeOfRings_pair (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) (c : C.Obj) (d : D.Obj)
    (m : (M.obj d).V) (f : (D.Hom (F.obj c) d).V) (x : (X.obj c).V) :
    (F.derivedChangeOfRings M X).f
      ((barPair M (F.induceLeft X) d).f
        (m ⊗ₜ (barPair ((Bimodule.ofFunctor F).right d) X c).f (f ⊗ₜ x))) =
      (barPair (F.restrictRight M) X c).f (M.actR (F.obj c) d m f ⊗ₜ x) :=
  let P := Bimodule.ofFunctor F
  let y := Bimodule.tensorWord X.asBimodule (P.tensor M.asBimodule) () () 0 c
    (Bimodule.tensorWord P M.asBimodule c () 0 d m f) x
  have h := Bimodule.barAssoc_inv_apply X.asBimodule P M.asBimodule () () y
  have h' := Bimodule.BarReassociate.assocV_gen X.asBimodule P M.asBimodule
    () () 0 c 0 d m f x
  (congrArg (F.changeOfRingsAug M X).f
    ((congrArg (barModuleAssoc M P X).f h'.symm).trans h)).trans
    (F.changeOfRingsAug_pair M X c d m f x)

end ExoticS4.DGCat
