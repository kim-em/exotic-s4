module

public import ExoticS4.Lib.Annular.FiniteComoduleFilteredColimits
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EssentiallySmall
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.CategoryTheory.Abelian.Transfer
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.CategoryTheory.Presentable.FinitelyAccessible

/-!
# Ordinary Ind-completion of finite-dimensional rational comodules

The finite subrepresentation property used in X 4345–4353 presents each rational
comodule as the filtered colimit of its finite-dimensional subcomodules.
These subcomodules give a small family of finitely presentable generators up
to isomorphism, so their ordinary Ind-completion is the category of all comodules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ComoduleCat

universe u

variable {k C : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The finite-dimensional subcomodules of a rational comodule (X 4345–4353). -/
abbrev FiniteSubcomodule (V : ComoduleCat.{u, u, u} k C) :=
  ↥(Subcomodule.finiteSubcomodules (R := k) (C := C) (M := V))

namespace FiniteSubcomodule

variable (V : ComoduleCat.{u, u, u} k C)

instance : Nonempty (FiniteSubcomodule V) :=
  Subcomodule.nonempty_finiteSubcomodules.to_subtype

instance : IsDirectedOrder (FiniteSubcomodule V) :=
  Subcomodule.directedOn_finiteSubcomodules.isDirectedOrder

/-- The diagram of finite-dimensional subcomodules and their inclusions (X 4345–4353). -/
def diagram : FiniteSubcomodule V ⥤ ComoduleCat.{u, u, u} k C where
  obj S := ComoduleCat.of k C S.val
  map f := Subcomodule.inclusion (leOfHom f)
  map_id S := by
    apply Comodule.Hom.ext
    intro x
    apply Subtype.ext
    rw [Subcomodule.inclusion_apply]
    rfl
  map_comp f g := by
    apply Comodule.Hom.ext
    intro x
    apply Subtype.ext
    change (↑(Subcomodule.inclusion (leOfHom (f ≫ g)) x) : V) =
      ↑(Subcomodule.inclusion (leOfHom g) (Subcomodule.inclusion (leOfHom f) x))
    simp only [Subcomodule.inclusion_apply]
    rfl

/-- The inclusions into the ambient comodule give a cocone (X 4345–4353). -/
def cocone : Cocone (diagram V) where
  pt := V
  ι :=
    { app S := S.val.subtype
      naturality S T f := by
        apply Comodule.Hom.ext
        intro x
        change ↥S.val at x
        change (T.val.subtype (Subcomodule.inclusion (leOfHom f) x) : V) =
          S.val.subtype x
        rw [Subcomodule.subtype_apply, Subcomodule.subtype_apply, Subcomodule.inclusion_apply]
        rfl }

/-- A comodule is the filtered colimit of its finite-dimensional subcomodules,
with the inclusions as colimit maps (X 4345–4353). -/
@[no_expose]
def isColimit : IsColimit (cocone V) := by
  let U := forget₂ (ComoduleCat.{u, u, u} k C) (ModuleCat.{u} k)
  apply isColimitOfReflects U
  refine TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ ?_ ?_
  · intro x
    obtain ⟨S, hS, hx⟩ := Subcomodule.exists_finite_subcomodule_mem
      (R := k) (C := C) (M := V) x
    let T : FiniteSubcomodule V := ⟨S, Subcomodule.mem_finiteSubcomodules.mpr hS⟩
    refine ⟨T, ⟨x, hx⟩, ?_⟩
    change S.subtype ⟨x, hx⟩ = x
    exact Subcomodule.subtype_apply S _
  · intro S x hx
    change S.val.subtype x = 0 at hx
    have hz : x = 0 := S.val.subtype_injective (hx.trans (map_zero S.val.subtype).symm)
    refine ⟨S, le_rfl, ?_⟩
    rw [hz, map_zero]

end FiniteSubcomodule

/-- A rational comodule is finite-dimensional exactly when it is finitely presentable.
For the converse, factor the identity through a finite-dimensional subcomodule
in the canonical filtered colimit (X 4345–4353). -/
theorem finite_iff_isFinitelyPresentable (V : ComoduleCat.{u, u, u} k C) :
    Module.Finite k V ↔ IsFinitelyPresentable.{u} V := by
  refine ⟨fun h ↦ isFinitelyPresentable_of_finite V, fun h ↦ ?_⟩
  obtain ⟨S, f, hf⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit (FiniteSubcomodule.isColimit V) (𝟙 V)
  let : Module.Finite k S.val := Subcomodule.mem_finiteSubcomodules.mp S.property
  refine Module.Finite.of_surjective S.val.subtype.toLinearMap fun x ↦ ⟨f x, ?_⟩
  exact congrArg (fun g : V ⟶ V ↦ g x) hf

/-- Rational comodules form a locally finitely presentable category, generated under
filtered colimits by the finite-dimensional comodules (X 4345–4353). -/
instance locallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (ComoduleCat.{u, u, u} k C) where
  exists_generator := by
    let P := isFG.{u, u, u} k C
    have hs : P.EssentiallySmall.{u} :=
      (ObjectProperty.exists_equivalence_iff.{u, u} P).mp
        ⟨SmallModel.{u} (FGComoduleCat.{u, u, u} k C), inferInstance,
          ⟨equivSmallModel.{u} (FGComoduleCat.{u, u, u} k C)⟩⟩
    refine ⟨P, hs, ⟨fun V hV ↦ (finite_iff_isFinitelyPresentable V).mp hV, ?_⟩⟩
    intro V
    exact ⟨FiniteSubcomodule V, inferInstance, (isCardinalFiltered_aleph0_iff _).mpr inferInstance,
      ⟨{ diag := FiniteSubcomodule.diagram V
         ι := (FiniteSubcomodule.cocone V).ι
         isColimit := FiniteSubcomodule.isColimit V
         prop_diag_obj := fun S ↦ Subcomodule.mem_finiteSubcomodules.mp S.property }⟩⟩

private noncomputable def indEquivalenceOfEqFinitelyPresentable
    (P : ObjectProperty (ComoduleCat.{u, u, u} k C)) [EssentiallySmall.{u} P.FullSubcategory]
    (h : P = ObjectProperty.isFinitelyPresentable.{u} (ComoduleCat.{u, u, u} k C)) :
    Σ E : Ind (SmallModel.{u} P.FullSubcategory) ≌ ComoduleCat.{u, u, u} k C,
      Ind.yoneda ⋙ E.functor ≅ (equivSmallModel.{u} P.FullSubcategory).inverse ⋙ P.ι := by
  subst P
  let A := ComoduleCat.{u, u, u} k C
  let S := SmallModel.{u} (FinitelyPresented.{u} A)
  let J := (equivSmallModel.{u} (FinitelyPresented.{u} A)).inverse ⋙
    (ObjectProperty.isFinitelyPresentable.{u} A).ι
  let E := equivIndFinitelyPresented.{u} A
  have i : J ⋙ E.functor ≅ Ind.yoneda :=
    (Ind.inclusion.fullyFaithful.whiskeringRight S).preimageIso
      (Functor.associator J E.functor (Ind.inclusion S) ≪≫
        Functor.isoWhiskerLeft J (equivIndFinitelyPresentedCompInclusion.{u} A) ≪≫
        J.compRestrictedShrinkYonedaIso ≪≫ Ind.yonedaCompInclusion.symm)
  exact ⟨E.symm, Iso.compInverseIso (H := E) i.symm⟩

private noncomputable def finiteComoduleIndEquivalenceWithInclusion
    (k C : Type u) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] :
    Σ E : Ind (SmallModel.{u} (FGComoduleCat.{u, u, u} k C)) ≌ ComoduleCat.{u, u, u} k C,
      Ind.yoneda ⋙ E.functor ≅
        (equivSmallModel.{u} (FGComoduleCat.{u, u, u} k C)).inverse ⋙ FGComoduleCat.incl :=
  indEquivalenceOfEqFinitelyPresentable (isFG k C)
    (funext fun V ↦ propext (finite_iff_isFinitelyPresentable V))

/-- The ordinary Ind-completion of the finite-dimensional rational comodules is
equivalent to the category of all rational comodules (X 4345–4353). -/
@[no_expose]
def finiteComoduleIndEquivalence (k C : Type u)
    [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] :
    Ind (SmallModel.{u} (FGComoduleCat.{u, u, u} k C)) ≌ ComoduleCat.{u, u, u} k C :=
  (finiteComoduleIndEquivalenceWithInclusion k C).1

/-- On representable Ind-objects, the equivalence agrees with the inclusion of
finite-dimensional rational comodules (X 4345–4353). -/
@[no_expose]
def finiteComoduleIndEquivalenceCompYoneda (k C : Type u)
    [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] :
    Ind.yoneda ⋙ (finiteComoduleIndEquivalence k C).functor ≅
      (equivSmallModel.{u} (FGComoduleCat.{u, u, u} k C)).inverse ⋙ FGComoduleCat.incl :=
  (finiteComoduleIndEquivalenceWithInclusion k C).2

/-- The ordinary Ind-completion carries the abelian structure transported from
rational comodules (X 4345–4353). -/
@[no_expose]
instance finiteComoduleIndAbelian :
    Abelian (Ind (SmallModel.{u} (FGComoduleCat.{u, u, u} k C))) := by
  let e := finiteComoduleIndEquivalence k C
  letI : Preadditive (Ind (SmallModel.{u} (FGComoduleCat.{u, u, u} k C))) :=
    Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  letI : HasFiniteProducts (Ind (SmallModel.{u} (FGComoduleCat.{u, u, u} k C))) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

/-- The ordinary Ind-equivalence is additive for the transported abelian
structure (X 4345–4353). -/
instance finiteComoduleIndEquivalenceAdditive :
    (finiteComoduleIndEquivalence k C).functor.Additive :=
  (finiteComoduleIndEquivalence k C).fullyFaithfulFunctor.additive_ofFullyFaithful

end TauCeti.ComoduleCat
