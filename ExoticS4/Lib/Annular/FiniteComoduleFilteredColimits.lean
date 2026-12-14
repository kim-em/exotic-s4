module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable

/-!
# Filtered colimits of Hom from finite-dimensional comodules

For the rational representations in X 4345–4353, a morphism from a
finite-dimensional comodule to a filtered colimit factors through a stage
of the diagram. Two such morphisms agreeing in the colimit agree at a
common stage. The corresponding statements for vector spaces apply first
to the underlying linear maps and then to the two sides of the coaction
equation.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u

variable {k C : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The forgetful functor creates colimits of comodules over a field
(the rational comodule model in X 4345–4353). -/
instance createsColimitsForget :
    CreatesColimitsOfSize.{u, u} (forget₂ (ComoduleCat.{u, u, u} k C) (ModuleCat.{u} k)) := by
  let U := forget₂ (ComoduleCat.{u, u, u} k C) (ModuleCat.{u} k)
  letI : Comonad.PreservesLimitOfIsCoreflexivePair U := ⟨fun _ _ ↦ inferInstance⟩
  letI : ComonadicLeftAdjoint U :=
    Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms
      (cofreeAdjunction k C)
  exact comonadicCreatesColimits U

/-- In particular, rational comodules admit the filtered colimits used at X 4345–4353. -/
instance hasColimitsOfSize : HasColimitsOfSize.{u, u} (ComoduleCat.{u, u, u} k C) :=
  hasColimits_of_hasColimits_createsColimits
    (forget₂ (ComoduleCat.{u, u, u} k C) (ModuleCat.{u} k))

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ ComoduleCat.{u, u, u} k C} {c : Cocone F}
  {V : ComoduleCat.{u, u, u} k C} [Module.Finite k V]

/-- Given a colimit cocone for a small filtered diagram of rational comodules
and a morphism from a finite-dimensional rational comodule to its vertex,
the morphism factors through a stage as a comodule morphism (X 4345–4353). -/
theorem exists_hom_of_isColimit (hc : IsColimit c) (f : V ⟶ c.pt) :
    ∃ (j : J) (g : V ⟶ F.obj j), g ≫ c.ι.app j = f := by
  let U := forget₂ (ComoduleCat.{u, u, u} k C) (ModuleCat.{u} k)
  let T := MonoidalCategory.tensorRight (ModuleCat.of k C)
  have : U.IsLeftAdjoint := (cofreeAdjunction k C).isLeftAdjoint
  have : IsFinitelyPresentable (U.obj V) :=
    (ModuleCat.isFinitelyPresentable_iff_finitePresentation (U.obj V)).2
      (Module.finitePresentation_of_finite k V)
  have hcU := isColimitOfPreserves U hc
  have hcT := isColimitOfPreserves T hcU
  -- First lift the underlying linear map.
  obtain ⟨i, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcU (U.map f)
  change g ≫ U.map (c.ι.app i) = U.map f at hg
  let ρ (M : ComoduleCat.{u, u, u} k C) : U.obj M ⟶ T.obj (U.obj M) :=
    show ModuleCat.of k M ⟶ ModuleCat.of k (M ⊗[k] C) from
      ModuleCat.ofHom (Comodule.coact (R := k) (C := C) (M := M))
  have hρ {M N : ComoduleCat.{u, u, u} k C} (p : M ⟶ N) :
      ρ M ≫ T.map (U.map p) = U.map p ≫ ρ N := by
    apply ModuleCat.hom_ext
    exact p.map_coact
  let a := ρ V ≫ T.map g
  let b := g ≫ ρ (F.obj i)
  -- The two sides of the coaction equation agree after mapping to the colimit.
  have hab : a ≫ (T.mapCocone (U.mapCocone c)).ι.app i =
      b ≫ (T.mapCocone (U.mapCocone c)).ι.app i := by
    change (ρ V ≫ T.map g) ≫ T.map (U.map (c.ι.app i)) =
      (g ≫ ρ (F.obj i)) ≫ T.map (U.map (c.ι.app i))
    rw [Category.assoc, ← T.map_comp, hg, hρ f, Category.assoc, hρ (c.ι.app i),
      ← Category.assoc, hg]
  obtain ⟨j, r, heq⟩ := exists_eq_of_preservesColimit_coyoneda_self hcT a b hab
  change a ≫ T.map (U.map (F.map r)) = b ≫ T.map (U.map (F.map r)) at heq
  let g' := g ≫ U.map (F.map r)
  have hcoact : ρ V ≫ T.map g' = g' ≫ ρ _ := by
    change ρ V ≫ T.map (g ≫ U.map (F.map r)) = (g ≫ U.map (F.map r)) ≫ ρ _
    rw [T.map_comp, ← Category.assoc]
    change a ≫ T.map (U.map (F.map r)) = _
    rw [heq]
    change (g ≫ ρ (F.obj i)) ≫ T.map (U.map (F.map r)) = _
    rw [Category.assoc, hρ (F.map r), ← Category.assoc]
  let lift : V ⟶ F.obj j :=
    { toLinearMap := g'.hom
      map_coact := congrArg ModuleCat.Hom.hom hcoact }
  refine ⟨_, lift, U.map_injective ?_⟩
  rw [U.map_comp]
  change (g ≫ U.map (F.map r)) ≫ U.map (c.ι.app _) = U.map f
  rw [Category.assoc, ← U.map_comp, c.w r, hg]

/-- Given two morphisms from a finite-dimensional rational comodule to stages
of a small filtered diagram that agree in a specified colimit cocone,
their images agree at a common stage (X 4345–4353). -/
theorem exists_eq_of_isColimit (hc : IsColimit c) {i j : J}
    (f : V ⟶ F.obj i) (g : V ⟶ F.obj j)
    (h : f ≫ c.ι.app i = g ≫ c.ι.app j) :
    ∃ (l : J) (p : i ⟶ l) (q : j ⟶ l), f ≫ F.map p = g ≫ F.map q := by
  let U := forget₂ (ComoduleCat.{u, u, u} k C) (ModuleCat.{u} k)
  have : U.IsLeftAdjoint := (cofreeAdjunction k C).isLeftAdjoint
  have : IsFinitelyPresentable (U.obj V) :=
    (ModuleCat.isFinitelyPresentable_iff_finitePresentation (U.obj V)).2
      (Module.finitePresentation_of_finite k V)
  have hU : U.map f ≫ U.map (c.ι.app i) = U.map g ≫ U.map (c.ι.app j) := by
    simpa only [Functor.map_comp] using congrArg U.map h
  obtain ⟨l, p, q, hpq⟩ :=
    IsFinitelyPresentable.exists_eq_of_isColimit (isColimitOfPreserves U hc) _ _ hU
  refine ⟨l, p, q, U.map_injective ?_⟩
  simpa only [Functor.map_comp, Functor.comp_map] using hpq

/-- The (k)-linear Hom functor from a finite-dimensional rational comodule
preserves filtered colimits (X 4345–4353). Its comparison maps are induced
by postcomposition with the colimit cocone maps. -/
instance preservesFilteredColimits_linearCoyoneda (V : ComoduleCat.{u, u, u} k C)
    [Module.Finite k V] :
    PreservesFilteredColimits ((linearCoyoneda k (ComoduleCat.{u, u, u} k C)).obj (op V)) where
  preserves_filtered_colimits _ _ _ := by
    constructor
    intro F
    constructor
    intro c hc
    exact ⟨TauCeti.ModuleCat.isColimitOfJointlySurjective _
      (exists_hom_of_isColimit hc) (fun _ _ ↦ exists_eq_of_isColimit hc)⟩

/-- Every finite-dimensional rational comodule is finitely presentable
in the category of all rational comodules (X 4345–4353). -/
instance isFinitelyPresentable_of_finite (V : ComoduleCat.{u, u, u} k C) [Module.Finite k V] :
    IsFinitelyPresentable.{u} V := by
  apply isFinitelyPresentable_iff_preservesFilteredColimits.mpr
  change PreservesFilteredColimits
    (((linearCoyoneda k (ComoduleCat.{u, u, u} k C)).obj (op V)) ⋙ forget (ModuleCat.{u} k))
  infer_instance

end TauCeti.ComoduleCat
