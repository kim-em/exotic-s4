module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
import ExoticS4.Lib.Annular.FiniteComoduleExt
import TauCeti.CategoryTheory.Triangulated.MapBijective

/-!
# Bounded derived inclusion of finite-dimensional comodules

For the rational comodule comparison in X l.4345–4353, the exact inclusion of
finite-dimensional comodules induces a fully faithful functor on bounded derived categories.
-/

public section

open CategoryTheory CategoryTheory.Abelian DerivedCategory TauCeti

namespace ExoticS4.Annular

universe u v w a b

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

variable [HasDerivedCategory.{a} (FGComoduleCat.{u, v, w} k C)]
  [HasDerivedCategory.{b} (ComoduleCat.{u, v, w} k C)]

/-- The functor on bounded derived categories induced by the exact inclusion of
finite-dimensional comodules (X l.4345–4353). -/
noncomputable abbrev finiteComoduleBoundedDerivedInclusion :
    DerivedCategory.Bounded (FGComoduleCat.{u, v, w} k C) ⥤
      DerivedCategory.Bounded (ComoduleCat.{u, v, w} k C) :=
  FGComoduleCat.incl.mapBoundedDerivedCategory

private theorem single_hom_shift_eq_zero {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (X Y : A) (n : ℤ) (hn : n < 0)
    (f : (singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦n⟧) :
    f = 0 := by
  let t := TStructure.t (C := A)
  have := t.isGE_shift ((singleFunctor A 0).obj Y) 0 n (-n)
  exact t.zero f 0 (-n) (by omega)

/-- The derived inclusion is bijective on morphisms from a degree-zero stalk to any
integer shift of a degree-zero stalk. In nonnegative degrees this uses the Ext comparison
by finite subextensions (X l.4347–4349). -/
theorem finiteComodule_mapDerivedCategory_bijective_stalks
    (X Y : FGComoduleCat.{u, v, w} k C) (n : ℤ) :
    Function.Bijective (FGComoduleCat.incl.mapDerivedCategory.map :
      ((singleFunctor _ 0).obj X ⟶ ((singleFunctor _ 0).obj Y)⟦n⟧) → _) := by
  let F : FGComoduleCat.{u, v, w} k C ⥤ ComoduleCat.{u, v, w} k C := FGComoduleCat.incl
  let G := F.mapDerivedCategory
  let e := F.mapDerivedCategorySingleFunctor 0
  let compare := Iso.homCongr (e.app X)
    ((G.commShiftIso n).app ((singleFunctor _ 0).obj Y) ≪≫
      (shiftFunctor _ n).mapIso (e.app Y))
  change Function.Bijective (G.map : _ → _)
  apply (Function.Bijective.of_comp_iff' compare.bijective _).mp
  by_cases hn : n < 0
  · have hs (f : (singleFunctor _ 0).obj X ⟶ ((singleFunctor _ 0).obj Y)⟦n⟧) :
        f = 0 := single_hom_shift_eq_zero X Y n hn f
    have ht (f : (singleFunctor _ 0).obj (F.obj X) ⟶ ((singleFunctor _ 0).obj (F.obj Y))⟦n⟧) :
        f = 0 := single_hom_shift_eq_zero (F.obj X) (F.obj Y) n hn f
    exact ⟨fun f g _ ↦ (hs f).trans (hs g).symm, fun f ↦ ⟨0, (ht _).trans (ht f).symm⟩⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
    let := HasExt.standard (FGComoduleCat.{u, v, w} k C)
    let := HasExt.standard (ComoduleCat.{u, v, w} k C)
    let source := Ext.homEquiv (X := X) (Y := Y) (n := m)
    let target := Ext.homEquiv (X := F.obj X) (Y := F.obj Y) (n := m)
    apply (Function.Bijective.of_comp_iff _ source.bijective).mp
    have h : (compare ∘ G.map) ∘ source = target ∘ F.mapExtAddHom X Y m := by
      funext f
      simpa [source, target, compare, Iso.homCongr, ShiftedHom.map, Ext.hom] using
        (Ext.mapExactFunctor_hom F f).symm
    rw [h]
    exact target.bijective.comp (finite_comodule_mapExt_bijective_of_hasExt X Y m)

/-- Bounded objects are obtained from shifts of degree-zero stalks by truncation triangles. -/
private theorem bounded_le_of_stalks {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ M, P ((singleFunctor A 0).obj M)) :
    (TStructure.t (C := A)).bounded ≤ P := by
  let t := TStructure.t (C := A)
  have induction_on_bounds (n : ℕ) (X : DerivedCategory A) (a b : ℤ)
      (ha : t.IsGE X a) (hb : t.IsLE X b) (h : b < a + n) : P X := by
    induction n generalizing X a b with
    | zero => exact P.prop_of_isZero (t.isZero X b a (by omega))
    | succ n ih =>
      refine P.ext_of_isTriangulatedClosed₂ _ (t.triangleLTGE_distinguished b X) ?_ ?_
      · exact ih ((t.truncLT b).obj X) a (b - 1) (by infer_instance)
          (t.isLE_truncLT_obj X b (b - 1)) (by omega)
      · let Y := (t.truncGE b).obj X
        have : t.IsGE Y b := by dsimp [Y]; infer_instance
        have : t.IsLE Y b := by dsimp [Y]; infer_instance
        have := t.isGE_shift Y b b 0
        have := t.isLE_shift Y b b 0
        obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Y⟦b⟧) 0
        exact (P.prop_shift_iff_of_isStableUnderShift Y b).1 (P.prop_of_iso e.symm (hP M))
  rintro X ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact induction_on_bounds ((b - a).toNat + 1) X a b ha hb (by omega)

/-- The inclusion of finite-dimensional comodules induces bijections on all morphism spaces
in the bounded derived category (X l.4345–4353). -/
theorem finiteComoduleBoundedDerivedInclusion_map_bijective
    (X Y : DerivedCategory.Bounded (FGComoduleCat.{u, v, w} k C)) :
    Function.Bijective (finiteComoduleBoundedDerivedInclusion.map : (X ⟶ Y) → _) := by
  let F : FGComoduleCat.{u, v, w} k C ⥤ ComoduleCat.{u, v, w} k C := FGComoduleCat.incl
  let G := F.mapDerivedCategory
  let P : ObjectProperty (DerivedCategory (FGComoduleCat.{u, v, w} k C)) :=
    fun Z ↦ ∃ M, (singleFunctor _ 0).obj M = Z
  have h := G.map_bijective_of_forall_le (P := P)
    (S := (TStructure.t (C := FGComoduleCat.{u, v, w} k C)).bounded)
    (fun Q _ _ _ hPQ ↦ bounded_le_of_stalks Q (fun M ↦ hPQ _ ⟨M, rfl⟩))
    (by
      rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩ n
      exact finiteComodule_mapDerivedCategory_bijective_stalks M N n)
    X.property Y.property
  have h₁ := (TStructure.t (C := FGComoduleCat.{u, v, w} k C)).bounded.fullyFaithfulι
  have h₂ := (TStructure.t (C := ComoduleCat.{u, v, w} k C)).bounded.fullyFaithfulι
  let e := F.mapBoundedDerivedCategoryCompιIso
  let compare := Iso.homCongr (e.app X) (e.app Y)
  have he : compare ∘ ((F.mapBoundedDerivedCategory ⋙ DerivedCategory.Bounded.ι).map :
      (X ⟶ Y) → _) =
      (DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory).map := by
    funext f
    simp only [Function.comp_apply, compare, Iso.homCongr_apply, Iso.app_inv, Iso.app_hom,
      e.hom.naturality, Iso.inv_hom_id_app_assoc]
  apply ((h₂.map_bijective _ _).of_comp_iff' _).mp
  apply (compare.bijective.of_comp_iff' _).mp
  change Function.Bijective
    (compare ∘ (F.mapBoundedDerivedCategory ⋙ DerivedCategory.Bounded.ι).map)
  rw [he]
  exact h.comp (h₁.map_bijective X Y)

/-- The induced triangulated functor on bounded derived categories is fully faithful
(X l.4345–4353). -/
noncomputable def finiteComoduleBoundedDerivedInclusionFullyFaithful :
    (finiteComoduleBoundedDerivedInclusion (k := k) (C := C)).FullyFaithful :=
  Classical.choice ((Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
    finiteComoduleBoundedDerivedInclusion_map_bijective)

end ExoticS4.Annular
