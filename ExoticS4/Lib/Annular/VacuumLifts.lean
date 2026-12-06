module

public import ExoticS4.Lib.Annular.VacuumSections

/-!
# Graded lifts of the marked vacuum

In degrees below two the unit triangle computes restricted sections directly.
In higher degrees the compact adjunction computes each graded lift. Passing from
these lifts to the ungraded sections is the descent step in X 4345–4353, 4923–4926.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits DerivedCategory
open Pretriangulated TauCeti

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}

/-- Through degree one, every section comes uniquely from the restricted unit.
The arrow used here is the image of the actual realization unit (X 4337–4343). -/
theorem RadialBoundary.vacuumUnit_bijective (R : RadialBoundary D) (n : ℤ) (hn : n < 2) :
    Function.Bijective (fun f : (singleFunctor _ n).obj (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
        D.coordinates.arcRestriction.obj D.coordinates.unit =>
      f ≫ D.coordinates.arcRestriction.map D.defectUnit) := by
  let F := D.coordinates.arcRestriction
  let T := Triangle.mk D.defectUnit R.toDplus R.unitBoundary
  let S := F.mapTriangle.obj T
  let hS := F.map_distinguished T R.unitTriangle
  let t := DerivedCategory.TStructure.t (C := ComoduleCat k (ArcGroup.PGL2Arc k))
  have hbound : t.IsGE S.obj₃ 2 := restrictedCofiberBound R
  have hprev : t.IsGE S.invRotate.obj₁ 3 := t.isGE_shift S.obj₃ 2 (-1) 3 (by decide)
  constructor
  · intro f g h
    have hz : (f - g) ≫ S.mor₁ = 0 := (Preadditive.sub_comp ..).trans (sub_eq_zero.mpr h)
    obtain ⟨a, ha⟩ := S.invRotate.coyoneda_exact₂ (inv_rot_of_distTriang _ hS) (f - g) hz
    exact sub_eq_zero.mp (ha.trans (by rw [t.zero a n 3 (by omega), zero_comp]))
  · intro f
    obtain ⟨g, hg⟩ := S.coyoneda_exact₂ hS f (t.zero _ n 2 hn)
    exact ⟨g, hg.symm⟩

/-- The scalar endomorphism of the trivial comodule, evaluated on the actual unit. -/
def scalarEnd (r : k) : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶
    vacuumScalar k (ArcGroup.PGL2Arc k) := r • 𝟙 _

private theorem scalarEnd_bijective : Function.Bijective (scalarEnd (k := k)) :=
  by
  let H := ArcGroup.PGL2Arc k
  let : Comodule k H k := Comodule.trivial
  constructor
  · intro r s h
    have e := congrArg (fun f : Comodule.Hom k H k k => f 1) h
    change r * 1 = s * 1 at e
    simpa using e
  · intro f
    refine ⟨f 1, Comodule.Hom.toLinearMap_injective (M := k) (N := k) (LinearMap.ext_ring ?_)⟩
    change f 1 * 1 = f 1
    exact mul_one _

/-- The unique degree-zero reading of the scalar on the rational side, normalized
at the marked unit of X 4923–4924. -/
def RadialBoundary.vacuumScalarEquiv (R : RadialBoundary D) : k ≃+ D.vacuumSections 0 :=
  let S := singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 0
  let e := D.coordinates.restrictUnitIso
  let f : k →+ D.vacuumSections 0 :=
    { toFun := fun r => S.map (scalarEnd r) ≫ e.inv ≫ D.coordinates.arcRestriction.map D.defectUnit
      map_zero' := by simp [scalarEnd]
      map_add' := fun _ _ => by simp [scalarEnd, add_smul, Preadditive.add_comp] }
  AddEquiv.ofBijective f (by
    change Function.Bijective (fun r : k => S.map (scalarEnd r) ≫ e.inv ≫
      D.coordinates.arcRestriction.map D.defectUnit)
    simpa only [f, Function.comp_def, Iso.homToEquiv, Iso.symm_hom, Equiv.coe_fn_mk, assoc] using
      (R.vacuumUnit_bijective 0 (by decide)).comp
        (e.symm.homToEquiv.bijective.comp
          (((Functor.FullyFaithful.ofFullyFaithful S).map_bijective _ _).comp scalarEnd_bijective)))

theorem RadialBoundary.vacuumScalarEquiv_one (R : RadialBoundary D) :
    R.vacuumScalarEquiv 1 = D.vacuumUnit := by
  change (singleFunctor _ 0).map (scalarEnd (1 : k)) ≫ _ = _
  simp [scalarEnd, DefectRealization.vacuumUnit]

/-- Restrict a graded test arrow along its specified marking at the arc vacuum. -/
def DefectRealization.restrictLift (D : DefectRealization C one) (n : ℤ)
    (X : D.coordinates.Compact)
    (e : (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅ D.coordinates.arcRestriction.obj X.obj)
    (f : X.obj ⟶ D.defect) : D.vacuumSections n :=
  e.hom ≫ D.coordinates.arcRestriction.map f

/-- The remaining rotation descent in one degree. A test becomes the arc vacuum
after restriction. Its maps to the defect generate ungraded sections additively.
The annular reading tests its realization in the indicated bidegree
(X 4325–4343, 4923–4926). -/
def VacuumLiftTests (D : DefectRealization C one) (n : ℤ) : Prop :=
  ∃ (test : ℤ → D.coordinates.Compact)
    (mark : ∀ q, (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅ D.coordinates.arcRestriction.obj (test q).obj),
    (∀ q, Nonempty ((D.L.obj (test q) ⟶ C.derivedRepresentable one) ↪
      ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)))) ∧
    ∀ x : D.vacuumSections n, ∃ (weights : Finset ℤ) (f : ∀ q, (test q).obj ⟶ D.defect),
      x = ∑ q ∈ weights, D.restrictLift n (test q) (mark q) (f q)

/-- Once the homogeneous annular tests vanish, the compact adjunction kills every
graded lift, and additive generation kills all the ungraded sections (X 4923–4926). -/
theorem VacuumLiftTests.vanishes {n : ℤ} (V : VacuumLiftTests D n)
    (zero : Subsingleton ↥((C.Hom one one).Hδ n)) : Subsingleton (D.vacuumSections n) := by
  obtain ⟨test, mark, detect, generate⟩ := V
  have hz (q : ℤ) : Subsingleton ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
    (Submodule.inclusion_injective ((C.Hom one one).Hdeg_le_Hδ
      (h := n - 2 * q) (q := 2 * q) (n := n) (by omega))).subsingleton
  have small (q : ℤ) : Subsingleton ((test q).obj ⟶ D.defect) :=
    let := hz q
    let e := (D.adjunctionOnUnit.app (Opposite.op (test q))).toEquiv
    ((detect q).some.injective.comp e.symm.injective).subsingleton
  exact subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨weights, f, hx⟩ := generate x
    exact hx.trans (Finset.sum_eq_zero fun q _ => by
      rw [DefectRealization.restrictLift, (small q).elim (f q) 0, Functor.map_zero, comp_zero])

end ExoticS4.Annular
