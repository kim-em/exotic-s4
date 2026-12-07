module

public import ExoticS4.Lib.Annular.RadialBoundary
public import ExoticS4.Lib.Annular.VacuumExt
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# All-weight fixed vectors of the annular realization defect

X 4923–4926 applies derived sections to the marked unit triangle. Restrict the
rational coefficient to the normal arc group before taking maps from its unit.
-/

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti Pretriangulated
open scoped TensorProduct

namespace ExoticS4.Annular

-- Resolve flatness of the arc Hopf algebra directly over its coefficient field.
attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] (B : GradedArcCoordinates k)

instance : B.forgetGrading.Additive where
  map_add := by intros; rfl

/-- Restriction to the arc group preserves exact sequences because the underlying
linear maps are unchanged (X 4923–4926). -/
private theorem forgetGrading_exact :
    PreservesFiniteLimits B.forgetGrading ∧ PreservesFiniteColimits B.forgetGrading :=
  ((Functor.exact_tfae B.forgetGrading).out 2 4).mp fun (S : ShortComplex B.Rep) h =>
    (S.map B.forgetGrading).comoduleCat_exact_iff_function_exact.mpr
      (S.comoduleCat_exact_iff_function_exact.mp h)

instance : PreservesFiniteLimits B.forgetGrading := (forgetGrading_exact B).1
instance : PreservesFiniteColimits B.forgetGrading := (forgetGrading_exact B).2

/-- Restrict a graded derived object to the normal rational arc group. -/
abbrev GradedArcCoordinates.arcRestriction := B.forgetGrading.mapDerivedCategory

/-- For a complex starting in degree two, every section of its degree-two cohomology
lifts uniquely to a derived section in that degree (X 4925–4926). -/
def bottomSectionsEquiv {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (U : A) (X : DerivedCategory A) [X.IsGE 2] :
    (U ⟶ (homologyFunctor A 2).obj X) ≃ ((singleFunctor A 2).obj U ⟶ X) :=
  let t := DerivedCategory.TStructure.t (C := A)
  let Y := (t.truncLT 3).obj X
  have := isIso_homologyFunctor_map_truncLTι_app X (show (2 : ℤ) < 3 by decide)
  have : Y.IsLE 2 := DerivedCategory.TStructure.t.isLE_truncLT_obj X 3 2 (by decide)
  have : t.IsLE ((singleFunctor A 2).obj U) (3 - 1) :=
    inferInstanceAs (((singleFunctor A 2).obj U).IsLE 2)
  let e := isoSingleFunctorHomology Y 2 ≪≫ (singleFunctor A 2).mapIso
    (asIso ((homologyFunctor A 2).map ((t.truncLTι 3).app X)))
  (Functor.FullyFaithful.ofFullyFaithful (singleFunctor A 2)).homEquiv.trans
    (e.symm.homToEquiv.trans
      { toFun := fun f => f ≫ (t.truncLTι 3).app X
        invFun := fun f => t.liftTruncLT f 2 3 rfl
        left_inv := fun _ => t.to_truncLT_obj_ext (t.liftTruncLT_ι _ 2 3 rfl)
        right_inv := fun f => t.liftTruncLT_ι f 2 3 rfl })

/-- Restriction of the actual graded trivial representation is the arc vacuum. -/
def GradedArcCoordinates.restrictUnitIso :
    B.arcRestriction.obj B.unit ≅ (singleFunctor _ 0).obj (vacuumScalar k (ArcGroup.PGL2Arc k)) :=
  letI : Comodule k B.coordinate k := Comodule.trivial
  let K := ComoduleCat.of k B.coordinate k
  (B.forgetGrading.mapDerivedCategorySingleFunctor 0).app K ≪≫
    (singleFunctor _ 0).mapIso (ComoduleCat.isoOfLinearEquiv k _ (LinearEquiv.refl k k) (by
      apply LinearMap.ext_ring
      change TensorProduct.map _ LinearMap.id
        (TensorProduct.map LinearMap.id B.restrict.hom.toCoalgHom.toLinearMap
          ((1 : k) ⊗ₜ[k] (1 : B.coordinate))) = (1 : k) ⊗ₜ[k] 1
      simp))

/-- Derived sections of the restricted coefficient, retaining every internal weight. -/
abbrev DefectRealization.vacuumSections {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (n : ℤ) :=
  (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
    (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj D.defect

/-- Restrict the named unit of this defect to the vacuum of the arc group. -/
def DefectRealization.vacuumUnit {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) : D.vacuumSections 0 :=
  D.coordinates.restrictUnitIso.inv ≫ D.coordinates.arcRestriction.map D.defectUnit

/-- Forgetting rotation preserves the lower bound on the unit cofiber (X 4337–4338). -/
theorem restrictedCofiberBound {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) : (D.coordinates.arcRestriction.obj R.Dplus).IsGE 2 :=
  (isGE_iff _ _).mpr fun n hn =>
    (D.coordinates.forgetGrading.map_isZero ((isGE_iff _ _).mp R.cofiberBound n hn)).of_iso
      ((D.coordinates.forgetGrading.mapDerivedCategoryCompHomologyFunctorIso n).app R.Dplus)

/-- All derived sections of the unit cofiber vanish after restriction to the
arc group. Below degree two this follows from the lower bound. In higher degrees
use the marked empty cut and Lemma 7.9 on the unit triangle (X 4923–4926). -/
theorem RadialBoundary.cofiber_vacuum_vanishes_at [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D)
    (n : ℤ) (vacuum : 2 ≤ n → Subsingleton (D.vacuumSections n)) :
    Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj R.Dplus) := by
  by_cases hn : n < 2
  · have := restrictedCofiberBound R
    exact subsingleton_of_forall_eq 0 fun f => DerivedCategory.TStructure.t.zero f n 2 hn
  lift n to ℕ using (by omega)
  let B := D.coordinates
  let F := B.arcRestriction
  let U := vacuumScalar k (ArcGroup.PGL2Arc k)
  let A := (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj U
  let T := Triangle.mk D.defectUnit R.toDplus R.unitBoundary
  let S := F.mapTriangle.obj T
  have hS := F.map_distinguished T R.unitTriangle
  let e := (shiftFunctor _ (1 : ℤ)).mapIso B.restrictUnitIso
  have h := (ArcGroup.cohomologyOfRankTwoArcs k).2 two_ne_zero n
  have := ModuleCat.subsingleton_of_isZero h
  have last : Subsingleton (A ⟶ S.obj₁⟦(1 : ℤ)⟧) :=
    (e.homToEquiv.trans (vacuumConnectingEquiv (k := k) (H := ArcGroup.PGL2Arc k) n)
      ).injective.subsingleton
  exact subsingleton_of_forall_eq 0 fun f => by
    obtain ⟨g, rfl⟩ := S.coyoneda_exact₃ hS f (last.elim _ _)
    rw [(vacuum (by omega)).elim g 0, zero_comp]

/-- All derived sections of the unit cofiber vanish after restriction to the
arc group. Below degree two this follows from the lower bound. In higher degrees
use the marked empty cut and Lemma 7.9 on the unit triangle (X 4923–4926). -/
theorem RadialBoundary.cofiber_vacuum_vanishes [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D)
    (vacuum : ∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)) (n : ℤ) :
    Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj R.Dplus) :=
  R.cofiber_vacuum_vanishes_at n fun hn => vacuum n (by omega)

/-- At the bottom degree, the vanishing of derived sections gives the
fixed-vector assertion of Theorem 7.1 on the original defect (X 4925–4926). -/
theorem RadialBoundary.invariants_of_vacuum_two [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D)
    (vacuum : Subsingleton (D.vacuumSections 2)) :
    D.InvariantsVanish := by
  let B := D.coordinates
  let F := B.arcRestriction
  let U := vacuumScalar k (ArcGroup.PGL2Arc k)
  have := restrictedCofiberBound R
  have cone := R.cofiber_vacuum_vanishes_at 2 (fun _ => vacuum)
  let η := B.forgetGrading.mapDerivedCategoryCompHomologyFunctorIso
  let c := ((η 2).app R.Dplus).symm
  let d := B.forgetGrading.mapIso R.degreeTwoIso
  let M := B.forgetGrading.obj ((homologyFunctor B.Rep 2).obj D.defect)
  have eqv := (vacuumFixedEquiv M).symm.toEquiv.trans
    ((d ≪≫ c).homToEquiv.trans
      (bottomSectionsEquiv (A := ComoduleCat k (ArcGroup.PGL2Arc k)) U (F.obj R.Dplus)))
  have : Subsingleton (Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) M) :=
    ⟨fun x y => eqv.injective (cone.elim _ _)⟩
  exact fun v hv => congrArg Subtype.val (Subsingleton.elim
    (⟨v, hv⟩ : Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k) M) 0)

/-- At the bottom degree, the vanishing of derived sections gives the
fixed-vector assertion of Theorem 7.1 on the original defect (X 4925–4926). -/
theorem RadialBoundary.invariants_of_vacuum [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D)
    (vacuum : ∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)) :
    D.InvariantsVanish :=
  R.invariants_of_vacuum_two (vacuum 2 (by decide))

end ExoticS4.Annular
