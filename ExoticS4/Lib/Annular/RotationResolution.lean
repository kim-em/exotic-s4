module

public import ExoticS4.Lib.Annular.GradedArcSemidirect
public import ExoticS4.Lib.Annular.RotationCycles
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Restricted sections on a graded injective resolution

For any bounded-below defect `D : DefectRealization C one`, right-translation
coordinates on `D.coordinates` show that restriction to the normal arc group
preserves injectives and that arc-fixed vectors factor through inflated
rational rotation comodules. Passing to a bounded-below graded injective
resolution produces rational cycle representatives in every degree
unconditionally (X 4345–4353, 4923–4926).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti HomologicalComplex

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- A bounded-below graded injective model of the actual defect still computes
derived sections after restriction if the ordinary restriction preserves injectives. -/
private theorem exists_model (hinj : ∀ J : D.coordinates.Rep, Injective J →
    Injective (D.coordinates.forgetGrading.obj J)) :
    ∃ I : CochainComplex D.coordinates.Rep ℤ, Nonempty (Q.obj I ≅ D.defect) ∧
      CochainComplex.IsKInjective
        ((D.coordinates.forgetGrading.mapHomologicalComplex (.up ℤ)).obj I) := by
  obtain ⟨lo, hlo⟩ := D.defect_boundedBelow
  obtain ⟨K, _, ⟨e⟩⟩ := D.defect.exists_iso_Q_obj_of_isGE lo
  obtain ⟨I, i, _, _, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K lo
  let F := D.coordinates.forgetGrading
  let J := (F.mapHomologicalComplex (.up ℤ)).obj I
  have hi (n : ℤ) : Injective (J.X n) := hinj (I.X n) inferInstance
  have : CochainComplex.IsStrictlyGE J lo := (CochainComplex.isStrictlyGE_iff J lo).2 fun n hn =>
    F.map_isZero (I.isZero_of_isStrictlyGE lo n hn)
  exact ⟨I, ⟨(e ≪≫ asIso (Q.map i)).symm⟩, CochainComplex.isKInjective_of_injective J lo⟩

private def kernelCycle (I : CochainComplex D.coordinates.Rep ℤ) (n : ℤ) :
    (single _ (.up ℤ) n).obj (kernel (I.d n (n + 1))) ⟶ I :=
  mkHomFromSingle (kernel.ι _) (fun j h => by
    obtain rfl : n + 1 = j := h
    exact kernel.condition _)

/-- Every chain map out of the restricted scalar factors through the restriction
of the *graded* kernel at its degree (X 4345–4353). -/
private theorem restrict_kernelCycle (I : CochainComplex D.coordinates.Rep ℤ) (n : ℤ)
    (U : ComoduleCat k (ArcGroup.PGL2Arc k))
    (f : (single _ (.up ℤ) n).obj U ⟶ (D.coordinates.forgetGrading.mapHomologicalComplex _).obj I) :
    let F := D.coordinates.forgetGrading
    ∃ b : U ⟶ F.obj (kernel (I.d n (n + 1))), f =
      (single _ (.up ℤ) n).map b ≫ (singleMapHomologicalComplex F (.up ℤ) n).inv.app _ ≫
        (F.mapHomologicalComplex _).map (kernelCycle D I n) := by
  let F := D.coordinates.forgetGrading
  let d := I.d n (n + 1)
  let u := (singleObjXSelf (.up ℤ) n U).inv ≫ f.f n
  have hu : u ≫ F.map d = 0 := by
    change _ ≫ ((F.mapHomologicalComplex _).obj I).d n (n + 1) = _
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (f.comm n (n + 1))).trans (by simp))
  let b := kernel.lift (F.map d) u hu ≫ (PreservesKernel.iso F d).inv
  refine ⟨b, from_single_hom_ext ?_⟩
  simp [b, kernelCycle, u, d, F, single_map_f_self, ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem restricted_class (n : ℤ) (I : CochainComplex D.coordinates.Rep ℤ)
    (e : Q.obj I ≅ D.defect)
    [CochainComplex.IsKInjective ((D.coordinates.forgetGrading.mapHomologicalComplex _).obj I)]
    (x : D.vacuumSections n) :
    ∃ V c b, x = D.arcCycleClass n (V := V) c b := by
  let F := D.coordinates.forgetGrading
  let U := vacuumScalar k (ArcGroup.PGL2Arc k)
  let J := (F.mapHomologicalComplex (.up ℤ)).obj I
  let E := (F.mapDerivedCategory.mapIso e).symm ≪≫ F.mapDerivedCategoryFactors.app I
  obtain ⟨f, hf⟩ := CochainComplex.IsKInjective.Q_map_surjective
    ((single _ (.up ℤ) n).obj U) J (x ≫ E.hom)
  obtain ⟨b, hb⟩ := restrict_kernelCycle D I n U f
  let c := kernelCycle D I n
  refine ⟨_, Q.map c ≫ e.hom, b, (cancel_mono E.hom).mp (hf.symm.trans ?_)⟩
  rw [hb]
  simp only [Functor.map_comp, Q_map_single_map]
  change _ = ((singleFunctor _ n).map b ≫ (F.mapDerivedCategorySingleFunctor n).inv.app _ ≫
    F.mapDerivedCategory.map (Q.map c ≫ e.hom)) ≫
      F.mapDerivedCategory.map e.inv ≫ F.mapDerivedCategoryFactors.hom.app I
  simp only [Functor.map_comp, Category.assoc]
  rw [← F.mapDerivedCategory.map_comp_assoc e.hom e.inv, e.hom_inv_id, F.mapDerivedCategory.map_id,
    Category.id_comp, F.mapDerivedCategoryFactors_hom_naturality]
  simp [Functor.mapDerivedCategorySingleFunctor_inv_app, singleFunctorIsoCompQ,
    F.mapDerivedCategory.map_id, CochainComplex.singleFunctor, c]
  rfl

/-- Ordinary descent of arc-fixed vectors to the rational rotation quotient.
It is enough to factor one fixed vector at a time, on unshifted comodules. -/
def GradedArcCoordinates.FixedFactors (B : GradedArcCoordinates k) : Prop :=
  ∀ (V : B.Rep) (b : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ B.forgetGrading.obj V),
    ∃ (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k)) (u : B.inflateRotation.obj Z ⟶ V)
      (v : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ B.forgetGrading.obj (B.inflateRotation.obj Z)),
      b = v ≫ B.forgetGrading.map u

/-- It suffices to check restriction on cofree coefficients. Every injective
splits off its own coaction before restriction (X 4345–4353). -/
theorem GradedArcCoordinates.restrict_injective_of_cofree (B : GradedArcCoordinates k)
    (h : ∀ U : ModuleCat.{0} k,
      Injective (B.forgetGrading.obj (ComoduleCat.cofree k B.coordinate U)))
    (J : B.Rep) [Injective J] : Injective (B.forgetGrading.obj J) :=
  let adj := ComoduleCat.cofreeAdjunction k B.coordinate
  let r : Retract J ((ComoduleCat.cofreeFunctor k B.coordinate).obj
      ((forget₂ B.Rep (ModuleCat k)).obj J)) :=
    ⟨adj.unit.app J, Injective.factorThru (𝟙 J) (adj.unit.app J), Injective.comp_factorThru ..⟩
  letI : Injective (B.forgetGrading.obj ((ComoduleCat.cofreeFunctor k B.coordinate).obj
      ((forget₂ B.Rep (ModuleCat k)).obj J))) := h _
  (r.map B.forgetGrading).injective

/-- Restriction from the graded arc group to the normal arc subgroup preserves
all injective rational comodules (X 4345–4353). -/
theorem GradedArcCoordinates.forgetGrading_preserves_injective (B : GradedArcCoordinates k)
    (J : B.Rep) [Injective J] : Injective (B.forgetGrading.obj J) :=
  B.restrict_injective_of_cofree B.forgetGrading_injective_cofree J

/-- Every arc-fixed vector in a graded rational arc representation factors
through an inflated rational rotation comodule (X 4345–4353). -/
theorem GradedArcCoordinates.fixedFactors (B : GradedArcCoordinates k) : B.FixedFactors :=
  B.fixedFactors_aux

set_option backward.isDefEq.respectTransparency false in
/-- Construct rational cycle representatives on the bounded-below defect in
every degree from ordinary restriction of injectives and arc-fixed vectors.
The degree-two case supplies the cycle input for C9 (X 4345–4353, 4923–4926). -/
theorem DefectRealization.rotationCycles_of_restriction
    (hinj : ∀ J : D.coordinates.Rep, Injective J → Injective (D.coordinates.forgetGrading.obj J))
    (fixed : D.coordinates.FixedFactors) (n : ℤ) : D.HasRotationCycles n := by
  obtain ⟨I, ⟨e⟩, hI⟩ := exists_model D hinj
  intro x
  obtain ⟨V, c, b, rfl⟩ := restricted_class D n I e x
  obtain ⟨Z, u, v, rfl⟩ := fixed V b
  refine ⟨Z, (singleFunctor _ n).map u ≫ c, v, ?_⟩
  let F := D.coordinates.forgetGrading
  have nat := (F.mapDerivedCategorySingleFunctor n).inv.naturality u
  change (singleFunctor _ n).map (v ≫ F.map u) ≫ _ ≫ F.mapDerivedCategory.map c =
    (singleFunctor _ n).map v ≫ _ ≫ F.mapDerivedCategory.map ((singleFunctor _ n).map u ≫ c)
  simp only [Functor.map_comp, Category.assoc]
  apply congrArg ((singleFunctor _ n).map v ≫ ·)
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (· ≫ F.mapDerivedCategory.map c) nat

/-- Every bounded-below realization defect admits rational rotation-cycle
representatives in every degree, unconditionally (X 4345–4353, 4923–4926). -/
theorem DefectRealization.hasRotationCycles (n : ℤ) : D.HasRotationCycles n :=
  D.rotationCycles_of_restriction
    (fun J _ => D.coordinates.forgetGrading_preserves_injective J)
    D.coordinates.fixedFactors n

end ExoticS4.Annular
