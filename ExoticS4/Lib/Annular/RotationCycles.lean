module

public import ExoticS4.Lib.Annular.VacuumCharacters
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

/-!
# Finite weight lifts of restricted rational cycles

The normal-arc fixed cycles in a graded resolution have a residual rotation
coaction. A derived section represented on such cycles is a finite sum of
restrictions of maps from the actual compact characters (X 4345–4353, 4923–4926).
The coefficient complex may be unbounded above.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti DerivedCategory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

variable {k : Type} [Field k] (B : GradedArcCoordinates k)

/-- Rotation coordinates in multiplicative notation for the weight decomposition. -/
abbrev rotationGroupRing (k : Type) [Field k] := MonoidAlgebra k (Multiplicative ℤ)

/-- Pullback of Laurent functions to the graded arc coordinates. -/
abbrev GradedArcCoordinates.inflateMap := B.rotationPullback.hom.comp
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).symm.toBialgHom

/-- Inflate a rational rotation comodule along the projection from the
graded arc group (X 4345–4353). -/
abbrev GradedArcCoordinates.inflateRotation :=
  ComoduleCat.corestrict (B.inflateMap).toCoalgHom

variable (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k))

/-- The component at weight q of one vector, as a map *over the graded arc
group* from its marked character (X 4345–4353). -/
def GradedArcCoordinates.rotationComponent (q : ℤ) (v : Z) :
    B.characterLine q ⟶ B.inflateRotation.obj Z :=
  letI := Comodule.groupLike (M := k) (B.vacuumCharacter q)
  letI := Comodule.Corestrict (M := Z) B.inflateMap.toCoalgHom
  let w := Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) v
  show Comodule.Hom k B.coordinate k Z from
    { toLinearMap := LinearMap.toSpanSingleton k Z w
      map_coact := LinearMap.ext_ring (by
        change TensorProduct.map _ LinearMap.id ((1 : k) ⊗ₜ[k] (B.vacuumCharacter q).val) =
          TensorProduct.map LinearMap.id B.inflateMap.toCoalgHom.toLinearMap
            (Comodule.coact (R := k) (C := rotationGroupRing k) (M := Z) ((1 : k) • w))
        rw [GradedArcCoordinates.vacuumCharacter, BialgHom.val_mapGroupLike,
          MultiplicativeGroup.groupLikeT_zpow_val]
        simp [w, GradedArcCoordinates.inflateMap, LaurentPolynomial.T,
          -LaurentPolynomial.single_eq_C_mul_T]) }

variable {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- Pass from a restricted cycle to its derived class, using the comparison
between restriction and the single complex with its given degree (X 4346–4353). -/
def DefectRealization.arcCycleClass (n : ℤ) {V : D.coordinates.Rep}
    (c : (singleFunctor _ n).obj V ⟶ D.defect) :
    (vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ D.coordinates.forgetGrading.obj V) →+
      D.vacuumSections n where
  toFun b := (singleFunctor _ n).map b ≫
    (D.coordinates.forgetGrading.mapDerivedCategorySingleFunctor n).inv.app V ≫
      D.coordinates.arcRestriction.map c
  map_zero' := by simp
  map_add' := by simp [Preadditive.add_comp]

/-- The ungraded resolution comparison needed in degree n. A restricted
section comes from a cycle object with residual rational rotation coaction.
The cycle arrow and its input can depend on the section (X 4345–4353). -/
def DefectRealization.HasRotationCycles (n : ℤ) : Prop :=
  ∀ x : D.vacuumSections n, ∃ (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k))
    (c : (singleFunctor _ n).obj (D.coordinates.inflateRotation.obj Z) ⟶ D.defect)
    (b : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶
      D.coordinates.forgetGrading.obj (D.coordinates.inflateRotation.obj Z)),
    x = D.arcCycleClass n c b

/-- Rational rotation cycles split every restricted derived section into a finite sum
of maps from the canonical compact weight lifts (X 4345–4353, 4923–4926). -/
theorem DefectRealization.generate_of_rotationCycles (n : ℤ) (cycles : D.HasRotationCycles n)
    (x : D.vacuumSections n) : ∃ (weights : Finset ℤ)
      (f : ∀ q, (D.coordinates.vacuumLift n q).obj ⟶ D.defect),
      x = ∑ q ∈ weights, D.restrictLift n _ (D.coordinates.vacuumLiftMark n q) (f q) := by
  classical
  obtain ⟨Z, c, b, rfl⟩ := cycles x
  let B := D.coordinates
  let W : Finset ℤ := (Comodule.weightDecomposition k (Multiplicative ℤ) Z (b 1)).support
  let u (q : ℤ) := B.rotationComponent Z q (b 1)
  let v (q : ℤ) := (B.restrictCharacter q).inv ≫ B.forgetGrading.map (u q)
  let ev : (vacuumScalar k (ArcGroup.PGL2Arc k) ⟶
      B.forgetGrading.obj (B.inflateRotation.obj Z)) →+ Z :=
    { toFun := fun g => g 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have each (q : ℤ) : ev (v q) =
      Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) (b 1) := by
    change (1 : k) • (Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) (b 1)) = _
    exact one_smul _ _
  have split : b = ∑ q ∈ W, v q := by
    let : Comodule k (ArcGroup.PGL2Arc k) k := Comodule.trivial
    let : Comodule k B.coordinate Z := Comodule.Corestrict (M := Z) B.inflateMap.toCoalgHom
    let : Comodule k (ArcGroup.PGL2Arc k) Z :=
      Comodule.Corestrict (M := Z) B.restrict.hom.toCoalgHom
    apply Comodule.Hom.toLinearMap_injective (M := k) (N := Z)
    apply LinearMap.ext_ring
    change ev b = ev (∑ q ∈ W, v q)
    rw [map_sum]
    have decomp := (Comodule.weightDecomposition_sum (R := k) (G := Multiplicative ℤ)
      (V := Z) (b 1)).symm
    exact decomp.trans (Finset.sum_congr rfl fun q _ =>
      (Comodule.weightDecomposition_apply (R := k) (G := Multiplicative ℤ) (V := Z)
        (b 1) q).trans (each q).symm)
  refine ⟨W, fun q => (singleFunctor _ n).map (u q) ≫ c, ?_⟩
  conv_lhs => rw [split, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have nat := (B.forgetGrading.mapDerivedCategorySingleFunctor n).inv.naturality (u q)
  change (singleFunctor _ n).map ((B.restrictCharacter q).inv ≫ B.forgetGrading.map (u q)) ≫
    _ ≫ _ = ((singleFunctor _ n).map (B.restrictCharacter q).inv ≫ _) ≫
      B.arcRestriction.map ((singleFunctor _ n).map (u q) ≫ c)
  simp only [Functor.map_comp, Category.assoc]
  apply congrArg ((singleFunctor _ n).map (B.restrictCharacter q).inv ≫ ·)
  simpa only [B, Iso.app_inv, GradedArcCoordinates.arcRestriction, Functor.comp_map,
    Category.assoc] using congrArg (· ≫ B.arcRestriction.map c) nat

end ExoticS4.Annular
