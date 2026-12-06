/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.AmitsurToDeRham
public import ExoticS4.Lib.ArcGroup.Reduction.RegularShear

/-!
# Explicit all-degree comparison for finite polynomial Hopf algebras

Apply the diagonal formula to the regular homogeneous resolution and take
right-translation invariants. The resulting chain map computes the comparison
needed in the characteristic-zero route to X Lemma 7.9 (lines 4830–4913).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct
open ExoticS4.ArcGroup.Unipotent

namespace ExoticS4.ArcGroup.Reduction

open AmitsurToDeRham RegularShear

universe u

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- Scalar coefficients use the trivial right comodule. -/
local instance comparisonTrivialScalarComodule : Comodule k A k := Comodule.trivial

/-- The regular homogeneous cochain complex is a resolution by cofree comodules. -/
def regularInjectiveResolution : InjectiveResolution (ComoduleCat.trivial k A) := by
  let _ : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  exact Homogeneous.injectiveResolution k A A (regular_unit k A)
    (fun n ↦ Injective.of_iso (regularTermIso k A n).symm inferInstance)

/-- The explicit Hochschild-to-invariant-forms map in all degrees. -/
def hochschildToInvariantForms :
    Comodule.Cohomology.cochainComplex k A k ⟶ invariantFormsCochainComplex k A :=
  (Standard.fixedComplexIso k A k).inv ≫
    ((fixedFunctor k A).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (regularComplexIso k A).inv ≫
    ((fixedFunctor k A).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (regularComparison k A) ≫ (deRhamFixedIso k A).inv

/-- A Hochschild cochain gives an invariant form by expressing its fixed cofree
tensor in homogeneous coordinates and applying the diagonal formula. -/
theorem hochschildToInvariantForms_apply (n : ℕ) (x : Comodule.Cohomology.cochains k A k n) :
    ((hochschildToInvariantForms k A).f n x).val =
      diagonal k A n ((CoordinateShear.termShearEquiv k A n).symm (x ⊗ₜ[k] (1 : A))) := by
  change ((deRhamFixedTermIso k A n).inv
    ((fixedFunctor k A).map (regularTermMap k A n)
      ((fixedFunctor k A).map (regularTermIso k A n).inv
        ((Standard.fixedTermIso k A k n).inv x)))).val = _
  have h (y : (fixedFunctor k A).obj (deRhamTerm k A n)) :
      ((deRhamFixedTermIso k A n).inv y).val = y.val.val := by
    change ((deRhamFixedTermEquiv k A n).symm y).val = _
    rfl
  rw [h]
  change ((regularTermMap k A n).fixedMap ((regularTermIso k A n).inv.fixedMap
    ((Standard.fixedTermIso k A k n).inv x))).val.val = _
  erw [Comodule.Hom.fixedMap_apply]
  change diagonal k A n
    ((regularTermIso k A n).inv.fixedMap ((Standard.fixedTermIso k A k n).inv x)).val = _
  erw [Comodule.Hom.fixedMap_apply]
  congr 1
  change (CoordinateShear.termShearEquiv k A n).symm
    ((Standard.fixedTermIso k A k n).inv x).val = _
  congr 1
  cases n
  · change ((Standard.fixedTermEquiv k A k 0).symm x).val = _
    rfl
  · rename_i n
    change ((Standard.fixedTermEquiv k A k (n + 1)).symm x).val = _
    rfl

section Polynomial

variable [CharZero k] {σ : Type*} (e : A ≃ₐ[k] MvPolynomial σ k)

/-- The explicit regular-to-de Rham comparison is a homotopy equivalence when
the coordinates are polynomial in characteristic zero. -/
def regularDeRhamHomotopyEquiv :
    HomotopyEquiv (Homogeneous.complex k A A (regular_unit k A))
      (deRhamResolutionComplex k A) := by
  let I := regularInjectiveResolution k A
  let J := deRhamInjectiveResolution k A e
  let E := I.homotopyEquiv J
  have h := InjectiveResolution.descHomotopy (I := I) (J := J)
    (𝟙 (ComoduleCat.trivial k A)) (regularComparison k A) E.hom
    (by
      change Homogeneous.augmentation k A A (regular_unit k A) ≫ regularComparison k A =
        (CochainComplex.single₀ (ComoduleCat k A)).map
          (𝟙 (ComoduleCat.trivial k A)) ≫ deRhamAugmentation k A
      rw [(CochainComplex.single₀ (ComoduleCat k A)).map_id, Category.id_comp]
      exact regularComparison_augmentation k A)
    (by
      rw [(CochainComplex.single₀ (ComoduleCat k A)).map_id, Category.id_comp]
      exact I.homotopyEquiv_hom_ι J)
  exact
    { hom := regularComparison k A
      inv := E.inv
      homotopyHomInvId := (h.compRight E.inv).trans E.homotopyHomInvId
      homotopyInvHomId := (h.compLeft E.inv).trans E.homotopyInvHomId }

include e in
/-- The explicit invariant-forms comparison is a quasi-isomorphism over a
characteristic-zero field for polynomial coordinate algebras. -/
theorem quasiIso_hochschildToInvariantForms : QuasiIso (hochschildToInvariantForms k A) := by
  let E := (fixedFunctor k A).mapHomotopyEquiv (regularDeRhamHomotopyEquiv k A e)
  let F := (HomotopyEquiv.ofIso (Standard.fixedComplexIso k A k).symm).trans
    ((HomotopyEquiv.ofIso (((fixedFunctor k A).mapHomologicalComplex (ComplexShape.up ℕ)).mapIso
      (regularComplexIso k A).symm)).trans
      (E.trans (HomotopyEquiv.ofIso (deRhamFixedIso k A).symm)))
  have h : F.hom = hochschildToInvariantForms k A := by
    simp only [F, E, HomotopyEquiv.trans, HomotopyEquiv.ofIso, Functor.mapHomotopyEquiv,
      regularDeRhamHomotopyEquiv, Functor.mapIso_hom, Iso.symm_hom, Iso.symm_inv,
      hochschildToInvariantForms]
    rfl
  exact h ▸ Standard.quasiIso_of_homotopyEquiv F

/-- The explicit all-degree comparison to the actual tangent
Chevalley–Eilenberg complex. -/
def hochschildToTangentCE :
    Comodule.Cohomology.cochainComplex k A k ⟶
      LieModule.Cohomology.cochainComplex k (TangentLie k A) (TangentScalarModule k A) :=
  hochschildToInvariantForms k A ≫ invariantFormsToCECochainMap k A

include e in
/-- For a finite polynomial presentation in characteristic zero, the explicit
map computes the rational-to-Lie cohomology comparison. -/
theorem quasiIso_hochschildToTangentCE [Finite σ] : QuasiIso (hochschildToTangentCE k A) := by
  let _ := quasiIso_hochschildToInvariantForms k A e
  let _ := isIso_invariantFormsToCECochainMap_of_mvPolynomial e
  unfold hochschildToTangentCE
  infer_instance

end Polynomial

end ExoticS4.ArcGroup.Reduction
