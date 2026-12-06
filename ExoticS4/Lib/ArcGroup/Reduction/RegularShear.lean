/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.KernelCochains

/-!
# The regular homogeneous resolution in cofree coordinates

The consecutive-ratio coordinate change identifies homogeneous cochains for
right translation with the standard cofree resolution in X Lemma 7.9
(lines 4830–4913).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction.RegularShear

open CoordinateShear

universe u

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

local notation "Δ" => (Bialgebra.comulAlgHom k A)
local notation "δα" => (LinearMap.flip (TensorProduct.mk k A A) 1)

/-- The translation diagonal coaction becomes the cofree coaction after a right shear. -/
theorem isEquivariant_rightShear :
    IsEquivariantLinearMap (tensorCoactOf (Δ).toLinearMap (Δ).toLinearMap)
      (tensorCoactOf δα (Δ).toLinearMap) (rightShearEquiv k A).toLinearMap := by
  let assoc := Algebra.TensorProduct.assoc k k k A A A
  let liftLeft := Algebra.TensorProduct.map Δ (AlgHom.id k A)
  let liftRight := Algebra.TensorProduct.map (AlgHom.id k A) Δ
  have hleft (z w : A ⊗[k] A) :
      assoc ((rightShearEquiv k A).toLinearMap.rTensor A
        (Comodule.tensorCombine (z ⊗ₜ[k] w))) =
      assoc (liftLeft z) * ((1 : A) ⊗ₜ[k] w) := by
    induction z with
    | tmul a c =>
      induction w with
      | tmul b e =>
        simp only [Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
          AlgEquiv.toLinearMap_apply, rightShearEquiv_tmul, liftLeft,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change assoc ((Δ a * ((1 : A) ⊗ₜ[k] b)) ⊗ₜ[k] (c * e)) =
          assoc (Δ a ⊗ₜ[k] c) * assoc (((1 : A) ⊗ₜ[k] b) ⊗ₜ[k] e)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add, add_mul, hu, hv]
  have hright (z : A ⊗[k] A) :
      assoc (tensorCoactOf δα (Δ).toLinearMap z) = liftRight z := by
    induction z with
    | tmul a b =>
      dsimp only [tensorCoactOf, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.flip_apply, TensorProduct.mk_apply, liftRight, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, AlgHom.toLinearMap_apply]
      generalize Δ b = w
      induction w with
      | tmul c e =>
        simp [Comodule.tensorCombine_tmul_tmul, assoc]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv =>
      simp only [map_add, hu, hv]
  refine TensorProduct.ext' fun a b ↦ assoc.injective ?_
  change assoc ((rightShearEquiv k A).toLinearMap.rTensor A
      (Comodule.tensorCombine (Δ a ⊗ₜ[k] Δ b))) =
    assoc (tensorCoactOf δα (Δ).toLinearMap (rightShearEquiv k A (a ⊗ₜ[k] b)))
  rw [hleft, hright, rightShearEquiv_tmul, map_mul]
  have hcoassoc : assoc (liftLeft (Δ a)) = liftRight (Δ a) := Coalgebra.coassoc_apply a
  rw [hcoassoc]
  congr 1

/-- Scalar coefficients use the trivial right comodule. -/
local instance regularTrivialScalarComodule : Comodule k A k := Comodule.trivial

private theorem trivialDiagonal (n : ℕ) :
    cochainCoactLinear δα n =
      (TensorProduct.mk k (Comodule.Cohomology.cochains k A k n) A).flip 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [cochainCoactLinear]
    rw [ih]
    refine TensorProduct.ext' fun x a ↦ ?_
    simp [tensorCoactOf, Comodule.tensorCombine_tmul_tmul]

/-- Combining a trivial coaction with right translation gives the cofree coaction. -/
theorem cofreeDiagonal (n : ℕ) :
    tensorCoactOf (cochainCoactLinear δα n) (Δ).toLinearMap =
      Comodule.cofreeCoact k A (Comodule.Cohomology.cochains k A k n) := by
  rw [trivialDiagonal]
  refine TensorProduct.ext' fun x a ↦ ?_
  rw [Comodule.cofreeCoact_tmul]
  change Comodule.tensorCombine ((x ⊗ₜ[k] (1 : A)) ⊗ₜ[k] Δ a) =
    (TensorProduct.assoc k _ A A).symm (x ⊗ₜ[k] Δ a)
  generalize Δ a = z
  induction z with
  | tmul b c => simp [Comodule.tensorCombine_tmul_tmul]
  | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]

/-- The regular homogeneous term becomes the standard cofree term after the
consecutive-ratio change of coordinates. -/
def regularTermIso (n : ℕ) : Homogeneous.term k A A n ≅ Standard.term k A k n := by
  let _ := Homogeneous.termCoaction k A A n
  let _ := Comodule.cofree k A (Comodule.Cohomology.cochains k A k n)
  refine isoOfEquivariantLinearEquiv (termShearEquiv k A n) ?_
  have hshear := isEquivariant_shearEquiv k A (isEquivariant_rightShear k A) n
  rw [cofreeDiagonal] at hshear
  exact (isEquivariant_revEquiv k A A n).comp hshear

/-- The cofree-coordinate isomorphism commutes with the resolution differential. -/
def regularComplexIso :
    Homogeneous.complex k A A
      (show Coalgebra.comul (R := k) (1 : A) = 1 ⊗ₜ[k] (1 : A) from Bialgebra.comul_one) ≅
      Standard.complex k A k :=
  HomologicalComplex.Hom.isoOfComponents (regularTermIso k A) (by
    rintro n _ rfl
    rw [Homogeneous.complex_d, Standard.complex_d]
    let _ := Homogeneous.termCoaction k A A n
    let _ := Homogeneous.termCoaction k A A (n + 1)
    let _ := Comodule.cofree k A (Comodule.Cohomology.cochains k A k n)
    let _ := Comodule.cofree k A (Comodule.Cohomology.cochains k A k (n + 1))
    apply Comodule.Hom.toLinearMap_injective
    change (Standard.differential k A k n).toLinearMap ∘ₗ (termShearEquiv k A n).toLinearMap =
      (termShearEquiv k A (n + 1)).toLinearMap ∘ₗ
        (Homogeneous.differential k A A _ n).toLinearMap
    rw [Homogeneous.differential_toLinearMap, Standard.differential_toLinearMap]
    exact (termShearEquiv_comp_differential k A n).symm)

end ExoticS4.ArcGroup.Reduction.RegularShear
