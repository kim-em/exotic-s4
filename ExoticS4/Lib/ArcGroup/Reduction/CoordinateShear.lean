/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# Coordinate shear on tensor powers of a commutative Hopf algebra

For step A of the characteristic-zero algebraic route to X Lemma 7.9
(lines 4830–4913), functions on `(n + 1)` copies of a group `K₁ = Spec A` carry a
diagonal action of an ambient group `Spec B` and are changed into inhomogeneous
cochain coordinates `(y₁, …, yₙ, xₙ)` with consecutive ratios `yᵢ = xᵢ₋₁ xᵢ⁻¹`.

This file builds:
1. Explicit linear-coaction combinators (`tensorCoactOf`, `IsEquivariantLinearMap`,
   `isoOfEquivariantLinearEquiv`) that avoid overlapping `Comodule` instances on
   the same tensor power.
2. The 2-factor right tensor shear `rightShearEquiv` (`a ⊗ b ↦ Δ(a) * (1 ⊗ b)`) on
   any commutative Hopf algebra `A`.
3. The signed reversal `revEquiv` from right-associated `Amitsur.cochain A k n` to
   left-associated `Cohomology.cochains k A k (n + 1)` and the recursive consecutive-ratio
   shear `shearEquiv`, together with their equivariance theorems.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction.CoordinateShear

universe u

/-! ### Explicit linear-coaction helpers -/

section LinearCoact

variable {k : Type u} [CommRing k] {C : Type u} [Ring C] [Bialgebra k C]

/-- Diagonal coaction linear map built from two explicit coaction maps. -/
def tensorCoactOf {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y]
    (ρX : X →ₗ[k] X ⊗[k] C) (ρY : Y →ₗ[k] Y ⊗[k] C) :
    X ⊗[k] Y →ₗ[k] (X ⊗[k] Y) ⊗[k] C :=
  Comodule.tensorCombine (R := k) (C := C) (M := X) (N := Y) ∘ₗ
    TensorProduct.map ρX ρY

/-- Compatibility of `tensorCoactOf` with `Comodule.tensor`. -/
theorem tensorCoactOf_eq_coact {X Y : Type u} [AddCommGroup X] [Module k X] [Comodule k C X]
    [AddCommGroup Y] [Module k Y] [Comodule k C Y] :
    tensorCoactOf (C := C)
        (Comodule.coact (R := k) (C := C) (M := X))
        (Comodule.coact (R := k) (C := C) (M := Y)) =
      letI := Comodule.tensor k C X Y
      Comodule.coact (R := k) (C := C) (M := X ⊗[k] Y) := by
  refine TensorProduct.ext' fun x y => ?_
  let _ := Comodule.tensor k C X Y
  simp [tensorCoactOf]

/-- Predicate asserting that a linear map `φ : X →ₗ[k] Y` intertwines two explicit
`C`-coaction linear maps. -/
def IsEquivariantLinearMap {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y]
    (ρX : X →ₗ[k] X ⊗[k] C) (ρY : Y →ₗ[k] Y ⊗[k] C) (φ : X →ₗ[k] Y) : Prop :=
  TensorProduct.map φ LinearMap.id ∘ₗ ρX = ρY ∘ₗ φ

/-- Identity map is equivariant for any linear coaction. -/
theorem isEquivariantLinearMap_id {X : Type u} [AddCommGroup X] [Module k X]
    (ρX : X →ₗ[k] X ⊗[k] C) :
    IsEquivariantLinearMap ρX ρX LinearMap.id := by
  simp [IsEquivariantLinearMap]

/-- Composition of equivariant linear maps is equivariant. -/
theorem IsEquivariantLinearMap.comp {X Y Z : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {ρX : X →ₗ[k] X ⊗[k] C} {ρY : Y →ₗ[k] Y ⊗[k] C} {ρZ : Z →ₗ[k] Z ⊗[k] C}
    {φ : X →ₗ[k] Y} {ψ : Y →ₗ[k] Z}
    (hφ : IsEquivariantLinearMap ρX ρY φ) (hψ : IsEquivariantLinearMap ρY ρZ ψ) :
    IsEquivariantLinearMap ρX ρZ (ψ ∘ₗ φ) := by
  unfold IsEquivariantLinearMap at *
  have hmap : TensorProduct.map (ψ ∘ₗ φ) (LinearMap.id : C →ₗ[k] C) =
      TensorProduct.map ψ LinearMap.id ∘ₗ TensorProduct.map φ LinearMap.id := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp]
  rw [hmap, LinearMap.comp_assoc, hφ, ← LinearMap.comp_assoc, hψ, LinearMap.comp_assoc]

/-- Scalar multiples of equivariant linear maps are equivariant. -/
theorem IsEquivariantLinearMap.smul {X Y : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {ρX : X →ₗ[k] X ⊗[k] C} {ρY : Y →ₗ[k] Y ⊗[k] C} {φ : X →ₗ[k] Y}
    (r : k) (hφ : IsEquivariantLinearMap ρX ρY φ) :
    IsEquivariantLinearMap ρX ρY (r • φ) := by
  unfold IsEquivariantLinearMap at *
  ext x
  have hx := LinearMap.congr_fun hφ x
  have hsmul (z : X ⊗[k] C) :
      TensorProduct.map (r • φ) (LinearMap.id : C →ₗ[k] C) z =
        r • TensorProduct.map φ LinearMap.id z := by
    induction z with
    | tmul u c => simp [TensorProduct.smul_tmul']
    | add u v hu hv => simp only [map_add, smul_add, hu, hv]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at hx ⊢
  rw [hsmul, hx]

/-- Tensor product of two equivariant linear maps is equivariant for `tensorCoactOf`. -/
theorem IsEquivariantLinearMap.tensorMap {X₁ X₂ Y₁ Y₂ : Type u}
    [AddCommGroup X₁] [Module k X₁] [AddCommGroup X₂] [Module k X₂]
    [AddCommGroup Y₁] [Module k Y₁] [AddCommGroup Y₂] [Module k Y₂]
    {ρX₁ : X₁ →ₗ[k] X₁ ⊗[k] C} {ρX₂ : X₂ →ₗ[k] X₂ ⊗[k] C}
    {ρY₁ : Y₁ →ₗ[k] Y₁ ⊗[k] C} {ρY₂ : Y₂ →ₗ[k] Y₂ ⊗[k] C}
    {φ : X₁ →ₗ[k] X₂} {ψ : Y₁ →ₗ[k] Y₂}
    (hφ : IsEquivariantLinearMap ρX₁ ρX₂ φ) (hψ : IsEquivariantLinearMap ρY₁ ρY₂ ψ) :
    IsEquivariantLinearMap (tensorCoactOf ρX₁ ρY₁) (tensorCoactOf ρX₂ ρY₂)
      (TensorProduct.map φ ψ) := by
  refine TensorProduct.ext' fun x y => ?_
  have hnat := LinearMap.congr_fun
    (Comodule.tensorCombine_natural (R := k) (C := C) φ ψ)
    (ρX₁ x ⊗ₜ[k] ρY₁ y)
  have hx := LinearMap.congr_fun hφ x
  have hy := LinearMap.congr_fun hψ y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hnat hx hy
  simpa only [tensorCoactOf, LinearMap.comp_apply, TensorProduct.map_tmul, hx, hy] using hnat

/-- Tensor symmetry is equivariant over any commutative bialgebra. -/
theorem isEquivariantLinearMap_comm {B : Type u} [CommRing B] [Bialgebra k B]
    {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (ρX : X →ₗ[k] X ⊗[k] B) (ρY : Y →ₗ[k] Y ⊗[k] B) :
    IsEquivariantLinearMap (tensorCoactOf ρX ρY) (tensorCoactOf ρY ρX)
      (TensorProduct.comm k X Y).toLinearMap := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [tensorCoactOf, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  generalize ρX x = u
  generalize ρY y = v
  induction u with
  | tmul x₀ b₁ =>
    induction v with
    | tmul y₀ b₂ =>
      simp only [Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, LinearMap.id_apply, mul_comm]
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hu₁, hu₂]

/-- Tensor associator is equivariant for `tensorCoactOf`. -/
theorem isEquivariantLinearMap_assoc {X Y Z : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (ρX : X →ₗ[k] X ⊗[k] C) (ρY : Y →ₗ[k] Y ⊗[k] C) (ρZ : Z →ₗ[k] Z ⊗[k] C) :
    IsEquivariantLinearMap (tensorCoactOf (tensorCoactOf ρX ρY) ρZ)
      (tensorCoactOf ρX (tensorCoactOf ρY ρZ))
      (TensorProduct.assoc k X Y Z).toLinearMap := by
  refine TensorProduct.ext' fun xy z => ?_
  induction xy with
  | tmul x y =>
    simpa only [tensorCoactOf, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul] using
      Comodule.tensorCombine_assoc (ρX x) (ρY y) (ρZ z)
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add, hu, hv]

/-- Inverse tensor associator is equivariant for `tensorCoactOf`. -/
theorem isEquivariantLinearMap_assoc_symm {X Y Z : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (ρX : X →ₗ[k] X ⊗[k] C) (ρY : Y →ₗ[k] Y ⊗[k] C) (ρZ : Z →ₗ[k] Z ⊗[k] C) :
    IsEquivariantLinearMap (tensorCoactOf ρX (tensorCoactOf ρY ρZ))
      (tensorCoactOf (tensorCoactOf ρX ρY) ρZ)
      (TensorProduct.assoc k X Y Z).symm.toLinearMap := by
  refine TensorProduct.ext' fun x yz => ?_
  induction yz with
  | tmul y z =>
    simpa only [tensorCoactOf, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul] using
      Comodule.tensorCombine_assoc_symm (ρX x) (ρY y) (ρZ z)
  | add u v hu hv =>
    simp only [TensorProduct.tmul_add, map_add, hu, hv]

/-- Package a `LinearEquiv` satisfying `IsEquivariantLinearMap` as a bundled `Iso`
in `ComoduleCat`, retaining `e.toLinearMap` and `e.symm.toLinearMap` definitionally. -/
def isoOfEquivariantLinearEquiv {X Y : Type u}
    [AddCommGroup X] [Module k X] [Comodule k C X]
    [AddCommGroup Y] [Module k Y] [Comodule k C Y]
    (e : X ≃ₗ[k] Y)
    (he : IsEquivariantLinearMap
      (Comodule.coact (R := k) (C := C) (M := X))
      (Comodule.coact (R := k) (C := C) (M := Y)) e.toLinearMap) :
    ComoduleCat.of k C X ≅ ComoduleCat.of k C Y := by
  let hom : Comodule.Hom k C X Y := { toLinearMap := e.toLinearMap, map_coact := he }
  have h1 : e.symm.toLinearMap ∘ₗ hom.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  have h2 : hom.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext e.apply_symm_apply
  exact
    { hom := hom
      inv := { toLinearMap := e.symm.toLinearMap
               map_coact := Comodule.Hom.map_coact_of_comp_eq_id hom h1 h2 }
      hom_inv_id := Comodule.Hom.toLinearMap_injective h1
      inv_hom_id := Comodule.Hom.toLinearMap_injective h2 }

/-- Recursive diagonal linear coaction on left-associated `Cohomology.cochains k A k n`. -/
def cochainCoactLinear {A : Type u} [Ring A] [Bialgebra k A]
    (ρ : A →ₗ[k] A ⊗[k] C) :
    (n : ℕ) → Comodule.Cohomology.cochains k A k n →ₗ[k]
      Comodule.Cohomology.cochains k A k n ⊗[k] C
  | 0 => (TensorProduct.mk k k C).flip 1
  | n + 1 => tensorCoactOf (cochainCoactLinear ρ n) ρ

end LinearCoact

/-! ### Right tensor shear, reversal, and consecutive-ratio shear -/

section Shear

variable (k A : Type u) [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- Forward algebra map of the right shear `(y, x) ↦ (y x, x)` on `A ⊗ A`. -/
def rightShearHom : A ⊗[k] A →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.lift (Bialgebra.comulAlgHom k A)
    Algebra.TensorProduct.includeRight (fun _ _ => .all _ _)

/-- Inverse algebra map of the right shear `(x₀, x₁) ↦ (x₀ x₁⁻¹, x₁)` on `A ⊗ A`. -/
def rightShearInv : A ⊗[k] A →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.lift
    (toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) *
      (toConv Algebra.TensorProduct.includeRight)⁻¹).ofConv
    Algebra.TensorProduct.includeRight (fun _ _ => .all _ _)

/-- Forward right shear followed by inverse right shear is the identity. -/
theorem rightShearHom_comp_inv :
    (rightShearHom k A).comp (rightShearInv k A) = AlgHom.id k _ := by
  apply Algebra.TensorProduct.ext
  · change (rightShearHom k A).comp ((rightShearInv k A).comp Algebra.TensorProduct.includeLeft) =
      Algebra.TensorProduct.includeLeft
    rw [rightShearInv, Algebra.TensorProduct.lift_comp_includeLeft]
    apply toConv_injective
    rw [← AlgHom.mapValue_apply (H := A), map_mul, map_inv]
    simpa only [AlgHom.mapValue_apply, ofConv_toConv,
      rightShearHom, Algebra.TensorProduct.lift_comp_includeLeft,
      Algebra.TensorProduct.lift_comp_includeRight', Bialgebra.comulPoint_eq_include_mul] using
      mul_inv_cancel_right
        (toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A))
        (toConv Algebra.TensorProduct.includeRight)
  · change (rightShearHom k A).comp ((rightShearInv k A).comp Algebra.TensorProduct.includeRight) =
      Algebra.TensorProduct.includeRight
    simp [rightShearHom, rightShearInv]

/-- Inverse right shear followed by forward right shear is the identity. -/
theorem rightShearInv_comp_hom :
    (rightShearInv k A).comp (rightShearHom k A) = AlgHom.id k _ := by
  apply Algebra.TensorProduct.ext
  · change (rightShearInv k A).comp ((rightShearHom k A).comp Algebra.TensorProduct.includeLeft) =
      Algebra.TensorProduct.includeLeft
    rw [rightShearHom, Algebra.TensorProduct.lift_comp_includeLeft,
      ← ofConv_toConv (Bialgebra.comulAlgHom k A),
      Bialgebra.comulPoint_eq_include_mul, AlgHom.comp_convMul_distrib]
    simpa only [rightShearInv, Algebra.TensorProduct.lift_comp_includeLeft,
      Algebra.TensorProduct.lift_comp_includeRight', toConv_ofConv] using
      congrArg ofConv (inv_mul_cancel_right
        (toConv (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A))
        (toConv Algebra.TensorProduct.includeRight))
  · change (rightShearInv k A).comp ((rightShearHom k A).comp Algebra.TensorProduct.includeRight) =
      Algebra.TensorProduct.includeRight
    simp [rightShearHom, rightShearInv]

/-- Right tensor shear `a ⊗ b ↦ Δ(a) * (1 ⊗ b)` on a commutative Hopf algebra `A`. -/
def rightShearEquiv : A ⊗[k] A ≃ₐ[k] A ⊗[k] A :=
  AlgEquiv.ofAlgHom (rightShearHom k A) (rightShearInv k A)
    (rightShearHom_comp_inv k A) (rightShearInv_comp_hom k A)

/-- Evaluation of `rightShearEquiv` on a pure tensor. -/
@[simp]
theorem rightShearEquiv_tmul (a b : A) :
    rightShearEquiv k A (a ⊗ₜ[k] b) =
      Coalgebra.comul (R := k) a * (1 ⊗ₜ[k] b) := by
  simp [rightShearEquiv, rightShearHom]

/-- Signed reversal linear equivalence from right-associated `Amitsur.cochain A k n` to
left-associated `Cohomology.cochains k A k (n + 1)`. -/
def revEquiv : (n : ℕ) →
    Amitsur.cochain (R := k) A k n ≃ₗ[k]
      Comodule.Cohomology.cochains k A k (n + 1)
  | 0 => TensorProduct.comm k A k
  | n + 1 =>
    let e := TensorProduct.congr (LinearEquiv.refl k A) (revEquiv n) ≪≫ₗ
      TensorProduct.comm k A (Comodule.Cohomology.cochains k A k (n + 1))
    LinearEquiv.ofLinearMap
      ((-1 : k) ^ (n + 1) • e.toLinearMap)
      ((-1 : k) ^ (n + 1) • e.symm.toLinearMap)
      (by
        ext z
        have hpow : (-1 : k) ^ (n + 1) * (-1 : k) ^ (n + 1) = 1 := by
          rw [← sq, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow]
        simp [smul_smul, hpow])
      (by
        ext z
        have hpow : (-1 : k) ^ (n + 1) * (-1 : k) ^ (n + 1) = 1 := by
          rw [← sq, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow]
        simp [smul_smul, hpow])

/-- Degree-zero evaluation of `revEquiv` on pure tensors. -/
@[simp]
theorem revEquiv_zero_tmul (a : A) (r : k) :
    revEquiv k A 0 (a ⊗ₜ[k] r) = r ⊗ₜ[k] a :=
  rfl

/-- Positive-degree evaluation of `revEquiv` on pure tensors. -/
@[simp]
theorem revEquiv_succ_tmul (n : ℕ) (a : A) (x : Amitsur.cochain (R := k) A k n) :
    revEquiv k A (n + 1) (a ⊗ₜ[k] x) =
      (-1 : k) ^ (n + 1) • (revEquiv k A n x ⊗ₜ[k] a) := by
  simp [revEquiv]

/-- Recursive right-shear linear equivalence transforming `(z₀, …, zₙ)` into consecutive
ratios `(z₀ z₁⁻¹, …, zₙ₋₁ zₙ⁻¹, zₙ)`. -/
def shearEquiv : (n : ℕ) →
    Comodule.Cohomology.cochains k A k (n + 1) ≃ₗ[k]
      Comodule.Cohomology.cochains k A k n ⊗[k] A
  | 0 => LinearEquiv.refl k (k ⊗[k] A)
  | n + 1 =>
    TensorProduct.congr (shearEquiv n) (LinearEquiv.refl k A) ≪≫ₗ
      (TensorProduct.assoc k (Comodule.Cohomology.cochains k A k n) A A ≪≫ₗ
      (TensorProduct.congr
        (LinearEquiv.refl k (Comodule.Cohomology.cochains k A k n))
        (rightShearEquiv k A).toLinearEquiv ≪≫ₗ
      (TensorProduct.assoc k (Comodule.Cohomology.cochains k A k n) A A).symm))

/-- Degree-zero evaluation of `shearEquiv`. -/
@[simp]
theorem shearEquiv_zero (z : Comodule.Cohomology.cochains k A k 1) :
    shearEquiv k A 0 z = z :=
  rfl

/-- Positive-degree evaluation of `shearEquiv` on pure tensors. -/
@[simp]
theorem shearEquiv_succ_tmul (n : ℕ)
    (u : Comodule.Cohomology.cochains k A k (n + 1)) (a : A) :
    shearEquiv k A (n + 1) (u ⊗ₜ[k] a) =
      (TensorProduct.assoc k (Comodule.Cohomology.cochains k A k n) A A).symm
        ((rightShearEquiv k A).toLinearMap.lTensor
          (Comodule.Cohomology.cochains k A k n)
          (TensorProduct.assoc k (Comodule.Cohomology.cochains k A k n) A A
            (shearEquiv k A n u ⊗ₜ[k] a))) :=
  rfl

/-- Composite coordinate-shear linear equivalence from `Amitsur.cochain A k n` to
`Cohomology.cochains k A k n ⊗ A`. -/
def termShearEquiv (n : ℕ) :
    Amitsur.cochain (R := k) A k n ≃ₗ[k]
      Comodule.Cohomology.cochains k A k n ⊗[k] A :=
  revEquiv k A n ≪≫ₗ shearEquiv k A n

/-- Evaluation of `termShearEquiv`. -/
@[simp]
theorem termShearEquiv_apply (n : ℕ) (x : Amitsur.cochain (R := k) A k n) :
    termShearEquiv k A n x = shearEquiv k A n (revEquiv k A n x) :=
  rfl

/-- Equivariance of `shearEquiv` for any pair of `B`-coactions `(ρ_conj, ρ_hom)` intertwined
by `rightShearEquiv`. -/
theorem isEquivariant_shearEquiv {B : Type u} [Ring B] [Bialgebra k B]
    {ρ_conj ρ_hom : A →ₗ[k] A ⊗[k] B}
    (hShear : IsEquivariantLinearMap
      (tensorCoactOf ρ_hom ρ_hom) (tensorCoactOf ρ_conj ρ_hom)
      (rightShearEquiv k A).toLinearMap) (n : ℕ) :
    IsEquivariantLinearMap
      (cochainCoactLinear ρ_hom (n + 1))
      (tensorCoactOf (cochainCoactLinear ρ_conj n) ρ_hom)
      (shearEquiv k A n).toLinearMap := by
  induction n with
  | zero => exact isEquivariantLinearMap_id _
  | succ n ih =>
    let ρN := cochainCoactLinear ρ_conj n
    have h₁ := IsEquivariantLinearMap.tensorMap ih (isEquivariantLinearMap_id ρ_hom)
    have h₂ := isEquivariantLinearMap_assoc ρN ρ_hom ρ_hom
    have h₃ := IsEquivariantLinearMap.tensorMap (isEquivariantLinearMap_id ρN) hShear
    have h₄ := isEquivariantLinearMap_assoc_symm ρN ρ_conj ρ_hom
    have hcomp := h₁.comp (h₂.comp (h₃.comp h₄))
    refine TensorProduct.ext' fun u a => ?_
    exact LinearMap.congr_fun hcomp (u ⊗ₜ[k] a)

end Shear

section Field

variable (k B A : Type u) [Field k] [CommRing B] [Bialgebra k B]
  [CommRing A] [HopfAlgebra k A] [Comodule k B A]

/-- Equivariance of `revEquiv` from `Homogeneous.termCoaction` to `cochainCoactLinear`. -/
theorem isEquivariant_revEquiv (n : ℕ) :
    letI := Homogeneous.termCoaction k B A n
    IsEquivariantLinearMap
      (Comodule.coact (R := k) (C := B) (M := Amitsur.cochain (R := k) A k n))
      (cochainCoactLinear (Comodule.coact (R := k) (C := B) (M := A)) (n + 1))
      (revEquiv k A n).toLinearMap := by
  induction n with
  | zero =>
    let _ : Comodule k B k := Comodule.trivial
    rw [← tensorCoactOf_eq_coact]
    exact isEquivariantLinearMap_comm
      (Comodule.coact (R := k) (C := B) (M := A)) ((TensorProduct.mk k k B).flip 1)
  | succ n ih =>
    let _ := Homogeneous.termCoaction k B A n
    rw [← tensorCoactOf_eq_coact]
    refine IsEquivariantLinearMap.smul ((-1 : k) ^ (n + 1)) ?_
    exact (IsEquivariantLinearMap.tensorMap
      (isEquivariantLinearMap_id (Comodule.coact (R := k) (C := B) (M := A))) ih).comp
      (isEquivariantLinearMap_comm (Comodule.coact (R := k) (C := B) (M := A))
        (cochainCoactLinear (Comodule.coact (R := k) (C := B) (M := A)) (n + 1)))

end Field

end ExoticS4.ArcGroup.Reduction.CoordinateShear
