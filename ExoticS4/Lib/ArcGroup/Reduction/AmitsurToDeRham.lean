/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.CoordinateShear
public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamResolution

/-!
# The Amitsur-to-de Rham comparison

For the characteristic-zero proof of X Lemma 7.9 (lines 4830–4913), the
homogeneous rational resolution compares to the de Rham resolution by the
diagonal formula `a₀ ⊗ ⋯ ⊗ aₙ ↦ a₀ da₁ ⋯ daₙ`. This formula permits
naturality and equivariance to be checked before taking invariants.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero restrictScalarsIntegerGrading)
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction.AmitsurToDeRham

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

local notation "Ω" => ExteriorAlgebra A Ω[A⁄k]
local notation "AmitsurTerm" => Amitsur.cochain (R := k) A k
local notation "j" => IsScalarTower.toAlgHom k A Ω
local notation "d" => extDeriv k A

/-- The product of the differentials of every algebra factor of an Amitsur tensor. -/
def differentialProduct : (n : ℕ) → AmitsurTerm n →ₗ[k] Ω
  | 0 => LinearMap.mul' k Ω ∘ₗ TensorProduct.map (d ∘ₗ (j).toLinearMap) (Algebra.linearMap k Ω)
  | n + 1 => LinearMap.mul' k Ω ∘ₗ TensorProduct.map (d ∘ₗ (j).toLinearMap)
      (differentialProduct n)

@[simp]
theorem differentialProduct_zero_tmul (a : A) (c : k) :
    differentialProduct k A 0 (a ⊗ₜ[k] c) = d (j a) * algebraMap k Ω c :=
  rfl

@[simp]
theorem differentialProduct_succ_tmul (n : ℕ) (a : A) (x : AmitsurTerm n) :
    differentialProduct k A (n + 1) (a ⊗ₜ[k] x) = d (j a) * differentialProduct k A n x :=
  rfl

/-- Multiply the first algebra factor by the product of the differentials of the others. -/
def diagonal : (n : ℕ) → AmitsurTerm n →ₗ[k] Ω
  | 0 => LinearMap.mul' k Ω ∘ₗ TensorProduct.map (j).toLinearMap (Algebra.linearMap k Ω)
  | n + 1 => LinearMap.mul' k Ω ∘ₗ TensorProduct.map (j).toLinearMap (differentialProduct k A n)

@[simp]
theorem diagonal_zero_tmul (a : A) (c : k) :
    diagonal k A 0 (a ⊗ₜ[k] c) = j a * algebraMap k Ω c :=
  rfl

@[simp]
theorem diagonal_succ_tmul (n : ℕ) (a : A) (x : AmitsurTerm n) :
    diagonal k A (n + 1) (a ⊗ₜ[k] x) = j a * differentialProduct k A n x :=
  rfl

private theorem differentialProduct_closed (n : ℕ) (x : AmitsurTerm n) :
    d (differentialProduct k A n x) = 0 := by
  induction n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change d (d (j a) * algebraMap k Ω c) = 0
      simp [extDeriv_mul, extDeriv_algebraMap_base]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change d (d (j a) * differentialProduct k A n x) = 0
      simp [extDeriv_mul, ih]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- Differentiating the diagonal formula differentiates the first factor. -/
theorem extDeriv_diagonal (n : ℕ) (x : AmitsurTerm n) :
    d (diagonal k A n x) = differentialProduct k A n x := by
  cases n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change d (j a * algebraMap k Ω c) = d (j a) * algebraMap k Ω c
      simp [extDeriv_mul, extDeriv_algebraMap_base]
    | add x y hx hy => simp only [map_add, hx, hy]
  | succ n =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change d (j a * differentialProduct k A n x) = d (j a) * differentialProduct k A n x
      simp [extDeriv_mul, differentialProduct_closed]
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem differentialProduct_differential (n : ℕ) (x : AmitsurTerm n) :
    differentialProduct k A (n + 1) (Amitsur.differential A k n x) = 0 := by
  induction n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      erw [Amitsur.differential_zero, LinearMap.neg_apply, Amitsur.d₀_tmul]
      simp only [map_neg, map_sub]
      change -(d (j a) * (d (j 1) * algebraMap k Ω c) -
        d (j 1) * (d (j a) * algebraMap k Ω c)) = 0
      simp [extDeriv_one]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      erw [Amitsur.differential_succ_tmul]
      rw [map_sub]
      change d (j 1) * differentialProduct k A (n + 1) (a ⊗ₜ[k] x) -
        d (j a) * differentialProduct k A (n + 1) (Amitsur.differential A k n x) = 0
      simp [extDeriv_one, ih]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The homogeneous Amitsur differential becomes the exterior differential. -/
theorem diagonal_differential (n : ℕ) (x : AmitsurTerm n) :
    diagonal k A (n + 1) (Amitsur.differential A k n x) = d (diagonal k A n x) := by
  rw [extDeriv_diagonal]
  cases n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      erw [Amitsur.differential_zero, LinearMap.neg_apply, Amitsur.d₀_tmul]
      simp only [map_neg, map_sub]
      change -(j a * (d (j 1) * algebraMap k Ω c) -
        j 1 * (d (j a) * algebraMap k Ω c)) = d (j a) * algebraMap k Ω c
      simp [extDeriv_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  | succ n =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      erw [Amitsur.differential_succ_tmul]
      rw [map_sub]
      change j 1 * differentialProduct k A (n + 1) (a ⊗ₜ[k] x) -
        j a * differentialProduct k A (n + 1) (Amitsur.differential A k n x) =
        differentialProduct k A (n + 1) (a ⊗ₜ[k] x)
      rw [differentialProduct_differential k A n x]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem differentialProduct_mem_grading (n : ℕ) (x : AmitsurTerm n) :
    differentialProduct k A n x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (n + 1 : ℕ) := by
  induction n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change d (j a) * algebraMap k Ω c ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 1
      simpa only [zero_add, add_zero] using SetLike.mul_mem_graded
        (show d (j a) ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (0 + 1) from
          (isDGAlgebra k A).map_mem (algebraMap_mem_restrictScalarsIntegerGrading_zero a))
        (show algebraMap k Ω c ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 0 from
          (IsScalarTower.algebraMap_apply k A Ω c).symm ▸ algebraMap_mem_restrictScalarsIntegerGrading_zero _)
    | add x y hx hy => exact map_add (differentialProduct k A 0) x y ▸ add_mem hx hy
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change d (j a) * differentialProduct k A n x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (↑(n + 1 + 1))
      simpa only [zero_add, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)] using
        SetLike.mul_mem_graded
          (show d (j a) ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (0 + 1) from
            (isDGAlgebra k A).map_mem (algebraMap_mem_restrictScalarsIntegerGrading_zero a)) (ih x)
    | add x y hx hy => exact map_add (differentialProduct k A (n + 1)) x y ▸ add_mem hx hy

/-- The diagonal formula lands in forms of the corresponding cochain degree. -/
theorem diagonal_mem_grading (n : ℕ) (x : AmitsurTerm n) :
    diagonal k A n x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] n := by
  cases n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change j a * algebraMap k Ω c ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 0
      simpa only [zero_add, add_zero] using SetLike.mul_mem_graded
        (show j a ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 0 from algebraMap_mem_restrictScalarsIntegerGrading_zero a)
        (show algebraMap k Ω c ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 0 from
          (IsScalarTower.algebraMap_apply k A Ω c).symm ▸ algebraMap_mem_restrictScalarsIntegerGrading_zero _)
    | add x y hx hy => exact map_add (diagonal k A 0) x y ▸ add_mem hx hy
  | succ n =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change j a * differentialProduct k A n x ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] (↑(n + 1))
      simpa only [zero_add] using SetLike.mul_mem_graded
        (show j a ∈ restrictScalarsIntegerGrading k A Ω[A⁄k] 0 from algebraMap_mem_restrictScalarsIntegerGrading_zero a)
        (differentialProduct_mem_grading k A n x)
    | add x y hx hy => exact map_add (diagonal k A (n + 1)) x y ▸ add_mem hx hy

section Naturality

variable {B : Type u} [CommRing B] [Algebra k B]

/-- Apply an algebra homomorphism to every algebra factor in the Amitsur term. -/
def tensorPullback (f : A →ₐ[k] B) :
    (n : ℕ) → AmitsurTerm n →ₗ[k] Amitsur.cochain (R := k) B k n
  | 0 => TensorProduct.map f.toLinearMap LinearMap.id
  | n + 1 => TensorProduct.map f.toLinearMap (tensorPullback f n)

private theorem differentialProduct_pullback (f : A →ₐ[k] B) (n : ℕ) (x : AmitsurTerm n) :
    differentialProduct k B n (tensorPullback k A f n x) =
      TauCeti.KaehlerDeRham.map f (differentialProduct k A n x) := by
  have hdiff (a : A) :
      TauCeti.KaehlerDeRham.map f (d (j a)) =
        extDeriv k B (algebraMap B _ (f a)) := by
    rw [← (TauCeti.KaehlerDeRham.map f).map_d]
    congr 1
    exact TauCeti.KaehlerDeRham.map_algebraMap f a
  induction n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change extDeriv k B (algebraMap B _ (f a)) * algebraMap k _ c =
        TauCeti.KaehlerDeRham.map f (d (j a) * algebraMap k Ω c)
      rw [map_mul, hdiff]
      exact congrArg ((extDeriv k B (algebraMap B _ (f a))) * ·)
        ((TauCeti.KaehlerDeRham.map f).toAlgHom.commutes c).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change extDeriv k B (algebraMap B _ (f a)) *
          differentialProduct k B n (tensorPullback k A f n x) =
        TauCeti.KaehlerDeRham.map f (d (j a) * differentialProduct k A n x)
      rw [map_mul, hdiff, ih x]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The all-degree diagonal formula commutes with pullback along algebra maps. -/
theorem diagonal_pullback (f : A →ₐ[k] B) (n : ℕ) (x : AmitsurTerm n) :
    diagonal k B n (tensorPullback k A f n x) =
      TauCeti.KaehlerDeRham.map f (diagonal k A n x) := by
  cases n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change algebraMap B _ (f a) * algebraMap k _ c =
        TauCeti.KaehlerDeRham.map f (j a * algebraMap k Ω c)
      rw [map_mul]
      exact congrArg₂ (· * ·) (TauCeti.KaehlerDeRham.map_algebraMap f a).symm
        ((TauCeti.KaehlerDeRham.map f).toAlgHom.commutes c).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  | succ n =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change algebraMap B _ (f a) * differentialProduct k B n (tensorPullback k A f n x) =
        TauCeti.KaehlerDeRham.map f (j a * differentialProduct k A n x)
      rw [map_mul, differentialProduct_pullback k A f n x]
      exact congrArg (· * _) (TauCeti.KaehlerDeRham.map_algebraMap f a).symm
    | add x y hx hy => simp only [map_add, hx, hy]

end Naturality

section Coaction

open CoordinateShear

variable {B : Type u} [CommRing B] [Bialgebra k B]

local notation "τ" => (LinearMap.flip (TensorProduct.mk k k B) 1)

/-- The diagonal linear coaction on the Amitsur terms from an algebra coaction. -/
def tensorCoaction (ρ : A →ₗ[k] A ⊗[k] B) : (n : ℕ) → AmitsurTerm n →ₗ[k] AmitsurTerm n ⊗[k] B
  | 0 => tensorCoactOf ρ τ
  | n + 1 => tensorCoactOf ρ (tensorCoaction ρ n)

private theorem isEquivariant_mul (φ : Ω →ₐ[k] Ω ⊗[k] B) :
    IsEquivariantLinearMap (tensorCoactOf φ.toLinearMap φ.toLinearMap)
      φ.toLinearMap (LinearMap.mul' k Ω) := by
  have hmul : (LinearMap.mul' k Ω).rTensor B ∘ₗ Comodule.tensorCombine =
      LinearMap.mul' k (Ω ⊗[k] B) := by
    refine TensorProduct.ext' fun x y ↦ ?_
    induction x with
    | tmul a b =>
      induction y with
      | tmul c e => simp only [LinearMap.comp_apply, Comodule.tensorCombine_tmul_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
    | add x y hx hy => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) hx hy
  refine TensorProduct.ext' fun x y ↦ ?_
  exact (LinearMap.congr_fun hmul (φ x ⊗ₜ[k] φ y)).trans (map_mul φ x y).symm

private theorem isEquivariant_scalars (φ : Ω →ₐ[k] Ω ⊗[k] B) :
    IsEquivariantLinearMap τ φ.toLinearMap (Algebra.linearMap k Ω) := by
  refine LinearMap.ext fun c ↦ ?_
  exact (Algebra.TensorProduct.algebraMap_apply c).symm.trans (φ.commutes c).symm

private theorem isEquivariant_differentialProduct (ρ : A →ₗ[k] A ⊗[k] B)
    (φ : Ω →ₐ[k] Ω ⊗[k] B) (hj : IsEquivariantLinearMap ρ φ.toLinearMap (j).toLinearMap)
    (hd : IsEquivariantLinearMap φ.toLinearMap φ.toLinearMap d) (n : ℕ) :
    IsEquivariantLinearMap (tensorCoaction k A ρ n) φ.toLinearMap
      (differentialProduct k A n) := by
  induction n with
  | zero =>
    exact ((hj.comp hd).tensorMap (isEquivariant_scalars k A φ)).comp
      (isEquivariant_mul k A φ)
  | succ n ih =>
    exact ((hj.comp hd).tensorMap ih).comp (isEquivariant_mul k A φ)

/-- Equivariance of the diagonal map for any extension of the algebra coaction to
forms that commutes with the exterior differential. -/
theorem isEquivariant_diagonal (ρ : A →ₗ[k] A ⊗[k] B)
    (φ : Ω →ₐ[k] Ω ⊗[k] B) (hj : IsEquivariantLinearMap ρ φ.toLinearMap (j).toLinearMap)
    (hd : IsEquivariantLinearMap φ.toLinearMap φ.toLinearMap d) (n : ℕ) :
    IsEquivariantLinearMap (tensorCoaction k A ρ n) φ.toLinearMap (diagonal k A n) := by
  cases n with
  | zero => exact (hj.tensorMap (isEquivariant_scalars k A φ)).comp (isEquivariant_mul k A φ)
  | succ n =>
    exact (hj.tensorMap (isEquivariant_differentialProduct k A ρ φ hj hd n)).comp
      (isEquivariant_mul k A φ)

end Coaction

section RightTranslation

open CoordinateShear ExoticS4.ArcGroup.Unipotent

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

local notation "ΩH" => ExteriorAlgebra H Ω[H⁄k]
local notation "ρ" => (Coalgebra.comul (R := k) (A := H))
local notation "D" => deRhamCoactAlgHom k H

/-- The coordinate unit is invariant under right translation. -/
theorem regular_unit : Comodule.coact (R := k) (C := H) (1 : H) = 1 ⊗ₜ[k] (1 : H) :=
  Bialgebra.comul_one

private theorem tensorCoaction_eq_termCoaction (n : ℕ) :
    tensorCoaction k H ρ n =
      let _ := Homogeneous.termCoaction k H H n
      Comodule.coact (R := k) (C := H) (M := Amitsur.cochain (R := k) H k n) := by
  induction n with
  | zero =>
    let _ : Comodule k H k := Comodule.trivial
    exact tensorCoactOf_eq_coact
  | succ n ih =>
    let _ := Homogeneous.termCoaction k H H n
    rw [tensorCoaction, ih]
    exact tensorCoactOf_eq_coact

/-- The diagonal comparison from homogeneous cochains to degree-`n` forms
is equivariant for right translation. -/
def regularTermMap (n : ℕ) : Homogeneous.term k H H n ⟶ deRhamTerm k H n where
  toLinearMap := (diagonal k H n).codRestrict _ (diagonal_mem_grading k H n)
  map_coact := by
    let _ := Homogeneous.termCoaction k H H n
    refine LinearMap.ext fun x ↦ subtype_rTensor_injective k H n H ?_
    have hj : IsEquivariantLinearMap ρ (D).toLinearMap
        (IsScalarTower.toAlgHom k H ΩH).toLinearMap :=
      LinearMap.ext fun a ↦ (deRhamCoactAlgHom_algebraMap k H a).symm
    have hd : IsEquivariantLinearMap (D).toLinearMap (D).toLinearMap (extDeriv k H) :=
      LinearMap.ext fun ω ↦ (deRhamCoactAlgHom_extDeriv k H ω).symm
    have heq := isEquivariant_diagonal k H ρ D hj hd n
    rw [tensorCoaction_eq_termCoaction k H n] at heq
    change _ = (restrictScalarsIntegerGrading k H Ω[H⁄k] (n : ℤ)).subtype.rTensor H
      (deRhamGradingCoact k H (n : ℤ) ⟨diagonal k H n x, diagonal_mem_grading k H n x⟩)
    rw [subtype_rTensor_deRhamGradingCoact k H]
    change ((restrictScalarsIntegerGrading k H Ω[H⁄k] (n : ℤ)).subtype.rTensor H)
      (TensorProduct.map ((diagonal k H n).codRestrict _ (diagonal_mem_grading k H n))
        LinearMap.id (Comodule.coact (R := k) (C := H) x)) = D (diagonal k H n x)
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_def, ← LinearMap.rTensor_comp]
    exact LinearMap.congr_fun heq x

/-- The right-translation equivariant comparison of augmented resolutions. -/
def regularComparison :
    Homogeneous.complex k H H (regular_unit k H) ⟶ deRhamResolutionComplex k H where
  f := regularTermMap k H
  comm' := by
    rintro n _ rfl
    rw [Homogeneous.complex_d, deRhamResolutionComplex_d]
    let _ := Homogeneous.termCoaction k H H n
    let _ := Homogeneous.termCoaction k H H (n + 1)
    refine Comodule.Hom.ext fun x ↦ Subtype.ext ?_
    change extDeriv k H (diagonal k H n x) = diagonal k H (n + 1)
      ((Homogeneous.differential k H H (regular_unit k H) n).toLinearMap x)
    rw [Homogeneous.differential_toLinearMap]
    exact (diagonal_differential k H n x).symm

/-- The diagonal comparison lifts the identity on the trivial coefficient. -/
theorem regularComparison_augmentation :
    Homogeneous.augmentation k H H (regular_unit k H) ≫ regularComparison k H =
      deRhamAugmentation k H := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (Homogeneous.augmentation k H H (regular_unit k H)).f 0 ≫
    (regularComparison k H).f 0 = (deRhamAugmentation k H).f 0
  unfold Homogeneous.augmentation deRhamAugmentation
  erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  refine Comodule.Hom.ext fun c ↦ Subtype.ext ?_
  change (IsScalarTower.toAlgHom k H ΩH) 1 * algebraMap k ΩH c = algebraMap k ΩH c
  simp

end RightTranslation

end ExoticS4.ArcGroup.Reduction.AmitsurToDeRham
