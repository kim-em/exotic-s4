/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Basic
public import ExoticS4.Lib.ArcGroup.Reduction.KernelResolution
public import ExoticS4.Lib.ArcGroup.Reduction.Shapiro
import Mathlib.Tactic.Module

/-!
# Identification of the fixed homogeneous complex and Step A of X Lemma 7.9

For step A of the characteristic-zero algebraic route to X Lemma 7.9
(lines 4830–4913), this file completes the identification of the fixed
homogeneous complex (including its differential) with the constant-group-invariant
inhomogeneous Hochschild cochains `(O(K₁)^{⊗•})^G`, and derives the Step A
chain homotopy equivalence, quasi-isomorphism, and rational cohomology
isomorphism:

1. `termShearEquiv_comp_differential`: on any commutative Hopf algebra `A`, the
   coordinate shear `CoordinateShear.termShearEquiv` intertwines
   `Amitsur.differential A k n` with `Standard.augLinear k A k (n + 1)`.
2. `kernelCochainComplex`: for any split coordinate Hopf morphism `f : D ⟶ B`,
   `s : B ⟶ D` (`f ≫ s = 𝟙 D`), the Hochschild differential
   `Comodule.Cohomology.d k (SplitKernel.kernel f) k n` is `D`-equivariant for
   the diagonal conjugation coaction, assembling into a cochain complex in
   `ComoduleCat k D` whose underlying `ModuleCat k` complex is isomorphic to
   `Comodule.Cohomology.cochainComplex k (SplitKernel.kernel f) k`.
3. `fixedHomogeneousIso`: `termInducedIso` followed by degree-zero Shapiro
   (`inducedFixedIso`) commutes with the differentials, giving an isomorphism of
   cochain complexes between `fixedComplex k B (Homogeneous.complex ...)` and
   `fixedComplex k D (kernelCochainComplex f s hs)`.
4. `arcStepAHomotopyEquiv`, `arcStepA_quasiIso`, `arcStepACohomologyIso` (and
   rank-two `[CharZero k]` specializations for `SL2Arc k` and `PGL2Arc k`):
   when `H` is linearly reductive over `k`, the Hochschild complex of
   `positiveLoopHopfAlgebra k H` with trivial coefficients is homotopy equivalent
   (hence quasi-isomorphic) to `fixedComplex k H (arcKernelCochainComplex k H)`.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct
open ExoticS4.ArcGroup.Reduction.CoordinateShear
open ExoticS4.ArcGroup.Reduction.SplitInduced

-- Arc points involve both a direct limit and Weil restriction.
set_option maxSynthPendingDepth 6

namespace ExoticS4.ArcGroup.Reduction

universe u

/-! ### Part 1: Differential comparison across the coordinate shear -/

section ShearDifferential

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

attribute [local instance] Comodule.trivial

/-- Left-associated homogeneous differential on `Cohomology.cochains k A k (n + 1)`
obtained by transporting `Amitsur.differential A k n` across `revEquiv`. -/
def leftHomogeneousDiff : (n : ℕ) →
    Comodule.Cohomology.cochains k A k (n + 1) →ₗ[k]
      Comodule.Cohomology.cochains k A k (n + 2)
  | 0 =>
    ((TensorProduct.mk k k A).flip 1).rTensor A -
      (TensorProduct.mk k (Comodule.Cohomology.cochains k A k 1) A).flip 1
  | n + 1 =>
    (leftHomogeneousDiff n).rTensor A +
      (-1 : k) ^ (n + 2) •
        (TensorProduct.mk k (Comodule.Cohomology.cochains k A k (n + 2)) A).flip 1

/-- Signed tensor reversal intertwines `Amitsur.differential` with `leftHomogeneousDiff`. -/
theorem revEquiv_comp_differential (n : ℕ) :
    (revEquiv k A (n + 1)).toLinearMap ∘ₗ Amitsur.differential (R := k) A k n =
      leftHomogeneousDiff k A n ∘ₗ (revEquiv k A n).toLinearMap := by
  induction n with
  | zero =>
    refine TensorProduct.ext' fun a r => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Amitsur.differential_zero,
      LinearMap.neg_apply, Amitsur.d₀_tmul, map_neg, map_sub]
    rw [revEquiv_succ_tmul k A 0 1 (a ⊗ₜ[k] r), revEquiv_succ_tmul k A 0 a (1 ⊗ₜ[k] r),
      revEquiv_zero_tmul, revEquiv_zero_tmul]
    simp only [zero_add, pow_one, leftHomogeneousDiff, LinearMap.sub_apply,
      LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
    module
  | succ n ih =>
    refine TensorProduct.ext' fun a x => ?_
    have hx := LinearMap.congr_fun ih x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    erw [Amitsur.differential_succ_tmul (R := k) A k n a x]
    rw [map_sub, revEquiv_succ_tmul k A (n + 1) 1 (a ⊗ₜ[k] x),
      revEquiv_succ_tmul k A (n + 1) a (Amitsur.differential (R := k) A k n x), hx,
      revEquiv_succ_tmul k A n a x, TensorProduct.smul_tmul', smul_smul,
      TensorProduct.smul_tmul']
    dsimp only [leftHomogeneousDiff]
    rw [map_smul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.smul_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, smul_add, smul_smul,
      mul_comm ((-1 : k) ^ (n + 1)) ((-1 : k) ^ (n + 2))]
    have hneg : -((-1 : k) ^ (n + 2) • (leftHomogeneousDiff k A n (revEquiv k A n x) ⊗ₜ[k] a)) =
        (-1 : k) ^ (n + 1) • (leftHomogeneousDiff k A n (revEquiv k A n x) ⊗ₜ[k] a) := by
      rw [pow_succ (-1 : k) (n + 1), mul_neg_one, neg_smul, neg_neg]
    rw [sub_eq_add_neg, hneg, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    exact add_comm _ _

/-- Single-step right shear on the last two tensor factors of `(X ⊗ A) ⊗ A`. -/
def stepShear (X : Type u) [AddCommGroup X] [Module k X] :
    (X ⊗[k] A) ⊗[k] A →ₗ[k] (X ⊗[k] A) ⊗[k] A :=
  (TensorProduct.assoc k X A A).symm.toLinearMap ∘ₗ
    (rightShearEquiv k A).toLinearMap.lTensor X ∘ₗ
      (TensorProduct.assoc k X A A).toLinearMap

/-- Evaluation of `stepShear` on `((x ⊗ a) ⊗ b)`. -/
@[simp]
theorem stepShear_tmul_tmul {X : Type u} [AddCommGroup X] [Module k X]
    (x : X) (a b : A) :
    stepShear k A X ((x ⊗ₜ[k] a) ⊗ₜ[k] b) =
      (TensorProduct.assoc k X A A).symm (x ⊗ₜ[k] (Coalgebra.comul (R := k) a * (1 ⊗ₜ[k] b))) := by
  simp [stepShear]

/-- Naturality of `stepShear` in the left tensor factor `X`. -/
theorem stepShear_comp_rTensor_rTensor {X Y : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] (g : X →ₗ[k] Y) :
    stepShear k A Y ∘ₗ (g.rTensor A).rTensor A =
      (g.rTensor A).rTensor A ∘ₗ stepShear k A X := by
  refine TensorProduct.ext' fun xa b => ?_
  induction xa with
  | tmul x a =>
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, stepShear_tmul_tmul]
    generalize Coalgebra.comul (R := k) a * (1 ⊗ₜ[k] b) = w
    induction w with
    | tmul a₁ a₂ => simp
    | add w₁ w₂ hw₁ hw₂ => simp only [TensorProduct.tmul_add, map_add, hw₁, hw₂]
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]

/-- Coassociativity of `A` makes `stepShear` commute with `(cofreeCoact k A X).rTensor A`. -/
theorem stepShear_comp_cofreeCoact_rTensor (X : Type u) [AddCommGroup X] [Module k X] :
    stepShear k A (X ⊗[k] A) ∘ₗ (Comodule.cofreeCoact k A X).rTensor A =
      (Comodule.cofreeCoact k A X).rTensor A ∘ₗ stepShear k A X := by
  refine TensorProduct.ext' fun xa b => ?_
  induction xa with
  | tmul x a =>
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, Comodule.cofreeCoact_tmul,
      stepShear_tmul_tmul]
    let Ψ : A ⊗[k] (A ⊗[k] A) →ₗ[k] ((X ⊗[k] A) ⊗[k] A) ⊗[k] A :=
      (TensorProduct.assoc k (X ⊗[k] A) A A).symm.toLinearMap ∘ₗ
        (TensorProduct.assoc k X A (A ⊗[k] A)).symm.toLinearMap ∘ₗ
          TensorProduct.mk k X (A ⊗[k] (A ⊗[k] A)) x ∘ₗ
            (LinearMap.mulRight k (1 ⊗ₜ[k] b)).lTensor A
    have hL (u : A ⊗[k] A) :
        stepShear k A (X ⊗[k] A) ((TensorProduct.assoc k X A A).symm (x ⊗ₜ[k] u) ⊗ₜ[k] b) =
          Ψ ((Coalgebra.comul (R := k) (A := A)).lTensor A u) := by
      induction u with
      | tmul u₁ u₂ =>
        simp only [TensorProduct.assoc_symm_tmul, stepShear_tmul_tmul, LinearMap.lTensor_tmul,
          Ψ, LinearMap.comp_apply, LinearMap.mulRight_apply, TensorProduct.mk_apply,
          LinearEquiv.coe_toLinearMap]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu₁, hu₂]
    have hR (u : A ⊗[k] A) :
        (Comodule.cofreeCoact k A X).rTensor A
            ((TensorProduct.assoc k X A A).symm (x ⊗ₜ[k] (u * (1 ⊗ₜ[k] b)))) =
          Ψ (TensorProduct.assoc k A A A ((Coalgebra.comul (R := k) (A := A)).rTensor A u)) := by
      induction u with
      | tmul u₁ u₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, Comodule.cofreeCoact_tmul]
        generalize Coalgebra.comul (R := k) u₁ = v
        induction v with
        | tmul v₁ v₂ =>
          simp [Ψ, Algebra.TensorProduct.tmul_mul_tmul]
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hv₁, hv₂]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [add_mul, TensorProduct.tmul_add, map_add, hu₁, hu₂]
    rw [hL, hR, Coalgebra.coassoc_apply]
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]

/-- `stepShear` commutes with `(Standard.augLinear k A k (m + 1)).rTensor A` in every degree. -/
theorem stepShear_comp_augLinear_succ_rTensor (m : ℕ) :
    stepShear k A (Comodule.Cohomology.cochains k A k (m + 1)) ∘ₗ
        (Standard.augLinear k A k (m + 1)).rTensor A =
      (Standard.augLinear k A k (m + 1)).rTensor A ∘ₗ
        stepShear k A (Comodule.Cohomology.cochains k A k m) := by
  dsimp only [Standard.augLinear]
  rw [LinearMap.rTensor_add, LinearMap.rTensor_smul, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_smul, LinearMap.smul_comp,
    stepShear_comp_rTensor_rTensor k A (Standard.augLinear k A k m),
    stepShear_comp_cofreeCoact_rTensor k A (Comodule.Cohomology.cochains k A k m)]

/-- Evaluating `shearEquiv (n + 1)` on `u ⊗ 1` gives `cofreeCoact (shearEquiv n u)`. -/
theorem shearEquiv_succ_tmul_one (n : ℕ)
    (u : Comodule.Cohomology.cochains k A k (n + 1)) :
    shearEquiv k A (n + 1) (u ⊗ₜ[k] (1 : A)) =
      Comodule.cofreeCoact k A (Comodule.Cohomology.cochains k A k n) (shearEquiv k A n u) := by
  rw [shearEquiv_succ_tmul]
  generalize shearEquiv k A n u = w
  induction w with
  | tmul c a =>
    simp [Comodule.cofreeCoact_tmul, ← Algebra.TensorProduct.one_def]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [TensorProduct.add_tmul, map_add, hw₁, hw₂]

/-- The consecutive-ratio shear intertwines `leftHomogeneousDiff` with `Standard.augLinear`. -/
theorem shearEquiv_comp_leftHomogeneousDiff (n : ℕ) :
    (shearEquiv k A (n + 1)).toLinearMap ∘ₗ leftHomogeneousDiff k A n =
      Standard.augLinear k A k (n + 1) ∘ₗ (shearEquiv k A n).toLinearMap := by
  induction n with
  | zero =>
    refine TensorProduct.ext' fun r a => ?_
    let r0 : k := r
    change (shearEquiv k A (0 + 1)) (leftHomogeneousDiff k A 0 (r0 ⊗ₜ[k] a)) =
      Standard.augLinear k A k (0 + 1) (shearEquiv k A 0 (r0 ⊗ₜ[k] a))
    dsimp only [leftHomogeneousDiff, Standard.augLinear]
    rw [LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, map_sub,
      shearEquiv_succ_tmul k A 0 (r0 ⊗ₜ[k] 1) a, shearEquiv_succ_tmul k A 0 (r0 ⊗ₜ[k] a) 1,
      shearEquiv_zero k A (r0 ⊗ₜ[k] 1), shearEquiv_zero k A (r0 ⊗ₜ[k] a),
      LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.smul_apply,
      Comodule.cofreeCoact_tmul]
    change (TensorProduct.assoc k k A A).symm
          ((rightShearEquiv k A).toLinearMap.lTensor k
            (TensorProduct.assoc k k A A ((r0 ⊗ₜ[k] 1) ⊗ₜ[k] a))) -
        (TensorProduct.assoc k k A A).symm
          ((rightShearEquiv k A).toLinearMap.lTensor k
            (TensorProduct.assoc k k A A ((r0 ⊗ₜ[k] a) ⊗ₜ[k] 1))) =
      (r0 ⊗ₜ[k] (1 : A)) ⊗ₜ[k] a +
        (-1 : k) ^ (0 + 1) • (TensorProduct.assoc k k A A).symm (r0 ⊗ₜ[k] Coalgebra.comul a)
    simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply,
      rightShearEquiv_tmul, Bialgebra.comul_one, one_mul, ← Algebra.TensorProduct.one_def,
      mul_one, TensorProduct.assoc_symm_tmul, zero_add, pow_one]
    module
  | succ n ih =>
    refine TensorProduct.ext' fun u a => ?_
    have hu := LinearMap.congr_fun ih u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hu ⊢
    dsimp only [leftHomogeneousDiff]
    rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul,
      LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
      shearEquiv_succ_tmul_one]
    have hstep : shearEquiv k A (n + 2) (leftHomogeneousDiff k A n u ⊗ₜ[k] a) =
        (Standard.augLinear k A k (n + 1)).rTensor A (shearEquiv k A (n + 1) (u ⊗ₜ[k] a)) := by
      change stepShear k A (Comodule.Cohomology.cochains k A k (n + 1))
          (shearEquiv k A (n + 1) (leftHomogeneousDiff k A n u) ⊗ₜ[k] a) =
        (Standard.augLinear k A k (n + 1)).rTensor A
          (stepShear k A (Comodule.Cohomology.cochains k A k n) (shearEquiv k A n u ⊗ₜ[k] a))
      rw [hu]
      exact LinearMap.congr_fun (stepShear_comp_augLinear_succ_rTensor k A n)
        (shearEquiv k A n u ⊗ₜ[k] a)
    rw [hstep]
    rfl

/-- `termShearEquiv` intertwines `Amitsur.differential A k n` with
`Standard.augLinear k A k (n + 1)` in every degree `n`. -/
theorem termShearEquiv_comp_differential (n : ℕ) :
    (termShearEquiv k A (n + 1)).toLinearMap ∘ₗ Amitsur.differential (R := k) A k n =
      Standard.augLinear k A k (n + 1) ∘ₗ (termShearEquiv k A n).toLinearMap := by
  have h1 : (termShearEquiv k A (n + 1)).toLinearMap =
      (shearEquiv k A (n + 1)).toLinearMap ∘ₗ (revEquiv k A (n + 1)).toLinearMap := rfl
  have h2 : (termShearEquiv k A n).toLinearMap =
      (shearEquiv k A n).toLinearMap ∘ₗ (revEquiv k A n).toLinearMap := rfl
  rw [h1, h2, LinearMap.comp_assoc, revEquiv_comp_differential,
    ← LinearMap.comp_assoc, shearEquiv_comp_leftHomogeneousDiff, LinearMap.comp_assoc]

end ShearDifferential

/-! ### Part 2: Equivariant kernel Hochschild complex and fixed-complex isomorphism -/

section SplitKernelCochains

variable {k : Type u} [Field k]
variable {D B : _root_.CommHopfAlgCat.{u} k} (f : D ⟶ B) (s : B ⟶ D)
  (hs : f ≫ s = 𝟙 D)

include hs

local instance : Nontrivial (SplitKernel.kernel f) := Bialgebra.nontrivial k

/-- Unit invariance for `SplitKernel.comoduleAlgebra`. -/
theorem splitKernel_coact_one :
    letI := SplitKernel.comoduleAlgebra f s hs
    Comodule.coact (R := k) (C := B) (1 : SplitKernel.kernel f) = 1 ⊗ₜ[k] (1 : B) := by
  let _ := SplitKernel.comoduleAlgebra f s hs
  simpa only [Algebra.TensorProduct.one_def] using
    (ComoduleAlgebra.coact_one (R := k) (H := B) (A := SplitKernel.kernel f))

/-- Bundled `B`-comodule `(Corestrict f N) ⊗ SplitKernel.kernel f`. -/
@[implicit_reducible] def inflatedKernelObj (N : ComoduleCat.{u, u, u} k D) :
    ComoduleCat.{u, u, u} k B :=
  letI := inflatedKernelTensor f s hs N
  ComoduleCat.of k B (N ⊗[k] SplitKernel.kernel f)

/-- Appending `1 : SplitKernel.kernel f` as a morphism in `ComoduleCat k D` into the
`s`-corestriction of `inflatedKernelObj f s hs N`. -/
def appendKernelUnitHom (N : ComoduleCat.{u, u, u} k D) :
    N ⟶ (ComoduleCat.corestrict s.hom.toCoalgHom).obj (inflatedKernelObj f s hs N) := by
  let _ := inflatedKernelTensor f s hs N
  let _ : Comodule k D (N ⊗[k] SplitKernel.kernel f) := Comodule.Corestrict s.hom.toCoalgHom
  refine
    { toLinearMap := (TensorProduct.mk k N (SplitKernel.kernel f)).flip 1
      map_coact := ?_ }
  apply LinearMap.ext
  intro m
  have hsf : s.hom.toAlgHom.toLinearMap ∘ₗ f.hom.toCoalgHom.toLinearMap = LinearMap.id := by
    ext d
    exact AlgHom.congr_fun (congrArg (fun g : D ⟶ D => g.hom.toAlgHom) hs) d
  have hpush := LinearMap.congr_fun
    (Comodule.lTensor_comp_tensorCombine (R := k) (M := N) (N := SplitKernel.kernel f)
      s.hom.toAlgHom)
    (TensorProduct.map LinearMap.id f.hom.toCoalgHom.toLinearMap
      (Comodule.coact (R := k) (C := D) m) ⊗ₜ[k] (1 ⊗ₜ[k] (1 : B)))
  simp only [LinearMap.lTensor_def, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.map_map, LinearMap.id_comp, hsf, TensorProduct.map_id, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, map_one] at hpush
  simp only [LinearMap.comp_apply]
  change TensorProduct.map ((TensorProduct.mk k N (SplitKernel.kernel f)).flip 1) LinearMap.id
      (Comodule.coact (R := k) (C := D) m) =
    Comodule.corestrictCoact s.hom.toCoalgHom (m ⊗ₜ[k] (1 : SplitKernel.kernel f))
  have htmul : Comodule.coact (R := k) (C := B) (m ⊗ₜ[k] (1 : SplitKernel.kernel f)) =
      Comodule.tensorCombine (R := k) (C := B) (M := N) (N := SplitKernel.kernel f)
        (TensorProduct.map LinearMap.id f.hom.toCoalgHom.toLinearMap
          (Comodule.coact (R := k) (C := D) m) ⊗ₜ[k] (1 ⊗ₜ[k] (1 : B))) := by
    let _ : Comodule k B N := Comodule.Corestrict f.hom.toCoalgHom
    let _ := SplitKernel.comoduleAlgebra f s hs
    rw [Comodule.tensor_coact, Comodule.tensorCoact_tmul, splitKernel_coact_one f s hs]
    rfl
  rw [Comodule.corestrictCoact_apply, htmul]
  refine Eq.trans ?_ hpush.symm
  generalize Comodule.coact (R := k) (C := D) m = u
  induction u with
  | tmul m₀ d₀ => simp
  | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]

/-- Bundled `ComoduleCat k D` version of `SplitInduced.evalKernelHom`. -/
def evalKernelCatHom (N : ComoduleCat.{u, u, u} k D) :
    (ComoduleCat.corestrict s.hom.toCoalgHom).obj (inflatedKernelObj f s hs N) ⟶ N :=
  evalKernelHom f s hs N

/-- Transport of `Homogeneous.differential` across `termShearIso` in `ComoduleCat k B`. -/
def shearedHomogeneousDiff (n : ℕ) :
    inflatedKernelObj f s hs (kernelCochainTerm f s hs n) ⟶
      inflatedKernelObj f s hs (kernelCochainTerm f s hs (n + 1)) :=
  letI := SplitKernel.comoduleAlgebra f s hs
  (termShearIso f s hs n).inv ≫
    Homogeneous.differential k B (SplitKernel.kernel f) (splitKernel_coact_one f s hs) n ≫
      (termShearIso f s hs (n + 1)).hom

/-- Underlying linear map of `shearedHomogeneousDiff n` is `Standard.augLinear (n + 1)`. -/
theorem shearedHomogeneousDiff_toLinearMap (n : ℕ) :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    (shearedHomogeneousDiff f s hs n : Comodule.Hom k B _ _).toLinearMap =
      Standard.augLinear k (SplitKernel.kernel f) k (n + 1) := by
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  let _ := SplitKernel.comoduleAlgebra f s hs
  let _ := Homogeneous.termCoaction k B (SplitKernel.kernel f) n
  let _ := Homogeneous.termCoaction k B (SplitKernel.kernel f) (n + 1)
  have hd := Homogeneous.differential_toLinearMap k B (SplitKernel.kernel f)
    (splitKernel_coact_one f s hs) n
  have hcomm := termShearEquiv_comp_differential k (SplitKernel.kernel f) n
  apply LinearMap.ext
  intro z
  have hz := LinearMap.congr_fun hcomm ((termShearEquiv k (SplitKernel.kernel f) n).symm z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at hz
  change (termShearEquiv k (SplitKernel.kernel f) (n + 1))
    ((Homogeneous.differential k B (SplitKernel.kernel f)
      (splitKernel_coact_one f s hs) n).toLinearMap
        ((termShearEquiv k (SplitKernel.kernel f) n).symm z)) = _
  rw [hd]
  exact hz

/-- The inhomogeneous Hochschild differential `Comodule.Cohomology.d k (SplitKernel.kernel f) k n`
is a morphism of `D`-comodules under the conjugation coaction. -/
def kernelCochainDiff (n : ℕ) :
    kernelCochainTerm f s hs n ⟶ kernelCochainTerm f s hs (n + 1) := by
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  let compositeD : kernelCochainTerm f s hs n ⟶ kernelCochainTerm f s hs (n + 1) :=
    appendKernelUnitHom f s hs (kernelCochainTerm f s hs n) ≫
      (ComoduleCat.corestrict s.hom.toCoalgHom).map (shearedHomogeneousDiff f s hs n) ≫
        evalKernelCatHom f s hs (kernelCochainTerm f s hs (n + 1))
  refine
    { toLinearMap := Comodule.Cohomology.d k (SplitKernel.kernel f) k n
      map_coact := ?_ }
  have hlin : (compositeD : Comodule.Hom k D _ _).toLinearMap =
      Comodule.Cohomology.d k (SplitKernel.kernel f) k n := by
    apply LinearMap.ext
    intro x
    change Comodule.cofreeCounit k (SplitKernel.kernel f)
        (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k (n + 1))
        ((shearedHomogeneousDiff f s hs n : Comodule.Hom k B _ _).toLinearMap
          (x ⊗ₜ[k] (1 : SplitKernel.kernel f))) = _
    rw [shearedHomogeneousDiff_toLinearMap, Standard.augLinear_succ_tmul_one]
    simp
  rw [← hlin]
  exact (compositeD : Comodule.Hom k D _ _).map_coact

/-- Underlying linear map of `kernelCochainDiff`. -/
@[simp]
theorem kernelCochainDiff_toLinearMap (n : ℕ) :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    (kernelCochainDiff f s hs n : Comodule.Hom k D _ _).toLinearMap =
      Comodule.Cohomology.d k (SplitKernel.kernel f) k n :=
  rfl

/-- Successive `D`-equivariant Hochschild differentials compose to zero. -/
theorem kernelCochainDiff_comp (n : ℕ) :
    kernelCochainDiff f s hs n ≫ kernelCochainDiff f s hs (n + 1) = 0 := by
  let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  apply Comodule.Hom.toLinearMap_injective
  change ((kernelCochainDiff f s hs (n + 1) : Comodule.Hom k D _ _).comp
    (kernelCochainDiff f s hs n)).toLinearMap = 0
  rw [Comodule.Hom.comp_toLinearMap, kernelCochainDiff_toLinearMap, kernelCochainDiff_toLinearMap]
  exact Comodule.Cohomology.d_comp_d k (SplitKernel.kernel f) k n

/-- The Hochschild cochain complex of `SplitKernel.kernel f` with trivial coefficients,
viewed as a cochain complex in `ComoduleCat k D` under conjugation. -/
def kernelCochainComplex : CochainComplex (ComoduleCat.{u, u, u} k D) ℕ :=
  CochainComplex.of (kernelCochainTerm f s hs) (kernelCochainDiff f s hs)
    (kernelCochainDiff_comp f s hs)

/-- Adjacent differentials of `kernelCochainComplex`. -/
@[simp]
theorem kernelCochainComplex_d (n : ℕ) :
    (kernelCochainComplex f s hs).d n (n + 1) = kernelCochainDiff f s hs n :=
  CochainComplex.of_d _ _ n

/-- Forgetting the `D`-coaction on `kernelCochainComplex` recovers the actual
Hochschild complex `Comodule.Cohomology.cochainComplex k (SplitKernel.kernel f) k`. -/
def forgetKernelCochainComplexIso :
    letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    (((forget₂ (ComoduleCat.{u, u, u} k D) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (kernelCochainComplex f s hs)) ≅
      Comodule.Cohomology.cochainComplex k (SplitKernel.kernel f) k := by
  letI : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
  exact HomologicalComplex.Hom.isoOfComponents
    (fun n => LinearEquiv.toModuleIso (LinearEquiv.refl k
      (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)))
    (by
      rintro n _ rfl
      apply ModuleCat.hom_ext
      ext x
      dsimp only [Functor.mapHomologicalComplex_obj_d]
      rw [kernelCochainComplex_d, Comodule.Cohomology.cochainComplex_d_succ]
      rfl)

/-- Degree-`n` module isomorphism on `fixedFunctor` objects between fixed vectors of
`Homogeneous.term` and `D`-invariant degree-`n` Hochschild cochains of `SplitKernel.kernel f`. -/
def fixedHomogeneousTermIsoAux (n : ℕ) :
    (letI := SplitKernel.comoduleAlgebra f s hs
     (fixedFunctor k B).obj (Homogeneous.term k B (SplitKernel.kernel f) n)) ≅
      (fixedFunctor k D).obj (kernelCochainTerm f s hs n) :=
  letI := SplitKernel.comoduleAlgebra f s hs
  (fixedFunctor k B).mapIso (termInducedIso f s hs n) ≪≫
    (inducedFixedIso s.hom.toCoalgHom (map_one s.hom)).app (kernelCochainTerm f s hs n)

/-- Inverse of `fixedHomogeneousTermIsoAux` acts by appending `1 : A` and applying
`(termShearEquiv k A n).symm`. -/
theorem fixedHomogeneousTermIsoAux_inv_val (n : ℕ)
    (c : Comodule.fixedSubcomodule k D (kernelCochainTerm f s hs n)) :
    letI := SplitKernel.comoduleAlgebra f s hs
    ((fixedHomogeneousTermIsoAux f s hs n).inv c).val =
      (termShearEquiv k (SplitKernel.kernel f) n).symm
        (c.val ⊗ₜ[k] (1 : SplitKernel.kernel f)) := by
  let _ := SplitKernel.comoduleAlgebra f s hs
  let _ := kernelCochainCoaction f s hs n
  dsimp only [fixedHomogeneousTermIsoAux, Iso.trans_inv, Functor.mapIso_inv,
    NatIso.ofComponents_inv_app, inducedFixedIso]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change ((termInducedIso f s hs n).inv.fixedMap
    (inducedFixedLift s.hom.toCoalgHom (map_one s.hom) (kernelCochainTerm f s hs n) c)).val = _
  rw [Comodule.Hom.fixedMap_apply]
  change (termShearEquiv k (SplitKernel.kernel f) n).symm
    ((splitInducedLinearEquiv f s hs
      (Comodule.Cohomology.cochains k (SplitKernel.kernel f) k n)).symm
        ⟨c.val ⊗ₜ[k] (1 : B), _⟩) = _
  rw [splitInducedLinearEquiv_symm_apply, LinearMap.lTensor_tmul]
  have hq1 : (quotientMap f).hom.toLinearMap (1 : B) = (1 : SplitKernel.kernel f) :=
    map_one (quotientMap f).hom
  rw [hq1]

/-- Degree-`n` module isomorphism between fixed vectors of the homogeneous term and
`D`-invariant degree-`n` Hochschild cochains of `SplitKernel.kernel f`, typed on the
cochain complexes' `.X n` objects. -/
def fixedHomogeneousTermIso : (n : ℕ) →
    (letI := SplitKernel.comoduleAlgebra f s hs
     (fixedComplex k B
       (Homogeneous.complex k B (SplitKernel.kernel f) (splitKernel_coact_one f s hs))).X n) ≅
      (fixedComplex k D (kernelCochainComplex f s hs)).X n
  | 0 => fixedHomogeneousTermIsoAux f s hs 0
  | n + 1 => fixedHomogeneousTermIsoAux f s hs (n + 1)

/-- Isomorphism of cochain complexes (with differentials) between the `B`-fixed
homogeneous complex on powers of `SplitKernel.kernel f` and the `D`-fixed complex
of `kernelCochainComplex f s hs`. -/
def fixedHomogeneousIso :
    (letI := SplitKernel.comoduleAlgebra f s hs
     fixedComplex k B
       (Homogeneous.complex k B (SplitKernel.kernel f) (splitKernel_coact_one f s hs))) ≅
      fixedComplex k D (kernelCochainComplex f s hs) := by
  letI := SplitKernel.comoduleAlgebra f s hs
  refine HomologicalComplex.Hom.isoOfComponents (fixedHomogeneousTermIso f s hs) ?_
  rintro n _ rfl
  have hcomm :
      (fixedHomogeneousTermIsoAux f s hs n).hom ≫
        (fixedFunctor k D).map (kernelCochainDiff f s hs n) =
      (fixedFunctor k B).map
        (Homogeneous.differential k B (SplitKernel.kernel f) (splitKernel_coact_one f s hs) n) ≫
          (fixedHomogeneousTermIsoAux f s hs (n + 1)).hom := by
    rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
    apply ModuleCat.hom_ext
    ext c
    apply Subtype.ext
    dsimp only [fixedFunctor]
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [fixedHomogeneousTermIsoAux_inv_val, Comodule.Hom.fixedMap_apply,
      Comodule.Hom.fixedMap_apply, fixedHomogeneousTermIsoAux_inv_val]
    let _ : Comodule k (SplitKernel.kernel f) k := Comodule.trivial
    let _ := Homogeneous.termCoaction k B (SplitKernel.kernel f) n
    let _ := Homogeneous.termCoaction k B (SplitKernel.kernel f) (n + 1)
    change (termShearEquiv k (SplitKernel.kernel f) (n + 1)).symm
        (Comodule.Cohomology.d k (SplitKernel.kernel f) k n c.val ⊗ₜ[k]
          (1 : SplitKernel.kernel f)) =
      (Homogeneous.differential k B (SplitKernel.kernel f)
        (splitKernel_coact_one f s hs) n).toLinearMap
          ((termShearEquiv k (SplitKernel.kernel f) n).symm
            (c.val ⊗ₜ[k] (1 : SplitKernel.kernel f)))
    rw [Homogeneous.differential_toLinearMap]
    apply (termShearEquiv k (SplitKernel.kernel f) (n + 1)).injective
    have hdiff := LinearMap.congr_fun
      (termShearEquiv_comp_differential k (SplitKernel.kernel f) n)
      ((termShearEquiv k (SplitKernel.kernel f) n).symm
        (c.val ⊗ₜ[k] (1 : SplitKernel.kernel f)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at hdiff
    rw [hdiff, LinearEquiv.apply_symm_apply, Standard.augLinear_succ_tmul_one]
  dsimp only [fixedComplex, Functor.mapHomologicalComplex_obj_d]
  rw [Homogeneous.complex_d, kernelCochainComplex_d]
  cases n with
  | zero => exact hcomm
  | succ n => exact hcomm

/-- When `D` is linearly reductive over `k`, the Hochschild cochain complex of `B`
with trivial coefficients is homotopy equivalent to
`fixedComplex k D (kernelCochainComplex f s hs)`. -/
def splitStepAHomotopyEquiv (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    letI : Comodule k B k := Comodule.trivial
    HomotopyEquiv
      (Comodule.Cohomology.cochainComplex k B k)
      (fixedComplex k D (kernelCochainComplex f s hs)) :=
  letI : Comodule k B k := Comodule.trivial
  letI := SplitKernel.comoduleAlgebra f s hs
  (Homogeneous.fixedHochschildComparison k B (SplitKernel.kernel f)
    (splitKernel_coact_one f s hs)
    (term_injective_of_linearlyReductive f s hs hD)).symm.trans
      (HomotopyEquiv.ofIso (fixedHomogeneousIso f s hs))

/-- Forward chain map of `splitStepAHomotopyEquiv` is a quasi-isomorphism. -/
instance splitStepA_quasiIso (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) :
    letI : Comodule k B k := Comodule.trivial
    QuasiIso (splitStepAHomotopyEquiv f s hs hD).hom :=
  letI : Comodule k B k := Comodule.trivial
  Standard.quasiIso_of_homotopyEquiv (splitStepAHomotopyEquiv f s hs hD)

/-- Rational cohomology isomorphism for a split extension with linearly reductive quotient `D`. -/
def splitStepACohomologyIso (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D) (n : ℕ) :
    letI : Comodule k B k := Comodule.trivial
    Comodule.Cohomology.cohomology k B k n ≅
      (fixedComplex k D (kernelCochainComplex f s hs)).homology n :=
  letI : Comodule k B k := Comodule.trivial
  Standard.homologyIsoOfHomotopyEquiv (splitStepAHomotopyEquiv f s hs hD) n

end SplitKernelCochains

/-! ### Part 3: Concrete instantiation for arc groups and Step A of X Lemma 7.9 -/

section ArcGroupStepA

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The Hochschild cochain complex of the first congruence kernel `O(K₁)` with
trivial coefficients, as a cochain complex of rational `H`-comodules under
conjugation by constant arcs. -/
def arcKernelCochainComplex : CochainComplex (ComoduleCat.{u, u, u} k H) ℕ :=
  kernelCochainComplex (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H)

/-- Forgetting the constant-group `H`-coaction on `arcKernelCochainComplex k H`
recovers the actual Hochschild complex of `arcKernelHopfAlgebra k H`. -/
def forgetArcKernelCochainComplexIso :
    letI : Comodule k (arcKernelHopfAlgebra k H) k := Comodule.trivial
    (((forget₂ (ComoduleCat.{u, u, u} k H) (ModuleCat.{u} k)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (arcKernelCochainComplex k H)) ≅
      Comodule.Cohomology.cochainComplex k (arcKernelHopfAlgebra k H) k :=
  forgetKernelCochainComplexIso (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H)

/-- The arc-group-fixed homogeneous complex on powers of `K₁` is isomorphic (with
its differential) to the constant-group-fixed subcomplex `(O(K₁)^{⊗•})^G` of
`arcKernelCochainComplex k H`. -/
def arcFixedHomogeneousIso :
    fixedComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) (arcKernelComplex k H) ≅
      fixedComplex k H (arcKernelCochainComplex k H) :=
  fixedHomogeneousIso (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H)

/-- **Step A of X Lemma 7.9 (chain homotopy equivalence)**, X lines 4830–4913:
when the constant group `Spec H` is linearly reductive over `k`, the actual
trivial-coefficient Hochschild cochain complex of the arc group
`positiveLoopHopfAlgebra k H` is homotopy equivalent to the `H`-invariant
subcomplex of the Hochschild cochain complex of `O(K₁)`. -/
def arcStepAHomotopyEquiv (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    HomotopyEquiv
      (Comodule.Cohomology.cochainComplex k (HopfAlgebra.positiveLoopHopfAlgebra k H) k)
      (fixedComplex k H (arcKernelCochainComplex k H)) :=
  splitStepAHomotopyEquiv (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH

/-- **Step A of X Lemma 7.9 (quasi-isomorphism)**: the forward chain map of
`arcStepAHomotopyEquiv` is a quasi-isomorphism. -/
instance arcStepA_quasiIso (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    letI : Comodule k (HopfAlgebra.positiveLoopHopfAlgebra k H) k := Comodule.trivial
    QuasiIso (arcStepAHomotopyEquiv k H hH).hom :=
  splitStepA_quasiIso (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH

/-- **Step A of X Lemma 7.9 (rational cohomology isomorphism)**: when `Spec H` is
linearly reductive over `k`, `ArcGroup.rationalCohomology` of `L⁺G` in every
degree `n` is isomorphic to the degree-`n` cohomology of the `H`-invariant
Hochschild cochains of `O(K₁)`. -/
def arcStepACohomologyIso (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (n : ℕ) :
    ArcGroup.rationalCohomology k (HopfAlgebra.positiveLoopHopfAlgebra k H) n ≅
      (fixedComplex k H (arcKernelCochainComplex k H)).homology n :=
  splitStepACohomologyIso (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) hH n

/-- Step A chain homotopy equivalence for `SL₂[[u]]` in characteristic zero. -/
def sl2ArcStepAHomotopyEquiv [CharZero k] :
    letI : Comodule k (ArcGroup.SL2Arc k) k := Comodule.trivial
    HomotopyEquiv
      (Comodule.Cohomology.cochainComplex k (ArcGroup.SL2Arc k) k)
      (fixedComplex k (SpecialLinear.coordinateHopfAlgebra k 2)
        (arcKernelCochainComplex k (SpecialLinear.coordinateHopfAlgebra k 2))) :=
  arcStepAHomotopyEquiv k (SpecialLinear.coordinateHopfAlgebra k 2)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))

/-- Step A rational cohomology isomorphism for `SL₂[[u]]` in characteristic zero. -/
def sl2ArcStepACohomologyIso [CharZero k] (n : ℕ) :
    ArcGroup.rationalCohomology k (ArcGroup.SL2Arc k) n ≅
      (fixedComplex k (SpecialLinear.coordinateHopfAlgebra k 2)
        (arcKernelCochainComplex k (SpecialLinear.coordinateHopfAlgebra k 2))).homology n :=
  arcStepACohomologyIso k (SpecialLinear.coordinateHopfAlgebra k 2)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (SpecialLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2)) n

/-- Step A chain homotopy equivalence for `PGL₂[[u]]` in characteristic zero. -/
def pgl2ArcStepAHomotopyEquiv [CharZero k] :
    letI : Comodule k (ArcGroup.PGL2Arc k) k := Comodule.trivial
    HomotopyEquiv
      (Comodule.Cohomology.cochainComplex k (ArcGroup.PGL2Arc k) k)
      (fixedComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
        (arcKernelCochainComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))) :=
  arcStepAHomotopyEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k))

/-- Step A rational cohomology isomorphism for `PGL₂[[u]]` in characteristic zero. -/
def pgl2ArcStepACohomologyIso [CharZero k] (n : ℕ) :
    ArcGroup.rationalCohomology k (ArcGroup.PGL2Arc k) n ≅
      (fixedComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
        (arcKernelCochainComplex k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))).homology
          n :=
  arcStepACohomologyIso k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (ProjectiveGeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra 2 k)) n

end ArcGroupStepA

end ExoticS4.ArcGroup.Reduction
