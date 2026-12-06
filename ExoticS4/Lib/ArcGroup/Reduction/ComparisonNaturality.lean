/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.FiniteDeRhamComparison
public import ExoticS4.Lib.ArcGroup.Reduction.CochainPullback

/-!
# Naturality of the explicit Hochschild-to-Chevalley–Eilenberg map

For X Lemma 7.9 (lines 4830–4913), loop rotations and conjugation by constant
points are group morphisms of the finite kernels. Naturality with respect to
Hopf pullbacks puts these symmetries on the explicit all-degree comparison.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

open CoordinateShear AmitsurToDeRham ExoticS4.ArcGroup.Unipotent

variable {k A B : Type} [Field k] [CommRing A] [CommRing B]
  [HopfAlgebra k A] [HopfAlgebra k B]

attribute [local instance] Comodule.trivial

local notation "Cochains" => Comodule.Cohomology.cochains

private theorem revEquiv_pullback (f : A →ₐc[k] B) (n : ℕ)
    (x : Amitsur.cochain (R := k) A k n) :
    revEquiv k B n (tensorPullback k A f.toAlgHom n x) =
      trivialCochainsMap f (n + 1) (revEquiv k A n x) := by
  induction n with
  | zero =>
    induction x using TensorProduct.inductionOn with
    | tmul a c => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      change revEquiv k B (n + 1) (f a ⊗ₜ[k] tensorPullback k A f.toAlgHom n x) = _
      erw [revEquiv_succ_tmul, revEquiv_succ_tmul, map_smul, trivialCochainsMap_succ_tmul, ih x]
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem rightShear_pullback (f : A →ₐc[k] B) (x : A ⊗[k] A) :
    rightShearEquiv k B (TensorProduct.map f.toLinearMap f.toLinearMap x) =
      TensorProduct.map f.toLinearMap f.toLinearMap (rightShearEquiv k A x) := by
  induction x with
  | tmul a b =>
    rw [TensorProduct.map_tmul, rightShearEquiv_tmul, rightShearEquiv_tmul]
    change Coalgebra.comul (R := k) (f a) * (1 ⊗ₜ[k] f b) =
      Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
        (Coalgebra.comul (R := k) a * (1 ⊗ₜ[k] b))
    rw [map_mul, Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (· * (1 ⊗ₜ[k] f b)) (CoalgHomClass.map_comp_comul_apply f a).symm
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem stepShear_pullback (f : A →ₐc[k] B) (n : ℕ)
    (x : Cochains k A k (n + 2)) :
    stepShear k B (Cochains k B k n) (trivialCochainsMap f (n + 2) x) =
      trivialCochainsMap f (n + 2) (stepShear k A (Cochains k A k n) x) := by
  have hassoc (y : Cochains k A k n) (z : A ⊗[k] A) :
      trivialCochainsMap f (n + 2) ((TensorProduct.assoc k _ A A).symm (y ⊗ₜ[k] z)) =
        (TensorProduct.assoc k _ B B).symm (trivialCochainsMap f n y ⊗ₜ[k]
          (TensorProduct.map f.toLinearMap f.toLinearMap z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  induction x using TensorProduct.inductionOn with
  | tmul y a =>
    induction y using TensorProduct.inductionOn with
    | tmul x b =>
      rw [trivialCochainsMap_succ_tmul, trivialCochainsMap_succ_tmul,
        stepShear_tmul_tmul, stepShear_tmul_tmul, hassoc]
      rw [← rightShearEquiv_tmul, ← rightShearEquiv_tmul, ← rightShear_pullback]
      rfl
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem shearEquiv_pullback (f : A →ₐc[k] B) (n : ℕ)
    (x : Cochains k A k (n + 1)) :
    shearEquiv k B n (trivialCochainsMap f (n + 1) x) =
      trivialCochainsMap f (n + 1) (shearEquiv k A n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul x a =>
      rw [trivialCochainsMap_succ_tmul]
      change stepShear k B (Cochains k B k n)
          (shearEquiv k B n (trivialCochainsMap f (n + 1) x) ⊗ₜ[k] f a) =
        trivialCochainsMap f (n + 2) (stepShear k A (Cochains k A k n)
          (shearEquiv k A n x ⊗ₜ[k] a))
      rw [ih x, ← trivialCochainsMap_succ_tmul, stepShear_pullback]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The change from homogeneous to cofree cochain coordinates commutes with
Hopf pullbacks, including the pullbacks by rotation and conjugation. -/
theorem termShearEquiv_pullback (f : A →ₐc[k] B) (n : ℕ)
    (x : Amitsur.cochain (R := k) A k n) :
    termShearEquiv k B n (tensorPullback k A f.toAlgHom n x) =
      trivialCochainsMap f (n + 1) (termShearEquiv k A n x) := by
  rw [termShearEquiv_apply, revEquiv_pullback, shearEquiv_pullback, termShearEquiv_apply]

/-- The explicit all-degree comparison to invariant forms commutes with
pullback along every morphism of affine groups. -/
theorem hochschildToInvariantForms_pullback (f : A →ₐc[k] B) (n : ℕ)
    (x : Cochains k A k n) :
    (hochschildToInvariantForms k B).f n (trivialCochainsMap f n x) =
      invariantFormsMap k A f n ((hochschildToInvariantForms k A).f n x) := by
  have hs : (termShearEquiv k B n).symm (trivialCochainsMap f n x ⊗ₜ[k] (1 : B)) =
      tensorPullback k A f.toAlgHom n ((termShearEquiv k A n).symm (x ⊗ₜ[k] (1 : A))) := by
    apply (termShearEquiv k B n).injective
    rw [LinearEquiv.apply_symm_apply, termShearEquiv_pullback, LinearEquiv.apply_symm_apply,
      trivialCochainsMap_succ_tmul, map_one]
  apply Subtype.ext
  erw [hochschildToInvariantForms_apply, invariantFormsMap_val,
    hochschildToInvariantForms_apply, hs]
  exact diagonal_pullback k A f.toAlgHom n _

/-- The explicit all-degree map to Chevalley–Eilenberg cochains commutes with
the tangent pullback associated to every morphism of affine groups. -/
theorem hochschildToTangentCE_pullback (f : A →ₐc[k] B) (n : ℕ)
    (x : Cochains k A k n) :
    (hochschildToTangentCE k B).f n (trivialCochainsMap f n x) =
      ((TrivialLieModule.equiv k (TangentLie k B) k).symm.toLinearMap ∘ₗ
        (TrivialLieModule.equiv k (TangentLie k A) k).toLinearMap).compAlternatingMap
        (((hochschildToTangentCE k A).f n x).compLinearMap
          (derivationCompLieHom (B := k) f).toLinearMap) := by
  change invariantFormToCE k B n
      ((hochschildToInvariantForms k B).f n (trivialCochainsMap f n x)) = _
  rw [hochschildToInvariantForms_pullback]
  exact invariantFormToCE_map k A f n ((hochschildToInvariantForms k A).f n x)

end ExoticS4.ArcGroup.Reduction
