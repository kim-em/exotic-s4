/-
Pullback in the trivial-coefficient Hochschild complex.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.KernelCochains

/-!
# Trivial-coefficient pullback

The cochains used in X Lemma 7.9 (lines 4898–4909) are functorial in the
coordinate Hopf algebra. The map tensors the coordinate map on each factor.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

variable {k A B : Type} [Field k] [CommRing A] [CommRing B]
  [Bialgebra k A] [Bialgebra k B]

attribute [local instance] Comodule.trivial

open Comodule.Cohomology

/-- Pullback on the tensor powers in the trivial-coefficient complex. -/
def trivialCochainsMap (f : A →ₐc[k] B) :
    (n : ℕ) → TauCeti.Comodule.hochschildCochains k A k n →ₗ[k] TauCeti.Comodule.hochschildCochains k B k n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (trivialCochainsMap f n) f.toLinearMap

@[simp]
theorem trivialCochainsMap_zero (f : A →ₐc[k] B) :
    trivialCochainsMap f 0 = LinearMap.id := rfl

@[simp]
theorem trivialCochainsMap_succ_tmul (f : A →ₐc[k] B) (n : ℕ)
    (x : TauCeti.Comodule.hochschildCochains k A k n) (a : A) :
    trivialCochainsMap f (n + 1) (x ⊗ₜ[k] a) =
      trivialCochainsMap f n x ⊗ₜ[k] f a :=
  TensorProduct.map_tmul _ _ _ _

theorem trivialCochainsMap_comp {D : Type} [CommRing D] [Bialgebra k D]
    (f : A →ₐc[k] B) (g : B →ₐc[k] D) (n : ℕ) :
    trivialCochainsMap (g.comp f) n = trivialCochainsMap g n ∘ₗ trivialCochainsMap f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.map (trivialCochainsMap (g.comp f) n) (g.comp f).toLinearMap =
      TensorProduct.map (trivialCochainsMap g n) g.toLinearMap ∘ₗ
        TensorProduct.map (trivialCochainsMap f n) f.toLinearMap
    rw [ih, ← TensorProduct.map_comp]
    rfl

theorem trivialCochainsMap_injective (f : A →ₐc[k] B) (hf : Function.Injective f) :
    ∀ n, Function.Injective (trivialCochainsMap f n)
  | 0 => fun _ _ h => h
  | n + 1 => TensorProduct.map_injective_of_flat_flat _ _
      (trivialCochainsMap_injective f hf n) hf

theorem d_trivialCochainsMap (f : A →ₐc[k] B) :
    ∀ n, TauCeti.Comodule.hochschildDifferential k B k n ∘ₗ trivialCochainsMap f n =
      trivialCochainsMap f (n + 1) ∘ₗ TauCeti.Comodule.hochschildDifferential k A k n
  | 0 => by
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, trivialCochainsMap_zero, LinearMap.id_apply,
      TauCeti.Comodule.hochschildDifferential_zero_apply, TauCeti.Comodule.hochschildDifferential_zero_apply, Comodule.trivial_coact_apply, Comodule.trivial_coact_apply,
      sub_self, sub_self, map_zero]
  | n + 1 => by
    refine TensorProduct.ext' fun x a => ?_
    have hassoc (v : A ⊗[k] A) :
        trivialCochainsMap f (n + 2)
          ((TensorProduct.assoc k (TauCeti.Comodule.hochschildCochains k A k n) A A).symm (x ⊗ₜ[k] v)) =
        (TensorProduct.assoc k (TauCeti.Comodule.hochschildCochains k B k n) B B).symm
          (trivialCochainsMap f n x ⊗ₜ[k] (TensorProduct.map f.toLinearMap f.toLinearMap) v) := by
      induction v using TensorProduct.inductionOn with
      | tmul a b =>
        rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
          TensorProduct.assoc_symm_tmul, trivialCochainsMap_succ_tmul,
          trivialCochainsMap_succ_tmul]
        rfl
      | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb]
    have hcomul (a : A) :
        (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul a) =
          Coalgebra.comul (f a) := CoalgHomClass.map_comp_comul_apply f a
    have hrec := DFunLike.congr_fun (d_trivialCochainsMap f n) x
    change TauCeti.Comodule.hochschildDifferential k B k n (trivialCochainsMap f n x) = _ at hrec
    rw [LinearMap.comp_apply, LinearMap.comp_apply, trivialCochainsMap_succ_tmul,
      TauCeti.Comodule.hochschildDifferential_succ_tmul, TauCeti.Comodule.hochschildDifferential_succ_tmul, hrec, map_add, map_smul, map_sub, map_sub,
      hassoc, hcomul, trivialCochainsMap_succ_tmul, trivialCochainsMap_succ_tmul,
      trivialCochainsMap_succ_tmul, trivialCochainsMap_succ_tmul,
      trivialCochainsMap_succ_tmul, map_one, LinearMap.comp_apply]

/-- Induced map on genuine trivial-coefficient Hochschild cochain complexes. -/
def trivialCochainComplexMap (f : A →ₐc[k] B) :
    TauCeti.Comodule.hochschildComplex k A k ⟶ TauCeti.Comodule.hochschildComplex k B k :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (trivialCochainsMap f n))
    fun n => by
      rw [TauCeti.Comodule.hochschildComplex_d, TauCeti.Comodule.hochschildComplex_d]
      exact ModuleCat.hom_ext (d_trivialCochainsMap f n).symm

theorem trivialCochainComplexMap_comp {D : Type} [CommRing D] [Bialgebra k D]
    (f : A →ₐc[k] B) (g : B →ₐc[k] D) :
    trivialCochainComplexMap (g.comp f) =
      trivialCochainComplexMap f ≫ trivialCochainComplexMap g := by
  apply HomologicalComplex.Hom.ext
  apply funext
  intro n
  exact ModuleCat.hom_ext (trivialCochainsMap_comp f g n)

end ExoticS4.ArcGroup.Reduction
