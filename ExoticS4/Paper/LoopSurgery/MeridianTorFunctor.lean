/-
Paper F, Theorem 6.1: Tor of the restricted meridian algebra against the counit.
-/
module

public import ExoticS4.Paper.LoopSurgery.MeridianTor
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Tor of the restricted meridian algebra (F l.≈4045-4055)

In the proof of Theorem F:6.1 the Tor page of the gluing of the meridian caps is
`Tor^{E^{⊗r}}((E^{⊗r})_{[A]^*}, k)`, with `[A]^*` the pullback and `k` carrying the counit
action (F l.≈4045-4049), and the paper concludes (F l.≈4053-4055): "Thus Tor vanishes in positive
length and in length zero has dimension `∏ᵢ dᵢ = |det A|`."

`MeridianTor.lean` proves the module-theoretic input: for `φ : A →ₐ[k] A'` with `A'_φ` free and
an isomorphism `σ : B ≃ₐ[k] B'`, the restricted algebra `(A' ⊗ B')_{φ ⊗ σ}` is free over
`A ⊗ B`, and its length-zero quotient is `A' ⧸ ⟨φ(ker ε_A)⟩`. This file states the conclusion
with Mathlib's Tor functor, for commutative algebras over a commutative ring `k` in one universe.

For a commutative ring `S`, `Tor_n^S(X, Y)` is Mathlib's `Tor' (ModuleCat S) n`, the `n`th
left-derived functor of `- ⊗_S Y` evaluated at `X` (computed from a projective resolution of
`X`). The counit module is `k_ε = RestrictedAlgebra ε`, the ring `k` regarded as an `S`-module
through an augmentation `ε : S →ₐ[k] k`.

* `isZero_tor_succ_of_free`: `Tor_{n+1}^S(X, Y) = 0` for a free `S`-module `X`.
* `torZeroLinearEquiv`: `Tor_0^S(X, Y) ≃ X ⊗_S Y`.
* `finrank_tor_zero_counit`: for an `S`-algebra `C` and an augmentation `ε`,
  `Tor_0^S(C, k_ε)` has `k`-dimension that of `C ⧸ ⟨ker ε⟩`.
* `isZero_tor_succ_restrictedTensor`, `finrank_tor_zero_restrictedTensor`: for `C` the restricted
  tensor product `(A' ⊗ B')_{φ ⊗ σ}` over `S = A ⊗ B` with `A'_φ` free and `ε = ε_A ⊗ ε_B`
  (`ε_{B'} ∘ σ = ε_B`): Tor vanishes in positive length, and `Tor_0` has the `k`-dimension of
  `A' ⧸ ⟨φ(ker ε_A)⟩`.
* `isZero_tor_succ_restrictedLaurentTensor`, `finrank_tor_zero_restrictedLaurentTensor`,
  `finrank_tor_zero_restrictedLaurentTensor_of_smith`: on the Laurent factor `k[ℤ^r]` with
  `φ = [M]^*`, `det M ≠ 0`: Tor vanishes in positive length and `Tor_0` has dimension
  `|det M|`, which is `∏ᵢ dᵢ` for `M = P · diag(d₁, …, d_r) · Q`.

**Scope.** As in `MeridianTor.lean`, only a pullback of the form `φ ⊗ σ` is covered; the action
of the Smith changes on the Hopf factor of `E^{⊗r}`, the identification `E = k[t^{±1}] ⊗ H`,
the choice of `σ`, the regrouping of the factors and the bigrading are not formalized. The
balancing `Tor' ≅ Tor` of Mathlib (deriving in the second variable) is not used.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.LoopSurgery

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe u

section General

variable {S : Type u} [CommRing S]

/-- **Tor vanishes on free modules.** `Tor_{n+1}^S(X, Y) = 0` if `X` is free over `S`. -/
theorem isZero_tor_succ_of_free (X Y : Type u) [AddCommGroup X] [Module S X] [Module.Free S X]
    [AddCommGroup Y] [Module S Y] (n : ℕ) :
    IsZero (((Tor' (ModuleCat.{u} S) (n + 1)).obj (ModuleCat.of S X)).obj (ModuleCat.of S Y)) :=
  have : Projective (ModuleCat.of S X) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis S X)
  isZero_Tor'_succ_of_projective _ _ _ n

/-- **Tor in length zero.** `Tor_0^S(X, Y) ≃ X ⊗_S Y`, since `- ⊗_S Y` is right exact. -/
def torZeroLinearEquiv (X Y : ModuleCat.{u} S) :
    ((Tor' (ModuleCat.{u} S) 0).obj X).obj Y ≃ₗ[S] X ⊗[S] Y :=
  (((tensoringRight (ModuleCat.{u} S)).obj Y).leftDerivedZeroIsoSelf.app X).toLinearEquiv

variable {k : Type u} [CommRing k] [Algebra k S]

/-- An `S`-linear isomorphism `X ≃ Y` is a `k`-linear isomorphism of the underlying `k`-modules,
so the `k`-dimension of `X` is that of `Y`. -/
theorem finrank_restrictScalars_eq {X : ModuleCat.{u} S} {Y : Type*} [AddCommGroup Y] [Module S Y]
    [Module k Y] [IsScalarTower k S Y] (e : X ≃ₗ[S] Y) :
    Module.finrank k ((ModuleCat.restrictScalars (algebraMap k S)).obj X) =
      Module.finrank k Y := by
  let e' : (ModuleCat.restrictScalars (algebraMap k S)).obj X ≃ₗ[k] Y :=
    { toFun := fun x ↦ e x
      invFun := fun y ↦ e.symm y
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := fun c x ↦
        (e.map_smul (algebraMap k S c) (show X from x)).trans (algebraMap_smul S c (e x)) }
  exact e'.finrank_eq

variable (ε : S →ₐ[k] k)

/-- The counit module `k_ε` is `S ⧸ ker ε`. -/
def counitLinearEquiv :
    (S ⧸ RingHom.ker ε) ≃ₗ[S] RestrictedAlgebra ε :=
  (Submodule.quotEquivOfEq _ _ (by
      ext s
      change ε s = 0 ↔ RestrictedAlgebra.of ε (ε s * 1) = 0
      rw [mul_one, LinearEquiv.map_eq_zero_iff])).trans
    (LinearMap.quotKerEquivOfSurjective (LinearMap.toSpanSingleton S _ 1) fun x ↦
      ⟨algebraMap k S ((RestrictedAlgebra.of ε).symm x), by
        change RestrictedAlgebra.of ε (ε (algebraMap k S _) * 1) = x
        rw [mul_one, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          LinearEquiv.apply_symm_apply]⟩)

variable {C : Type u} [CommRing C] [Algebra S C] [Algebra k C] [IsScalarTower k S C]

/-- `C ⊗_S k_ε` is `C ⧸ (ker ε) C`. -/
def tensorCounitLinearEquiv :
    C ⊗[S] RestrictedAlgebra ε ≃ₗ[S] C ⧸ (RingHom.ker ε • (⊤ : Submodule S C)) :=
  (LinearEquiv.lTensor C (counitLinearEquiv ε).symm).trans
    (TensorProduct.tensorQuotEquivQuotSMul C (RingHom.ker ε))

/-- `C ⧸ (ker ε) C` is the quotient of the ring `C` by the ideal `⟨ker ε⟩`. -/
def smulTopQuotientLinearEquiv :
    (C ⧸ (RingHom.ker ε • (⊤ : Submodule S C))) ≃ₗ[k]
      C ⧸ (RingHom.ker ε).map (algebraMap S C) :=
  ((Submodule.Quotient.restrictScalarsEquiv k _).symm.trans
    (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_top_eq_map]; rfl))).trans
    (Submodule.Quotient.restrictScalarsEquiv k _)

/-- **Tor in length zero against the counit.** For an `S`-algebra `C` and an augmentation `ε`,
`Tor_0^S(C, k_ε) = C ⊗_S k` has the `k`-dimension of `C ⧸ ⟨ker ε⟩`. -/
theorem finrank_tor_zero_counit :
    Module.finrank k ((ModuleCat.restrictScalars (algebraMap k S)).obj
        (((Tor' (ModuleCat.{u} S) 0).obj (ModuleCat.of S C)).obj
          (ModuleCat.of S (RestrictedAlgebra ε)))) =
      Module.finrank k (C ⧸ (RingHom.ker ε).map (algebraMap S C)) := by
  rw [finrank_restrictScalars_eq ((torZeroLinearEquiv _ _).trans (tensorCounitLinearEquiv ε))]
  exact (smulTopQuotientLinearEquiv ε).finrank_eq

end General

section Tensor

open RestrictedAlgebra

variable {k A A' B B' : Type u} [CommRing k] [CommRing A] [CommRing A'] [CommRing B]
  [CommRing B'] [Algebra k A] [Algebra k A'] [Algebra k B] [Algebra k B']
  (φ : A →ₐ[k] A') (σ : B ≃ₐ[k] B')

/-- **Tor vanishes in positive length** (F l.≈4053-4055). If `A'_φ` is free over `A`, then
`Tor_{n+1}^{A ⊗ B}((A' ⊗ B')_{φ ⊗ σ}, Y) = 0` for every `A ⊗ B`-module `Y`, in particular for
the counit module. -/
theorem isZero_tor_succ_restrictedTensor [Module.Free A (RestrictedAlgebra φ)]
    (Y : Type u) [AddCommGroup Y] [Module (A ⊗[k] B) Y] (n : ℕ) :
    IsZero (((Tor' (ModuleCat.{u} (A ⊗[k] B)) (n + 1)).obj
        (ModuleCat.of _ (RestrictedAlgebra (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B'))))).obj
          (ModuleCat.of _ Y)) :=
  have := free_restrictedAlgebra_map (φ := φ) (σ := σ)
  isZero_tor_succ_of_free _ _ n

variable (εA : A →ₐ[k] k) {εB : B →ₐ[k] k} {εB' : B' →ₐ[k] k} (hσ : ∀ y, εB' (σ y) = εB y)
include hσ

/-- **Tor in length zero** (F l.≈4053-4055). If `ε_{B'} ∘ σ = ε_B`, then
`Tor_0^{A ⊗ B}((A' ⊗ B')_{φ ⊗ σ}, k_{ε_A ⊗ ε_B})` has the `k`-dimension of
`A' ⧸ ⟨φ(ker ε_A)⟩`. -/
theorem finrank_tor_zero_restrictedTensor :
    Module.finrank k ((ModuleCat.restrictScalars (algebraMap k (A ⊗[k] B))).obj
        (((Tor' (ModuleCat.{u} (A ⊗[k] B)) 0).obj
          (ModuleCat.of _ (RestrictedAlgebra (Algebra.TensorProduct.map φ (σ : B →ₐ[k] B'))))).obj
            (ModuleCat.of _ (RestrictedAlgebra (Algebra.TensorProduct.productMap εA εB))))) =
      Module.finrank k (A' ⧸ restrictedRelationIdeal φ εA) := by
  rw [finrank_tor_zero_counit]
  exact finrank_lengthZero φ εA hσ

end Tensor

section Laurent

open RestrictedAlgebra AddMonoidAlgebra

variable {k B B' : Type u} [CommRing k] {r : ℕ} [CommRing B] [CommRing B'] [Algebra k B]
  [Algebra k B'] {M : Matrix (Fin r) (Fin r) ℤ} (σ : B ≃ₐ[k] B')

/-- **Tor vanishes in positive length on the Laurent factor** (F l.≈4053-4055). If
`det M ≠ 0`, then `Tor_{n+1}^{k[ℤ^r] ⊗ B}((k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}, Y) = 0` for every
`k[ℤ^r] ⊗ B`-module `Y`, in particular for the counit module. -/
theorem isZero_tor_succ_restrictedLaurentTensor (hM : M.det ≠ 0) (Y : Type u) [AddCommGroup Y]
    [Module (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B) Y] (n : ℕ) :
    IsZero (((Tor' (ModuleCat.{u} (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)) (n + 1)).obj
        (ModuleCat.of _
          (RestrictedAlgebra (Algebra.TensorProduct.map (pullback k M) (σ : B →ₐ[k] B'))))).obj
            (ModuleCat.of _ Y)) :=
  have := Module.Free.of_basis (laurentTensorBasis hM Quotient.out QuotientAddGroup.out_eq' σ)
  isZero_tor_succ_of_free _ _ n

variable {σ} {εB : B →ₐ[k] k} {εB' : B' →ₐ[k] k} (hσ : ∀ y, εB' (σ y) = εB y)
include hσ

/-- **Tor in length zero on the Laurent factor** (F l.≈4053-4055). If `det M ≠ 0` and
`ε_{B'} ∘ σ = ε_B`, then `Tor_0^{k[ℤ^r] ⊗ B}((k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}, k)`, with `k` carrying
the counit action of `ε ⊗ ε_B`, has dimension `|det M|` over `k`. -/
theorem finrank_tor_zero_restrictedLaurentTensor [Nontrivial k] (hM : M.det ≠ 0) :
    Module.finrank k ((ModuleCat.restrictScalars
        (algebraMap k (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B))).obj
        (((Tor' (ModuleCat.{u} (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)) 0).obj
          (ModuleCat.of _
            (RestrictedAlgebra (Algebra.TensorProduct.map (pullback k M) (σ : B →ₐ[k] B'))))).obj
            (ModuleCat.of _ (RestrictedAlgebra
              (Algebra.TensorProduct.productMap (counit k (Fin r → ℤ)) εB))))) =
      M.det.natAbs := by
  rw [finrank_tor_zero_counit]
  exact finrank_laurentLengthZero hσ hM

/-- **Tor in length zero after the Smith changes** (F l.≈4053-4055). If
`M = P · diag(d₁, …, d_r) · Q` with `P, Q ∈ GL_r(ℤ)`, all `dᵢ > 0`, and `ε_{B'} ∘ σ = ε_B`, then
`Tor_0^{k[ℤ^r] ⊗ B}((k[ℤ^r] ⊗ B')_{[M]^* ⊗ σ}, k)` has dimension `∏ᵢ dᵢ` over `k`. -/
theorem finrank_tor_zero_restrictedLaurentTensor_of_smith [Nontrivial k] (d : Fin r → ℕ)
    (hd : ∀ i, d i ≠ 0) (P Q : Matrix.GeneralLinearGroup (Fin r) ℤ) :
    Module.finrank k ((ModuleCat.restrictScalars
        (algebraMap k (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B))).obj
        (((Tor' (ModuleCat.{u} (AddMonoidAlgebra k (Fin r → ℤ) ⊗[k] B)) 0).obj
          (ModuleCat.of _ (RestrictedAlgebra (Algebra.TensorProduct.map
            (pullback k (P.val * smithDiagonal d * Q.val)) (σ : B →ₐ[k] B'))))).obj
            (ModuleCat.of _ (RestrictedAlgebra
              (Algebra.TensorProduct.productMap (counit k (Fin r → ℤ)) εB))))) =
      ∏ i, d i := by
  have h := finrank_laurentLengthZero_of_smith (d := d) (hσ := hσ) (hd := hd) P Q
  generalize P.val * smithDiagonal d * Q.val = M at h ⊢
  rw [finrank_tor_zero_counit]
  exact h

end Laurent

end ExoticS4.LoopSurgery
