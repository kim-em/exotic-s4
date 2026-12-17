module

public import Mathlib

/-!
# Adjoining a square root to Hom modules (Remark F:5.5)

Remark F:5.5 (F l.3398–3416) extends scalars on graded Homs along
`S = A[d]/(d^2 - D)`, where `2` is a unit. It uses four facts:

* the extension detects zero Homs;
* the invariants of the sign change `d ↦ -d` recover the original Homs;
* a sign-invariant sum of orthogonal idempotents descends to an idempotent over `A`;
* a factorization of an identity over `S` yields one over `A` through a finite
  direct sum, by extracting the coefficient of `1`.

We prove them for one root over an arbitrary commutative base `A`, so the
statements apply root by root to `A[d_1, …, d_n]`. A Hom module is any
`A`-module, and composition is any `A`-bilinear map `μ`. Its extension
`rootComp μ` is the base change `(s ⊗ g, t ⊗ f) ↦ s t ⊗ μ g f`. Since `D` is a
scalar of bidegree zero, the statements apply in each bidegree separately.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct Polynomial

/-- The ring `S = A[d]/(d^2 - D)` of Remark F:5.5 (F l.3398–3416): a root `d`
of `D`, the `A`-basis `1, d` of `S`, and the sign change `d ↦ -d`. -/
structure SquareRootExt (A S : Type*) [CommRing A] [CommRing S] [Algebra A S] (D : A) where
  /-- The adjoined square root. -/
  d : S
  d_mul_self : d * d = algebraMap A S D
  /-- The `A`-basis `1, d` of `S`. -/
  basis : Module.Basis (Fin 2) A S
  basis_zero : basis 0 = 1
  basis_one : basis 1 = d
  /-- The sign change of the root. -/
  conj : S →ₐ[A] S
  conj_d : conj d = -d

namespace SquareRootExt

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {D : A}
  (R : SquareRootExt A S D)
variable {M N P Q : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]

/-! ### Coefficients of `1` and `d` -/

/-- The coefficient of the basis element `R.basis i` of an element of `S ⊗[A] M`:
`i = 0` is the coefficient of `1` and `i = 1` that of `d`. -/
noncomputable def coeff (i : Fin 2) : S ⊗[A] M →ₗ[A] M :=
  Finsupp.lapply i ∘ₗ (TensorProduct.equivFinsuppOfBasisLeft R.basis).toLinearMap

theorem coeff_tmul (i : Fin 2) (s : S) (m : M) :
    R.coeff i (s ⊗ₜ[A] m) = R.basis.repr s i • m := by
  simp [coeff, Finsupp.lapply_apply, Finsupp.mapRange_apply]

@[simp] theorem coeff_zero_one_tmul (m : M) : R.coeff 0 ((1 : S) ⊗ₜ[A] m) = m := by
  rw [coeff_tmul, ← R.basis_zero, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

@[simp] theorem coeff_one_one_tmul (m : M) : R.coeff 1 ((1 : S) ⊗ₜ[A] m) = 0 := by
  rw [coeff_tmul, ← R.basis_zero, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by decide), zero_smul]

@[simp] theorem coeff_zero_d_tmul (m : M) : R.coeff 0 (R.d ⊗ₜ[A] m) = 0 := by
  rw [coeff_tmul, ← R.basis_one, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by decide), zero_smul]

@[simp] theorem coeff_one_d_tmul (m : M) : R.coeff 1 (R.d ⊗ₜ[A] m) = m := by
  rw [coeff_tmul, ← R.basis_one, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

/-- Every element of `S ⊗[A] M` is `1 ⊗ m₀ + d ⊗ m₁` for its two coefficients. -/
theorem eq_decomp (z : S ⊗[A] M) :
    z = (1 : S) ⊗ₜ[A] R.coeff 0 z + R.d ⊗ₜ[A] R.coeff 1 z := by
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    have hs : s = R.basis.repr s 0 • (1 : S) + R.basis.repr s 1 • R.d := by
      conv_lhs => rw [← R.basis.sum_repr s]
      rw [Fin.sum_univ_two, R.basis_zero, R.basis_one]
    rw [coeff_tmul, coeff_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul, ← hs]
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    conv_lhs => rw [hx, hy]
    abel

/-- Two elements agree when both of their coefficients agree. -/
theorem ext_coeff {z w : S ⊗[A] M} (h0 : R.coeff 0 z = R.coeff 0 w)
    (h1 : R.coeff 1 z = R.coeff 1 w) : z = w := by
  rw [R.eq_decomp z, R.eq_decomp w, h0, h1]

/-! ### The extension detects zero -/

include R in
/-- The inclusion `m ↦ 1 ⊗ m` of the original Homs is injective (F l.3398–3416). -/
theorem one_tmul_injective : Function.Injective fun m : M => (1 : S) ⊗ₜ[A] m :=
  fun m m' h => by simpa using congrArg (R.coeff 0) h

include R in
/-- Scalar extension along `S` detects zero modules (F l.3398–3416). -/
theorem subsingleton_tensor_iff : Subsingleton (S ⊗[A] M) ↔ Subsingleton M :=
  ⟨fun _ => ⟨fun _ _ => R.one_tmul_injective (Subsingleton.elim _ _)⟩,
    fun _ => ⟨fun _ _ => R.ext_coeff (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩

/-- An element of the extension vanishes exactly when both coefficients vanish. -/
theorem eq_zero_iff (z : S ⊗[A] M) : z = 0 ↔ R.coeff 0 z = 0 ∧ R.coeff 1 z = 0 :=
  ⟨fun h => by simp [h], fun h => R.ext_coeff (by simp [h.1]) (by simp [h.2])⟩

/-! ### Sign invariants -/

/-- The sign change `d ↦ -d` acting on the extended Hom module. -/
noncomputable def sign : S ⊗[A] M →ₗ[A] S ⊗[A] M :=
  TensorProduct.map R.conj.toLinearMap LinearMap.id

theorem sign_tmul (s : S) (m : M) : R.sign (s ⊗ₜ[A] m) = R.conj s ⊗ₜ[A] m := rfl

/-- The sign change negates the coefficient of `d`. -/
theorem sign_eq (z : S ⊗[A] M) :
    R.sign z = (1 : S) ⊗ₜ[A] R.coeff 0 z - R.d ⊗ₜ[A] R.coeff 1 z := by
  conv_lhs => rw [R.eq_decomp z]
  rw [map_add, sign_tmul, sign_tmul, map_one, R.conj_d, TensorProduct.neg_tmul, sub_eq_add_neg]

@[simp] theorem coeff_zero_sign (z : S ⊗[A] M) : R.coeff 0 (R.sign z) = R.coeff 0 z := by
  simp [sign_eq]

@[simp] theorem coeff_one_sign (z : S ⊗[A] M) : R.coeff 1 (R.sign z) = -R.coeff 1 z := by
  simp [sign_eq]

theorem sign_sign (z : S ⊗[A] M) : R.sign (R.sign z) = z :=
  R.ext_coeff (by simp) (by simp)

theorem sign_one_tmul (m : M) : R.sign ((1 : S) ⊗ₜ[A] m) = (1 : S) ⊗ₜ[A] m := by
  rw [sign_tmul, map_one]

/-- The sign average is twice the coefficient of `1`. -/
theorem add_sign (z : S ⊗[A] M) :
    z + R.sign z = (2 : A) • ((1 : S) ⊗ₜ[A] R.coeff 0 z) :=
  R.ext_coeff (by simp [two_smul]) (by simp)

/-- With `2` a unit, the sign-invariant elements are exactly the original Homs
(F l.3398–3416). -/
theorem sign_eq_self_iff (h2 : IsUnit (2 : A)) (z : S ⊗[A] M) :
    R.sign z = z ↔ ∃ m : M, z = (1 : S) ⊗ₜ[A] m := by
  constructor
  · intro h
    have h1 : (2 : A) • R.coeff 1 z = 0 := by
      have := congrArg (R.coeff 1) h
      rw [coeff_one_sign, neg_eq_iff_add_eq_zero] at this
      rw [two_smul, ← this, add_comm]
    have h1' : R.coeff 1 z = 0 :=
      h2.smul_left_cancel.mp (h1.trans (smul_zero (2 : A)).symm)
    exact ⟨R.coeff 0 z, R.ext_coeff (by simp) (by simp [h1'])⟩
  · rintro ⟨m, rfl⟩
    exact R.sign_one_tmul m

/-! ### Extension of composition -/

/-- The extension of an `A`-bilinear composition `μ` to the extended Hom modules:
`(s ⊗ g, t ⊗ f) ↦ s t ⊗ μ g f`. -/
noncomputable def rootComp (μ : N →ₗ[A] P →ₗ[A] Q) :
    S ⊗[A] N →ₗ[A] S ⊗[A] P →ₗ[A] S ⊗[A] Q :=
  TensorProduct.map₂ (LinearMap.mul A S) μ

@[simp] theorem rootComp_tmul (μ : N →ₗ[A] P →ₗ[A] Q) (s t : S) (g : N) (f : P) :
    rootComp μ (s ⊗ₜ[A] g) (t ⊗ₜ[A] f) = (s * t) ⊗ₜ[A] μ g f := by
  rw [rootComp, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, LinearMap.mul_apply']

theorem rootComp_one_tmul (μ : N →ₗ[A] P →ₗ[A] Q) (g : N) (f : P) :
    rootComp μ ((1 : S) ⊗ₜ[A] g) ((1 : S) ⊗ₜ[A] f) = (1 : S) ⊗ₜ[A] μ g f := by
  rw [rootComp_tmul, one_mul]

theorem d_mul_self_tmul (q : Q) : (R.d * R.d) ⊗ₜ[A] q = (1 : S) ⊗ₜ[A] (D • q) := by
  rw [R.d_mul_self, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- The extended composition in coefficients:
`(g₀ + d g₁)(f₀ + d f₁) = (g₀ f₀ + D g₁ f₁) + d (g₀ f₁ + g₁ f₀)`. -/
theorem rootComp_eq (μ : N →ₗ[A] P →ₗ[A] Q) (z : S ⊗[A] N) (w : S ⊗[A] P) :
    rootComp μ z w =
      (1 : S) ⊗ₜ[A] (μ (R.coeff 0 z) (R.coeff 0 w) + D • μ (R.coeff 1 z) (R.coeff 1 w)) +
        R.d ⊗ₜ[A] (μ (R.coeff 0 z) (R.coeff 1 w) + μ (R.coeff 1 z) (R.coeff 0 w)) := by
  conv_lhs => rw [R.eq_decomp z, R.eq_decomp w]
  simp only [map_add, LinearMap.add_apply, rootComp_tmul, one_mul, mul_one,
    R.d_mul_self_tmul, TensorProduct.tmul_add]
  abel

@[simp] theorem coeff_zero_rootComp (μ : N →ₗ[A] P →ₗ[A] Q) (z : S ⊗[A] N)
    (w : S ⊗[A] P) :
    R.coeff 0 (rootComp μ z w) =
      μ (R.coeff 0 z) (R.coeff 0 w) + D • μ (R.coeff 1 z) (R.coeff 1 w) := by
  rw [R.rootComp_eq]
  simp

@[simp] theorem coeff_one_rootComp (μ : N →ₗ[A] P →ₗ[A] Q) (z : S ⊗[A] N)
    (w : S ⊗[A] P) :
    R.coeff 1 (rootComp μ z w) =
      μ (R.coeff 0 z) (R.coeff 1 w) + μ (R.coeff 1 z) (R.coeff 0 w) := by
  rw [R.rootComp_eq]
  simp

/-- The sign change is compatible with the extended composition. -/
theorem sign_rootComp (μ : N →ₗ[A] P →ₗ[A] Q) (z : S ⊗[A] N) (w : S ⊗[A] P) :
    R.sign (rootComp μ z w) = rootComp μ (R.sign z) (R.sign w) :=
  R.ext_coeff (by simp) (by simp [add_comm])

/-! ### Descent of idempotents and of factorizations -/

/-- A sign-invariant idempotent of the extended endomorphisms comes from an
idempotent over `A` (F l.3398–3416). Here `μ` is composition of endomorphisms. -/
theorem exists_descent_of_idempotent (h2 : IsUnit (2 : A)) (μ : M →ₗ[A] M →ₗ[A] M)
    (z : S ⊗[A] M) (hz : R.sign z = z) (hidem : rootComp μ z z = z) :
    ∃ e : M, z = (1 : S) ⊗ₜ[A] e ∧ μ e e = e := by
  obtain ⟨e, rfl⟩ := (R.sign_eq_self_iff h2 z).mp hz
  exact ⟨e, rfl, R.one_tmul_injective ((rootComp_one_tmul μ e e).symm.trans hidem)⟩

/-- **Remark F:5.5, projectors** (F l.3398–3416). Let orthogonal idempotents of
the extended endomorphisms be permuted by the sign change. Their sum descends
to an idempotent over `A`. -/
theorem exists_descent_of_orthogonal_sum (h2 : IsUnit (2 : A)) (μ : M →ₗ[A] M →ₗ[A] M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → S ⊗[A] M) (π : Equiv.Perm ι)
    (hsign : ∀ i, R.sign (p i) = p (π i))
    (horth : ∀ i j, rootComp μ (p i) (p j) = if i = j then p i else 0) :
    ∃ e : M, ∑ i, p i = (1 : S) ⊗ₜ[A] e ∧ μ e e = e := by
  refine R.exists_descent_of_idempotent h2 μ _ ?_ ?_
  · rw [map_sum]
    simp only [hsign]
    exact Equiv.sum_comp π p
  · calc rootComp μ (∑ i, p i) (∑ j, p j) = ∑ i, ∑ j, rootComp μ (p i) (p j) := by
          simp only [map_sum, LinearMap.sum_apply]
          exact Finset.sum_comm
      _ = ∑ i, p i := by simp [horth]

/-- The extracted factorization: if `g ∘ f = 1 ⊗ q` over `S`, then over `A`
`q = g₀ ∘ f₀ + (D g₁) ∘ f₁`, using the coefficients of `1` and `d`. -/
theorem factor_coeff (μ : N →ₗ[A] P →ₗ[A] Q) (g : S ⊗[A] N) (f : S ⊗[A] P) (q : Q)
    (h : rootComp μ g f = (1 : S) ⊗ₜ[A] q) :
    μ (R.coeff 0 g) (R.coeff 0 f) + μ (D • R.coeff 1 g) (R.coeff 1 f) = q := by
  simpa using congrArg (R.coeff 0) h

include R in
/-- **Remark F:5.5, factorizations** (F l.3398–3416). A factorization
`g ∘ f = 1 ⊗ q` over `S` gives `q = ∑ᵢ gᵢ ∘ fᵢ` over `A` with two summands,
that is, a factorization of `q` through a direct sum of two copies. -/
theorem exists_factorization_two (μ : N →ₗ[A] P →ₗ[A] Q) (g : S ⊗[A] N) (f : S ⊗[A] P)
    (q : Q) (h : rootComp μ g f = (1 : S) ⊗ₜ[A] q) :
    ∃ (g' : Fin 2 → N) (f' : Fin 2 → P), ∑ i, μ (g' i) (f' i) = q :=
  ⟨![R.coeff 0 g, D • R.coeff 1 g], ![R.coeff 0 f, R.coeff 1 f], by
    simpa [Fin.sum_univ_two] using R.factor_coeff μ g f q h⟩

end SquareRootExt

/-! ### The adjoined root -/

namespace SquareRootExt

variable {A : Type*} [CommRing A] [Nontrivial A]

/-- `A[d]/(d^2 - D)`, with the power basis `1, d` and the sign change `d ↦ -d`. -/
noncomputable def adjoinRoot (D : A) :
    SquareRootExt A (AdjoinRoot (X ^ 2 - C D)) D where
  d := AdjoinRoot.root _
  d_mul_self := by
    have h := AdjoinRoot.eval₂_root (X ^ 2 - C D)
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    rw [← pow_two, h, AdjoinRoot.algebraMap_eq]
  basis := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C D two_ne_zero)).basis.reindex
    (finCongr (natDegree_X_pow_sub_C (n := 2) D))
  basis_zero := by
    simp only [Module.Basis.coe_reindex, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      Function.comp_apply]
    exact pow_zero _
  basis_one := by
    simp only [Module.Basis.coe_reindex, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      Function.comp_apply]
    exact pow_one _
  conj := AdjoinRoot.liftAlgHom (X ^ 2 - C D) (Algebra.ofId A _) (-AdjoinRoot.root _) (by
    have h := AdjoinRoot.eval₂_root (X ^ 2 - C D)
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    simp [h, AdjoinRoot.algebraMap_eq])
  conj_d := by simp

end SquareRootExt

end ExoticS4
