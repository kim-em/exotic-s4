module

public import ExoticS4.Lib.Algebra.SquareRootExtension

/-!
# Adjoining several square roots to Hom modules (Remark F:5.5)

Remark F:5.5 (F l.3398–3416) extends scalars on graded Homs by square roots
`d_i` of scalars `D_i`. In the rooted model of the vacuum sewing there is one
root, and one sign change `d_i ↦ -d_i`, for every page cut and every polygon
(see `blueprint/spikes/U09.md`), and the original Homs are the common invariants
of all sign changes. `SquareRootExt` treats one root. Applying it root by root
compares `S_{n} = S_{n-1}[d_n]` with `S_{n-1}` only, while the earlier sign
changes are not linear over `S_{n-1}`. Here we treat a finite family of roots
at once.

`MultiRootExt A S D` records roots `d i` of `D i` for `i : ι`, the `A`-basis of
`S` by the square-free monomials `d_I = ∏_{i ∈ I} d_i`, and the sign changes.
We prove:

* scalar extension along `S` detects zero modules (`subsingleton_tensor_iff`);
* with `2` a unit, the elements of `S ⊗[A] M` fixed by every sign change are
  exactly the original elements `1 ⊗ m` (`forall_sign_eq_self_iff`);
* a sum of orthogonal idempotents, permuted by every sign change, descends to an
  idempotent over `A` (`exists_descent_of_orthogonal_sum`);
* a factorization `g ∘ f = 1 ⊗ q` over `S` gives
  `q = ∑_I (D_I g_I) ∘ f_I` over `A`, a factorization through `2 ^ |ι|`
  copies (`factor_coeff`, `exists_factorization`).

Finally the extensions are closed under tensor products (`MultiRootExt.tensor`)
and relabelling (`MultiRootExt.reindex`), and every finite family of scalars
over a nontrivial ring has one (`MultiRootExt.exists_of_finite`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

/-- Square roots `d i` of scalars `D i`, `i : ι`, adjoined to `A` (Remark F:5.5,
F l.3398–3416): the square-free monomials form an `A`-basis of `S`, and each
root has its sign change. -/
structure MultiRootExt (A S : Type*) [CommRing A] [CommRing S] [Algebra A S]
    {ι : Type*} [DecidableEq ι] (D : ι → A) where
  /-- The adjoined square roots. -/
  d : ι → S
  d_mul_self : ∀ i, d i * d i = algebraMap A S (D i)
  /-- The `A`-basis of square-free monomials. -/
  basis : Module.Basis (Finset ι) A S
  basis_eq : ∀ I, basis I = ∏ i ∈ I, d i
  /-- The sign change of the root `d j`. -/
  conj : ι → S →ₐ[A] S
  conj_d : ∀ j i, conj j (d i) = if i = j then -d i else d i

namespace MultiRootExt

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  {ι : Type*} [DecidableEq ι] {D : ι → A} (R : MultiRootExt A S D)
variable {M N P Q : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]

/-! ### Monomials -/

/-- The square-free monomial `d_I = ∏_{i ∈ I} d_i`. -/
def mono (I : Finset ι) : S := ∏ i ∈ I, R.d i

theorem basis_apply (I : Finset ι) : R.basis I = R.mono I := R.basis_eq I

@[simp] theorem mono_empty : R.mono ∅ = 1 := Finset.prod_empty

/-- The product of the scalars `D_i` over `I`. -/
def discr (D : ι → A) (I : Finset ι) : A := ∏ i ∈ I, D i

theorem mono_mul_self (I : Finset ι) : R.mono I * R.mono I = algebraMap A S (discr D I) := by
  rw [mono, ← Finset.prod_mul_distrib, discr, map_prod]
  exact Finset.prod_congr rfl fun i _ => R.d_mul_self i

theorem mono_union {I J : Finset ι} (h : Disjoint I J) :
    R.mono (I ∪ J) = R.mono I * R.mono J := Finset.prod_union h

/-- `d_I d_J = D_{I ∩ J} d_{I ∆ J}`. -/
theorem mono_mul_mono (I J : Finset ι) :
    R.mono I * R.mono J = algebraMap A S (discr D (I ∩ J)) * R.mono (symmDiff I J) := by
  have hI : R.mono I = R.mono (I \ J) * R.mono (I ∩ J) := by
    rw [← R.mono_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
  have hJ : R.mono J = R.mono (J \ I) * R.mono (I ∩ J) := by
    rw [Finset.inter_comm I J, ← R.mono_union (Finset.disjoint_sdiff_inter J I),
      Finset.sdiff_union_inter]
  have hS : R.mono (symmDiff I J) = R.mono (I \ J) * R.mono (J \ I) := by
    rw [symmDiff_def, ← R.mono_union disjoint_sdiff_sdiff]
  rw [hI, hJ, hS, ← R.mono_mul_self]
  ring

theorem conj_mono (j : ι) (I : Finset ι) :
    R.conj j (R.mono I) = if j ∈ I then -R.mono I else R.mono I := by
  have h : ∀ i ∈ I, R.conj j (R.d i) = (if i = j then (-1 : S) else 1) * R.d i := by
    intro i _
    rw [R.conj_d]
    split_ifs <;> simp
  rw [mono, map_prod, Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  split_ifs <;> simp

/-- The sign change `d_j ↦ -d_j` negates the coordinates of the monomials
containing `d_j`. -/
theorem repr_conj (j : ι) (s : S) (I : Finset ι) :
    R.basis.repr (R.conj j s) I = if j ∈ I then -R.basis.repr s I else R.basis.repr s I := by
  have h : (R.basis.coord I) ∘ₗ (R.conj j).toLinearMap =
      (if j ∈ I then -1 else 1 : A) • R.basis.coord I := by
    refine R.basis.ext fun K => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, R.basis_apply, R.conj_mono,
      LinearMap.smul_apply, ← R.basis_apply]
    by_cases hKI : K = I
    · subst hKI
      split_ifs <;> simp
    · have h0 : R.basis.coord I (R.basis K) = 0 := by
        simp [Module.Basis.coord_apply, Module.Basis.repr_self, hKI]
      split_ifs <;> simp only [map_neg, h0, neg_zero, smul_zero]
  have := LinearMap.congr_fun h s
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply] at this
  rw [this]
  split_ifs <;> simp

/-! ### Coefficients -/

/-- The coefficient of the monomial `d_I` of an element of `S ⊗[A] M`. -/
noncomputable def coeff (I : Finset ι) : S ⊗[A] M →ₗ[A] M :=
  Finsupp.lapply I ∘ₗ (TensorProduct.equivFinsuppOfBasisLeft R.basis).toLinearMap

theorem coeff_tmul (I : Finset ι) (s : S) (m : M) :
    R.coeff I (s ⊗ₜ[A] m) = R.basis.repr s I • m := by
  simp [coeff, Finsupp.lapply_apply, Finsupp.mapRange_apply]

@[simp] theorem coeff_mono_tmul (K I : Finset ι) (m : M) :
    R.coeff K (R.mono I ⊗ₜ[A] m) = if I = K then m else 0 := by
  rw [coeff_tmul, ← R.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : I = K
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp] theorem coeff_one_tmul (K : Finset ι) (m : M) :
    R.coeff K ((1 : S) ⊗ₜ[A] m) = if ∅ = K then m else 0 := by
  rw [← R.mono_empty, coeff_mono_tmul]

/-- Two elements agree when all of their coefficients agree. -/
theorem ext_coeff {z w : S ⊗[A] M} (h : ∀ I, R.coeff I z = R.coeff I w) : z = w :=
  (TensorProduct.equivFinsuppOfBasisLeft R.basis).injective (Finsupp.ext h)

/-! ### The extension detects zero -/

include R in
/-- The inclusion `m ↦ 1 ⊗ m` of the original Homs is injective (F l.3398–3416). -/
theorem one_tmul_injective : Function.Injective fun m : M => (1 : S) ⊗ₜ[A] m :=
  fun m m' h => by simpa using congrArg (R.coeff ∅) h

include R in
/-- Scalar extension along `S` detects zero modules (F l.3398–3416). -/
theorem subsingleton_tensor_iff : Subsingleton (S ⊗[A] M) ↔ Subsingleton M :=
  ⟨fun _ => ⟨fun _ _ => R.one_tmul_injective (Subsingleton.elim _ _)⟩,
    fun _ => ⟨fun _ _ => R.ext_coeff fun _ => Subsingleton.elim _ _⟩⟩

/-! ### Sign invariants -/

/-- The sign change `d_j ↦ -d_j` acting on the extended Hom module. -/
noncomputable def sign (j : ι) : S ⊗[A] M →ₗ[A] S ⊗[A] M :=
  TensorProduct.map (R.conj j).toLinearMap LinearMap.id

theorem sign_tmul (j : ι) (s : S) (m : M) : R.sign j (s ⊗ₜ[A] m) = R.conj j s ⊗ₜ[A] m := rfl

/-- The sign change `d_j ↦ -d_j` negates the coefficients of the monomials
containing `d_j`. -/
@[simp] theorem coeff_sign (j : ι) (I : Finset ι) (z : S ⊗[A] M) :
    R.coeff I (R.sign j z) = if j ∈ I then -R.coeff I z else R.coeff I z := by
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    rw [sign_tmul, coeff_tmul, coeff_tmul, R.repr_conj]
    split_ifs <;> simp [neg_smul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    split_ifs <;> abel

theorem sign_sign (j : ι) (z : S ⊗[A] M) : R.sign j (R.sign j z) = z :=
  R.ext_coeff fun I => by simp only [coeff_sign]; split_ifs <;> simp

theorem sign_one_tmul (j : ι) (m : M) : R.sign j ((1 : S) ⊗ₜ[A] m) = (1 : S) ⊗ₜ[A] m := by
  rw [sign_tmul, map_one]

/-- With `2` a unit, the elements fixed by every sign change are exactly the
original Homs (F l.3398–3416). -/
theorem forall_sign_eq_self_iff (h2 : IsUnit (2 : A)) (z : S ⊗[A] M) :
    (∀ j, R.sign j z = z) ↔ ∃ m : M, z = (1 : S) ⊗ₜ[A] m := by
  constructor
  · intro h
    refine ⟨R.coeff ∅ z, R.ext_coeff fun I => ?_⟩
    rw [coeff_one_tmul]
    split_ifs with hI
    · rw [hI]
    · obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty (Ne.symm hI)
      have hneg := congrArg (R.coeff I) (h j)
      simp only [coeff_sign, hj, ↓reduceIte] at hneg
      rw [neg_eq_iff_add_eq_zero] at hneg
      have h2' : (2 : A) • R.coeff I z = 0 := by rw [two_smul, hneg]
      exact h2.smul_left_cancel.mp (h2'.trans (smul_zero (2 : A)).symm)
  · rintro ⟨m, rfl⟩ j
    exact R.sign_one_tmul j m

/-! ### Extension of composition -/

/-- The extension `(s ⊗ g, t ⊗ f) ↦ s t ⊗ μ g f` of an `A`-bilinear composition. -/
noncomputable abbrev rootComp (μ : N →ₗ[A] P →ₗ[A] Q) :
    S ⊗[A] N →ₗ[A] S ⊗[A] P →ₗ[A] S ⊗[A] Q :=
  SquareRootExt.rootComp μ

/-- Every sign change is compatible with the extended composition. -/
theorem sign_rootComp (μ : N →ₗ[A] P →ₗ[A] Q) (j : ι) (z : S ⊗[A] N) (w : S ⊗[A] P) :
    R.sign j (rootComp μ z w) = rootComp μ (R.sign j z) (R.sign j w) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul s g =>
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t f =>
      simp only [sign_tmul, SquareRootExt.rootComp_tmul, map_mul]

/-! ### Descent of idempotents and of factorizations -/

/-- An idempotent of the extended endomorphisms fixed by every sign change comes
from an idempotent over `A` (F l.3398–3416). Here `μ` is composition. -/
theorem exists_descent_of_idempotent (h2 : IsUnit (2 : A)) (μ : M →ₗ[A] M →ₗ[A] M)
    (z : S ⊗[A] M) (hz : ∀ j, R.sign j z = z) (hidem : rootComp μ z z = z) :
    ∃ e : M, z = (1 : S) ⊗ₜ[A] e ∧ μ e e = e := by
  obtain ⟨e, rfl⟩ := (R.forall_sign_eq_self_iff h2 z).mp hz
  exact ⟨e, rfl, R.one_tmul_injective
    ((SquareRootExt.rootComp_one_tmul μ e e).symm.trans hidem)⟩

/-- **Remark F:5.5, projectors** (F l.3398–3416). Let orthogonal idempotents of
the extended endomorphisms be permuted by every sign change. Their sum descends
to an idempotent over `A`. -/
theorem exists_descent_of_orthogonal_sum (h2 : IsUnit (2 : A)) (μ : M →ₗ[A] M →ₗ[A] M)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → S ⊗[A] M) (π : ι → Equiv.Perm κ)
    (hsign : ∀ j k, R.sign j (p k) = p (π j k))
    (horth : ∀ k l, rootComp μ (p k) (p l) = if k = l then p k else 0) :
    ∃ e : M, ∑ k, p k = (1 : S) ⊗ₜ[A] e ∧ μ e e = e := by
  refine R.exists_descent_of_idempotent h2 μ _ (fun j => ?_) ?_
  · rw [map_sum]
    simp only [hsign]
    exact Equiv.sum_comp (π j) p
  · calc rootComp μ (∑ k, p k) (∑ l, p l) = ∑ k, ∑ l, rootComp μ (p k) (p l) := by
          simp only [map_sum, LinearMap.sum_apply]
          exact Finset.sum_comm
      _ = ∑ k, p k := by simp [horth]

section Finite

variable [Fintype ι]

/-- Every element of `S ⊗[A] M` is `∑_I d_I ⊗ m_I` for its coefficients. -/
theorem eq_decomp (z : S ⊗[A] M) :
    z = ∑ I : Finset ι, R.mono I ⊗ₜ[A] R.coeff I z :=
  R.ext_coeff fun K => by simp [map_sum]

/-- The coefficient of `1` of a product: `(∑ d_I g_I)(∑ d_J f_J)` has constant
coefficient `∑_I D_I g_I f_I`. -/
theorem coeff_empty_rootComp (μ : N →ₗ[A] P →ₗ[A] Q) (g : S ⊗[A] N) (f : S ⊗[A] P) :
    R.coeff ∅ (rootComp μ g f) = ∑ I : Finset ι, μ (discr D I • R.coeff I g) (R.coeff I f) := by
  have key : ∀ (I J : Finset ι) (q : Q), R.coeff ∅ ((R.mono I * R.mono J) ⊗ₜ[A] q) =
      if I = J then discr D I • q else 0 := by
    intro I J q
    rw [R.mono_mul_mono, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← TensorProduct.smul_tmul', map_smul, coeff_mono_tmul]
    by_cases h : I = J
    · subst h
      simp
    · have : symmDiff I J ≠ ∅ := by
        rwa [Ne, ← Finset.bot_eq_empty, symmDiff_eq_bot]
      simp [h, this]
  conv_lhs => rw [R.eq_decomp g, R.eq_decomp f]
  simp only [map_sum, LinearMap.sum_apply, SquareRootExt.rootComp_tmul, key]
  simp [Finset.sum_ite_eq', map_smul]

/-- The extracted factorization: if `g ∘ f = 1 ⊗ q` over `S`, then over `A`
`q = ∑_I (D_I g_I) ∘ f_I`, using the coefficients of the monomials `d_I`. -/
theorem factor_coeff (μ : N →ₗ[A] P →ₗ[A] Q) (g : S ⊗[A] N) (f : S ⊗[A] P) (q : Q)
    (h : rootComp μ g f = (1 : S) ⊗ₜ[A] q) :
    ∑ I : Finset ι, μ (discr D I • R.coeff I g) (R.coeff I f) = q := by
  simpa [R.coeff_empty_rootComp] using congrArg (R.coeff ∅) h

include R in
/-- **Remark F:5.5, factorizations** (F l.3398–3416). A factorization
`g ∘ f = 1 ⊗ q` over `S` gives `q = ∑_I g_I ∘ f_I` over `A`, a factorization of
`q` through a direct sum of `2 ^ |ι|` copies, one for each monomial. -/
theorem exists_factorization (μ : N →ₗ[A] P →ₗ[A] Q) (g : S ⊗[A] N) (f : S ⊗[A] P)
    (q : Q) (h : rootComp μ g f = (1 : S) ⊗ₜ[A] q) :
    ∃ (g' : Finset ι → N) (f' : Finset ι → P), ∑ I, μ (g' I) (f' I) = q :=
  ⟨fun I => discr D I • R.coeff I g, fun I => R.coeff I f, R.factor_coeff μ g f q h⟩

end Finite

/-! ### Constructions -/

section Constructions

variable {ι' : Type*} [DecidableEq ι']

/-- Relabel the roots along an equivalence of index types. -/
noncomputable def reindex (e : ι ≃ ι') : MultiRootExt A S (D ∘ e.symm) where
  d := R.d ∘ e.symm
  d_mul_self i := R.d_mul_self (e.symm i)
  basis := R.basis.reindex (Equiv.finsetCongr e)
  basis_eq I := by
    rw [Module.Basis.reindex_apply, R.basis_eq, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply,
      Finset.prod_map]
    rfl
  conj j := R.conj (e.symm j)
  conj_d j i := by
    simp only [Function.comp_apply, R.conj_d, e.symm.injective.eq_iff]

/-- No roots: `S = A`. -/
noncomputable def empty (A : Type*) [CommRing A] {ι : Type*} [DecidableEq ι] [IsEmpty ι]
    (D : ι → A) : MultiRootExt A A D :=
  letI : Unique (Finset ι) := ⟨⟨∅⟩, fun I => Finset.eq_empty_of_isEmpty I⟩
  { d := fun i => isEmptyElim i
    d_mul_self := fun i => isEmptyElim i
    basis := Module.Basis.singleton (Finset ι) A
    basis_eq := fun I => by
      rw [Module.Basis.singleton_apply, Finset.eq_empty_of_isEmpty I, Finset.prod_empty]
    conj := fun i => isEmptyElim i
    conj_d := fun i => isEmptyElim i }

/-- The two subsets `∅, {0}` of `Fin 1`, matching the basis `1, d` of a single root. -/
def finOneFinsetEquiv : Fin 2 ≃ Finset (Fin 1) where
  toFun := ![∅, Finset.univ]
  invFun I := if I = ∅ then 0 else 1
  left_inv := by decide
  right_inv := by decide

/-- A single root (`SquareRootExt`) as a family indexed by `Fin 1`. -/
noncomputable def ofSquareRootExt {D : A} (R : SquareRootExt A S D) :
    MultiRootExt A S fun _ : Fin 1 => D where
  d _ := R.d
  d_mul_self _ := R.d_mul_self
  basis := R.basis.reindex finOneFinsetEquiv
  basis_eq I := by
    rw [Module.Basis.reindex_apply]
    rcases Finset.eq_empty_or_nonempty I with rfl | hI
    · simpa [finOneFinsetEquiv] using R.basis_zero
    · have hI : I = Finset.univ :=
        Finset.eq_univ_of_forall fun i => by
          obtain ⟨k, hk⟩ := hI
          rwa [Subsingleton.elim i k]
      subst hI
      simpa [finOneFinsetEquiv] using R.basis_one
  conj _ := R.conj
  conj_d j i := by
    obtain rfl := Subsingleton.elim i j
    simp [R.conj_d]

variable {T : Type*} [CommRing T] [Algebra A T] {κ : Type*} [DecidableEq κ] {D' : κ → A}

/-- **Several roots at once.** Roots adjoined in `S` and `T` combine in
`S ⊗[A] T`, indexed by `ι ⊕ κ`. -/
noncomputable def tensor (R' : MultiRootExt A T D') :
    MultiRootExt A (S ⊗[A] T) (Sum.elim D D') where
  d := Sum.elim (fun i => R.d i ⊗ₜ[A] (1 : T)) (fun k => (1 : S) ⊗ₜ[A] R'.d k)
  d_mul_self x := by
    cases x with
    | inl i =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, R.d_mul_self]
    | inr k =>
      simp only [Sum.elim_inr, Algebra.TensorProduct.tmul_mul_tmul, one_mul, R'.d_mul_self]
      exact (Algebra.TensorProduct.algebraMap_apply' _).symm
  basis := (R.basis.tensorProduct R'.basis).reindex Finset.sumEquiv.symm.toEquiv
  basis_eq I := by
    rw [Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply']
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := I)]
    rw [Finset.prod_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, R.basis_eq, R'.basis_eq]
    have hL : ∏ i ∈ I.toLeft, R.d i ⊗ₜ[A] (1 : T) = (∏ i ∈ I.toLeft, R.d i) ⊗ₜ[A] (1 : T) :=
      (map_prod (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := S) (B := T))
        _ _).symm
    have hR : ∏ k ∈ I.toRight, (1 : S) ⊗ₜ[A] R'.d k =
        (1 : S) ⊗ₜ[A] ∏ k ∈ I.toRight, R'.d k :=
      (map_prod (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := T)) _ _).symm
    rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  conj := Sum.elim (fun i => Algebra.TensorProduct.map (R.conj i) (AlgHom.id A T))
    (fun k => Algebra.TensorProduct.map (AlgHom.id A S) (R'.conj k))
  conj_d j x := by
    cases j with
    | inl j =>
      cases x with
      | inl i =>
        simp only [Sum.elim_inl, Algebra.TensorProduct.map_tmul, R.conj_d, AlgHom.id_apply,
          Sum.inl.injEq]
        split_ifs <;> simp [TensorProduct.neg_tmul]
      | inr k => simp
    | inr j =>
      cases x with
      | inl i => simp
      | inr k =>
        simp only [Sum.elim_inr, Algebra.TensorProduct.map_tmul, R'.conj_d, map_one,
          Sum.inr.injEq]
        split_ifs <;> simp [TensorProduct.tmul_neg]

end Constructions

end MultiRootExt

/-! ### Existence -/

namespace MultiRootExt

universe u

/-- Every finite family of scalars `D : Fin n → A` over a nontrivial ring has an
extension adjoining their square roots. -/
theorem exists_fin {A : Type u} [CommRing A] [Nontrivial A] :
    ∀ (n : ℕ) (D : Fin n → A),
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S), Nonempty (MultiRootExt A S D)
  | 0, D => ⟨A, inferInstance, inferInstance, ⟨empty A D⟩⟩
  | n + 1, D => by
    obtain ⟨S, _, _, ⟨R⟩⟩ := exists_fin n (D ∘ Fin.castAdd 1)
    let R₁ := ofSquareRootExt (SquareRootExt.adjoinRoot (D (Fin.last n)))
    have hD : Sum.elim (D ∘ Fin.castAdd 1) (fun _ : Fin 1 => D (Fin.last n)) ∘
        finSumFinEquiv.symm = D := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have : (finSumFinEquiv.symm (Fin.last n) : Fin n ⊕ Fin 1) = Sum.inr 0 :=
          finSumFinEquiv.symm_apply_eq.mpr (by simp [finSumFinEquiv_apply_right]; rfl)
        simp [this]
      · simp
        rfl
    exact ⟨_, inferInstance, inferInstance, ⟨hD ▸ (R.tensor R₁).reindex finSumFinEquiv⟩⟩

/-- Every finite family of scalars over a nontrivial ring has an extension
adjoining their square roots. -/
theorem exists_of_finite {A : Type u} [CommRing A] [Nontrivial A] {ι : Type*}
    [DecidableEq ι] [Finite ι] (D : ι → A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S), Nonempty (MultiRootExt A S D) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨S, _, _, ⟨R⟩⟩ := exists_fin (Fintype.card ι) (D ∘ e.symm)
  have hD : (D ∘ e.symm) ∘ e.symm.symm = D := by funext i; simp
  exact ⟨S, inferInstance, inferInstance, ⟨hD ▸ R.reindex e.symm⟩⟩

end MultiRootExt

end ExoticS4
