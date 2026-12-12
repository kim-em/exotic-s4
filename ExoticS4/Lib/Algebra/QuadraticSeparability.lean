module

public import ExoticS4.Lib.Algebra.SquareRootExtension
public import ExoticS4.Lib.Algebra.MultiSquareRootExtension

/-!
# The diagonal of a square-root extension splits (Lemma 14.1)

In the proof of Lemma 14.1 (X l.8228–8231) the classical algebra `S` at a pant is
finite étale over the incident jet rings `T`, so that its diagonal is a direct summand of
`S ⊗_T S` as an `S`-bimodule. The same element appears in Lemma F:5.4 (F l.3318–3348),
where square roots of units are adjoined with `2` invertible. Here we make the splitting
explicit for square-root extensions.

A *separability idempotent* of an `A`-algebra `S` is an element `e : S ⊗[A] S` with
`(s ⊗ 1) e = (1 ⊗ s) e` for all `s` and multiplication `μ(e) = 1`. It is automatically
idempotent, and `s ↦ (s ⊗ 1) e` is a section of the multiplication `μ : S ⊗[A] S → S`
that is linear for both `S`-actions, so the diagonal is a bimodule summand
(`diagonalSection`, `IsSeparabilityIdempotent.lmul'_comp_diagonalSection`).

For a root `d` of `D`, with `2` and `D` invertible in `A`,
`e = ½ (1 ⊗ 1 + D⁻¹ d ⊗ d)` satisfies `(d ⊗ 1) e = (1 ⊗ d) e` and `μ(e) = 1`
(`rootIdempotent`). Hence:

* for `S = A[d]/(d² - D)` it is a separability idempotent
  (`SquareRootExt.isSeparabilityIdempotent`);
* for finitely many roots `d_i` of units `D_i`, the product of these elements is one
  (`MultiRootExt.isSeparabilityIdempotent`).

As a consequence both extensions are formally unramified
(`IsSeparabilityIdempotent.formallyUnramified`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-! ### Separability idempotents -/

/-- A separability idempotent of the `A`-algebra `S`: an element `e` of `S ⊗[A] S` with
`(s ⊗ 1) e = (1 ⊗ s) e` for every `s` and multiplication `μ(e) = 1`. -/
structure IsSeparabilityIdempotent (A : Type*) {S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (e : S ⊗[A] S) : Prop where
  tmul_one_mul : ∀ s : S, (s ⊗ₜ[A] (1 : S)) * e = ((1 : S) ⊗ₜ[A] s) * e
  lmul'_eq_one : Algebra.TensorProduct.lmul' A e = 1

/-- The elements `s` with `(s ⊗ 1) e = (1 ⊗ s) e` are closed under multiplication. -/
theorem tmul_one_mul_mul {e : S ⊗[A] S} {x y : S}
    (hx : (x ⊗ₜ[A] (1 : S)) * e = ((1 : S) ⊗ₜ[A] x) * e)
    (hy : (y ⊗ₜ[A] (1 : S)) * e = ((1 : S) ⊗ₜ[A] y) * e) :
    ((x * y) ⊗ₜ[A] (1 : S)) * e = ((1 : S) ⊗ₜ[A] (x * y)) * e := by
  have h1 : (x * y) ⊗ₜ[A] (1 : S) = (x ⊗ₜ[A] (1 : S)) * (y ⊗ₜ[A] (1 : S)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have h2 : (1 : S) ⊗ₜ[A] (x * y) = ((1 : S) ⊗ₜ[A] y) * ((1 : S) ⊗ₜ[A] x) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
  rw [h1, h2, mul_assoc, hy, ← mul_assoc, mul_comm (x ⊗ₜ[A] (1 : S)), mul_assoc, hx,
    ← mul_assoc]

/-- If `(s ⊗ 1) e = (1 ⊗ s) e` holds on the elements of an `A`-basis of `S`, it holds
for all `s`. -/
theorem tmul_one_mul_of_basis {ι : Type*} (b : Module.Basis ι A S) {e : S ⊗[A] S}
    (hb : ∀ i, (b i ⊗ₜ[A] (1 : S)) * e = ((1 : S) ⊗ₜ[A] b i) * e) (s : S) :
    (s ⊗ₜ[A] (1 : S)) * e = ((1 : S) ⊗ₜ[A] s) * e := by
  let f : S →ₗ[A] S ⊗[A] S :=
    LinearMap.mulRight A e ∘ₗ ((TensorProduct.mk A S S).flip 1 - TensorProduct.mk A S S 1)
  have hf : f = 0 := b.ext fun i => by simp [f, sub_mul, hb i]
  simpa [f, sub_mul, sub_eq_zero] using LinearMap.congr_fun hf s

/-- The map `s ↦ (s ⊗ 1) e`, linear for the left action of `S` on `S ⊗[A] S`. For a
separability idempotent `e` it is a bimodule section of the multiplication map. -/
noncomputable def diagonalSection (e : S ⊗[A] S) : S →ₗ[S] S ⊗[A] S where
  toFun s := (s ⊗ₜ[A] (1 : S)) * e
  map_add' x y := by rw [add_tmul, add_mul]
  map_smul' x y := by
    rw [smul_eq_mul, RingHom.id_apply, Algebra.smul_def,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem diagonalSection_apply (e : S ⊗[A] S) (s : S) :
    diagonalSection e s = (s ⊗ₜ[A] (1 : S)) * e := rfl

namespace IsSeparabilityIdempotent

variable {e : S ⊗[A] S} (he : IsSeparabilityIdempotent A e)
include he

theorem one_tmul_sub_tmul_one_mul (s : S) :
    ((1 : S) ⊗ₜ[A] s - s ⊗ₜ[A] (1 : S)) * e = 0 := by
  rw [sub_mul, he.tmul_one_mul, sub_self]

/-- Multiplication by `e` factors through `μ`: `z e = (μ(z) ⊗ 1) e`. -/
theorem mul_eq_lmul'_tmul_one_mul (z : S ⊗[A] S) :
    z * e = (Algebra.TensorProduct.lmul' A z ⊗ₜ[A] (1 : S)) * e := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have h : x ⊗ₜ[A] y = (x ⊗ₜ[A] (1 : S)) * ((1 : S) ⊗ₜ[A] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Algebra.TensorProduct.lmul'_apply_tmul, h, mul_assoc, ← he.tmul_one_mul, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_tmul, add_mul]

/-- A separability idempotent is idempotent. -/
theorem isIdempotentElem : IsIdempotentElem e := by
  rw [IsIdempotentElem, he.mul_eq_lmul'_tmul_one_mul, he.lmul'_eq_one,
    ← Algebra.TensorProduct.one_def, one_mul]

@[simp] theorem lmul'_diagonalSection (s : S) :
    Algebra.TensorProduct.lmul' A (diagonalSection e s) = s := by
  rw [diagonalSection_apply, map_mul, he.lmul'_eq_one, Algebra.TensorProduct.lmul'_apply_tmul,
    mul_one, mul_one]

/-- The diagonal section splits the multiplication map `μ : S ⊗[A] S → S`. -/
theorem lmul'_comp_diagonalSection :
    (Algebra.TensorProduct.lmul' A).toLinearMap ∘ₗ ((diagonalSection e).restrictScalars A) =
      LinearMap.id :=
  LinearMap.ext fun s => he.lmul'_diagonalSection s

omit he in
theorem diagonalSection_mul_left (s t : S) :
    diagonalSection e (s * t) = (s ⊗ₜ[A] (1 : S)) * diagonalSection e t := by
  rw [diagonalSection_apply, diagonalSection_apply, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The diagonal section is linear for the right action of `S`. -/
theorem diagonalSection_mul_right (s t : S) :
    diagonalSection e (t * s) = diagonalSection e t * ((1 : S) ⊗ₜ[A] s) := by
  rw [diagonalSection_apply, diagonalSection_apply, mul_assoc, mul_comm e, ← he.tmul_one_mul,
    ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

omit he in
/-- The diagonal section sends `1` to the idempotent. -/
theorem diagonalSection_one : diagonalSection e 1 = e := by
  rw [diagonalSection_apply, ← Algebra.TensorProduct.one_def, one_mul]

/-- An algebra of finite type with a separability idempotent is formally unramified. -/
theorem formallyUnramified [Algebra.EssFiniteType A S] : Algebra.FormallyUnramified A S :=
  Algebra.FormallyUnramified.iff_exists_tensorProduct.mpr
    ⟨e, he.one_tmul_sub_tmul_one_mul, he.lmul'_eq_one⟩

end IsSeparabilityIdempotent

/-! ### The idempotent of one root -/

/-- For a root `d` of `D`, the element `e = ½ (1 ⊗ 1 + D⁻¹ d ⊗ d)` of `S ⊗[A] S`
(X l.8228–8231). -/
noncomputable def rootIdempotent (d : S) (D : A) [Invertible (2 : A)] [Invertible D] :
    S ⊗[A] S :=
  ⅟(2 : A) • ((1 : S) ⊗ₜ[A] (1 : S) + ⅟D • (d ⊗ₜ[A] d))

section rootIdempotent

variable {d : S} {D : A} [Invertible (2 : A)] [Invertible D]

theorem tmul_one_mul_rootIdempotent (hd : d * d = algebraMap A S D) :
    (d ⊗ₜ[A] (1 : S)) * rootIdempotent d D = ⅟(2 : A) • (d ⊗ₜ[A] 1 + 1 ⊗ₜ[A] d) := by
  rw [rootIdempotent, mul_smul_comm, mul_add, mul_smul_comm]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hd, Algebra.algebraMap_eq_smul_one, ← smul_tmul', smul_smul, invOf_mul_self, one_smul]

theorem one_tmul_mul_rootIdempotent (hd : d * d = algebraMap A S D) :
    ((1 : S) ⊗ₜ[A] d) * rootIdempotent d D = ⅟(2 : A) • (d ⊗ₜ[A] 1 + 1 ⊗ₜ[A] d) := by
  rw [rootIdempotent, mul_smul_comm, mul_add, mul_smul_comm]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hd, Algebra.algebraMap_eq_smul_one, tmul_smul, smul_smul, invOf_mul_self, one_smul,
    add_comm]

/-- The root commutes past the idempotent: `(d ⊗ 1) e = (1 ⊗ d) e`. -/
theorem tmul_one_mul_rootIdempotent_eq (hd : d * d = algebraMap A S D) :
    (d ⊗ₜ[A] (1 : S)) * rootIdempotent d D = ((1 : S) ⊗ₜ[A] d) * rootIdempotent d D := by
  rw [tmul_one_mul_rootIdempotent hd, one_tmul_mul_rootIdempotent hd]

/-- The multiplication map sends the idempotent to `1`. -/
theorem lmul'_rootIdempotent (hd : d * d = algebraMap A S D) :
    Algebra.TensorProduct.lmul' A (rootIdempotent d D) = 1 := by
  rw [rootIdempotent, map_smul, map_add, map_smul, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, hd, one_mul, Algebra.algebraMap_eq_smul_one,
    smul_smul, invOf_mul_self, one_smul, ← two_smul A (1 : S), smul_smul, invOf_mul_self,
    one_smul]

end rootIdempotent

/-! ### One square root -/

namespace SquareRootExt

variable {D : A} (R : SquareRootExt A S D) [Invertible (2 : A)] [Invertible D]

/-- The separability idempotent `½ (1 ⊗ 1 + D⁻¹ d ⊗ d)` of `S = A[d]/(d² - D)`
(X l.8228–8231). -/
noncomputable def sepIdem : S ⊗[A] S := rootIdempotent R.d D

/-- **Lemma 14.1, diagonal summand** (X l.8228–8231). With `2` and `D` invertible,
`½ (1 ⊗ 1 + D⁻¹ d ⊗ d)` is a separability idempotent of `S = A[d]/(d² - D)`. -/
theorem isSeparabilityIdempotent : IsSeparabilityIdempotent A R.sepIdem where
  tmul_one_mul := tmul_one_mul_of_basis R.basis fun i => by
    fin_cases i
    · simp [R.basis_zero]
    · simpa [R.basis_one, sepIdem] using tmul_one_mul_rootIdempotent_eq R.d_mul_self
  lmul'_eq_one := lmul'_rootIdempotent R.d_mul_self

theorem isIdempotentElem_sepIdem : IsIdempotentElem R.sepIdem :=
  R.isSeparabilityIdempotent.isIdempotentElem

include R in
theorem formallyUnramified : Algebra.FormallyUnramified A S :=
  haveI : Module.Finite A S := Module.Finite.of_basis R.basis
  R.isSeparabilityIdempotent.formallyUnramified

end SquareRootExt

/-! ### Several square roots -/

namespace MultiRootExt

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → A} (R : MultiRootExt A S D)
  [Invertible (2 : A)] [∀ i, Invertible (D i)]

/-- The product over all roots of the idempotents `½ (1 ⊗ 1 + D_i⁻¹ d_i ⊗ d_i)`. -/
noncomputable def sepIdem : S ⊗[A] S := ∏ i, rootIdempotent (R.d i) (D i)

theorem tmul_one_mul_sepIdem_d (j : ι) :
    (R.d j ⊗ₜ[A] (1 : S)) * R.sepIdem = ((1 : S) ⊗ₜ[A] R.d j) * R.sepIdem := by
  rw [sepIdem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, ← mul_assoc,
    tmul_one_mul_rootIdempotent_eq (R.d_mul_self j)]

/-- **Lemma 14.1, diagonal summand, several roots** (X l.8228–8231). With `2` and every
`D_i` invertible, the product of the idempotents of the roots is a separability idempotent
of `S = A[d_i]/(d_i² - D_i)`. -/
theorem isSeparabilityIdempotent : IsSeparabilityIdempotent A R.sepIdem where
  tmul_one_mul := tmul_one_mul_of_basis R.basis fun I => by
    rw [R.basis_eq]
    induction I using Finset.induction_on with
    | empty => simp
    | insert j I hj ih =>
      rw [Finset.prod_insert hj]
      exact tmul_one_mul_mul (R.tmul_one_mul_sepIdem_d j) ih
  lmul'_eq_one := by
    rw [sepIdem, map_prod]
    exact Finset.prod_eq_one fun i _ => lmul'_rootIdempotent (R.d_mul_self i)

theorem isIdempotentElem_sepIdem : IsIdempotentElem R.sepIdem :=
  R.isSeparabilityIdempotent.isIdempotentElem

omit [Fintype ι] in
include R in
theorem formallyUnramified [Finite ι] : Algebra.FormallyUnramified A S :=
  haveI := Fintype.ofFinite ι
  haveI : Module.Finite A S := Module.Finite.of_basis R.basis
  R.isSeparabilityIdempotent.formallyUnramified

end MultiRootExt

end ExoticS4
