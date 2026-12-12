/-
Paper F, Theorem 6.9: the algebraic steps of the proof for homotopy spheres without one-handles.
-/
module

public import Mathlib

/-!
# Algebra in the proof of Theorem F:6.9 (F l.≈4234-4270)

Theorem F:6.9 (F l.≈4226) treats a smooth homotopy four-sphere with a handle decomposition
without one-handles. Its proof uses three purely algebraic facts, formalized here.

* **Unimodularity** (F l.≈4239-4245). Turned upside down, the decomposition gives a presentation
  of the puncture `P∗` with one zero-handle, `r₁` one-handles and `r₂` two-handles. Its integral
  cellular chain complex is `ℤ^{r₂} → ℤ^{r₁} → ℤ`, and with a single zero-cell the first boundary
  vanishes. Acyclicity of `P∗` says `H₂ = ker ∂₂ = 0` and `H₁ = ℤ^{r₁} ⧸ im ∂₂ = 0`, so the
  boundary `∂₂` is bijective. Then `r₁ = r₂` and the exponent matrix of the surgery is
  unimodular: `exists_equiv_isUnit_det_of_ker_eq_bot_of_range_eq_top`.
* **Künneth** (F l.≈4253-4255). The evaluation on the punctured double is the tensor product
  `V ⊗ W` of the two evaluations of the puncture and is one-dimensional, and the tensor of the
  two vacua is nonzero. Then each factor is the line spanned by its vacuum:
  `span_eq_top_of_finrank_tensorProduct_eq_one`. No finiteness of `V` or `W` is assumed.
* **Localization** (F l.≈4258-4267). A class over an integral domain `Λ` that vanishes over the
  fraction field is killed by a nonzero element of `Λ` (`exists_smul_eq_zero_of_tmul_eq_zero`),
  hence vanishes after base change to any `Λ`-algebra in which that element is a unit
  (`tmul_eq_zero_of_smul_eq_zero`). For `Λ = ℤ` this means: there is a finite set of primes
  such that the class vanishes over every field whose characteristic is not in the set
  (`exists_primes_tmul_eq_zero`).

**Scope.** Not formalized here: the handle calculus (turning the decomposition upside down,
cancelling extra extrema), the identification of the thickened two-handles with framed surgery
on loops in `#ʳ(S¹ × S³)` and of their exponent matrix with `∂₂`, the evaluations
`KP∗(e)`, the gluing over the three-ball interface, Theorem F:6.1, Lemmas F:6.6 and F:6.7, the
bidegree argument for `b`, and faithful flatness of `C` over the fraction field. The algebraic
statements are applied to these objects only in the paper's prose.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.LoopSurgery

open Module TensorProduct

section Unimodular

variable {m n : Type*} [Fintype m] [Fintype n]

/-- An integral matrix whose `mulVec` is bijective, i.e. the boundary `∂₂ : ℤ^{r₂} → ℤ^{r₁}` of
an acyclic cellular chain complex with one zero-cell, has as many columns as rows. -/
theorem card_eq_of_bijective_mulVec {A : Matrix m n ℤ}
    (hA : Function.Bijective A.mulVec) : Fintype.card m = Fintype.card n := by
  let e : (n → ℤ) ≃ₗ[ℤ] (m → ℤ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hA
  simpa using e.finrank_eq.symm

/-- An integral matrix whose `mulVec` is bijective becomes, after identifying its column index
with its row index, a square matrix with unit determinant `±1` (F l.≈4244-4245). -/
theorem exists_equiv_isUnit_det_of_bijective_mulVec [DecidableEq m] {A : Matrix m n ℤ}
    (hA : Function.Bijective A.mulVec) : ∃ e : m ≃ n, IsUnit (A.submatrix id e).det := by
  obtain e := Fintype.equivOfCardEq (card_eq_of_bijective_mulVec hA)
  refine ⟨e, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨x, rfl⟩ := hA.2 y
  refine ⟨x ∘ e, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- **Unimodularity of an acyclic handle complex** (F l.≈4239-4245). Let
`ℤ^n → ℤ^m → ℤ` be the integral cellular chain complex of a presentation with one zero-handle,
`m` one-handles and `n` two-handles, with boundary `∂₂ = A` (the first boundary vanishes since
there is one zero-cell). If the complex is acyclic, i.e. `H₂ = ker ∂₂ = 0` and
`H₁ = ℤ^m ⧸ im ∂₂ = 0`, then `m` and `n` have the same cardinality and `A` is unimodular. -/
theorem exists_equiv_isUnit_det_of_ker_eq_bot_of_range_eq_top [DecidableEq m]
    {A : Matrix m n ℤ}
    (hker : LinearMap.ker (Matrix.mulVecLin A) = ⊥)
    (hrange : LinearMap.range (Matrix.mulVecLin A) = ⊤) :
    Fintype.card m = Fintype.card n ∧ ∃ e : m ≃ n, IsUnit (A.submatrix id e).det := by
  have hA : Function.Bijective A.mulVec :=
    ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩
  exact ⟨card_eq_of_bijective_mulVec hA,
    exists_equiv_isUnit_det_of_bijective_mulVec hA⟩

end Unimodular

section Kunneth

universe u v

variable {k : Type*} {V : Type u} {W : Type v} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **Künneth step** (F l.≈4253-4255). If `V ⊗[k] W` is one-dimensional over a field `k` and
`v ⊗ w ≠ 0`, then `V` and `W` are one-dimensional. No finiteness of `V` or `W` is assumed. -/
theorem finrank_eq_one_of_finrank_tensorProduct_eq_one
    (h : finrank k (V ⊗[k] W) = 1) {v : V} {w : W} (hvw : v ⊗ₜ[k] w ≠ 0) :
    finrank k V = 1 ∧ finrank k W = 1 := by
  have hv : v ≠ 0 := by rintro rfl; simp at hvw
  have hw : w ≠ 0 := by rintro rfl; simp at hvw
  have : Module.Finite k (V ⊗[k] W) := Module.finite_of_finrank_eq_succ h
  have hrank : Cardinal.lift.{v} (Module.rank k V) * Cardinal.lift.{u} (Module.rank k W) = 1 := by
    rw [← rank_tensorProduct, ← Module.finrank_eq_rank, h, Nat.cast_one]
  have hV0 : Module.rank k V ≠ 0 := (rank_pos_iff_exists_ne_zero.2 ⟨v, hv⟩).ne'
  have hW0 : Module.rank k W ≠ 0 := (rank_pos_iff_exists_ne_zero.2 ⟨w, hw⟩).ne'
  have hVle : Module.rank k V ≤ 1 := by
    suffices Cardinal.lift.{v} (Module.rank k V) ≤ 1 by simpa using this
    calc _ ≤ _ := le_mul_of_one_le_right (by simp)
          (Cardinal.one_le_iff_ne_zero.2 (by simpa using hW0))
      _ = 1 := hrank
  have hWle : Module.rank k W ≤ 1 := by
    suffices Cardinal.lift.{u} (Module.rank k W) ≤ 1 by simpa using this
    calc _ ≤ _ := le_mul_of_one_le_left (by simp)
          (Cardinal.one_le_iff_ne_zero.2 (by simpa using hV0))
      _ = 1 := hrank
  have : Module.Finite k V :=
    Module.rank_lt_aleph0_iff.1 (hVle.trans_lt Cardinal.one_lt_aleph0)
  have : Module.Finite k W :=
    Module.rank_lt_aleph0_iff.1 (hWle.trans_lt Cardinal.one_lt_aleph0)
  rw [Module.finrank_tensorProduct] at h
  exact ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩

/-- **Künneth step**, spanning form (F l.≈4253-4255): if `V ⊗[k] W` is one-dimensional and
contains `v ⊗ w ≠ 0`, then `V` is the line `k v` and `W` is the line `k w`. -/
theorem span_eq_top_of_finrank_tensorProduct_eq_one
    (h : finrank k (V ⊗[k] W) = 1) {v : V} {w : W} (hvw : v ⊗ₜ[k] w ≠ 0) :
    Submodule.span k {v} = ⊤ ∧ Submodule.span k {w} = ⊤ := by
  have hv : v ≠ 0 := by rintro rfl; simp at hvw
  have hw : w ≠ 0 := by rintro rfl; simp at hvw
  obtain ⟨hV, hW⟩ := finrank_eq_one_of_finrank_tensorProduct_eq_one h hvw
  exact ⟨(finrank_eq_one_iff_of_ne_zero v hv).1 hV, (finrank_eq_one_iff_of_ne_zero w hw).1 hW⟩

end Kunneth

section Localization

variable {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]

/-- **Localization step** (F l.≈4260-4261). Over a commutative ring `Λ` with total fraction ring
`K` (for an integral domain, the fraction field), an element `x : M` with `1 ⊗ x = 0` in
`K ⊗[Λ] M` is killed by a non-zero-divisor of `Λ`. -/
theorem exists_smul_eq_zero_of_tmul_eq_zero (K : Type*) [CommRing K] [Algebra Λ K]
    [IsFractionRing Λ K] {x : M} (hx : (1 : K) ⊗ₜ[Λ] x = 0) :
    ∃ s ∈ nonZeroDivisors Λ, s • x = 0 := by
  have : IsLocalizedModule (nonZeroDivisors Λ) (TensorProduct.mk Λ K M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors Λ) K _).2
      (TensorProduct.isBaseChange Λ M K)
  obtain ⟨⟨s, hs⟩, hsx⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors Λ) (TensorProduct.mk Λ K M 1)).1 hx
  exact ⟨s, hs, hsx⟩

/-- If `s • x = 0` and `s` becomes a unit in a `Λ`-algebra `A`, then `1 ⊗ x = 0` in `A ⊗[Λ] M`
(F l.≈4261-4267). -/
theorem tmul_eq_zero_of_smul_eq_zero (A : Type*) [CommRing A] [Algebra Λ A] {s : Λ} {x : M}
    (hsx : s • x = 0) (hs : IsUnit (algebraMap Λ A s)) : (1 : A) ⊗ₜ[Λ] x = 0 := by
  obtain ⟨u, hu⟩ := hs
  calc (1 : A) ⊗ₜ[Λ] x = (↑u⁻¹ * algebraMap Λ A s) ⊗ₜ[Λ] x := by rw [← hu, Units.inv_mul]
    _ = (↑u⁻¹ : A) ⊗ₜ[Λ] (s • x) := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, TensorProduct.smul_tmul]
    _ = 0 := by rw [hsx, TensorProduct.tmul_zero]

/-- **Finitely many bad primes** (F l.≈4258-4267). An element `x` of an abelian group `M` whose
image `1 ⊗ x` in `ℚ ⊗ M` vanishes also has `1 ⊗ x = 0` in `k ⊗ M` for every field `k` whose
characteristic lies outside a finite set of primes, namely the prime divisors of a nonzero
integer annihilating `x`. -/
theorem exists_primes_tmul_eq_zero {M : Type*} [AddCommGroup M] {x : M}
    (hx : (1 : ℚ) ⊗ₜ[ℤ] x = 0) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ∀ (k : Type*) [Field k], ringChar k ∉ P → (1 : k) ⊗ₜ[ℤ] x = 0 := by
  obtain ⟨s, hs, hsx⟩ := exists_smul_eq_zero_of_tmul_eq_zero ℚ hx
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  refine ⟨s.natAbs.primeFactors, fun p hp => Nat.prime_of_mem_primeFactors hp, ?_⟩
  intro k _ hk
  refine tmul_eq_zero_of_smul_eq_zero k hsx ?_
  rw [isUnit_iff_ne_zero, eq_intCast, Ne, CharP.intCast_eq_zero_iff k (ringChar k)]
  intro hdvd
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · exact hk (Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hs0⟩)
  · rw [hp, Nat.cast_zero, zero_dvd_iff] at hdvd
    exact hs0 hdvd

end Localization

end ExoticS4.LoopSurgery
