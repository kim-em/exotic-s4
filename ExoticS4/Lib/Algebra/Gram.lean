/-
The Gram matrix of the trace pairing on `M_n(K)`, used in the proof of Theorem 5.A and in
Lemma 6.6 (X l.2087–2095, l.2102–2105; the Gram-minor argument of X l.3493–3512).
-/
module

public import Mathlib

/-!
# Gram matrix of the trace pairing on matrices

Blueprint `blueprint/notes-A-sec4-5.md`, item C9 (M 2087–2095, 2102–2105). If `X₁, …, Xₘ` are
`n × n` matrices over a field `K` with `m = n²` and the Gram determinant
`det (tr (Xᵢ * Xⱼ))` is nonzero, then the `Xᵢ` form a basis of `Mₙ(K)`.

This is the algebraic content of the two places paper X uses the Gram matrix:

* Theorem 5.A, step 3 (X l.2087–2095): nine words in one vertex group whose adjoint images
  have nonzero Gram minor span `M₃`, so the Laurent-series values come from a projective
  representation of the free punctured-page group.
* Lemma 6.6 (X l.2102–2105, l.3493–3512): the Gram minor is nonzero because it is a
  `d`-denominator; the conclusion is applied at the residue field of the support prime.

The notes cite `Matrix.traceForm` for this; Mathlib has `Algebra.traceForm` (the trace form of a
commutative algebra) but no `Matrix.traceForm`, so the pairing is built directly here. Mathlib
does supply the pieces: `Matrix.trace_mul_comm`, `Submodule.span_eq_top_of_card_eq_finrank`,
`Matrix.linearIndependent_cols_of_det_ne_zero`, `Matrix.exists_mulVec_eq_zero_iff`.

## Statements

* `eq_zero_of_forall_trace_mul_eq_zero`: nondegeneracy of `(A, B) ↦ tr (A * B)`.
* `linearIndependent_of_gramMatrix_det_ne_zero`: for any `m`, a nonzero Gram determinant
  forces the `X a` to be linearly independent.
* `span_eq_top_of_gramMatrix_det_ne_zero`: for `m = n * n`, nonzero Gram determinant forces the
  `X a` to span `Mₙ(K)`.
* `gramMatrix_det_ne_zero_iff`: for `m = n * n`, nonzero Gram determinant iff linear independence.
* `eq_one_of_gramMatrix_det_ne_zero`: if `det (gramMatrix X) ≠ 0` and `m = n * n`, then a
  matrix `Y` with `tr (Y * Z) = tr Z` on the span of the `X a` is the identity.
* `eq_of_forall_trace_mul_eq_of_span_eq_top`: uniqueness of a representing matrix for the trace
  functional on a spanning family.
-/

@[expose] public section

open Matrix Finset Submodule
open Module (Basis)

namespace ExoticS4

namespace GramMatrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The Gram matrix of the trace pairing on `M_n(K)`: `gramMatrix X a b = tr (X a * X b)`.
This is the matrix `P` of X l.2091. -/
def gramMatrix {m : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b => (X a * X b).trace

theorem gramMatrix_apply {m : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) K) (a b : Fin m) :
    gramMatrix X a b = (X a * X b).trace := rfl

/-- The Gram matrix is symmetric (the trace pairing is symmetric). -/
theorem gramMatrix_comm {m : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) K) (a b : Fin m) :
    gramMatrix X a b = gramMatrix X b a := by
  unfold gramMatrix
  rw [Matrix.of_apply, Matrix.of_apply, trace_mul_comm]

section Nondegenerate

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Nondegeneracy of the trace pairing on `M_n(R)`, left side: if `tr (A * B) = 0` for every
`B`, then `A = 0`. Proved by testing against the matrix units. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ B : Matrix (Fin n) (Fin n) R, (A * B).trace = 0) : A = 0 := by
  ext i j
  have h1 := h (single j i 1)
  rw [trace_mul_single] at h1
  simpa using h1

/-- Nondegeneracy on the other side: if `tr (B * A) = 0` for every `B`, then `A = 0`. -/
theorem eq_zero_of_forall_trace_mul_eq_zero' {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ B : Matrix (Fin n) (Fin n) R, (B * A).trace = 0) : A = 0 :=
  eq_zero_of_forall_trace_mul_eq_zero (fun B => by rw [← trace_mul_comm]; exact h B)

end Nondegenerate

section Field

variable {m : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) K)

/-- A left null vector of the Gram matrix pairs trivially with each `X b` against the `X a`. -/
theorem sum_mul_gramMatrix_eq_trace_sum_smul (v : Fin m → K) (b : Fin m) :
    (∑ a, v a * gramMatrix X a b) = (∑ a, v a • X a * X b).trace := by
  rw [trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (v a • (X a * X b)).trace = v a * (X a * X b).trace := by
    rw [trace_smul, smul_eq_mul]
  rw [smul_mul_assoc, h, mul_comm]
  simp [gramMatrix_apply, mul_comm]

/-- If the Gram determinant is nonzero, the matrices are linearly independent. This is the
direction of X l.2102–2105 used at the pin: a nonzero Gram minor produces a basis of `M₃`. -/
theorem linearIndependent_of_gramMatrix_det_ne_zero
    (hdet : (gramMatrix X).det ≠ 0) : LinearIndependent K X := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro v hv b
  have hsum : ∀ b, (∑ a, v a * gramMatrix X a b) = 0 := by
    intro b
    rw [sum_mul_gramMatrix_eq_trace_sum_smul]
    have hsplit : (∑ a, v a • X a * X b) = (∑ a, v a • X a) * X b := by
      rw [Finset.sum_mul, Finset.sum_congr rfl (fun a _ => smul_mul_assoc _ _ _)]
    rw [hsplit, hv, zero_mul, Matrix.trace_zero]
  have hv0 : v ᵥ* gramMatrix X = 0 := by
    funext b
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, gramMatrix, Matrix.of_apply]
    exact hsum b
  have hdetG : (gramMatrix X).det ≠ 0 := hdet
  have hvv : v = 0 := by
    have h0 : v ᵥ* gramMatrix X = (0 : Fin m → K) ᵥ* gramMatrix X := by
      rw [hv0]; simp
    have hinj : Function.Injective (fun w : Fin m → K => w ᵥ* gramMatrix X) := by
      have hdd : (gramMatrix X).det ≠ 0 := hdet
      have hrows : LinearIndependent K (gramMatrix X).row :=
        Matrix.linearIndependent_rows_of_det_ne_zero (R := K) hdd
      exact Matrix.vecMul_injective_iff.mpr hrows
    exact hinj h0
  exact congrFun hvv b

/-- If the `X a` are linearly independent and span `Mₙ(K)`, the Gram determinant is nonzero. -/
theorem gramMatrix_det_ne_zero_of_span_eq_top
    (hspan : Submodule.span K (Set.range X) = ⊤)
    (hli : LinearIndependent K X) :
    (gramMatrix X).det ≠ 0 := by
  classical
  by_contra hdet
  obtain ⟨v, hvne, hv0⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := (gramMatrix X)ᵀ)).mpr (by rwa [det_transpose])
  have hnull : ∀ b, (∑ a, gramMatrix X a b * v a) = 0 := by
    intro b
    have hb := congrFun hv0 b
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gramMatrix, Matrix.of_apply] using hb
  set Z : Matrix (Fin n) (Fin n) K := ∑ a, v a • X a with hZ
  have hZtrace : ∀ b, (Z * X b).trace = 0 := by
    intro b
    have hsplit : (Z * X b).trace = ∑ a, gramMatrix X a b * v a := by
      rw [hZ, Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc, trace_smul, smul_eq_mul, gramMatrix, Matrix.of_apply, mul_comm]
    rw [hsplit]
    exact hnull b
  have hZ : Z = 0 := by
    apply eq_zero_of_forall_trace_mul_eq_zero
    intro B
    have hB : B ∈ Submodule.span K (Set.range X) := by
      rw [hspan]; exact Submodule.mem_top
    -- conclude from the span-valued trace orthogonality
    have hTB : (Z * B).trace = 0 := by
      induction hB using Submodule.span_induction with
      | mem W hW =>
        obtain ⟨b, rfl⟩ := hW
        exact hZtrace b
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
      | smul r y _ hy => rw [mul_smul_comm, trace_smul, hy, smul_zero]
    exact hTB
  have hv : v = 0 := funext (Fintype.linearIndependent_iff.mp hli v hZ)
  exact hvne hv

/-- A basis of `Mₙ(K)` from a nonvanishing Gram determinant. -/
noncomputable def basisOfGramMatrixDetNeZero (hlen : m = n * n)
    (hdet : (gramMatrix X).det ≠ 0) : Basis (Fin m) K (Matrix (Fin n) (Fin n) K) :=
  Basis.mk (linearIndependent_of_gramMatrix_det_ne_zero X hdet)
    (by
      have hcard : Fintype.card (Fin m) =
          Module.finrank K (Matrix (Fin n) (Fin n) K) := by
        rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, hlen, Fintype.card_fin]
      exact (LinearIndependent.span_eq_top_of_card_eq_finrank'
        (linearIndependent_of_gramMatrix_det_ne_zero X hdet) hcard).ge)

/-- The span of the `X a` is everything, given a nonvanishing Gram determinant and `m = n * n`. -/
theorem span_eq_top_of_gramMatrix_det_ne_zero (hlen : m = n * n)
    (hdet : (gramMatrix X).det ≠ 0) :
    Submodule.span K (Set.range X) = ⊤ := by
  have hb := (basisOfGramMatrixDetNeZero X hlen hdet).span_eq
  simpa [basisOfGramMatrixDetNeZero] using hb

/-- For `n²` matrices, nonzero Gram determinant iff linear independence. -/
theorem gramMatrix_det_ne_zero_iff (hlen : m = n * n) :
    (gramMatrix X).det ≠ 0 ↔ LinearIndependent K X := by
  constructor
  · exact linearIndependent_of_gramMatrix_det_ne_zero X
  · intro hli
    have hcard : Fintype.card (Fin m) = Module.finrank K (Matrix (Fin n) (Fin n) K) := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, hlen, Fintype.card_fin]
    exact gramMatrix_det_ne_zero_of_span_eq_top X
      (LinearIndependent.span_eq_top_of_card_eq_finrank' hli hcard) hli

/-- The Gram-test conclusion of X l.2102–2105 / Lemma 6.6 (X l.3500–3512): if the Gram
determinant is nonzero and `m = n * n`, then any `Y` with `tr (Y * Z) = tr Z` on the span of
the `X a` is the identity. -/
theorem eq_one_of_gramMatrix_det_ne_zero (hlen : m = n * n)
    (hdet : (gramMatrix X).det ≠ 0) {Y : Matrix (Fin n) (Fin n) K}
    (hY : ∀ Z ∈ Submodule.span K (Set.range X), (Y * Z).trace = Z.trace) :
    Y = 1 := by
  have hspan := span_eq_top_of_gramMatrix_det_ne_zero X hlen hdet
  have hsub : Y - 1 = 0 := by
    apply eq_zero_of_forall_trace_mul_eq_zero (R := K) (n := n)
    intro Z
    have hmem : Z ∈ Submodule.span K (Set.range X) := by rw [hspan]; exact Submodule.mem_top
    have hZ := hY Z hmem
    rw [sub_mul, trace_sub, Matrix.one_mul, hZ]
    simp
  exact sub_eq_zero.mp hsub

/-- Uniqueness of the representing matrix: on a spanning family, if `tr (Y * Z) = tr (Y' * Z)`
for every `Z` in the span, then `Y = Y'`. -/
theorem eq_of_forall_trace_mul_eq_of_span_eq_top {X : Fin m → Matrix (Fin n) (Fin n) K}
    (hspan : Submodule.span K (Set.range X) = ⊤) {Y Y' : Matrix (Fin n) (Fin n) K}
    (h : ∀ Z ∈ Submodule.span K (Set.range X), (Y * Z).trace = (Y' * Z).trace) :
    Y = Y' := by
  have hsub : Y - Y' = 0 := by
    apply eq_zero_of_forall_trace_mul_eq_zero (R := K) (n := n)
    intro Z
    have hmem : Z ∈ Submodule.span K (Set.range X) := by rw [hspan]; exact Submodule.mem_top
    have hb := h Z hmem
    rw [sub_mul, trace_sub, sub_eq_zero]
    exact hb
  exact sub_eq_zero.mp hsub

end Field

end GramMatrix

end ExoticS4
