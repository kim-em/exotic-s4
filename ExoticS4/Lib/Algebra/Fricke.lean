/-
Fricke identities for `SL₂` and the discriminant factorization of Lemma 4.1.
-/
module

public import Mathlib
public import ExoticS4.Paper.Characters.Trace

/-!
# Fricke identities

Paper X, Section 3 (l.1870–1876) and the eigenvalue bookkeeping of Section 11 (l.2376–2378,
l.2493–2494), and Lemma 4.1's discriminant factorisation (l.1873–1876, l.1897). This file
records the remaining "C5" items of `blueprint/notes-A-sec4-5.md` that are not already in
`ExoticS4.Paper.Characters.Trace` (which proves `trace_commutator`, `fricke_discriminant_form`
and friends).

* `discriminant_identity`: for squared traces `t₁ = A²`, `t₂ = B²`, `t₃ = C²`, with
  `S = t₁ + t₂ + t₃`, `(S − 4)² − t₁ t₂ t₃ = (S − 4 − A·B·C)(S − 4 + A·B·C)`.
  (X l.1873–1876.)
* `discriminant_identity_four`: at `t₃ = 4` the left side is `(t₁ − t₂)²` (X l.1897).
* `discriminant_of_normalized`: the discriminant of `z² + (2 − t) z + 1 = 0` is `t (t − 4)`
  (X l.2376–2378, l.2493–2494).
* `eigenvalue_quadratic`: `a + ⅟ a = t − 2` implies `a² + (2 − t) a + 1 = 0`.
* `trace_adjoint_fin_two`: the adjoint action `X ↦ M * X * adjugate M` on `gl₂` has trace
  `tr M * tr (adjugate M)`; for `det M = 1` this is `tr M * tr M⁻¹`, and on the traceless
  summand `sl₂` it is `tr M * tr M⁻¹ - 1` (X l.2086–2087).
* `trace_adjugate_fin_two`: the adjugate of a `2 × 2` matrix has trace equal to the trace of
  the matrix.
* `tr_adjugate_eq_tr_sq`: equation (4.2) in adjugate form, `tr M * tr (adjugate M) = tr M ^ 2`
  (X l.1927–1929). When `det M` is invertible, `tr M * tr M⁻¹ = tr M² / det M`, the
  scale-invariant form used in Section 4.
* `unipotent_test`: if `(tr b + b₂₁)² = (tr b)²` and `(tr b − b₂₁)² = (tr b)²` then
  `2 b₂₁² = 0` (X l.2107–2110).
-/

@[expose] public section

namespace ExoticS4

namespace Fricke

open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R]

/-- **The discriminant factorization** (X l.1873–1876): with `S = t₁ + t₂ + t₃`,
`(S − 4)² − t₁ t₂ t₃ = (S − 4 − A·B·C)(S − 4 + A·B·C)` where `t₁ = A², t₂ = B², t₃ = C²`. -/
theorem discriminant_identity (A B C : R) :
    ((A ^ 2 + B ^ 2 + C ^ 2 - 4) ^ 2 - A ^ 2 * B ^ 2 * C ^ 2) =
      (A ^ 2 + B ^ 2 + C ^ 2 - 4 - A * B * C) * (A ^ 2 + B ^ 2 + C ^ 2 - 4 + A * B * C) := by
  ring

/-- The `t₃ = 4` specialization (X l.1897): `(t₁ + t₂ + 4 − 4)² − 4 t₁ t₂ = (t₁ − t₂)²`. -/
theorem discriminant_identity_four (t₁ t₂ : R) :
    (t₁ + t₂ + 4 - 4) ^ 2 - t₁ * t₂ * 4 = (t₁ - t₂) ^ 2 := by
  ring

/-- **The discriminant of the normalized eigenvalue equation** (X l.2376–2378, l.2493–2494):
the eigenvalues of `M / tr M` satisfy `z² + (2 − t) z + 1 = 0` with `t = tr M`, so the
discriminant is `(2 − t)² − 4 = t (t − 4)`. This is the polynomial whose vanishing cuts out
the non-split Cartan case `t² ∈ {0, 4}`. -/
theorem discriminant_of_normalized (t : R) :
    (2 - t) ^ 2 - 4 = t * (t - 4) := by
  ring

/-- The eigenvalue-product relation behind `a + 1/a = t − 2` (X l.2376–2378): if
`a + a⁻¹ = t − 2` in a commutative ring with `a` a unit, then `a` satisfies
`a² + (2 − t) a + 1 = 0`. -/
theorem eigenvalue_quadratic {R : Type*} [CommRing R] {t : R} {a : R} [Invertible a]
    (h : a + ⅟ a = t - 2) : a ^ 2 + (2 - t) * a + 1 = 0 := by
  have hmul : a * ⅟a = 1 := mul_invOf_self a
  have hmul' : ⅟ a * a = 1 := invOf_mul_self a
  have h1 : a ^ 2 + 1 = (t - 2) * a := by
    have := congrArg (a * ·) h
    simp only [mul_add, hmul] at this
    linear_combination this
  linear_combination h1


/-- **Trace of the adjoint on `gl₂`** (X l.2086–2087): for a `2 × 2` matrix `M` over a
commutative ring, the adjoint action `X ↦ M * X * adjugate M` has trace
`tr M * tr (adjugate M)`. Specializing `det M = 1`, the adjoint action is `X ↦ M * X * M⁻¹`,
`tr (adjugate M) = tr M`, so the trace is `tr M * tr M⁻¹`; the trace of the adjoint on the
traceless part `sl₂` is one less (the scalar matrices are a one-dimensional invariant
summand), i.e. `tr M * tr M⁻¹ - 1`. -/
theorem trace_adjoint_fin_two (M : Matrix (Fin 2) (Fin 2) R) :
    ((M ⊗ₖ (M.adjugate)ᵀ)).trace = M.trace * M.adjugate.trace := by
  rw [Matrix.trace_kronecker, Matrix.trace_transpose]

/-- The adjugate of a `2 × 2` matrix has trace `tr M`. -/
theorem trace_adjugate_fin_two (M : Matrix (Fin 2) (Fin 2) R) :
    M.adjugate.trace = M.trace := by
  have h : M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  rw [h, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_fin_two]
  simp
  ring

/-- Equation (4.2) (X l.1927–1929) in adjugate form: over a commutative ring, `tr M * tr Mᵀᵃ =
`tr M ^ 2` where `Mᵀᵃ` is the adjugate. When `det M` is invertible this says
`tr M * tr M⁻¹ = tr M ^ 2 / det M`, the scale-invariant form of (4.2): scaling `M` by `c`
multiplies numerator and denominator by `c ^ 2`. -/
theorem tr_adjugate_eq_tr_sq (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace * M.adjugate.trace = M.trace ^ 2 := by
  rw [trace_adjugate_fin_two]
  ring

/-- Equation (4.2) with inverse, when `det M` is invertible:
`tr M * tr M⁻¹ = tr M ^ 2 / det M` (X l.1927–1929). Holds also for singular `M`,
since `Matrix.inv` is the nonsingular inverse (`0` when `det M = 0`). -/
theorem tr_mul_inv_trace_eq_tr_sq_div_det {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    M.trace * (M⁻¹).trace = M.trace ^ 2 / M.det := by
  have hinv : (M⁻¹ : Matrix (Fin 2) (Fin 2) K) = (M.det)⁻¹ • M.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv, Matrix.trace_smul, trace_adjugate_fin_two, smul_eq_mul, div_eq_inv_mul]
  ring

/-- The unipotent test (X l.2107–2110): if `(tr b + b₂₁)² = (tr b)²` and
`(tr b − b₂₁)² = (tr b)²` both hold, then `2 b₂₁² = 0`. -/
theorem unipotent_test {b : Matrix (Fin 2) (Fin 2) R}
    (h₁ : (b.trace + b 1 0) ^ 2 = b.trace ^ 2) (h₂ : (b.trace - b 1 0) ^ 2 = b.trace ^ 2) :
    2 * b 1 0 ^ 2 = 0 := by
  linear_combination h₁ + h₂

end Fricke

