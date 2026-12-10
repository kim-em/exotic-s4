/-
Power sums p_n = z^n + z^-n of the two eigenvalues of an SL_2 element, identified with
Chebyshev polynomials, together with the associated norm and binomial-sum identities.

The identity `aeval (z + z⁻¹) (Polynomial.Chebyshev.C R n) = z ^ n + z⁻¹ ^ n` is only valid
when `z ≠ 0`: for `z = 0` the left-hand side is a nonzero constant while the right-hand
side vanishes for `n ≠ 0`. So all theorems below assume `hz : z ≠ 0`. The identities are
stated over a field `R` so that `z⁻¹` can be used throughout.
-/
module

public import Mathlib

/-!
# Power sums as Chebyshev polynomials

For `z` in a field `R` with `z ≠ 0`, the power sums `p_n = z ^ n + z⁻¹ ^ n` (`n : ℤ`) satisfy
`p_{n+2} = (z + z⁻¹) * p_{n+1} - p_n` with `p_0 = 2` and `p_1 = z + z⁻¹`, which is also the
defining recurrence of Mathlib's `Polynomial.Chebyshev.C R n`. Hence
`aeval (z + z⁻¹) (Polynomial.Chebyshev.C R n) = z ^ n + z⁻¹ ^ n` for all `n : ℤ`, including
negative `n` (since `C_{-n} = C_n`).

This file collects the identities used for the trace identities of `SL_2`:

* `aeval_chebyshev_C` — the identification above;
* `norm_sub_one` — expanding `(z ^ a - 1) * (z⁻¹ ^ a - 1) = 2 - C_a(z + z⁻¹)`;
* `natDegree_two_sub_chebyshev_C` — `2 - C_a` has degree `a` in `z + z⁻¹` for `a ≥ 1`;
* `sum_neg_one_pow_choose` — the alternating binomial sum vanishes for `m ≥ 1`.

Ledger: `blueprint/notes-C-sec8-10.md`, section C, items 1-2 (SL_2 trace identities; the norm
of `alpha^a - 1`). The blueprint notes are the source for those items; no claim is made here
about the paper itself.
-/

@[expose] public section

open Polynomial Finset

namespace ExoticS4.ChebyshevPowerSums

/-- Helper: any nonzero `w` in a field satisfies `w ^ (m + 2) = (w + w⁻¹) * w ^ (m + 1) - w ^ m`.
This is the exponent-level form of the Chebyshev recurrence. -/
private theorem pow_add_two {R : Type*} [Field R] {w : R} (hw : w ≠ 0) (m : ℤ) :
    w ^ (m + 2) = (w + w⁻¹) * w ^ (m + 1) - w ^ m := by
  have e1 : w ^ (m + 2) = w ^ (m + 1) * w := by
    rw [show m + 2 = m + 1 + 1 by ring, zpow_add_one₀ hw]
  have e3 : w ^ m = w ^ (m + 1) * w⁻¹ := by
    have h := zpow_sub_one₀ hw (m + 1)
    rwa [show m + 1 - 1 = m by ring] at h
  rw [e1]
  linear_combination e3

/-- **The Chebyshev `C` polynomial evaluated at `z + z⁻¹` is the power sum `z ^ n + z⁻¹ ^ n`.**

Ledger: `blueprint/notes-C-sec8-10.md`, section C, items 1-2 (SL_2 trace identities; the norm
of `alpha^a - 1`). The blueprint notes are the source for those items; no claim is made here
about the paper itself.

The hypothesis `hz : z ≠ 0` is necessary: for `z = 0` the left-hand side is the constant
term of `C R n` while the right-hand side vanishes, and the two differ already at `n = 2`. -/
theorem aeval_chebyshev_C {R : Type*} [Field R] (z : R) (hz : z ≠ 0) (n : ℤ) :
    aeval (z + z⁻¹) (Polynomial.Chebyshev.C R n) = z ^ n + z⁻¹ ^ n := by
  have hz0 : z⁻¹ ≠ 0 := inv_ne_zero hz
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp [Polynomial.Chebyshev.C_zero, one_add_one_eq_two]
  | one => simp [Polynomial.Chebyshev.C_one]
  | add_two n ih1 ih2 =>
      have h1 := pow_add_two hz (n : ℤ)
      have h2 := pow_add_two hz0 (n : ℤ)
      rw [inv_inv] at h2
      rw [Polynomial.Chebyshev.C_add_two, map_sub, map_mul, Polynomial.aeval_X, ih1, ih2]
      linear_combination -(h1 + h2)
  | neg_add_one n ih1 ih2 =>
      have h1 := pow_add_two hz (-(n : ℤ) - 1)
      have h2 := pow_add_two hz0 (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 2 = -(n : ℤ) + 1 by ring,
        show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at h1 h2
      rw [inv_inv] at h2
      rw [Polynomial.Chebyshev.C_sub_one, map_sub, map_mul, Polynomial.aeval_X, ih1, ih2]
      linear_combination -(h1 + h2)

/-- **Norm of `z ^ a - 1`**: `(z ^ a - 1) * (z⁻¹ ^ a - 1) = 2 - C_a(z + z⁻¹)`.

Ledger: `blueprint/notes-C-sec8-10.md`, section C, items 1-2 (SL_2 trace identities; the norm
of `alpha^a - 1`). The blueprint notes are the source for those items; no claim is made here
about the paper itself. -/
theorem norm_sub_one {R : Type*} [Field R] (z : R) (hz : z ≠ 0) (a : ℤ) :
    (z ^ a - 1) * ((z⁻¹) ^ a - 1) = 2 - (Polynomial.Chebyshev.C R a).eval (z + z⁻¹) := by
  have key := aeval_chebyshev_C z hz a
  rw [Polynomial.coe_aeval_eq_eval] at key
  have h1 : z ^ a * (z⁻¹) ^ a = 1 := by
    rw [← mul_zpow, mul_inv_cancel₀ hz, one_zpow]
  rw [key]
  linear_combination h1

/-- Degree and leading-coefficient data for `C R n` with `n : ℕ`, proved simultaneously by
two-step induction: `natDegree (C R n) = n`, and `leadingCoeff (C R n) = 1` for `n ≥ 1`.
This is an auxiliary fact for `natDegree_two_sub_chebyshev_C`. -/
private theorem chebyshev_C_natDegree_leadingCoeff {R : Type*} [Field R] (n : ℕ) :
    (Polynomial.Chebyshev.C R (n : ℤ)).natDegree = n ∧
      (1 ≤ n → (Polynomial.Chebyshev.C R (n : ℤ)).leadingCoeff = 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      refine ⟨by simp [Polynomial.Chebyshev.C_zero], fun h => absurd h (by omega)⟩
  | one =>
      exact ⟨by simp [Polynomial.Chebyshev.C_one], fun _ => by simp [Polynomial.Chebyshev.C_one]⟩
  | more n ih ih1 =>
      have hcast2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      have ih1n : (Polynomial.Chebyshev.C R ((n : ℤ) + 1)).natDegree = n + 1 := by
        have h := ih1.1
        rwa [hcast1] at h
      have hC : Polynomial.Chebyshev.C R ((n : ℤ) + 1) ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at ih1n
        omega
      have hX : (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)).natDegree = n + 2 := by
        rw [natDegree_X_mul hC, ih1n]
      have hdeg : natDegree (Polynomial.Chebyshev.C R (n : ℤ)) <
          natDegree (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)) := by
        rw [ih.1, hX]; omega
      have hlt : Polynomial.degree (Polynomial.Chebyshev.C R (n : ℤ)) <
          Polynomial.degree (X * Polynomial.Chebyshev.C R ((n : ℤ) + 1)) :=
        degree_lt_degree hdeg
      rw [hcast2]
      refine ⟨?_, fun _ => ?_⟩
      · rw [Polynomial.Chebyshev.C_add_two,
          natDegree_sub_eq_left_of_natDegree_lt hdeg, hX]
      · rw [Polynomial.Chebyshev.C_add_two, leadingCoeff_sub_of_degree_lt hlt,
          leadingCoeff_mul, leadingCoeff_X, one_mul]
        exact ih1.2 (by omega)

/-- `2 - C_a` has degree `a` for `a ≥ 1`: this is the polynomial whose vanishing detects
`α ^ a = 1`, and its degree in `z + z⁻¹` is `a`.

Ledger: `blueprint/notes-C-sec8-10.md`, section C, items 1-2 (SL_2 trace identities; the norm
of `alpha^a - 1`). The blueprint notes are the source for those items; no claim is made here
about the paper itself. -/
theorem natDegree_two_sub_chebyshev_C {R : Type*} [Field R] {a : ℕ} (ha : 1 ≤ a) :
    (2 - Polynomial.Chebyshev.C R (a : ℤ)).natDegree = a := by
  have hnd : (Polynomial.Chebyshev.C R (a : ℤ)).natDegree = a :=
    (chebyshev_C_natDegree_leadingCoeff a).1
  have hlt : natDegree (2 : R[X]) < natDegree (Polynomial.Chebyshev.C R (a : ℤ)) := by
    rw [natDegree_ofNat, hnd]; exact ha
  have hneg : (2 : R[X]) - Polynomial.Chebyshev.C R (a : ℤ)
      = -(Polynomial.Chebyshev.C R (a : ℤ) - 2) := by ring
  rw [hneg, natDegree_neg, natDegree_sub_eq_left_of_natDegree_lt hlt, hnd]

/-- **Alternating binomial sum.** `∑_{a=0}^m (-1)^a * choose m a = 0` for `m ≥ 1`;
equivalently `∑_{a=1}^m (-1)^a * choose m a = -1`. This is `(1 + (-1))^m = 0` expanded by
the binomial theorem.

Ledger: `blueprint/notes-C-sec8-10.md`, section C, items 1-2 (SL_2 trace identities; the norm
of `alpha^a - 1`). The blueprint notes are the source for those items; no claim is made here
about the paper itself. -/
theorem sum_neg_one_pow_choose {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ Finset.range (m + 1), (-1 : R) ^ a * (m.choose a : R) = 0 := by
  have h := add_pow (-1 : R) 1 m
  rw [neg_add_cancel, zero_pow (show m ≠ 0 by omega)] at h
  have hsum : ∑ x ∈ Finset.range (m + 1), (-1 : R) ^ x * (m.choose x : R)
      = ∑ x ∈ Finset.range (m + 1), (-1 : R) ^ x * 1 ^ (m - x) * (m.choose x : R) :=
    Finset.sum_congr rfl fun x _ => by simp
  rw [hsum, ← h]

end ExoticS4.ChebyshevPowerSums
