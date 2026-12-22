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
* `sum_neg_one_pow_choose` — the alternating binomial sum vanishes for `m ≥ 1`;
* `eval_normPoly`, `natDegree_normPoly`, `leadingCoeff_normPoly` — with `α + α⁻¹ = t₀ - 2`,
  the norm `(α ^ a - 1)(α⁻ᵃ - 1)` is the value at `t₀` of `normPoly R a = 2 - C_a(t₀ - 2)`,
  of degree `|a|` with leading coefficient `-1` for every nonzero `a : ℤ` (X l.5601-5602).

Ledger: `blueprint/notes-C-sec8-10.md`, items C.1-C.2 (trace identities for `SL_2`, paper
l.5505-5519 and l.6105-6129; the norm of `alpha^a - 1`, l.5601-5602 — line numbers as recorded
there).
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

Ledger: `blueprint/notes-C-sec8-10.md`, items C.1-C.2 (trace identities for `SL_2`, paper
l.5505-5519 and l.6105-6129; the norm of `alpha^a - 1`, l.5601-5602 — line numbers as recorded
there).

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

Ledger: `blueprint/notes-C-sec8-10.md`, items C.1-C.2 (trace identities for `SL_2`, paper
l.5505-5519 and l.6105-6129; the norm of `alpha^a - 1`, l.5601-5602 — line numbers as recorded
there). -/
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

Ledger: `blueprint/notes-C-sec8-10.md`, items C.1-C.2 (trace identities for `SL_2`, paper
l.5505-5519 and l.6105-6129; the norm of `alpha^a - 1`, l.5601-5602 — line numbers as recorded
there). -/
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

Ledger: `blueprint/notes-C-sec8-10.md`, items C.1-C.2 (trace identities for `SL_2`, paper
l.5505-5519 and l.6105-6129; the norm of `alpha^a - 1`, l.5601-5602 — line numbers as recorded
there). -/
theorem sum_neg_one_pow_choose {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ Finset.range (m + 1), (-1 : R) ^ a * (m.choose a : R) = 0 := by
  have h := add_pow (-1 : R) 1 m
  rw [neg_add_cancel, zero_pow (show m ≠ 0 by omega)] at h
  have hsum : ∑ x ∈ Finset.range (m + 1), (-1 : R) ^ x * (m.choose x : R)
      = ∑ x ∈ Finset.range (m + 1), (-1 : R) ^ x * 1 ^ (m - x) * (m.choose x : R) :=
    Finset.sum_congr rfl fun x _ => by simp
  rw [hsum, ← h]

/-! ### The norm of `α ^ a - 1` in the variable `t₀`

In the proof of X Theorem 8.5 (handle pages, l.5454-5721) the eigenlines on each leg are
ordered by adjoining `α` with `α + α⁻¹ = t₀ - 2` (l.5488), and for `a ≠ 0` the norm of
`α ^ a - 1` is
`2 - α ^ a - α⁻ᵃ`, a polynomial of degree `|a|` in `t₀` with leading coefficient `-1`.
(l.5601-5602); this makes the boundary holonomy minus one invertible on a nonzero torus weight
once the norm is a unit. The polynomial is `2 - C_a(t₀ - 2)`; since `C_{-a} = C_a` the case
`a < 0` reduces to `|a|`. Within the library the same norm, in the variable `α + α⁻¹`, is used by
`zpow_eq_one_iff_eval_chebyshev_C_sub_two_eq_zero` and `ChebyshevResiduePackage.deg_two_sub_C`
in `ExoticS4/Lib/Algebra/SquareRootSectorSeparabilityAssembly.lean`. -/

/-- The norm of `α ^ a - 1` as a polynomial in the variable `t₀` of X Theorem 8.5 (l.5488), where
`α + α⁻¹ = t₀ - 2`: the polynomial `2 - C_a(t₀ - 2)` (X l.5601-5602). -/
noncomputable def normPoly (R : Type*) [CommRing R] (a : ℤ) : R[X] :=
  2 - (Polynomial.Chebyshev.C R a).comp (X - Polynomial.C 2)

/-- **The norm of `α ^ a - 1` in the variable `t₀`** (X l.5601-5602): if `α ≠ 0` and
`α + α⁻¹ = t₀ - 2`, then `normPoly R a` evaluated at `t₀` is `(α ^ a - 1) * (α⁻¹ ^ a - 1)`,
for every `a : ℤ`. -/
theorem eval_normPoly {R : Type*} [Field R] {z t₀ : R} (hz : z ≠ 0) (ht : z + z⁻¹ = t₀ - 2)
    (a : ℤ) : (normPoly R a).eval t₀ = (z ^ a - 1) * (z⁻¹ ^ a - 1) := by
  rw [norm_sub_one z hz a, normPoly, eval_sub, eval_comp, eval_sub, eval_X, eval_C, ← ht]
  simp

/-- The norm of `α ^ a - 1` in the form of X l.5601: with `α + α⁻¹ = t₀ - 2`, `normPoly R a`
evaluated at `t₀` is `2 - α ^ a - α⁻ᵃ`. -/
theorem eval_normPoly_eq_two_sub {R : Type*} [Field R] {z t₀ : R} (hz : z ≠ 0)
    (ht : z + z⁻¹ = t₀ - 2) (a : ℤ) : (normPoly R a).eval t₀ = 2 - z ^ a - z⁻¹ ^ a := by
  have h1 : z ^ a * z⁻¹ ^ a = 1 := by
    rw [← mul_zpow, mul_inv_cancel₀ hz, one_zpow]
  rw [eval_normPoly hz ht]
  linear_combination h1

/-- `C_n(t₀ - 2)` has degree `n` and leading coefficient `1` for `n ≥ 1`. -/
private theorem chebyshev_C_comp_natDegree_leadingCoeff {R : Type*} [Field R] {n : ℕ}
    (hn : 1 ≤ n) :
    ((Polynomial.Chebyshev.C R (n : ℤ)).comp (X - Polynomial.C 2)).natDegree = n ∧
      ((Polynomial.Chebyshev.C R (n : ℤ)).comp (X - Polynomial.C 2)).leadingCoeff = 1 := by
  obtain ⟨hd, hl⟩ := chebyshev_C_natDegree_leadingCoeff (R := R) n
  have hq : (X - Polynomial.C (2 : R)).natDegree ≠ 0 := by
    rw [natDegree_X_sub_C]; exact one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [natDegree_comp, hd, natDegree_X_sub_C, mul_one]
  · rw [leadingCoeff_comp hq, hl hn, leadingCoeff_X_sub_C, one_pow, one_mul]

/-- `normPoly R a = -(C_{|a|}(t₀ - 2) - 2)`, using `C_{-a} = C_a`. -/
private theorem normPoly_eq_neg {R : Type*} [Field R] (a : ℤ) :
    normPoly R a =
      -((Polynomial.Chebyshev.C R (a.natAbs : ℤ)).comp (X - Polynomial.C 2) - 2) := by
  rw [normPoly, Polynomial.Chebyshev.C_natAbs]
  ring

/-- **The norm of `α ^ a - 1` has degree `|a|` in `t₀`** (X l.5601-5602), for every nonzero
`a : ℤ`, including negative `a`. -/
theorem natDegree_normPoly {R : Type*} [Field R] {a : ℤ} (ha : a ≠ 0) :
    (normPoly R a).natDegree = a.natAbs := by
  have hn : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  obtain ⟨hd, -⟩ := chebyshev_C_comp_natDegree_leadingCoeff (R := R) hn
  have hlt : natDegree (2 : R[X]) <
      natDegree ((Polynomial.Chebyshev.C R (a.natAbs : ℤ)).comp (X - Polynomial.C 2)) := by
    rw [natDegree_ofNat, hd]; exact hn
  rw [normPoly_eq_neg, natDegree_neg, natDegree_sub_eq_left_of_natDegree_lt hlt, hd]

/-- **The norm of `α ^ a - 1` has leading coefficient `-1` in `t₀`** (X l.5601-5602), for
every nonzero `a : ℤ`, including negative `a`. -/
theorem leadingCoeff_normPoly {R : Type*} [Field R] {a : ℤ} (ha : a ≠ 0) :
    (normPoly R a).leadingCoeff = -1 := by
  have hn : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  obtain ⟨hd, hl⟩ := chebyshev_C_comp_natDegree_leadingCoeff (R := R) hn
  have hlt : natDegree (2 : R[X]) <
      natDegree ((Polynomial.Chebyshev.C R (a.natAbs : ℤ)).comp (X - Polynomial.C 2)) := by
    rw [natDegree_ofNat, hd]; exact hn
  rw [normPoly_eq_neg, leadingCoeff_neg, leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt),
    hl]

end ExoticS4.ChebyshevPowerSums
