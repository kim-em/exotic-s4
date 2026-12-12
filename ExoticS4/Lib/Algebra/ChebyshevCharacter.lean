/-
Closed binomial-coefficient form for the characters of the symmetric powers.

The special case needed for the lowest-layer calculation in paper X, Section 11.4
(X l.7045–7053) is an identity between the signed count of switched pairs and
the Chebyshev polynomial `S`. This file records the polynomial identity in a form
usable over an arbitrary commutative ring, generalizing `throughChar` in
`ExoticS4/Paper/Heart/ThroughStateCube.lean` from `ℤ[X]` to any commutative ring.
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Binomial form of the Chebyshev `S` polynomials

For `r : ℕ`,
\[
  S_r(X) = \sum_{i=0}^{r} (-1)^i \binom{r-i}{i} X^{r-2i},
\]
where the terms with `r < 2i` vanish because `r - i < i`.
-/

@[expose] public section

open Polynomial Finset

namespace ExoticS4.ChebyshevCharacter

variable {R : Type*} [CommRing R]

/-- The contribution of the choices of `i` disjoint adjacent pairs among `r` parallels:
`(-1)^i * (r - i).choose i * X ^ (r - 2*i)`. -/
noncomputable def binomTerm (r i : ℕ) : R[X] :=
  C (((-1 : R) ^ i) * (((r - i).choose i : ℕ) : R)) * X ^ (r - 2 * i)

/-- The sum `∑ i ∈ range (r + 1), binomTerm r i`; the summand vanishes past `r / 2`. -/
noncomputable def binomS (R : Type*) [CommRing R] (r : ℕ) : R[X] :=
  ∑ i ∈ range (r + 1), binomTerm (R := R) r i

theorem binomTerm_succ (r i : ℕ) :
    binomTerm (R := R) (r + 2) (i + 1) =
      X * binomTerm (R := R) (r + 1) (i + 1) - binomTerm (R := R) r i := by
  unfold binomTerm
  by_cases hi : i ≤ r
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e1 : i + j + 2 - (i + 1) = j + 1 := by omega
    have e2 : i + j + 1 - (i + 1) = j := by omega
    have e3 : i + j - i = j := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ]
    by_cases hj : j ≤ i
    · have e4 : i + j + 2 - 2 * (i + 1) = i + j - 2 * i := by omega
      rw [e4, Nat.choose_eq_zero_of_lt (show j < i + 1 by omega)]
      simp only [add_zero, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_sub, pow_succ,
        mul_neg, mul_one, neg_mul, map_neg]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
      have e4 : i + (i + 1 + m) + 2 - 2 * (i + 1) = m + 1 := by omega
      have e5 : i + (i + 1 + m) + 1 - 2 * (i + 1) = m := by omega
      have e6 : i + (i + 1 + m) - 2 * i = m + 1 := by omega
      rw [e4, e5, e6]
      simp only [Nat.cast_add, map_mul, map_add, map_pow, map_neg, map_one, pow_succ]
      ring
  · have e1 : r + 2 - (i + 1) = 0 := by omega
    have e2 : r + 1 - (i + 1) = 0 := by omega
    have e3 : r - i = 0 := by omega
    rw [e1, e2, e3, Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (show 0 < i by omega)]
    simp

/-- The sum satisfies `C_r = X * C_{r-1} - C_{r-2}`. -/
theorem binomS_add_two (r : ℕ) :
    binomS R (r + 2) = X * binomS R (r + 1) - binomS R r := by
  have h0 : binomTerm (R := R) (r + 2) 0 = X * binomTerm (R := R) (r + 1) 0 := by
    simp [binomTerm, pow_succ, mul_comm]
  have h1 : binomTerm (R := R) (r + 1) (r + 2) = 0 := by
    simp [binomTerm, show r + 1 - (r + 2) = 0 by omega]
  have h2 : binomTerm (R := R) r (r + 1) = 0 := by
    simp [binomTerm, show r - (r + 1) = 0 by omega]
  have e1 :
      ∑ i ∈ Finset.range (r + 1 + 1), binomTerm (R := R) (r + 1) i =
        ∑ i ∈ Finset.range (r + 2), binomTerm (R := R) (r + 1) (i + 1) +
          binomTerm (R := R) (r + 1) 0 := by
    rw [← Finset.sum_range_succ' (fun i => binomTerm (R := R) (r + 1) i) (r + 2),
      Finset.sum_range_succ _ (r + 2), h1, add_zero]
  have e2 : ∑ i ∈ Finset.range (r + 1), binomTerm (R := R) r i =
      ∑ i ∈ Finset.range (r + 2), binomTerm (R := R) r i := by
    rw [Finset.sum_range_succ _ (r + 1), h2, add_zero]
  unfold binomS
  rw [e1, e2, Finset.sum_range_succ' _ (r + 2), h0]
  simp only [binomTerm_succ, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **The binomial sum is the Chebyshev `S` polynomial.** -/
theorem S_nat_eq_binomS (r : ℕ) :
    Polynomial.Chebyshev.S R (r : ℤ) = binomS R r := by
  induction r using Nat.twoStepInduction with
  | zero =>
      simp [binomS, binomTerm, Polynomial.Chebyshev.S_zero]
  | one =>
      simp [binomS, binomTerm, Polynomial.Chebyshev.S_one, Finset.sum_range_succ]
  | more r ih0 ih1 =>
      have hcast : ((r + 2 : ℕ) : ℤ) = (r : ℤ) + 2 := by push_cast; ring
      have ih1' : Polynomial.Chebyshev.S R ((r : ℤ) + 1) = binomS R (r + 1) := by
        simpa using ih1
      rw [hcast, Polynomial.Chebyshev.S_add_two, ih1', ih0, binomS_add_two]

end ExoticS4.ChebyshevCharacter
