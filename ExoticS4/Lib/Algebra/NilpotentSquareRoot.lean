module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Binomial square roots of `1 + x` for nilpotent `x`, `m`-th roots, and quadratic CRT splitting

This pure-Mathlib module formalizes the binomial square-root construction, Newton/Hensel lifting,
general `m`-th roots of unipotent elements `1 + x` (`IsNilpotent x`), and explicit Chinese
Remainder Theorem (CRT) splittings of quadratic quotient algebras (Paper F, Lemma 5.4;
`notes-F-companion.md` §F.8):

1. **Catalan half-integer binomial coefficients (`halfBinom`) & polynomial identity (`sqrtPoly`)**:
   Over ANY (possibly noncommutative) ring `R` with `h2 : IsUnit (2 : R)` — requiring neither
   `CharZero` nor a `ℚ`-algebra structure — we define
   `halfBinom h2 0 = 1`, `halfBinom h2 (k + 1) = (-1)^k * catalan k * (2⁻¹)^(2*k + 1)`.
   Using the Catalan recurrence `catalan (m + 1) = ∑ i, catalan i * catalan (m - i)`, we prove the
   exact convolution identity `sum_halfBinom_mul_halfBinom` and the polynomial congruence
   `sqrtPoly_sq_mod_X_pow`: `X ^ N ∣ (sqrtPoly h2 N) ^ 2 - (1 + X)` in `R[X]`.

2. **Canonical nilpotent square root (`nilSqrt`), inverse (`nilInvSqrt`), uniqueness,
   multiplicativity, functoriality, and Newton iteration**:
   For any `[Ring R]` with `IsUnit (2 : R)` and `hx : IsNilpotent x`, we define `nilSqrt h2 hx`
   independently of the nilpotency exponent `N`, proving `(nilSqrt h2 hx) ^ 2 = 1 + x`,
   `IsNilpotent (nilSqrt h2 hx - 1)`, `IsUnit (nilSqrt h2 hx)`, explicit inverse `nilInvSqrt`,
   uniqueness (`eq_nilSqrt_of_sq_eq_of_isUnit_add_one`, `eq_nilSqrt_of_sq_eq`), multiplicativity
   for commuting nilpotents (`nilSqrt_mul_nilSqrt`), functoriality under ring homomorphisms
   (`map_nilSqrt`), and quadratic convergence of Heron/Newton iteration (`newtonSqrtIter_eq_nilSqrt`
   in `⌈log₂ N⌉` steps).

3. **Perturbed square roots (Paper F, Lemma 5.4) & general `m`-th roots (`nilRoot`)**:
   Given a unit `a` and a commuting nilpotent perturbation `ε`, `existsUnique_sqrt_perturbation`
   gives a unique commuting `b` with `b ^ 2 = a ^ 2 + ε` and `IsNilpotent (b - a)`.
   Via quadratically convergent Newton iteration for `y ^ m = 1 + x`, we construct `nilRoot hm hx`
   for ANY `m : ℕ` with `hm : IsUnit (m : R)`, proving `(nilRoot hm hx) ^ m = 1 + x`, uniqueness,
   `nilRoot_two_eq_nilSqrt`, multiplicativity, functoriality, and `existsUnique_root_perturbation`.

4. **Quadratic CRT splitting (`quadraticCRTSplit` & `monicQuadraticCRTSplit`)**:
   Over any `[CommRing R]` with `IsUnit (2 : R)`, given `u = a ^ 2 + ε` (`IsUnit a`,
   `IsNilpotent ε`), we construct the explicit `R`-algebra equivalence
   `R[X] ⧸ Ideal.span {X ^ 2 - C (a ^ 2 + ε)} ≃ₐ[R] R × R` sending `[X] ↦ (b, -b)`, with explicit
   orthogonal idempotents `e₊ = (1 + b⁻¹ X)/2`, `e₋ = (1 - b⁻¹ X)/2`, explicit inverse, and
   compatibility with the involution `X ↦ -X` swapping the two `R` factors. We also extend this to
   general monic quadratics `X ^ 2 + C p * X + C q` whose discriminant `p ^ 2 - 4 * q = a ^ 2 + ε`.
-/

open Finset Polynomial

@[expose] public noncomputable section

namespace ExoticS4.NilpotentSquareRoot

/-! ### Section 1: Binomial half-integer coefficients and polynomial congruence -/

section HalfBinom

variable {R S : Type*} [Ring R] [Ring S]

/-- The canonical inverse of `2` in a ring `R` given `IsUnit (2 : R)`. -/
def invTwo (h2 : IsUnit (2 : R)) : R :=
  ↑h2.unit⁻¹

@[simp]
theorem two_mul_invTwo (h2 : IsUnit (2 : R)) : (2 : R) * invTwo h2 = 1 := by
  simp [invTwo]

@[simp]
theorem invTwo_mul_two (h2 : IsUnit (2 : R)) : invTwo h2 * (2 : R) = 1 := by
  simp [invTwo]

theorem invTwo_eq_of_mul_eq_one {h2 : IsUnit (2 : R)} {u : R} (hu : (2 : R) * u = 1) :
    invTwo h2 = u := by
  calc
    invTwo h2 = invTwo h2 * ((2 : R) * u) := by rw [hu, mul_one]
    _ = (invTwo h2 * 2) * u := by rw [mul_assoc]
    _ = u := by rw [invTwo_mul_two, one_mul]

theorem commute_two_left (r : R) : Commute (2 : R) r := by
  simpa using (Nat.commute_cast r 2).symm

theorem commute_invTwo_left (h2 : IsUnit (2 : R)) (r : R) : Commute (invTwo h2) r := by
  have h : Commute (h2.unit : R) r := by
    simpa [IsUnit.unit_spec] using commute_two_left r
  simpa [invTwo] using h.units_inv_left

theorem commute_invTwo_right (h2 : IsUnit (2 : R)) (r : R) : Commute r (invTwo h2) :=
  (commute_invTwo_left h2 r).symm

theorem isUnit_two_map (f : R →+* S) (h2 : IsUnit (2 : R)) : IsUnit (2 : S) := by
  have h := h2.map f
  rwa [map_ofNat] at h

theorem map_invTwo (f : R →+* S) (h2 : IsUnit (2 : R)) (h2' : IsUnit (2 : S)) :
    f (invTwo h2) = invTwo h2' := by
  symm
  apply invTwo_eq_of_mul_eq_one
  rw [← map_ofNat f 2, ← map_mul, two_mul_invTwo, map_one]

/-- The half-integer binomial coefficient `choose (1/2) n` in any ring `R` where `2` is a unit:
`c₀ = 1` and `c_{k+1} = (-1)^k * catalan k * (2⁻¹)^(2k + 1)`. -/
def halfBinom (h2 : IsUnit (2 : R)) : ℕ → R
  | 0 => 1
  | k + 1 => (-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1)

@[simp]
theorem halfBinom_zero (h2 : IsUnit (2 : R)) : halfBinom h2 0 = 1 := rfl

@[simp]
theorem halfBinom_one (h2 : IsUnit (2 : R)) : halfBinom h2 1 = invTwo h2 := by
  simp [halfBinom]

theorem halfBinom_succ (h2 : IsUnit (2 : R)) (k : ℕ) :
    halfBinom h2 (k + 1) = (-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1) := rfl

theorem commute_halfBinom_left (h2 : IsUnit (2 : R)) (n : ℕ) (r : R) :
    Commute (halfBinom h2 n) r := by
  cases n with
  | zero => exact Commute.one_left r
  | succ k =>
    rw [halfBinom_succ]
    refine Commute.mul_left ?_ ((commute_invTwo_left h2 r).pow_left _)
    exact Commute.mul_left (((Commute.one_left r).neg_left).pow_left _)
      (Nat.commute_cast r (catalan k)).symm

theorem commute_halfBinom_right (h2 : IsUnit (2 : R)) (n : ℕ) (r : R) :
    Commute r (halfBinom h2 n) :=
  (commute_halfBinom_left h2 n r).symm

theorem map_halfBinom (f : R →+* S) (h2 : IsUnit (2 : R)) (h2' : IsUnit (2 : S)) (n : ℕ) :
    f (halfBinom h2 n) = halfBinom h2' n := by
  cases n with
  | zero => simp
  | succ k =>
    simp [halfBinom_succ, map_invTwo f h2 h2']

/-- Clearing the power of `2` in `halfBinom h2 (k + 1)` recovers the signed Catalan integer. -/
theorem two_pow_mul_halfBinom_succ (h2 : IsUnit (2 : R)) (k : ℕ) :
    (2 : R) ^ (2 * k + 1) * halfBinom h2 (k + 1) = (-1 : R) ^ k * (catalan k : R) := by
  rw [halfBinom_succ]
  have hcomm : Commute ((2 : R) ^ (2 * k + 1)) ((-1 : R) ^ k * (catalan k : R)) :=
    (commute_two_left _).pow_left _
  calc
    (2 : R) ^ (2 * k + 1) * ((-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1))
        = ((-1 : R) ^ k * (catalan k : R)) * ((2 : R) ^ (2 * k + 1) * invTwo h2 ^ (2 * k + 1)) := by
          rw [← mul_assoc, hcomm.eq, mul_assoc]
    _ = ((-1 : R) ^ k * (catalan k : R)) * ((2 : R) * invTwo h2) ^ (2 * k + 1) := by
          rw [(commute_two_left (invTwo h2)).mul_pow]
    _ = (-1 : R) ^ k * (catalan k : R) := by
          rw [two_mul_invTwo, one_pow, mul_one]

/-- Exact Catalan convolution identity for `halfBinom`:
`∑_{k=0}^n c_k c_{n-k} = 1` for `n = 0, 1` and `0` for `n ≥ 2`. -/
theorem sum_halfBinom_mul_halfBinom (h2 : IsUnit (2 : R)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), halfBinom h2 k * halfBinom h2 (n - k) =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  match n with
  | 0 => simp
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [← two_mul]
  | m + 2 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.reduceEqDiff]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero, halfBinom_zero, one_mul, mul_one]
    have hfirst :
        halfBinom h2 (m + 2) + halfBinom h2 (m + 2) =
          (-1 : R) ^ (m + 1) * (catalan (m + 1) : R) * invTwo h2 ^ (2 * m + 2) := by
      rw [← two_mul, halfBinom_succ]
      set A : R := (-1 : R) ^ (m + 1) * (catalan (m + 1) : R)
      have hcomm : Commute (2 : R) A := commute_two_left A
      have hexp : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      calc
        (2 : R) * (A * invTwo h2 ^ (2 * (m + 1) + 1))
            = (2 : R) * A * (invTwo h2 * invTwo h2 ^ (2 * m + 2)) := by
              rw [hexp, pow_succ']; simp only [A, mul_assoc]
        _ = (A * 2) * (invTwo h2 * invTwo h2 ^ (2 * m + 2)) := by rw [hcomm.eq]
        _ = A * ((2 : R) * invTwo h2 * invTwo h2 ^ (2 * m + 2)) := by simp only [mul_assoc]
        _ = A * invTwo h2 ^ (2 * m + 2) := by rw [two_mul_invTwo, one_mul]
    have hmid :
        ∑ k ∈ Finset.range (m + 1),
            halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1)) =
          (-1 : R) ^ m * (catalan (m + 1) : R) * invTwo h2 ^ (2 * m + 2) := by
      have hterm : ∀ k ∈ Finset.range (m + 1),
          halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1)) =
            (-1 : R) ^ m * ((catalan k : R) * (catalan (m - k) : R)) *
              invTwo h2 ^ (2 * m + 2) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 2 - (k + 1) = (m - k) + 1 := by omega
        rw [hsub, halfBinom_succ, halfBinom_succ]
        have h1 : Commute (invTwo h2 ^ (2 * k + 1))
            ((-1 : R) ^ (m - k) * (catalan (m - k) : R)) :=
          (commute_invTwo_left h2 _).pow_left _
        have h2c : Commute (catalan k : R) ((-1 : R) ^ (m - k)) :=
          (Nat.commute_cast ((-1 : R) ^ (m - k)) (catalan k)).symm
        have hexp1 : k + (m - k) = m := Nat.add_sub_of_le hkm
        have hexp2 : (2 * k + 1) + (2 * (m - k) + 1) = 2 * m + 2 := by omega
        calc
          ((-1 : R) ^ k * (catalan k : R) * invTwo h2 ^ (2 * k + 1)) *
              ((-1 : R) ^ (m - k) * (catalan (m - k) : R) * invTwo h2 ^ (2 * (m - k) + 1))
              = ((-1 : R) ^ k * (catalan k : R)) *
                  (invTwo h2 ^ (2 * k + 1) * ((-1 : R) ^ (m - k) * (catalan (m - k) : R))) *
                  invTwo h2 ^ (2 * (m - k) + 1) := by
                simp only [mul_assoc]
          _ = ((-1 : R) ^ k * (catalan k : R)) *
                  (((-1 : R) ^ (m - k) * (catalan (m - k) : R)) * invTwo h2 ^ (2 * k + 1)) *
                  invTwo h2 ^ (2 * (m - k) + 1) := by
                rw [h1.eq]
          _ = ((-1 : R) ^ k * ((catalan k : R) * (-1 : R) ^ (m - k)) * (catalan (m - k) : R)) *
                  (invTwo h2 ^ (2 * k + 1) * invTwo h2 ^ (2 * (m - k) + 1)) := by
                simp only [mul_assoc]
          _ = ((-1 : R) ^ k * ((-1 : R) ^ (m - k) * (catalan k : R)) * (catalan (m - k) : R)) *
                  invTwo h2 ^ (2 * m + 2) := by
                rw [h2c.eq, ← pow_add, hexp2]
          _ = ((-1 : R) ^ k * (-1 : R) ^ (m - k)) *
                  ((catalan k : R) * (catalan (m - k) : R)) * invTwo h2 ^ (2 * m + 2) := by
                simp only [mul_assoc]
          _ = (-1 : R) ^ m * ((catalan k : R) * (catalan (m - k) : R)) *
                  invTwo h2 ^ (2 * m + 2) := by
                rw [← pow_add, hexp1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      have hcat : (catalan (m + 1) : R) =
          ∑ k ∈ Finset.range (m + 1), (catalan k : R) * (catalan (m - k) : R) := by
        rw [catalan_succ, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
          (fun k => (catalan k : R) * (catalan (m - k) : R))]
        simp [Nat.cast_mul]
      rw [← hcat]
    set C : R := (catalan (m + 1) : R) * invTwo h2 ^ (2 * m + 2)
    calc
      (∑ k ∈ Finset.range (m + 1), halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1)) +
          halfBinom h2 (m + 2)) + halfBinom h2 (m + 2)
          = (∑ k ∈ Finset.range (m + 1), halfBinom h2 (k + 1) * halfBinom h2 (m + 2 - (k + 1))) +
              (halfBinom h2 (m + 2) + halfBinom h2 (m + 2)) := by rw [add_assoc]
      _ = (-1 : R) ^ m * C + (-1 : R) ^ (m + 1) * C := by
          rw [hmid, hfirst]; simp only [C, mul_assoc]
      _ = (-1 : R) ^ m * C + -((-1 : R) ^ m * C) := by
          rw [pow_succ', neg_one_mul, neg_mul]
      _ = 0 := add_neg_cancel _

/-- Antidiagonal form of `sum_halfBinom_mul_halfBinom`. -/
theorem sum_antidiagonal_halfBinom (h2 : IsUnit (2 : R)) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, halfBinom h2 ij.1 * halfBinom h2 ij.2 =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => halfBinom h2 i * halfBinom h2 j)]
  exact sum_halfBinom_mul_halfBinom h2 n

/-- The `N`-th truncated binomial square-root polynomial `∑_{k < N} choose (1/2) k * X^k`. -/
def sqrtPoly (h2 : IsUnit (2 : R)) (N : ℕ) : R[X] :=
  ∑ k ∈ Finset.range N, Polynomial.C (halfBinom h2 k) * Polynomial.X ^ k

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

theorem coeff_sqrtPoly (h2 : IsUnit (2 : R)) (N k : ℕ) :
    (sqrtPoly h2 N).coeff k = if k < N then halfBinom h2 k else 0 := by
  rw [sqrtPoly, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right_iff.mpr (fun h => absurd h.symm hbk)
    · intro h
      exact absurd (Finset.mem_range.mpr hk) h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : b ≠ k := by
      have : b < N := Finset.mem_range.mp hb
      omega
    exact ite_eq_right_iff.mpr (fun h => absurd h.symm hbk)

theorem coeff_sqrtPoly_sq_lt (h2 : IsUnit (2 : R)) {N n : ℕ} (hn : n < N) :
    ((sqrtPoly h2 N) ^ 2).coeff n = if n = 0 then 1 else if n = 1 then 1 else 0 := by
  rw [sq, Polynomial.coeff_mul]
  have hcongr : ∀ ij ∈ Finset.antidiagonal n,
      (sqrtPoly h2 N).coeff ij.1 * (sqrtPoly h2 N).coeff ij.2 =
        halfBinom h2 ij.1 * halfBinom h2 ij.2 := by
    intro ij hij
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have h1 : ij.1 < N := by omega
    have h2' : ij.2 < N := by omega
    rw [coeff_sqrtPoly, coeff_sqrtPoly,
      ite_eq_left_iff.mpr (fun h => absurd h1 h),
      ite_eq_left_iff.mpr (fun h => absurd h2' h)]
  rw [Finset.sum_congr rfl hcongr, sum_antidiagonal_halfBinom]

/-- Polynomial congruence: `(sqrtPoly h2 N) ^ 2 ≡ 1 + X (mod X ^ N)` in `R[X]`. -/
theorem sqrtPoly_sq_mod_X_pow (h2 : IsUnit (2 : R)) (N : ℕ) :
    Polynomial.X ^ N ∣ (sqrtPoly h2 N) ^ 2 - (1 + Polynomial.X) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, coeff_sqrtPoly_sq_lt h2 hd, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X]
  by_cases h0 : d = 0
  · subst h0; simp
  · by_cases h1 : d = 1
    · subst h1; simp
    · simp [h0, h1, Ne.symm h1]

end HalfBinom

/-! ### Section 2: Canonical nilpotent square root, inverse, uniqueness, and Newton iteration -/

section NilSqrt

variable {R S : Type*} [Ring R] [Ring S]

/-- Helper: a positive power of a nilpotent element is nilpotent. -/
private theorem isNilpotent_pow_pos {x : R} (hx : IsNilpotent x) {k : ℕ} (hk : 0 < k) :
    IsNilpotent (x ^ k) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, ?_⟩
  rw [← pow_mul]
  exact pow_eq_zero_of_le (Nat.le_mul_of_pos_left N hk) hN

/-- Truncated binomial square-root evaluation `∑_{k < N} halfBinom h2 k * x^k`. -/
def nilSqrtTrunc (h2 : IsUnit (2 : R)) (x : R) (N : ℕ) : R :=
  ∑ k ∈ Finset.range N, halfBinom h2 k * x ^ k

theorem nilSqrtTrunc_eq_of_pow_eq_zero (h2 : IsUnit (2 : R)) {x : R} {N M : ℕ}
    (hxN : x ^ N = 0) (hNM : N ≤ M) :
    nilSqrtTrunc h2 x M = nilSqrtTrunc h2 x N := by
  unfold nilSqrtTrunc
  symm
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro k _ hkN
  have hle : N ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hkN)
  rw [pow_eq_zero_of_le hle hxN, mul_zero]

theorem nilSqrtTrunc_sq_eq (h2 : IsUnit (2 : R)) {x : R} {N : ℕ} (hxN : x ^ N = 0) :
    (nilSqrtTrunc h2 x N) ^ 2 = 1 + x := by
  cases N with
  | zero =>
    rw [pow_zero] at hxN
    have h0 : ∀ r : R, r = 0 := fun r => by rw [← one_mul r, hxN, zero_mul]
    rw [h0 ((nilSqrtTrunc h2 x 0) ^ 2), h0 (1 + x)]
  | succ N' =>
    cases N' with
    | zero =>
      rw [pow_one] at hxN
      simp [nilSqrtTrunc, hxN]
    | succ M =>
      set N := M + 2
      have hsq : (nilSqrtTrunc h2 x N) ^ 2 =
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
            (halfBinom h2 k * halfBinom h2 l) * x ^ (k + l) := by
        rw [sq, nilSqrtTrunc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hc : Commute (x ^ k) (halfBinom h2 l) := commute_halfBinom_right h2 l (x ^ k)
        calc
          halfBinom h2 k * x ^ k * (halfBinom h2 l * x ^ l)
              = halfBinom h2 k * (x ^ k * halfBinom h2 l) * x ^ l := by simp only [mul_assoc]
          _ = halfBinom h2 k * (halfBinom h2 l * x ^ k) * x ^ l := by rw [hc.eq]
          _ = (halfBinom h2 k * halfBinom h2 l) * (x ^ k * x ^ l) := by simp only [mul_assoc]
          _ = (halfBinom h2 k * halfBinom h2 l) * x ^ (k + l) := by rw [← pow_add]
      rw [hsq, ← Finset.sum_product']
      have hfilter :
          ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              (halfBinom h2 p.1 * halfBinom h2 p.2) * x ^ (p.1 + p.2) =
            ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
              (halfBinom h2 p.1 * halfBinom h2 p.2) * x ^ (p.1 + p.2) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hp'
        have hge : N ≤ p.1 + p.2 := by
          simp only [Finset.mem_filter, hp, true_and, not_lt] at hp'
          exact hp'
        rw [pow_eq_zero_of_le hge hxN, mul_zero]
      rw [hfilter]
      have hbi :
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
              (halfBinom h2 p.1 * halfBinom h2 p.2) * x ^ (p.1 + p.2) =
            ∑ n ∈ Finset.range N,
              (∑ ij ∈ Finset.antidiagonal n, halfBinom h2 ij.1 * halfBinom h2 ij.2) * x ^ n := by
        have hset :
            (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N) =
              (Finset.range N).biUnion Finset.antidiagonal := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_biUnion, Finset.mem_antidiagonal]
          constructor
          · rintro ⟨⟨_, _⟩, hij⟩
            exact ⟨i + j, hij, rfl⟩
          · rintro ⟨n, hn, rfl⟩
            exact ⟨⟨by omega, by omega⟩, hn⟩
        rw [hset, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij => ?_
          rw [Finset.mem_antidiagonal.mp hij]
        · intro a _ b _ hab
          change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
          rw [Finset.disjoint_left]
          intro p hpa hpb
          exact hab ((Finset.mem_antidiagonal.mp hpa).symm.trans (Finset.mem_antidiagonal.mp hpb))
      rw [hbi]
      have hconv :
          ∑ n ∈ Finset.range N,
              (∑ ij ∈ Finset.antidiagonal n, halfBinom h2 ij.1 * halfBinom h2 ij.2) * x ^ n =
            ∑ n ∈ Finset.range N,
              (if n = 0 then (1 : R) else if n = 1 then 1 else 0) * x ^ n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [sum_antidiagonal_halfBinom]
      rw [hconv]
      have hN : N = M + 2 := rfl
      rw [hN, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, pow_one]
      have hrest :
          ∑ k ∈ Finset.range M,
              (if k + 1 + 1 = 1 then (1 : R) else 0) * x ^ (k + 1 + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp
      rw [hrest, zero_add, add_comm]

/-- The canonical binomial square root of `1 + x` for a nilpotent element `x` in any ring `R`
where `2` is a unit. -/
def nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) : R :=
  nilSqrtTrunc h2 x (Classical.choose hx)

/-- `nilSqrt h2 hx` agrees with `nilSqrtTrunc h2 x N` for EVERY `N` such that `x ^ N = 0`. -/
theorem nilSqrt_eq_trunc (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hxN : x ^ N = 0) :
    nilSqrt h2 hx = nilSqrtTrunc h2 x N := by
  unfold nilSqrt
  set M := Classical.choose hx
  have hxM : x ^ M = 0 := Classical.choose_spec hx
  have h1 := nilSqrtTrunc_eq_of_pow_eq_zero h2 hxM (le_max_left M N)
  have h2' := nilSqrtTrunc_eq_of_pow_eq_zero h2 hxN (le_max_right M N)
  exact h1.symm.trans h2'

@[simp]
theorem nilSqrt_zero (h2 : IsUnit (2 : R)) :
    nilSqrt h2 (IsNilpotent.zero : IsNilpotent (0 : R)) = 1 := by
  rw [nilSqrt_eq_trunc h2 IsNilpotent.zero (N := 1) (by simp)]
  simp [nilSqrtTrunc]

/-- The square of `nilSqrt h2 hx` equals `1 + x`. -/
theorem nilSqrt_sq (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    (nilSqrt h2 hx) ^ 2 = 1 + x :=
  nilSqrtTrunc_sq_eq h2 (Classical.choose_spec hx)

theorem commute_nilSqrt_of_commute (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute y x) : Commute y (nilSqrt h2 hx) := by
  unfold nilSqrt nilSqrtTrunc
  refine Commute.sum_right _ _ _ fun k _ => ?_
  exact Commute.mul_right (commute_halfBinom_right h2 k y) (hxy.pow_right k)

theorem nilSqrt_commute_of_commute (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute x y) : Commute (nilSqrt h2 hx) y :=
  (commute_nilSqrt_of_commute h2 hx hxy.symm).symm

theorem nilSqrt_commute_self (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    Commute (nilSqrt h2 hx) x :=
  nilSqrt_commute_of_commute h2 hx (Commute.refl x)

/-- `nilSqrt h2 hx - 1` factors as `x * s` for an explicit commuting element `s`. -/
theorem nilSqrt_sub_one_eq_mul (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hxN : x ^ (N + 1) = 0) :
    nilSqrt h2 hx - 1 =
      x * ∑ k ∈ Finset.range N, halfBinom h2 (k + 1) * x ^ k := by
  rw [nilSqrt_eq_trunc h2 hx hxN, nilSqrtTrunc, Finset.sum_range_succ']
  simp only [pow_zero, halfBinom_zero, mul_one, add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : Commute x (halfBinom h2 (k + 1)) := commute_halfBinom_right h2 (k + 1) x
  calc
    halfBinom h2 (k + 1) * x ^ (k + 1)
        = halfBinom h2 (k + 1) * (x * x ^ k) := by rw [pow_succ']
    _ = (halfBinom h2 (k + 1) * x) * x ^ k := by rw [mul_assoc]
    _ = (x * halfBinom h2 (k + 1)) * x ^ k := by rw [hc.eq]
    _ = x * (halfBinom h2 (k + 1) * x ^ k) := by rw [mul_assoc]

/-- If `x ^ N = 0`, then `(nilSqrt h2 hx - 1) ^ N = 0`. -/
theorem nilSqrt_sub_one_pow_eq_zero (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hxN : x ^ N = 0) : (nilSqrt h2 hx - 1) ^ N = 0 := by
  cases N with
  | zero =>
    rw [pow_zero] at hxN ⊢
    exact hxN
  | succ N' =>
    rw [nilSqrt_sub_one_eq_mul h2 hx hxN]
    set s := ∑ k ∈ Finset.range N', halfBinom h2 (k + 1) * x ^ k
    have hc : Commute x s := by
      refine Commute.sum_right _ _ _ fun k _ => ?_
      exact Commute.mul_right (commute_halfBinom_right h2 (k + 1) x) ((Commute.refl x).pow_right k)
    rw [hc.mul_pow, hxN, zero_mul]

/-- `nilSqrt h2 hx - 1` is nilpotent. -/
theorem nilSqrt_sub_one_isNilpotent (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (nilSqrt h2 hx - 1) :=
  ⟨Classical.choose hx, nilSqrt_sub_one_pow_eq_zero h2 hx (Classical.choose_spec hx)⟩

/-- `nilSqrt h2 hx` is a unit in `R`. -/
theorem nilSqrt_isUnit (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsUnit (nilSqrt h2 hx) := by
  have h := (nilSqrt_sub_one_isNilpotent h2 hx).isUnit_one_add
  simpa using h

/-- `nilSqrt h2 hx` lies in the subring generated by `x` and `invTwo h2`. -/
theorem nilSqrt_mem_subring (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilSqrt h2 hx ∈ Subring.closure ({x, invTwo h2} : Set R) := by
  unfold nilSqrt nilSqrtTrunc
  refine sum_mem fun k _ => mul_mem ?_ (pow_mem (Subring.subset_closure (by simp)) k)
  cases k with
  | zero => exact one_mem _
  | succ j =>
    rw [halfBinom_succ]
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) j) (natCast_mem _ _)) ?_
    exact pow_mem (Subring.subset_closure (by simp)) _

/-- `nilSqrt h2 hx - 1` lies in the subring generated by `x` and `invTwo h2`. -/
theorem nilSqrt_sub_one_mem_subring (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilSqrt h2 hx - 1 ∈ Subring.closure ({x, invTwo h2} : Set R) :=
  sub_mem (nilSqrt_mem_subring h2 hx) (one_mem _)

/-- Explicit inverse of `1 + x` for nilpotent `x`, given by the alternating geometric series
`∑_{k < N} (-1)^k * x^k`. -/
def nilInvOneAdd {x : R} (hx : IsNilpotent x) : R :=
  ∑ k ∈ Finset.range (Classical.choose hx), (-1 : R) ^ k * x ^ k

theorem one_add_mul_nilInvOneAdd {x : R} (hx : IsNilpotent x) :
    (1 + x) * nilInvOneAdd hx = 1 := by
  unfold nilInvOneAdd
  set N := Classical.choose hx
  have hxN : x ^ N = 0 := Classical.choose_spec hx
  have hneg : (-x) ^ N = 0 := by rw [neg_pow, hxN, mul_zero]
  have hsum : ∑ k ∈ Finset.range N, (-1 : R) ^ k * x ^ k = ∑ k ∈ Finset.range N, (-x) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← neg_pow]
  rw [hsum]
  have hg := mul_neg_geom_sum (-x) N
  have h1 : (1 - (-x)) * ∑ k ∈ Finset.range N, (-x) ^ k = 1 - (-x) ^ N := by
    simpa [sub_neg_eq_add] using hg
  simpa [sub_neg_eq_add, hneg] using h1

theorem nilInvOneAdd_mul_one_add {x : R} (hx : IsNilpotent x) :
    nilInvOneAdd hx * (1 + x) = 1 := by
  have hc : Commute (1 + x) (nilInvOneAdd hx) := by
    unfold nilInvOneAdd
    refine Commute.sum_right _ _ _ fun k _ => ?_
    have h1x : Commute (1 + x) x := Commute.add_left (Commute.one_left x) (Commute.refl x)
    exact Commute.mul_right (((Commute.one_right _).neg_right).pow_right k) (h1x.pow_right k)
  rw [← hc.eq, one_add_mul_nilInvOneAdd]

theorem commute_nilInvOneAdd_of_commute {x y : R} (hx : IsNilpotent x) (hxy : Commute y x) :
    Commute y (nilInvOneAdd hx) := by
  unfold nilInvOneAdd
  refine Commute.sum_right _ _ _ fun k _ => ?_
  exact Commute.mul_right (((Commute.one_right y).neg_right).pow_right k) (hxy.pow_right k)

/-- Explicit inverse square root `(1 + x)^(-1/2)` for nilpotent `x`, defined as
`nilSqrt h2 hx * (1 + x)⁻¹`. -/
def nilInvSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) : R :=
  nilSqrt h2 hx * nilInvOneAdd hx

theorem nilSqrt_mul_nilInvSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilSqrt h2 hx * nilInvSqrt h2 hx = 1 := by
  unfold nilInvSqrt
  rw [← mul_assoc, ← sq, nilSqrt_sq, one_add_mul_nilInvOneAdd]

theorem nilInvSqrt_mul_nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilInvSqrt h2 hx * nilSqrt h2 hx = 1 := by
  unfold nilInvSqrt
  have hc : Commute (nilInvOneAdd hx) (nilSqrt h2 hx) :=
    commute_nilSqrt_of_commute h2 hx (commute_nilInvOneAdd_of_commute hx (Commute.refl x)).symm
  rw [mul_assoc, hc.eq, ← mul_assoc, ← sq, nilSqrt_sq, one_add_mul_nilInvOneAdd]

theorem nilInvSqrt_sq_mul (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    (nilInvSqrt h2 hx) ^ 2 * (1 + x) = 1 := by
  rw [← nilSqrt_sq h2 hx, sq, sq]
  calc
    nilInvSqrt h2 hx * nilInvSqrt h2 hx * (nilSqrt h2 hx * nilSqrt h2 hx)
        = nilInvSqrt h2 hx * (nilInvSqrt h2 hx * nilSqrt h2 hx) * nilSqrt h2 hx := by
          simp only [mul_assoc]
    _ = nilInvSqrt h2 hx * 1 * nilSqrt h2 hx := by rw [nilInvSqrt_mul_nilSqrt]
    _ = nilInvSqrt h2 hx * nilSqrt h2 hx := by rw [mul_one]
    _ = 1 := nilInvSqrt_mul_nilSqrt h2 hx

theorem mul_nilInvSqrt_sq (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    (1 + x) * (nilInvSqrt h2 hx) ^ 2 = 1 := by
  rw [← nilSqrt_sq h2 hx, sq, sq]
  calc
    nilSqrt h2 hx * nilSqrt h2 hx * (nilInvSqrt h2 hx * nilInvSqrt h2 hx)
        = nilSqrt h2 hx * (nilSqrt h2 hx * nilInvSqrt h2 hx) * nilInvSqrt h2 hx := by
          simp only [mul_assoc]
    _ = nilSqrt h2 hx * 1 * nilInvSqrt h2 hx := by rw [nilSqrt_mul_nilInvSqrt]
    _ = nilSqrt h2 hx * nilInvSqrt h2 hx := by rw [mul_one]
    _ = 1 := nilSqrt_mul_nilInvSqrt h2 hx

theorem nilInvSqrt_isUnit (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsUnit (nilInvSqrt h2 hx) :=
  ⟨⟨nilInvSqrt h2 hx, nilSqrt h2 hx, nilInvSqrt_mul_nilSqrt h2 hx,
    nilSqrt_mul_nilInvSqrt h2 hx⟩, rfl⟩

theorem commute_nilInvSqrt_of_commute (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute y x) : Commute y (nilInvSqrt h2 hx) :=
  Commute.mul_right (commute_nilSqrt_of_commute h2 hx hxy) (commute_nilInvOneAdd_of_commute hx hxy)

theorem nilInvSqrt_sub_one_isNilpotent (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (nilInvSqrt h2 hx - 1) := by
  have heq : nilInvSqrt h2 hx - 1 = -(nilInvSqrt h2 hx * (nilSqrt h2 hx - 1)) := by
    rw [mul_sub, nilInvSqrt_mul_nilSqrt, mul_one, neg_sub]
  rw [heq]
  have hc : Commute (nilInvSqrt h2 hx) (nilSqrt h2 hx - 1) :=
    Commute.sub_right
      (commute_nilSqrt_of_commute h2 hx
        (commute_nilInvSqrt_of_commute h2 hx (Commute.refl x)).symm)
      (Commute.one_right _)
  exact (hc.isNilpotent_mul_left (nilSqrt_sub_one_isNilpotent h2 hx)).neg

/-- Uniqueness of the square root of `1 + x` under the weak unit condition `IsUnit (y + 1)`. -/
theorem eq_nilSqrt_of_sq_eq_of_isUnit_add_one (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hy : y ^ 2 = 1 + x) (hcomm : Commute y x) (hunit : IsUnit (y + 1)) :
    y = nilSqrt h2 hx := by
  set s := nilSqrt h2 hx
  have hys : Commute y s := commute_nilSqrt_of_commute h2 hx hcomm
  have hprod : (y - s) * (y + s) = 0 := by
    calc
      (y - s) * (y + s) = y * y + y * s - s * y - s * s := by noncomm_ring
      _ = y ^ 2 - s ^ 2 := by rw [hys.eq, sq, sq]; abel
      _ = 0 := by rw [hy, nilSqrt_sq, sub_self]
  have hsum_eq : y + s = (y + 1) + (s - 1) := by abel
  have hcomm_sum : Commute (s - 1) (y + 1) :=
    Commute.add_right (Commute.sub_left hys.symm (Commute.one_left y))
      (Commute.one_right (s - 1))
  have hunit_sum : IsUnit (y + s) := by
    rw [hsum_eq]
    exact (nilSqrt_sub_one_isNilpotent h2 hx).isUnit_add_left_of_commute hunit hcomm_sum
  have hsub : y - s = 0 := hunit_sum.mul_left_eq_zero.mp hprod
  exact sub_eq_zero.mp hsub

/-- Uniqueness of the nilpotent square root of `1 + x`: if `y ^ 2 = 1 + x`, `Commute y x`,
and `IsNilpotent (y - 1)`, then `y = nilSqrt h2 hx`. -/
theorem eq_nilSqrt_of_sq_eq (h2 : IsUnit (2 : R)) {x y : R} (hx : IsNilpotent x)
    (hy : y ^ 2 = 1 + x) (hcomm : Commute y x) (hynil : IsNilpotent (y - 1)) :
    y = nilSqrt h2 hx := by
  have hunit : IsUnit (y + 1) := by
    have heq : y + 1 = (2 : R) + (y - 1) := by
      rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm]
      abel
    rw [heq]
    exact hynil.isUnit_add_left_of_commute h2 (commute_two_left (y - 1)).symm
  exact eq_nilSqrt_of_sq_eq_of_isUnit_add_one h2 hx hy hcomm hunit

/-- If `x` and `y` are commuting nilpotent elements, then `x + y + x * y` is nilpotent. -/
theorem isNilpotent_add_add_mul {x y : R} (hxy : Commute x y) (hx : IsNilpotent x)
    (hy : IsNilpotent y) : IsNilpotent (x + y + x * y) := by
  have h1 : IsNilpotent (x + y) := hxy.isNilpotent_add hx hy
  have h2 : IsNilpotent (x * y) := hxy.isNilpotent_mul_right hx
  have hc : Commute (x + y) (x * y) :=
    Commute.add_left (Commute.mul_right (Commute.refl x) hxy)
      (Commute.mul_right hxy.symm (Commute.refl y))
  exact hc.isNilpotent_add h1 h2

/-- Multiplicativity of `nilSqrt` for commuting nilpotent elements:
`nilSqrt h2 hx * nilSqrt h2 hy = nilSqrt h2 (x + y + x * y)`. -/
theorem nilSqrt_mul_nilSqrt (h2 : IsUnit (2 : R)) {x y : R} (hxy : Commute x y)
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilSqrt h2 hx * nilSqrt h2 hy = nilSqrt h2 (isNilpotent_add_add_mul hxy hx hy) := by
  set sx := nilSqrt h2 hx
  set sy := nilSqrt h2 hy
  have hsxy : Commute sx sy :=
    commute_nilSqrt_of_commute h2 hy (nilSqrt_commute_of_commute h2 hx hxy)
  have hsq : (sx * sy) ^ 2 = 1 + (x + y + x * y) := by
    rw [hsxy.mul_pow, nilSqrt_sq, nilSqrt_sq]
    noncomm_ring
  have hcomm : Commute (sx * sy) (x + y + x * y) := by
    have hsx_x : Commute sx x := nilSqrt_commute_self h2 hx
    have hsx_y : Commute sx y := nilSqrt_commute_of_commute h2 hx hxy
    have hsy_x : Commute sy x := nilSqrt_commute_of_commute h2 hy hxy.symm
    have hsy_y : Commute sy y := nilSqrt_commute_self h2 hy
    have h1 : Commute (sx * sy) x := Commute.mul_left hsx_x hsy_x
    have h2' : Commute (sx * sy) y := Commute.mul_left hsx_y hsy_y
    exact Commute.add_right (Commute.add_right h1 h2') (Commute.mul_right h1 h2')
  have hnil : IsNilpotent (sx * sy - 1) := by
    have heq : sx * sy - 1 = (sx - 1) + (sy - 1) + (sx - 1) * (sy - 1) := by noncomm_ring
    rw [heq]
    have hc : Commute (sx - 1) (sy - 1) :=
      Commute.sub_right (Commute.sub_left hsxy (Commute.one_left sy)) (Commute.one_right _)
    exact isNilpotent_add_add_mul hc (nilSqrt_sub_one_isNilpotent h2 hx)
      (nilSqrt_sub_one_isNilpotent h2 hy)
  exact eq_nilSqrt_of_sq_eq h2 (isNilpotent_add_add_mul hxy hx hy) hsq hcomm hnil

/-- Functoriality of `nilSqrt` under ring homomorphisms. -/
theorem map_nilSqrt (f : R →+* S) (h2 : IsUnit (2 : R)) (h2' : IsUnit (2 : S))
    {x : R} (hx : IsNilpotent x) :
    f (nilSqrt h2 hx) = nilSqrt h2' (hx.map f) := by
  obtain ⟨N, hxN⟩ := hx
  have hfxN : f x ^ N = 0 := by rw [← map_pow, hxN, map_zero]
  have hx' : IsNilpotent x := ⟨N, hxN⟩
  rw [nilSqrt_eq_trunc h2 hx' hxN, nilSqrt_eq_trunc h2' (hx'.map f) hfxN]
  simp only [nilSqrtTrunc, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_halfBinom f h2 h2' k]

/-! #### Heron / Newton quadratic iteration for `nilSqrt` -/

/-- Heron / Newton iteration for `y ^ 2 = 1 + x` starting at `y₀ = 1`:
`y_{n+1} = 2⁻¹ * (y_n + (1 + x) * Ring.inverse y_n)`. -/
def newtonSqrtIter (h2 : IsUnit (2 : R)) (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => invTwo h2 * (newtonSqrtIter h2 x n + (1 + x) * Ring.inverse (newtonSqrtIter h2 x n))

@[simp]
theorem newtonSqrtIter_zero (h2 : IsUnit (2 : R)) (x : R) :
    newtonSqrtIter h2 x 0 = 1 := rfl

theorem newtonSqrtIter_succ (h2 : IsUnit (2 : R)) (x : R) (n : ℕ) :
    newtonSqrtIter h2 x (n + 1) =
      invTwo h2 * (newtonSqrtIter h2 x n + (1 + x) * Ring.inverse (newtonSqrtIter h2 x n)) := rfl

/-- Helper: if `y` is a unit commuting with `z`, then `Ring.inverse y` commutes with `z`. -/
private theorem commute_ringInverse_of_commute {y z : R} (hy : IsUnit y) (h : Commute y z) :
    Commute (Ring.inverse y) z := by
  have hinv : Ring.inverse y = ↑hy.unit⁻¹ := by
    simp [Ring.inverse, hy]
  rw [hinv]
  have hu : Commute (hy.unit : R) z := by simpa [IsUnit.unit_spec] using h
  exact hu.units_inv_left

/-- Quadratic convergence invariant for `newtonSqrtIter`:
at step `n`, `newtonSqrtIter h2 x n` commutes with `x`, is unipotent (`IsNilpotent (y_n - 1)`),
and its error `y_n - nilSqrt h2 hx` is divisible by `x ^ (2 ^ n)`. -/
theorem newtonSqrtIter_invariant (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) (n : ℕ) :
    Commute (newtonSqrtIter h2 x n) x ∧
      IsNilpotent (newtonSqrtIter h2 x n - 1) ∧
      ∃ r : R, Commute x r ∧ newtonSqrtIter h2 x n - nilSqrt h2 hx = x ^ (2 ^ n) * r := by
  set s := nilSqrt h2 hx
  induction n with
  | zero =>
    refine ⟨Commute.one_left x, by simp, ?_⟩
    obtain ⟨N, hxN⟩ := hx
    have hxN1 : x ^ (N + 1) = 0 := by rw [pow_succ, hxN, zero_mul]
    have hfac := nilSqrt_sub_one_eq_mul h2 ⟨N, hxN⟩ hxN1
    set r0 := ∑ k ∈ Finset.range N, halfBinom h2 (k + 1) * x ^ k
    refine ⟨-r0, ?_, ?_⟩
    · refine (Commute.sum_right _ _ _ fun k _ => ?_).neg_right
      exact Commute.mul_right (commute_halfBinom_right h2 (k + 1) x) ((Commute.refl x).pow_right k)
    · rw [newtonSqrtIter_zero, pow_zero, pow_one, mul_neg]
      have : (1 : R) - s = -(s - 1) := by abel
      rw [this, hfac]
  | succ n ih =>
    rcases ih with ⟨hcomm_n, hnil_n, r, hxr, herr_n⟩
    set y := newtonSqrtIter h2 x n
    have hy_unit : IsUnit y := by
      simpa using hnil_n.isUnit_one_add
    have hy_mul_inv : y * Ring.inverse y = 1 := Ring.mul_inverse_cancel y hy_unit
    have hinv_x : Commute (Ring.inverse y) x := commute_ringInverse_of_commute hy_unit hcomm_n
    have hys : Commute y s := commute_nilSqrt_of_commute h2 hx hcomm_n
    have hcomm_succ : Commute (newtonSqrtIter h2 x (n + 1)) x := by
      rw [newtonSqrtIter_succ]
      refine Commute.mul_left (commute_invTwo_left h2 x) ?_
      exact Commute.add_left hcomm_n
        (Commute.mul_left (Commute.add_left (Commute.one_left x) (Commute.refl x)) hinv_x)
    have herr_step :
        newtonSqrtIter h2 x (n + 1) - s = invTwo h2 * (y - s) ^ 2 * Ring.inverse y := by
      rw [newtonSqrtIter_succ, ← nilSqrt_sq h2 hx]
      have h2s : invTwo h2 * (2 * s) = s := by
        rw [← mul_assoc, invTwo_mul_two, one_mul]
      have h2s' : 2 * s * y * Ring.inverse y = 2 * s := by
        rw [mul_assoc, hy_mul_inv, mul_one]
      have hy' : y * y * Ring.inverse y = y := by
        rw [mul_assoc, hy_mul_inv, mul_one]
      have hsq_exp : (y - s) ^ 2 = y * y - 2 * s * y + s ^ 2 := by
        rw [sq]
        have : s * y = y * s := hys.symm.eq
        calc
          (y - s) * (y - s) = y * y - y * s - s * y + s * s := by noncomm_ring
          _ = y * y - (s * y + s * y) + s ^ 2 := by rw [← this, sq]; abel
          _ = y * y - 2 * s * y + s ^ 2 := by rw [two_mul, add_mul]
      have hinner :
          y + s ^ 2 * Ring.inverse y - 2 * s = (y - s) ^ 2 * Ring.inverse y := by
        rw [hsq_exp]
        calc
          y + s ^ 2 * Ring.inverse y - 2 * s
              = y * y * Ring.inverse y + s ^ 2 * Ring.inverse y - 2 * s * y * Ring.inverse y := by
                rw [hy', h2s']
          _ = (y * y - 2 * s * y + s ^ 2) * Ring.inverse y := by noncomm_ring
      calc
        invTwo h2 * (y + s ^ 2 * Ring.inverse y) - s
            = invTwo h2 * (y + s ^ 2 * Ring.inverse y) - invTwo h2 * (2 * s) := by rw [h2s]
        _ = invTwo h2 * (y + s ^ 2 * Ring.inverse y - 2 * s) := by rw [mul_sub]
        _ = invTwo h2 * (y - s) ^ 2 * Ring.inverse y := by rw [hinner, mul_assoc]
    have hpow_err : (y - s) ^ 2 = x ^ (2 ^ (n + 1)) * r ^ 2 := by
      rw [herr_n, (hxr.pow_left _).mul_pow, ← pow_mul, ← pow_succ]
    have hcomm_x_inv : Commute x (Ring.inverse y) := hinv_x.symm
    have herr_succ : ∃ r' : R, Commute x r' ∧
        newtonSqrtIter h2 x (n + 1) - s = x ^ (2 ^ (n + 1)) * r' := by
      refine ⟨invTwo h2 * r ^ 2 * Ring.inverse y, ?_, ?_⟩
      · exact Commute.mul_right
          (Commute.mul_right (commute_invTwo_right h2 x) (hxr.pow_right 2)) hcomm_x_inv
      · rw [herr_step, hpow_err]
        have hc1 : Commute (invTwo h2) (x ^ (2 ^ (n + 1))) := commute_invTwo_left h2 _
        calc
          invTwo h2 * (x ^ (2 ^ (n + 1)) * r ^ 2) * Ring.inverse y
              = (invTwo h2 * x ^ (2 ^ (n + 1))) * r ^ 2 * Ring.inverse y := by
                simp only [mul_assoc]
          _ = (x ^ (2 ^ (n + 1)) * invTwo h2) * r ^ 2 * Ring.inverse y := by rw [hc1.eq]
          _ = x ^ (2 ^ (n + 1)) * (invTwo h2 * r ^ 2 * Ring.inverse y) := by
                simp only [mul_assoc]
    rcases herr_succ with ⟨r', hxr', hdiff⟩
    have hnil_diff : IsNilpotent (newtonSqrtIter h2 x (n + 1) - s) := by
      rw [hdiff]
      exact (hxr'.pow_left _).isNilpotent_mul_right (isNilpotent_pow_pos hx (by positivity))
    have hnil_succ : IsNilpotent (newtonSqrtIter h2 x (n + 1) - 1) := by
      have heq : newtonSqrtIter h2 x (n + 1) - 1 =
          (newtonSqrtIter h2 x (n + 1) - s) + (s - 1) := by abel
      rw [heq]
      have hc : Commute (newtonSqrtIter h2 x (n + 1) - s) (s - 1) := by
        have hc1 : Commute (newtonSqrtIter h2 x (n + 1)) s :=
          commute_nilSqrt_of_commute h2 hx hcomm_succ
        exact Commute.sub_right (Commute.sub_left hc1 (Commute.refl s)) (Commute.one_right _)
      exact hc.isNilpotent_add hnil_diff (nilSqrt_sub_one_isNilpotent h2 hx)
    exact ⟨hcomm_succ, hnil_succ, r', hxr', hdiff⟩

/-- Heron / Newton iteration stabilizes to `nilSqrt h2 hx` in `⌈log₂ N⌉` steps:
whenever `x ^ N = 0` and `N ≤ 2 ^ n`, `newtonSqrtIter h2 x n = nilSqrt h2 hx`. -/
theorem newtonSqrtIter_eq_nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x)
    {N n : ℕ} (hxN : x ^ N = 0) (hN : N ≤ 2 ^ n) :
    newtonSqrtIter h2 x n = nilSqrt h2 hx := by
  rcases (newtonSqrtIter_invariant h2 hx n).2.2 with ⟨r, _, hdiff⟩
  rw [pow_eq_zero_of_le hN hxN, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

end NilSqrt

/-! ### Section 3: Perturbed square roots (Paper F, Lemma 5.4) and general `m`-th roots -/

section PerturbationAndRoots

variable {R S : Type*} [Ring R] [Ring S]

/-- Helper: a unit commutes with its inverse. -/
private theorem commute_self_unit_inv {a : R} (ha : IsUnit a) :
    Commute a (↑ha.unit⁻¹ : R) := by
  rw [Commute, SemiconjBy, ha.mul_val_inv, ha.val_inv_mul]

/-- Given a unit `a` and a commuting nilpotent perturbation `ε`, the normalized nilpotent
perturbation `a⁻² * ε` is nilpotent. -/
theorem isNilpotent_inv_sq_mul {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε)
    (hcomm : Commute a ε) : IsNilpotent ((↑ha.unit⁻¹ : R) ^ 2 * ε) := by
  have hinv_comm : Commute (↑ha.unit⁻¹ : R) ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  exact (hinv_comm.pow_left 2).isNilpotent_mul_left hε

/-- Explicit square root of `a ^ 2 + ε` close to `a`: `b = a * nilSqrt h2 (a⁻² * ε)`. -/
def nilSqrtPerturb (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε)
    (hcomm : Commute a ε) : R :=
  a * nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm)

theorem nilSqrtPerturb_commute_left (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    Commute (nilSqrtPerturb h2 ha hε hcomm) a := by
  unfold nilSqrtPerturb
  have hax : Commute a ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right ((commute_self_unit_inv ha).pow_right 2) hcomm
  exact Commute.mul_left (Commute.refl a) (commute_nilSqrt_of_commute h2 _ hax).symm

theorem nilSqrtPerturb_commute_right (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    Commute (nilSqrtPerturb h2 ha hε hcomm) ε := by
  unfold nilSqrtPerturb
  have hinv_comm : Commute (↑ha.unit⁻¹ : R) ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  have hex : Commute ε ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right (hinv_comm.symm.pow_right 2) (Commute.refl ε)
  exact Commute.mul_left hcomm (commute_nilSqrt_of_commute h2 _ hex).symm

theorem nilSqrtPerturb_sq (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε)
    (hcomm : Commute a ε) :
    (nilSqrtPerturb h2 ha hε hcomm) ^ 2 = a ^ 2 + ε := by
  unfold nilSqrtPerturb
  have ha_inv : Commute a (↑ha.unit⁻¹ : R) := commute_self_unit_inv ha
  have hax : Commute a ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right (ha_inv.pow_right 2) hcomm
  have hcs : Commute a (nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm)) :=
    commute_nilSqrt_of_commute h2 _ hax
  rw [hcs.mul_pow, nilSqrt_sq, mul_add, mul_one, ← mul_assoc, ← ha_inv.mul_pow,
    ha.mul_val_inv, one_pow, one_mul]

theorem nilSqrtPerturb_sub_isNilpotent (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    IsNilpotent (nilSqrtPerturb h2 ha hε hcomm - a) := by
  unfold nilSqrtPerturb
  set s := nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm)
  have heq : a * s - a = a * (s - 1) := by rw [mul_sub, mul_one]
  rw [heq]
  have hax : Commute a ((↑ha.unit⁻¹ : R) ^ 2 * ε) :=
    Commute.mul_right ((commute_self_unit_inv ha).pow_right 2) hcomm
  have hcs : Commute a (s - 1) :=
    Commute.sub_right (commute_nilSqrt_of_commute h2 _ hax) (Commute.one_right a)
  exact hcs.isNilpotent_mul_left (nilSqrt_sub_one_isNilpotent h2 _)

theorem nilSqrtPerturb_isUnit (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    IsUnit (nilSqrtPerturb h2 ha hε hcomm) :=
  ha.mul (nilSqrt_isUnit h2 _)

/-- Paper F, Lemma 5.4 (noncommutative version): given a unit `a` and a commuting nilpotent
perturbation `ε` in a ring where `2` is a unit, there exists a UNIQUE `b` commuting with `a` and
`ε` such that `b ^ 2 = a ^ 2 + ε` and `IsNilpotent (b - a)`. -/
theorem existsUnique_sqrt_perturbation (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    ∃! b : R, Commute b a ∧ Commute b ε ∧ b ^ 2 = a ^ 2 + ε ∧ IsNilpotent (b - a) := by
  refine ⟨nilSqrtPerturb h2 ha hε hcomm,
    ⟨nilSqrtPerturb_commute_left h2 ha hε hcomm,
     nilSqrtPerturb_commute_right h2 ha hε hcomm,
     nilSqrtPerturb_sq h2 ha hε hcomm,
     nilSqrtPerturb_sub_isNilpotent h2 ha hε hcomm⟩, ?_⟩
  rintro b ⟨hba, hbε, hbsq, hbnil⟩
  set aInv : R := ↑ha.unit⁻¹
  have hbaInv : Commute b aInv :=
    (show Commute (ha.unit : R) b by simpa [IsUnit.unit_spec] using hba.symm).units_inv_left.symm
  have haInv_a : aInv * a = 1 := ha.val_inv_mul
  have ha_aInv : a * aInv = 1 := ha.mul_val_inv
  have haInv_comm : Commute aInv a := (commute_self_unit_inv ha).symm
  have haInv_ε : Commute aInv ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  set y := aInv * b
  have hy_sq : y ^ 2 = 1 + aInv ^ 2 * ε := by
    rw [hbaInv.symm.mul_pow, hbsq, mul_add, ← haInv_comm.mul_pow, haInv_a, one_pow]
  have hy_comm : Commute y (aInv ^ 2 * ε) := by
    have h1 : Commute y aInv := Commute.mul_left (Commute.refl aInv) hbaInv
    have h2' : Commute y ε := Commute.mul_left haInv_ε hbε
    exact Commute.mul_right (h1.pow_right 2) h2'
  have hy_nil : IsNilpotent (y - 1) := by
    have heq : y - 1 = aInv * (b - a) := by rw [mul_sub, haInv_a]
    rw [heq]
    have hc : Commute aInv (b - a) := Commute.sub_right hbaInv.symm haInv_comm
    exact hc.isNilpotent_mul_left hbnil
  have hy_eq : aInv * b = nilSqrt h2 (isNilpotent_inv_sq_mul ha hε hcomm) :=
    eq_nilSqrt_of_sq_eq h2 (isNilpotent_inv_sq_mul ha hε hcomm) hy_sq hy_comm hy_nil
  calc
    b = a * (aInv * b) := by rw [← mul_assoc, ha_aInv, one_mul]
    _ = nilSqrtPerturb h2 ha hε hcomm := by rw [hy_eq]; rfl

/-- Paper F, Lemma 5.4 (commutative version): given a unit `a` and a nilpotent perturbation `ε`
in a commutative ring where `2` is a unit, there exists a UNIQUE `b` such that `b ^ 2 = a ^ 2 + ε`
and `IsNilpotent (b - a)`. -/
theorem existsUnique_sqrt_perturbation_comm {C : Type*} [CommRing C] (h2 : IsUnit (2 : C))
    {a ε : C} (ha : IsUnit a) (hε : IsNilpotent ε) :
    ∃! b : C, b ^ 2 = a ^ 2 + ε ∧ IsNilpotent (b - a) := by
  obtain ⟨b, ⟨_, _, hbsq, hbnil⟩, huniq⟩ :=
    existsUnique_sqrt_perturbation h2 ha hε (Commute.all a ε)
  exact ⟨b, ⟨hbsq, hbnil⟩, fun c ⟨hcsq, hcnil⟩ =>
    huniq c ⟨Commute.all c a, Commute.all c ε, hcsq, hcnil⟩⟩

/-! #### General `m`-th roots of `1 + x` via Newton / Hensel iteration -/

/-- The canonical inverse of a natural number `m` in a ring `R` given `IsUnit (m : R)`. -/
def invNat {m : ℕ} (hm : IsUnit (m : R)) : R :=
  ↑hm.unit⁻¹

@[simp]
theorem natCast_mul_invNat {m : ℕ} (hm : IsUnit (m : R)) : (m : R) * invNat hm = 1 := by
  simp [invNat]

@[simp]
theorem invNat_mul_natCast {m : ℕ} (hm : IsUnit (m : R)) : invNat hm * (m : R) = 1 := by
  simp [invNat]

theorem commute_invNat_left {m : ℕ} (hm : IsUnit (m : R)) (r : R) : Commute (invNat hm) r := by
  have h : Commute (hm.unit : R) r := by
    simpa [IsUnit.unit_spec] using (Nat.commute_cast r m).symm
  simpa [invNat] using h.units_inv_left

theorem commute_invNat_right {m : ℕ} (hm : IsUnit (m : R)) (r : R) : Commute r (invNat hm) :=
  (commute_invNat_left hm r).symm

theorem isUnit_nat_map (f : R →+* S) {m : ℕ} (hm : IsUnit (m : R)) : IsUnit (m : S) := by
  have h := hm.map f
  rwa [map_natCast] at h

theorem map_invNat (f : R →+* S) {m : ℕ} (hm : IsUnit (m : R)) (hm' : IsUnit (m : S)) :
    f (invNat hm) = invNat hm' := by
  have h : (m : S) * f (invNat hm) = 1 := by
    rw [← map_natCast f m, ← map_mul, natCast_mul_invNat, map_one]
  calc
    f (invNat hm) = (invNat hm' * (m : S)) * f (invNat hm) := by
      rw [invNat_mul_natCast, one_mul]
    _ = invNat hm' * ((m : S) * f (invNat hm)) := by rw [mul_assoc]
    _ = invNat hm' := by rw [h, mul_one]

/-- Helper binomial expansion: `(1 + t) ^ m = 1 + m * t + t ^ 2 * P`, where `P` commutes with
anything commuting with `t`. -/
private theorem one_add_pow_eq_linear_add_sq_mul (m : ℕ) (t : R) :
    ∃ P : R, (∀ z : R, Commute z t → Commute z P) ∧
      (1 + t) ^ m = 1 + (m : R) * t + t ^ 2 * P := by
  induction m with
  | zero =>
    refine ⟨0, fun _ _ => Commute.zero_right _, by simp⟩
  | succ m ih =>
    rcases ih with ⟨P, hPcomm, hP⟩
    refine ⟨(m : R) + P + t * P, ?_, ?_⟩
    · intro z hzt
      exact Commute.add_right (Commute.add_right (Nat.commute_cast z m) (hPcomm z hzt))
        (Commute.mul_right hzt (hPcomm z hzt))
    · have htP : Commute t P := hPcomm t (Commute.refl t)
      have hmt : Commute (m : R) (t ^ 2) := (Nat.commute_cast (t ^ 2) m).symm
      rw [pow_succ, hP]
      calc
        (1 + (m : R) * t + t ^ 2 * P) * (1 + t)
            = 1 + ((m : R) + 1) * t + ((m : R) * t ^ 2 + t ^ 2 * P + t ^ 2 * P * t) := by
              rw [sq]; noncomm_ring
        _ = 1 + ((m + 1 : ℕ) : R) * t + t ^ 2 * ((m : R) + P + t * P) := by
              push_cast
              have h2 : t ^ 2 * P * t = t ^ 2 * (t * P) := by
                rw [mul_assoc, htP.symm.eq]
              rw [hmt.eq, h2]
              noncomm_ring

/-- Newton / Hensel iteration for `y ^ m = 1 + x` starting at `y₀ = 1`:
`y_{n+1} = y_n * (1 + m⁻¹ * ((1 + x) * (Ring.inverse y_n) ^ m - 1))`. -/
def newtonRootIter {m : ℕ} (hm : IsUnit (m : R)) (x : R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    let y := newtonRootIter hm x n
    y * (1 + invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1))

@[simp]
theorem newtonRootIter_zero {m : ℕ} (hm : IsUnit (m : R)) (x : R) :
    newtonRootIter hm x 0 = 1 := rfl

theorem newtonRootIter_succ {m : ℕ} (hm : IsUnit (m : R)) (x : R) (n : ℕ) :
    newtonRootIter hm x (n + 1) =
      newtonRootIter hm x n *
        (1 + invNat hm * ((1 + x) * (Ring.inverse (newtonRootIter hm x n)) ^ m - 1)) := rfl

/-- Quadratic convergence invariant for `newtonRootIter`:
at step `n`, `y_n` commutes with everything commuting with `x`, is unipotent, and
`y_n ^ m - (1 + x)` is divisible by `x ^ (2 ^ n)`. -/
theorem newtonRootIter_invariant {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x)
    (n : ℕ) :
    (∀ z : R, Commute z x → Commute z (newtonRootIter hm x n)) ∧
      IsNilpotent (newtonRootIter hm x n - 1) ∧
      ∃ r : R, Commute x r ∧ newtonRootIter hm x n ^ m - (1 + x) = x ^ (2 ^ n) * r := by
  induction n with
  | zero =>
    refine ⟨fun z _ => Commute.one_right z, by simp, -1, (Commute.one_right x).neg_right, ?_⟩
    simp [pow_zero, pow_one]
  | succ n ih =>
    rcases ih with ⟨hcomm_n, hnil_n, r, hxr, herr_n⟩
    set y := newtonRootIter hm x n
    have hy_unit : IsUnit y := by simpa using hnil_n.isUnit_one_add
    have hyx : Commute y x := (hcomm_n x (Commute.refl x)).symm
    have hinv_all : ∀ z : R, Commute z x → Commute z (Ring.inverse y) :=
      fun z hzx => (commute_ringInverse_of_commute hy_unit (hcomm_n z hzx).symm).symm
    have hy_inv_mul : Ring.inverse y * y = 1 := Ring.inverse_mul_cancel y hy_unit
    have hy_mul_inv : y * Ring.inverse y = 1 := Ring.mul_inverse_cancel y hy_unit
    have hcomm_y_inv : Commute y (Ring.inverse y) := by
      rw [Commute, SemiconjBy, hy_mul_inv, hy_inv_mul]
    have hpow_mul_inv : y ^ m * (Ring.inverse y) ^ m = 1 := by
      rw [← hcomm_y_inv.mul_pow, hy_mul_inv, one_pow]
    set t := invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1)
    have ht_all : ∀ z : R, Commute z x → Commute z t := by
      intro z hzx
      refine Commute.mul_right (commute_invNat_right hm z) ?_
      refine Commute.sub_right ?_ (Commute.one_right z)
      exact Commute.mul_right (Commute.add_right (Commute.one_right z) hzx)
        ((hinv_all z hzx).pow_right m)
    have hcomm_succ : ∀ z : R, Commute z x → Commute z (newtonRootIter hm x (n + 1)) := by
      intro z hzx
      rw [newtonRootIter_succ]
      exact Commute.mul_right (hcomm_n z hzx)
        (Commute.add_right (Commute.one_right z) (ht_all z hzx))
    have ht_eq : t = -invNat hm * (y ^ m - (1 + x)) * (Ring.inverse y) ^ m := by
      have hsub :
          (1 + x) * (Ring.inverse y) ^ m - 1 = -(y ^ m - (1 + x)) * (Ring.inverse y) ^ m := by
        rw [neg_sub, sub_mul, hpow_mul_inv]
      rw [show t = invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1) from rfl, hsub]
      noncomm_ring
    have ht_fac : ∃ q : R, Commute x q ∧ t = x ^ (2 ^ n) * q := by
      refine ⟨-invNat hm * r * (Ring.inverse y) ^ m, ?_, ?_⟩
      · exact Commute.mul_right
          (Commute.mul_right (commute_invNat_right hm x).neg_right hxr)
          ((hinv_all x (Commute.refl x)).pow_right m)
      · rw [ht_eq, herr_n]
        have hc1 : Commute (-invNat hm) (x ^ (2 ^ n)) :=
          (commute_invNat_left hm (x ^ (2 ^ n))).neg_left
        calc
          -invNat hm * (x ^ (2 ^ n) * r) * (Ring.inverse y) ^ m
              = (-invNat hm * x ^ (2 ^ n)) * r * (Ring.inverse y) ^ m := by simp only [mul_assoc]
          _ = (x ^ (2 ^ n) * -invNat hm) * r * (Ring.inverse y) ^ m := by rw [hc1.eq]
          _ = x ^ (2 ^ n) * (-invNat hm * r * (Ring.inverse y) ^ m) := by simp only [mul_assoc]
    rcases ht_fac with ⟨q, hxq, htq⟩
    have ht_nil : IsNilpotent t := by
      rw [htq]
      exact (hxq.pow_left _).isNilpotent_mul_right (isNilpotent_pow_pos hx (by positivity))
    have hyt : Commute y t := ht_all y hyx
    have hnil_succ : IsNilpotent (newtonRootIter hm x (n + 1) - 1) := by
      have heq : newtonRootIter hm x (n + 1) - 1 = (y - 1) + y * t := by
        rw [newtonRootIter_succ]; change y * (1 + t) - 1 = (y - 1) + y * t; noncomm_ring
      rw [heq]
      have hyt_nil : IsNilpotent (y * t) := hyt.isNilpotent_mul_left ht_nil
      have hc : Commute (y - 1) (y * t) :=
        Commute.sub_left (Commute.mul_right (Commute.refl y) hyt) (Commute.one_left _)
      exact hc.isNilpotent_add hnil_n hyt_nil
    rcases one_add_pow_eq_linear_add_sq_mul m t with ⟨P, hPcomm, hP⟩
    have h1mt : 1 + (m : R) * t = (1 + x) * (Ring.inverse y) ^ m := by
      have hmt : (m : R) * t = (1 + x) * (Ring.inverse y) ^ m - 1 := by
        calc
          (m : R) * t = (m : R) * (invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1)) := rfl
          _ = ((m : R) * invNat hm) * ((1 + x) * (Ring.inverse y) ^ m - 1) := by rw [mul_assoc]
          _ = (1 + x) * (Ring.inverse y) ^ m - 1 := by rw [natCast_mul_invNat, one_mul]
      rw [hmt, add_sub_cancel]
    have hy_pow_succ : newtonRootIter hm x (n + 1) ^ m - (1 + x) = y ^ m * (t ^ 2 * P) := by
      rw [newtonRootIter_succ, (Commute.add_right (Commute.one_right y) hyt).mul_pow, hP, h1mt,
        mul_add]
      have hcomm_ym : Commute (y ^ m) (1 + x) :=
        Commute.add_right (Commute.one_right _) (hyx.pow_left m)
      have hmain : y ^ m * ((1 + x) * (Ring.inverse y) ^ m) = 1 + x := by
        rw [← mul_assoc, hcomm_ym.eq, mul_assoc, hpow_mul_inv, mul_one]
      rw [hmain, add_sub_cancel_left]
    have htsq : t ^ 2 = x ^ (2 ^ (n + 1)) * q ^ 2 := by
      rw [htq, (hxq.pow_left _).mul_pow, ← pow_mul, ← pow_succ]
    have hxP : Commute x P := hPcomm x (ht_all x (Commute.refl x))
    have herr_succ : ∃ r' : R, Commute x r' ∧
        newtonRootIter hm x (n + 1) ^ m - (1 + x) = x ^ (2 ^ (n + 1)) * r' := by
      refine ⟨y ^ m * q ^ 2 * P, ?_, ?_⟩
      · exact Commute.mul_right
          (Commute.mul_right ((hyx.symm).pow_right m) (hxq.pow_right 2)) hxP
      · rw [hy_pow_succ, htsq]
        have hcym : Commute (y ^ m) (x ^ (2 ^ (n + 1))) := (hyx.pow_left m).pow_right _
        calc
          y ^ m * (x ^ (2 ^ (n + 1)) * q ^ 2 * P)
              = (y ^ m * x ^ (2 ^ (n + 1))) * q ^ 2 * P := by simp only [mul_assoc]
          _ = (x ^ (2 ^ (n + 1)) * y ^ m) * q ^ 2 * P := by rw [hcym.eq]
          _ = x ^ (2 ^ (n + 1)) * (y ^ m * q ^ 2 * P) := by simp only [mul_assoc]
    exact ⟨hcomm_succ, hnil_succ, herr_succ⟩

/-- Once `newtonRootIter hm x n ^ m = 1 + x`, the Newton iteration stabilizes permanently. -/
theorem newtonRootIter_succ_of_pow_eq {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x)
    {n : ℕ} (hpow : newtonRootIter hm x n ^ m = 1 + x) :
    newtonRootIter hm x (n + 1) = newtonRootIter hm x n := by
  set y := newtonRootIter hm x n
  have hnil : IsNilpotent (y - 1) := (newtonRootIter_invariant hm hx n).2.1
  have hy_unit : IsUnit y := by simpa using hnil.isUnit_one_add
  have hcomm_y_inv : Commute y (Ring.inverse y) := by
    rw [Commute, SemiconjBy, Ring.mul_inverse_cancel y hy_unit, Ring.inverse_mul_cancel y hy_unit]
  have hpow_mul_inv : y ^ m * (Ring.inverse y) ^ m = 1 := by
    rw [← hcomm_y_inv.mul_pow, Ring.mul_inverse_cancel y hy_unit, one_pow]
  rw [newtonRootIter_succ]
  change y * (1 + invNat hm * ((1 + x) * (Ring.inverse y) ^ m - 1)) = y
  rw [← hpow, hpow_mul_inv, sub_self, mul_zero, add_zero, mul_one]

/-- The canonical `m`-th root of `1 + x` for a nilpotent element `x` in any ring `R` where `m` is
a unit, constructed via quadratically convergent Newton iteration. -/
def nilRoot {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) : R :=
  newtonRootIter hm x (Classical.choose hx)

/-- `nilRoot hm hx` equals `newtonRootIter hm x n` whenever `x ^ N = 0` and `N ≤ 2 ^ n`. -/
theorem nilRoot_eq_newtonRootIter {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x)
    {N n : ℕ} (hxN : x ^ N = 0) (hN : N ≤ 2 ^ n) :
    nilRoot hm hx = newtonRootIter hm x n := by
  have hpow_of : ∀ k, N ≤ 2 ^ k → newtonRootIter hm x k ^ m = 1 + x := by
    intro k hk
    rcases (newtonRootIter_invariant hm hx k).2.2 with ⟨r, _, hdiff⟩
    rw [pow_eq_zero_of_le hk hxN, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  have hstab : ∀ a b, N ≤ 2 ^ a → a ≤ b →
      newtonRootIter hm x b = newtonRootIter hm x a := by
    intro a b ha hab
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      rw [ha0]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hb : N ≤ 2 ^ b := le_trans ha (Nat.pow_le_pow_right (by omega) hab')
        rw [newtonRootIter_succ_of_pow_eq hm hx (hpow_of b hb), ih hab']
  set M := Classical.choose hx
  have hxM : x ^ M = 0 := Classical.choose_spec hx
  have hpowM : newtonRootIter hm x M ^ m = 1 + x := by
    rcases (newtonRootIter_invariant hm hx M).2.2 with ⟨r, _, hdiff⟩
    have hMle : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
    rw [pow_eq_zero_of_le hMle hxM, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  have hstabM : ∀ b, M ≤ b → newtonRootIter hm x b = newtonRootIter hm x M := by
    intro b hMb
    induction b with
    | zero =>
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMb
      rw [hM0]
    | succ b ih =>
      rcases eq_or_lt_of_le hMb with hEq | hlt
      · rw [hEq]
      · have hMb' : M ≤ b := Nat.lt_succ_iff.mp hlt
        have hpow_b : newtonRootIter hm x b ^ m = 1 + x := by rw [ih hMb', hpowM]
        rw [newtonRootIter_succ_of_pow_eq hm hx hpow_b, ih hMb']
  unfold nilRoot
  have h1 := hstabM (max M n) (le_max_left M n)
  have h2 := hstab n (max M n) hN (le_max_right M n)
  exact h1.symm.trans h2

/-- `(nilRoot hm hx) ^ m = 1 + x`. -/
theorem nilRoot_pow {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) :
    (nilRoot hm hx) ^ m = 1 + x := by
  unfold nilRoot
  set M := Classical.choose hx
  have hxM : x ^ M = 0 := Classical.choose_spec hx
  rcases (newtonRootIter_invariant hm hx M).2.2 with ⟨r, _, hdiff⟩
  have hMle : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
  rw [pow_eq_zero_of_le hMle hxM, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

theorem nilRoot_sub_one_isNilpotent {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) :
    IsNilpotent (nilRoot hm hx - 1) :=
  (newtonRootIter_invariant hm hx (Classical.choose hx)).2.1

theorem nilRoot_isUnit {m : ℕ} (hm : IsUnit (m : R)) {x : R} (hx : IsNilpotent x) :
    IsUnit (nilRoot hm hx) := by
  simpa using (nilRoot_sub_one_isNilpotent hm hx).isUnit_one_add

theorem commute_nilRoot_of_commute {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute y x) : Commute y (nilRoot hm hx) :=
  (newtonRootIter_invariant hm hx (Classical.choose hx)).1 y hxy

theorem nilRoot_commute_of_commute {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hx : IsNilpotent x)
    (hxy : Commute x y) : Commute (nilRoot hm hx) y :=
  (commute_nilRoot_of_commute hm hx hxy.symm).symm

/-- Helper: if `y - 1` is nilpotent, then `y ^ k - 1` is nilpotent for every `k : ℕ`. -/
private theorem isNilpotent_pow_sub_one {y : R} (hy : IsNilpotent (y - 1)) (k : ℕ) :
    IsNilpotent (y ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : y ^ (k + 1) - 1 = (y ^ k - 1) + (y - 1) + (y ^ k - 1) * (y - 1) := by
      rw [pow_succ]; noncomm_ring
    rw [heq]
    have hc : Commute (y ^ k - 1) (y - 1) :=
      Commute.sub_right
        (Commute.sub_left ((Commute.refl y).pow_left k) (Commute.one_left y))
        (Commute.one_right _)
    exact isNilpotent_add_add_mul hc ih hy

/-- Uniqueness of the unipotent `m`-th root of `1 + x`: if `y ^ m = 1 + x`, `Commute y x`,
and `IsNilpotent (y - 1)`, then `y = nilRoot hm hx`. -/
theorem eq_nilRoot_of_pow_eq {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hx : IsNilpotent x)
    (hy : y ^ m = 1 + x) (hcomm : Commute y x) (hynil : IsNilpotent (y - 1)) :
    y = nilRoot hm hx := by
  set z := nilRoot hm hx
  have hyz : Commute y z := commute_nilRoot_of_commute hm hx hcomm
  have hprod : (y - z) * (∑ k ∈ Finset.range m, y ^ k * z ^ (m - 1 - k)) = 0 := by
    rw [hyz.mul_geom_sum₂ m, hy, nilRoot_pow, sub_self]
  set S := ∑ k ∈ Finset.range m, y ^ k * z ^ (m - 1 - k)
  have hS_sub : S - (m : R) = ∑ k ∈ Finset.range m, (y ^ k * z ^ (m - 1 - k) - 1) := by
    simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hterm_nil : ∀ k : ℕ, IsNilpotent (y ^ k * z ^ (m - 1 - k) - 1) := by
    intro k
    have heq : y ^ k * z ^ (m - 1 - k) - 1 =
        (y ^ k - 1) + (z ^ (m - 1 - k) - 1) + (y ^ k - 1) * (z ^ (m - 1 - k) - 1) := by
      noncomm_ring
    rw [heq]
    have hc : Commute (y ^ k - 1) (z ^ (m - 1 - k) - 1) :=
      Commute.sub_right
        (Commute.sub_left ((hyz.pow_left k).pow_right _) (Commute.one_left _))
        (Commute.one_right _)
    exact isNilpotent_add_add_mul hc (isNilpotent_pow_sub_one hynil k)
      (isNilpotent_pow_sub_one (nilRoot_sub_one_isNilpotent hm hx) (m - 1 - k))
  have hterm_comm : ∀ i j : ℕ,
      Commute (y ^ i * z ^ (m - 1 - i) - 1) (y ^ j * z ^ (m - 1 - j) - 1) := by
    intro i j
    refine Commute.sub_right (Commute.sub_left ?_ (Commute.one_left _)) (Commute.one_right _)
    refine Commute.mul_left ?_ ?_
    · exact Commute.mul_right ((Commute.refl y).pow_left i |>.pow_right j)
        ((hyz.pow_left i).pow_right _)
    · exact Commute.mul_right ((hyz.symm.pow_left _).pow_right j)
        ((Commute.refl z).pow_left _ |>.pow_right _)
  have hS_nil : IsNilpotent (S - (m : R)) := by
    rw [hS_sub]
    have hsum_nil : ∀ s : Finset ℕ, IsNilpotent (∑ k ∈ s, (y ^ k * z ^ (m - 1 - k) - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hc : Commute (y ^ a * z ^ (m - 1 - a) - 1)
            (∑ k ∈ s, (y ^ k * z ^ (m - 1 - k) - 1)) :=
          Commute.sum_right _ _ _ fun k _ => hterm_comm a k
        exact hc.isNilpotent_add (hterm_nil a) ih
    exact hsum_nil (Finset.range m)
  have hS_unit : IsUnit S := by
    have heq : S = (m : R) + (S - (m : R)) := by abel
    rw [heq]
    exact hS_nil.isUnit_add_left_of_commute hm (Nat.commute_cast (S - (m : R)) m)
  exact sub_eq_zero.mp (hS_unit.mul_left_eq_zero.mp hprod)

/-- For `m = 2`, `nilRoot` coincides with the Catalan-binomial `nilSqrt`. -/
theorem nilRoot_two_eq_nilSqrt (h2 : IsUnit (2 : R)) {x : R} (hx : IsNilpotent x) :
    nilRoot h2 hx = nilSqrt h2 hx := by
  symm
  exact eq_nilRoot_of_pow_eq h2 hx (nilSqrt_sq h2 hx) (nilSqrt_commute_self h2 hx)
    (nilSqrt_sub_one_isNilpotent h2 hx)

/-- Multiplicativity of `nilRoot` for commuting nilpotent elements. -/
theorem nilRoot_mul_nilRoot {m : ℕ} (hm : IsUnit (m : R)) {x y : R} (hxy : Commute x y)
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilRoot hm hx * nilRoot hm hy = nilRoot hm (isNilpotent_add_add_mul hxy hx hy) := by
  set sx := nilRoot hm hx
  set sy := nilRoot hm hy
  have hsxy : Commute sx sy :=
    commute_nilRoot_of_commute hm hy (nilRoot_commute_of_commute hm hx hxy)
  have hpow : (sx * sy) ^ m = 1 + (x + y + x * y) := by
    rw [hsxy.mul_pow, nilRoot_pow, nilRoot_pow]
    noncomm_ring
  have hcomm : Commute (sx * sy) (x + y + x * y) := by
    have h1 : Commute (sx * sy) x :=
      Commute.mul_left (nilRoot_commute_of_commute hm hx (Commute.refl x))
        (nilRoot_commute_of_commute hm hy hxy.symm)
    have h2 : Commute (sx * sy) y :=
      Commute.mul_left (nilRoot_commute_of_commute hm hx hxy)
        (nilRoot_commute_of_commute hm hy (Commute.refl y))
    exact Commute.add_right (Commute.add_right h1 h2) (Commute.mul_right h1 h2)
  have hnil : IsNilpotent (sx * sy - 1) := by
    have heq : sx * sy - 1 = (sx - 1) + (sy - 1) + (sx - 1) * (sy - 1) := by noncomm_ring
    rw [heq]
    have hc : Commute (sx - 1) (sy - 1) :=
      Commute.sub_right (Commute.sub_left hsxy (Commute.one_left sy)) (Commute.one_right _)
    exact isNilpotent_add_add_mul hc (nilRoot_sub_one_isNilpotent hm hx)
      (nilRoot_sub_one_isNilpotent hm hy)
  exact eq_nilRoot_of_pow_eq hm (isNilpotent_add_add_mul hxy hx hy) hpow hcomm hnil

/-- Functoriality of `nilRoot` under ring homomorphisms. -/
theorem map_nilRoot (f : R →+* S) {m : ℕ} (hm : IsUnit (m : R)) (hm' : IsUnit (m : S))
    {x : R} (hx : IsNilpotent x) :
    f (nilRoot hm hx) = nilRoot hm' (hx.map f) := by
  refine eq_nilRoot_of_pow_eq hm' (hx.map f) ?_ ?_ ?_
  · rw [← map_pow, nilRoot_pow, map_add, map_one]
  · exact (nilRoot_commute_of_commute hm hx (Commute.refl x)).map f
  · have h := (nilRoot_sub_one_isNilpotent hm hx).map f
    simpa [map_sub, map_one] using h

/-- General `m`-th root perturbation theorem: given a unit `a` and a commuting nilpotent
perturbation `ε` in a ring where `m` is a unit, there exists a UNIQUE `b` commuting with `a` and
`ε` such that `b ^ m = a ^ m + ε` and `IsNilpotent (b - a)`. -/
theorem existsUnique_root_perturbation {m : ℕ} (hm : IsUnit (m : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hcomm : Commute a ε) :
    ∃! b : R, Commute b a ∧ Commute b ε ∧ b ^ m = a ^ m + ε ∧ IsNilpotent (b - a) := by
  set aInv : R := ↑ha.unit⁻¹
  have haInv_a : aInv * a = 1 := ha.val_inv_mul
  have ha_aInv : a * aInv = 1 := ha.mul_val_inv
  have ha_aInv_comm : Commute a aInv := commute_self_unit_inv ha
  have haInv_ε : Commute aInv ε :=
    (show Commute (ha.unit : R) ε by simpa [IsUnit.unit_spec] using hcomm).units_inv_left
  have hx : IsNilpotent (aInv ^ m * ε) := (haInv_ε.pow_left m).isNilpotent_mul_left hε
  set s := nilRoot hm hx
  have hax : Commute a (aInv ^ m * ε) := Commute.mul_right (ha_aInv_comm.pow_right m) hcomm
  have hex : Commute ε (aInv ^ m * ε) :=
    Commute.mul_right (haInv_ε.symm.pow_right m) (Commute.refl ε)
  have has : Commute a s := commute_nilRoot_of_commute hm hx hax
  have hes : Commute ε s := commute_nilRoot_of_commute hm hx hex
  refine ⟨a * s, ⟨Commute.mul_left (Commute.refl a) has.symm,
    Commute.mul_left hcomm hes.symm, ?_, ?_⟩, ?_⟩
  · rw [has.mul_pow, nilRoot_pow, mul_add, mul_one, ← mul_assoc, ← ha_aInv_comm.mul_pow,
      ha_aInv, one_pow, one_mul]
  · have heq : a * s - a = a * (s - 1) := by rw [mul_sub, mul_one]
    rw [heq]
    exact (Commute.sub_right has (Commute.one_right a)).isNilpotent_mul_left
      (nilRoot_sub_one_isNilpotent hm hx)
  · rintro b ⟨hba, hbε, hbpow, hbnil⟩
    have hbaInv : Commute b aInv :=
      (show Commute (ha.unit : R) b by simpa [IsUnit.unit_spec] using hba.symm).units_inv_left.symm
    set y := aInv * b
    have hy_pow : y ^ m = 1 + aInv ^ m * ε := by
      rw [hbaInv.symm.mul_pow, hbpow, mul_add, ← ha_aInv_comm.symm.mul_pow, haInv_a, one_pow]
    have hy_comm : Commute y (aInv ^ m * ε) := by
      have h1 : Commute y aInv := Commute.mul_left (Commute.refl aInv) hbaInv
      have h2' : Commute y ε := Commute.mul_left haInv_ε hbε
      exact Commute.mul_right (h1.pow_right m) h2'
    have hy_nil : IsNilpotent (y - 1) := by
      have heq : y - 1 = aInv * (b - a) := by rw [mul_sub, haInv_a]
      rw [heq]
      exact (Commute.sub_right hbaInv.symm ha_aInv_comm.symm).isNilpotent_mul_left hbnil
    have hy_eq : aInv * b = s := eq_nilRoot_of_pow_eq hm hx hy_pow hy_comm hy_nil
    calc
      b = a * (aInv * b) := by rw [← mul_assoc, ha_aInv, one_mul]
      _ = a * s := by rw [hy_eq]

end PerturbationAndRoots

/-! ### Section 4: Quadratic CRT splitting and general monic quadratic splitting -/

section QuadraticCRT

variable {R : Type*} [CommRing R]

/-- Helper: evaluating `Ideal.Quotient.liftₐ` on a quotient class `Ideal.Quotient.mk I p`. -/
private theorem liftₐ_mk {A : Type*} [CommRing A] [Algebra R A]
    (I : Ideal R[X]) (f : R[X] →ₐ[R] A) (hI : ∀ a ∈ I, f a = 0) (p : R[X]) :
    Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I p) = f p :=
  AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I f hI) p

/-- Helper: `R`-algebra homomorphisms out of `R[X] ⧸ I` are determined on `mk X`. -/
private theorem quotient_algHom_ext {A : Type*} [CommRing A] [Algebra R A]
    (I : Ideal R[X]) {f g : R[X] ⧸ I →ₐ[R] A}
    (hX : f (Ideal.Quotient.mk I Polynomial.X) = g (Ideal.Quotient.mk I Polynomial.X)) :
    f = g := by
  have hcomp : f.comp (Ideal.Quotient.mkₐ R I) = g.comp (Ideal.Quotient.mkₐ R I) := by
    apply Polynomial.algHom_ext
    simpa [Ideal.Quotient.mkₐ_eq_mk] using hX
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun hcomp p

/-- The quotient algebra `R[X] ⧸ Ideal.span {X ^ 2 - C u}`. -/
abbrev QuadQuot (u : R) : Type _ :=
  R[X] ⧸ Ideal.span {(Polynomial.X ^ 2 - Polynomial.C u : R[X])}

/-- The canonical generator `[X]` in `QuadQuot u`. -/
def quadX (u : R) : QuadQuot u :=
  Ideal.Quotient.mk _ Polynomial.X

theorem quadX_sq (u : R) : (quadX u) ^ 2 = algebraMap R (QuadQuot u) u := by
  have hmem : (Polynomial.X ^ 2 - Polynomial.C u : R[X]) ∈
      Ideal.span {(Polynomial.X ^ 2 - Polynomial.C u : R[X])} :=
    Ideal.subset_span (Set.mem_singleton _)
  have hzero : Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 - Polynomial.C u : R[X])})
      (Polynomial.X ^ 2 - Polynomial.C u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow] at hzero
  exact sub_eq_zero.mp hzero

/-- The positive orthogonal idempotent `e₊ = (1 + b⁻¹ * [X]) / 2` in `QuadQuot u`, where `b ^ 2 = u`
and `b` is a unit. -/
def quadIdempPlus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) : QuadQuot u :=
  algebraMap R (QuadQuot u) (invTwo h2) *
    (1 + algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u)

/-- The negative orthogonal idempotent `e₋ = (1 - b⁻¹ * [X]) / 2` in `QuadQuot u`, where `b ^ 2 = u`
and `b` is a unit. -/
def quadIdempMinus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) : QuadQuot u :=
  algebraMap R (QuadQuot u) (invTwo h2) *
    (1 - algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u)

private theorem quad_inv_mul_X_sq {u b : R} (hb : IsUnit b) (hbu : b ^ 2 = u) :
    (algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u) ^ 2 = 1 := by
  rw [mul_pow, quadX_sq, ← map_pow, ← map_mul, ← hbu, ← mul_pow, hb.val_inv_mul, one_pow, map_one]

theorem quadIdempPlus_add_minus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) :
    quadIdempPlus h2 (u := u) hb + quadIdempMinus h2 (u := u) hb = 1 := by
  unfold quadIdempPlus quadIdempMinus
  set w := algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u
  calc
    algebraMap R (QuadQuot u) (invTwo h2) * (1 + w) +
        algebraMap R (QuadQuot u) (invTwo h2) * (1 - w)
        = algebraMap R (QuadQuot u) (invTwo h2) * 2 := by ring
    _ = algebraMap R (QuadQuot u) (invTwo h2 * 2) := by rw [map_mul, map_ofNat]
    _ = 1 := by rw [invTwo_mul_two, map_one]

theorem quadIdempPlus_sub_minus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) :
    quadIdempPlus h2 (u := u) hb - quadIdempMinus h2 (u := u) hb =
      algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u := by
  unfold quadIdempPlus quadIdempMinus
  set w := algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u
  calc
    algebraMap R (QuadQuot u) (invTwo h2) * (1 + w) -
        algebraMap R (QuadQuot u) (invTwo h2) * (1 - w)
        = (algebraMap R (QuadQuot u) (invTwo h2) * 2) * w := by ring
    _ = algebraMap R (QuadQuot u) (invTwo h2 * 2) * w := by rw [map_mul, map_ofNat]
    _ = w := by rw [invTwo_mul_two, map_one, one_mul]

theorem quadIdempPlus_mul_minus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) :
    quadIdempPlus h2 (u := u) hb * quadIdempMinus h2 (u := u) hb = 0 := by
  unfold quadIdempPlus quadIdempMinus
  set w := algebraMap R (QuadQuot u) (↑hb.unit⁻¹ : R) * quadX u
  have hw : w ^ 2 = 1 := quad_inv_mul_X_sq hb hbu
  calc
    algebraMap R (QuadQuot u) (invTwo h2) * (1 + w) *
        (algebraMap R (QuadQuot u) (invTwo h2) * (1 - w))
        = (algebraMap R (QuadQuot u) (invTwo h2)) ^ 2 * (1 - w ^ 2) := by ring
    _ = 0 := by rw [hw, sub_self, mul_zero]

theorem quadIdempMinus_mul_plus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) :
    quadIdempMinus h2 (u := u) hb * quadIdempPlus h2 (u := u) hb = 0 := by
  rw [mul_comm]
  exact quadIdempPlus_mul_minus h2 hb hbu

theorem quadIdempPlus_mul_self (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) :
    quadIdempPlus h2 (u := u) hb * quadIdempPlus h2 (u := u) hb =
      quadIdempPlus h2 (u := u) hb := by
  calc
    quadIdempPlus h2 hb * quadIdempPlus h2 hb
        = quadIdempPlus h2 hb * (quadIdempPlus h2 hb + quadIdempMinus h2 hb) -
            quadIdempPlus h2 hb * quadIdempMinus h2 hb := by ring
    _ = quadIdempPlus h2 hb := by
      rw [quadIdempPlus_add_minus, mul_one, quadIdempPlus_mul_minus h2 hb hbu, sub_zero]

theorem quadIdempMinus_mul_self (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) :
    quadIdempMinus h2 (u := u) hb * quadIdempMinus h2 (u := u) hb =
      quadIdempMinus h2 (u := u) hb := by
  calc
    quadIdempMinus h2 hb * quadIdempMinus h2 hb
        = quadIdempMinus h2 hb * (quadIdempPlus h2 hb + quadIdempMinus h2 hb) -
            quadIdempMinus h2 hb * quadIdempPlus h2 hb := by ring
    _ = quadIdempMinus h2 hb := by
      rw [quadIdempPlus_add_minus, mul_one, quadIdempMinus_mul_plus h2 hb hbu, sub_zero]

theorem isIdempotentElem_quadIdempPlus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) : IsIdempotentElem (quadIdempPlus h2 (u := u) hb) :=
  quadIdempPlus_mul_self h2 hb hbu

theorem isIdempotentElem_quadIdempMinus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) : IsIdempotentElem (quadIdempMinus h2 (u := u) hb) :=
  quadIdempMinus_mul_self h2 hb hbu

/-- Forward `R`-algebra homomorphism `QuadQuot u →ₐ[R] R × R` sending `[X] ↦ (b, -b)`. -/
def unitSquareCRTToFun {u b : R} (hbu : b ^ 2 = u) : QuadQuot u →ₐ[R] R × R :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X ^ 2 - Polynomial.C u : R[X])})
    (Polynomial.aeval (b, -b))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      have h0 : ((b, -b) : R × R) ^ 2 - algebraMap R (R × R) u = 0 := by
        ext <;> simp [hbu]
      rw [h0, zero_mul])

theorem unitSquareCRTToFun_quadX {u b : R} (hbu : b ^ 2 = u) :
    unitSquareCRTToFun hbu (quadX u) = (b, -b) :=
  (liftₐ_mk _ _ _ Polynomial.X).trans (Polynomial.aeval_X _)

/-- Inverse `R`-algebra homomorphism `R × R →ₐ[R] QuadQuot u` built from the orthogonal
idempotents `e₊, e₋`. -/
def unitSquareCRTInvFun (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) (hbu : b ^ 2 = u) :
    R × R →ₐ[R] QuadQuot u where
  toFun p := algebraMap R (QuadQuot u) p.1 * quadIdempPlus h2 hb +
    algebraMap R (QuadQuot u) p.2 * quadIdempMinus h2 hb
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, map_one, one_mul]
    exact quadIdempPlus_add_minus h2 hb
  map_mul' p q := by
    set ep := quadIdempPlus h2 (u := u) hb
    set em := quadIdempMinus h2 (u := u) hb
    have hpp : ep * ep = ep := quadIdempPlus_mul_self h2 hb hbu
    have hmm : em * em = em := quadIdempMinus_mul_self h2 hb hbu
    have hpm : ep * em = 0 := quadIdempPlus_mul_minus h2 hb hbu
    have hmp : em * ep = 0 := quadIdempMinus_mul_plus h2 hb hbu
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc
      algebraMap R (QuadQuot u) p.1 * algebraMap R (QuadQuot u) q.1 * ep +
          algebraMap R (QuadQuot u) p.2 * algebraMap R (QuadQuot u) q.2 * em
          = algebraMap R (QuadQuot u) p.1 * algebraMap R (QuadQuot u) q.1 * (ep * ep) +
              algebraMap R (QuadQuot u) p.1 * algebraMap R (QuadQuot u) q.2 * (ep * em) +
              algebraMap R (QuadQuot u) p.2 * algebraMap R (QuadQuot u) q.1 * (em * ep) +
              algebraMap R (QuadQuot u) p.2 * algebraMap R (QuadQuot u) q.2 * (em * em) := by
            rw [hpp, hmm, hpm, hmp]; ring
      _ = (algebraMap R (QuadQuot u) p.1 * ep + algebraMap R (QuadQuot u) p.2 * em) *
            (algebraMap R (QuadQuot u) q.1 * ep + algebraMap R (QuadQuot u) q.2 * em) := by
          ring
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  commutes' r := by
    change algebraMap R (QuadQuot u) r * quadIdempPlus h2 hb +
        algebraMap R (QuadQuot u) r * quadIdempMinus h2 hb = algebraMap R (QuadQuot u) r
    rw [← mul_add, quadIdempPlus_add_minus, mul_one]

/-- Explicit CRT algebra equivalence `R[X] ⧸ (X ^ 2 - C u) ≃ₐ[R] R × R` given any unit `b`
with `b ^ 2 = u`. -/
def unitSquareCRTSplit (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) (hbu : b ^ 2 = u) :
    QuadQuot u ≃ₐ[R] R × R :=
  AlgEquiv.ofAlgHom (unitSquareCRTToFun hbu) (unitSquareCRTInvFun h2 hb hbu)
    (by
      ext1 p
      simp only [AlgHom.comp_apply, AlgHom.id_apply, unitSquareCRTInvFun, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul,
        AlgHom.commutes]
      have hep : unitSquareCRTToFun hbu (quadIdempPlus h2 (u := u) hb) = (1, 0) := by
        unfold quadIdempPlus
        rw [map_mul, map_add, map_one, map_mul, AlgHom.commutes, AlgHom.commutes,
          unitSquareCRTToFun_quadX]
        ext
        · change invTwo h2 * (1 + (↑hb.unit⁻¹ : R) * b) = 1
          rw [hb.val_inv_mul, one_add_one_eq_two, invTwo_mul_two]
        · change invTwo h2 * (1 + (↑hb.unit⁻¹ : R) * -b) = 0
          rw [mul_neg, hb.val_inv_mul, add_neg_cancel, mul_zero]
      have hem : unitSquareCRTToFun hbu (quadIdempMinus h2 (u := u) hb) = (0, 1) := by
        unfold quadIdempMinus
        rw [map_mul, map_sub, map_one, map_mul, AlgHom.commutes, AlgHom.commutes,
          unitSquareCRTToFun_quadX]
        ext
        · change invTwo h2 * (1 - (↑hb.unit⁻¹ : R) * b) = 0
          rw [hb.val_inv_mul, sub_self, mul_zero]
        · change invTwo h2 * (1 - (↑hb.unit⁻¹ : R) * -b) = 1
          rw [mul_neg, sub_neg_eq_add, hb.val_inv_mul, one_add_one_eq_two, invTwo_mul_two]
      rw [hep, hem]
      ext <;> simp)
    (by
      apply quotient_algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change unitSquareCRTInvFun h2 hb hbu (unitSquareCRTToFun hbu (quadX u)) = quadX u
      rw [unitSquareCRTToFun_quadX]
      change algebraMap R (QuadQuot u) b * quadIdempPlus h2 hb +
          algebraMap R (QuadQuot u) (-b) * quadIdempMinus h2 hb = quadX u
      rw [map_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, quadIdempPlus_sub_minus,
        ← mul_assoc, ← map_mul, hb.mul_val_inv, map_one, one_mul])

/-- The canonical CRT algebra equivalence
`R[X] ⧸ Ideal.span {X ^ 2 - C (a ^ 2 + ε)} ≃ₐ[R] R × R` sending `[X] ↦ (b, -b)` where
`b = a * nilSqrt h2 (a⁻² * ε)`. -/
def quadraticCRTSplit (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a) (hε : IsNilpotent ε) :
    QuadQuot (a ^ 2 + ε) ≃ₐ[R] R × R :=
  unitSquareCRTSplit h2 (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε))
    (nilSqrtPerturb_sq h2 ha hε (Commute.all a ε))

theorem quadraticCRTSplit_mk_X (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) :
    quadraticCRTSplit h2 ha hε (quadX (a ^ 2 + ε)) =
      (nilSqrtPerturb h2 ha hε (Commute.all a ε),
        -nilSqrtPerturb h2 ha hε (Commute.all a ε)) :=
  unitSquareCRTToFun_quadX (nilSqrtPerturb_sq h2 ha hε (Commute.all a ε))

theorem unitSquareCRTSplit_ePlus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) :
    unitSquareCRTSplit h2 hb hbu (quadIdempPlus h2 (u := u) hb) = (1, 0) := by
  unfold quadIdempPlus
  rw [map_mul, map_add, map_one, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
  change (invTwo h2, invTwo h2) *
    ((1, 1) + ((↑hb.unit⁻¹ : R), (↑hb.unit⁻¹ : R)) * unitSquareCRTToFun hbu (quadX u)) = (1, 0)
  rw [unitSquareCRTToFun_quadX]
  ext
  · change invTwo h2 * (1 + (↑hb.unit⁻¹ : R) * b) = 1
    rw [hb.val_inv_mul, one_add_one_eq_two, invTwo_mul_two]
  · change invTwo h2 * (1 + (↑hb.unit⁻¹ : R) * -b) = 0
    rw [mul_neg, hb.val_inv_mul, add_neg_cancel, mul_zero]

theorem unitSquareCRTSplit_eMinus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) :
    unitSquareCRTSplit h2 hb hbu (quadIdempMinus h2 (u := u) hb) = (0, 1) := by
  unfold quadIdempMinus
  rw [map_mul, map_sub, map_one, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
  change (invTwo h2, invTwo h2) *
    ((1, 1) - ((↑hb.unit⁻¹ : R), (↑hb.unit⁻¹ : R)) * unitSquareCRTToFun hbu (quadX u)) = (0, 1)
  rw [unitSquareCRTToFun_quadX]
  ext
  · change invTwo h2 * (1 - (↑hb.unit⁻¹ : R) * b) = 0
    rw [hb.val_inv_mul, sub_self, mul_zero]
  · change invTwo h2 * (1 - (↑hb.unit⁻¹ : R) * -b) = 1
    rw [mul_neg, sub_neg_eq_add, hb.val_inv_mul, one_add_one_eq_two, invTwo_mul_two]

theorem quadraticCRTSplit_ePlus (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) :
    quadraticCRTSplit h2 ha hε
        (quadIdempPlus h2 (u := a ^ 2 + ε) (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε))) =
      (1, 0) :=
  unitSquareCRTSplit_ePlus h2 (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε))
    (nilSqrtPerturb_sq h2 ha hε (Commute.all a ε))

theorem quadraticCRTSplit_eMinus (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) :
    quadraticCRTSplit h2 ha hε
        (quadIdempMinus h2 (u := a ^ 2 + ε) (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε))) =
      (0, 1) :=
  unitSquareCRTSplit_eMinus h2 (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε))
    (nilSqrtPerturb_sq h2 ha hε (Commute.all a ε))

/-- Explicit inverse formula for `quadraticCRTSplit` in terms of the orthogonal idempotents. -/
theorem quadraticCRTSplit_symm_apply (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (p : R × R) :
    (quadraticCRTSplit h2 ha hε).symm p =
      algebraMap R (QuadQuot (a ^ 2 + ε)) p.1 *
          quadIdempPlus h2 (u := a ^ 2 + ε) (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)) +
        algebraMap R (QuadQuot (a ^ 2 + ε)) p.2 *
          quadIdempMinus h2 (u := a ^ 2 + ε) (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)) :=
  rfl

/-- Explicit inverse formula for `quadraticCRTSplit` in the `{1, [X]}` basis. -/
theorem quadraticCRTSplit_symm_eq_linear (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (p : R × R) :
    (quadraticCRTSplit h2 ha hε).symm p =
      algebraMap R (QuadQuot (a ^ 2 + ε)) (invTwo h2 * (p.1 + p.2)) +
        algebraMap R (QuadQuot (a ^ 2 + ε))
          (invTwo h2 * (p.1 - p.2) *
            (↑(nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)).unit⁻¹ : R)) *
          quadX (a ^ 2 + ε) := by
  rw [quadraticCRTSplit_symm_apply]
  unfold quadIdempPlus quadIdempMinus
  simp only [map_mul, map_add, map_sub]
  ring

/-! #### Involution `X ↦ -X` and factor swap -/

/-- The `R`-algebra endomorphism of `R × R` swapping the two coordinates. -/
private def prodSwapAlgHom (R : Type*) [CommRing R] : R × R →ₐ[R] R × R where
  toFun p := p.swap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The `R`-algebra endomorphism of `QuadQuot u` sending `[X] ↦ -[X]`. -/
def quadraticInvolutionHom (u : R) : QuadQuot u →ₐ[R] QuadQuot u :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X ^ 2 - Polynomial.C u : R[X])})
    (Polynomial.aeval (-quadX u))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq, quadX_sq,
        sub_self, zero_mul])

theorem quadraticInvolutionHom_quadX (u : R) :
    quadraticInvolutionHom u (quadX u) = -quadX u :=
  (liftₐ_mk _ _ _ Polynomial.X).trans (Polynomial.aeval_X _)

theorem quadraticInvolutionHom_comp_self (u : R) :
    (quadraticInvolutionHom u).comp (quadraticInvolutionHom u) = AlgHom.id R (QuadQuot u) := by
  apply quotient_algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  change quadraticInvolutionHom u (quadraticInvolutionHom u (quadX u)) = quadX u
  rw [quadraticInvolutionHom_quadX, map_neg, quadraticInvolutionHom_quadX, neg_neg]

/-- The `R`-algebra involution `X ↦ -X` on `R[X] ⧸ (X ^ 2 - C u)`. -/
def quadraticInvolution (u : R) : QuadQuot u ≃ₐ[R] QuadQuot u :=
  AlgEquiv.ofAlgHom (quadraticInvolutionHom u) (quadraticInvolutionHom u)
    (quadraticInvolutionHom_comp_self u) (quadraticInvolutionHom_comp_self u)

theorem quadraticInvolution_mk_X (u : R) :
    quadraticInvolution u (quadX u) = -quadX u :=
  quadraticInvolutionHom_quadX u

theorem quadraticInvolution_involutive (u : R) (z : QuadQuot u) :
    quadraticInvolution u (quadraticInvolution u z) = z :=
  AlgHom.congr_fun (quadraticInvolutionHom_comp_self u) z

theorem quadraticInvolution_ePlus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) :
    quadraticInvolution u (quadIdempPlus h2 (u := u) hb) = quadIdempMinus h2 (u := u) hb := by
  unfold quadIdempPlus quadIdempMinus
  rw [map_mul, map_add, map_one, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    quadraticInvolution_mk_X, mul_neg, ← sub_eq_add_neg]

theorem quadraticInvolution_eMinus (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b) :
    quadraticInvolution u (quadIdempMinus h2 (u := u) hb) = quadIdempPlus h2 (u := u) hb := by
  unfold quadIdempPlus quadIdempMinus
  rw [map_mul, map_sub, map_one, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    quadraticInvolution_mk_X, mul_neg, sub_neg_eq_add]

/-- The involution `X ↦ -X` corresponds under `unitSquareCRTSplit` to swapping the two `R`
factors. -/
theorem unitSquareCRTSplit_involution (h2 : IsUnit (2 : R)) {u b : R} (hb : IsUnit b)
    (hbu : b ^ 2 = u) (z : QuadQuot u) :
    unitSquareCRTSplit h2 hb hbu (quadraticInvolution u z) =
      (unitSquareCRTSplit h2 hb hbu z).swap := by
  have heq :
      (unitSquareCRTSplit h2 hb hbu).toAlgHom.comp (quadraticInvolution u).toAlgHom =
        (prodSwapAlgHom R).comp (unitSquareCRTSplit h2 hb hbu).toAlgHom := by
    apply quotient_algHom_ext
    simp only [AlgHom.comp_apply]
    change unitSquareCRTToFun hbu (quadraticInvolutionHom u (quadX u)) =
      (unitSquareCRTToFun hbu (quadX u)).swap
    rw [quadraticInvolutionHom_quadX, map_neg, unitSquareCRTToFun_quadX]
    ext <;> simp
  exact AlgHom.congr_fun heq z

/-- The involution `X ↦ -X` corresponds under `quadraticCRTSplit` to swapping the two `R`
factors. -/
theorem quadraticCRTSplit_involution (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (z : QuadQuot (a ^ 2 + ε)) :
    quadraticCRTSplit h2 ha hε (quadraticInvolution (a ^ 2 + ε) z) =
      (quadraticCRTSplit h2 ha hε z).swap :=
  unitSquareCRTSplit_involution h2 (nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε))
    (nilSqrtPerturb_sq h2 ha hε (Commute.all a ε)) z

/-- Trace identity: `z + σ(z)` equals the scalar `(φ z).1 + (φ z).2`. -/
theorem quadraticCRTSplit_trace (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (z : QuadQuot (a ^ 2 + ε)) :
    z + quadraticInvolution (a ^ 2 + ε) z =
      algebraMap R (QuadQuot (a ^ 2 + ε))
        ((quadraticCRTSplit h2 ha hε z).1 + (quadraticCRTSplit h2 ha hε z).2) := by
  apply (quadraticCRTSplit h2 ha hε).injective
  rw [map_add, quadraticCRTSplit_involution, AlgEquiv.commutes]
  ext <;> simp [add_comm]

/-- Norm identity: `z * σ(z)` equals the scalar `(φ z).1 * (φ z).2`. -/
theorem quadraticCRTSplit_norm (h2 : IsUnit (2 : R)) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (z : QuadQuot (a ^ 2 + ε)) :
    z * quadraticInvolution (a ^ 2 + ε) z =
      algebraMap R (QuadQuot (a ^ 2 + ε))
        ((quadraticCRTSplit h2 ha hε z).1 * (quadraticCRTSplit h2 ha hε z).2) := by
  apply (quadraticCRTSplit h2 ha hε).injective
  rw [map_mul, quadraticCRTSplit_involution, AlgEquiv.commutes]
  ext <;> simp [mul_comm]

/-! #### General monic quadratic `X ^ 2 + p X + q` with perturbed square discriminant -/

/-- The quotient algebra `R[X] ⧸ Ideal.span {X ^ 2 + C p * X + C q}`. -/
abbrev MonicQuadQuot (p q : R) : Type _ :=
  R[X] ⧸ Ideal.span {(Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q : R[X])}

/-- The canonical generator `[X]` in `MonicQuadQuot p q`. -/
def monicQuadX (p q : R) : MonicQuadQuot p q :=
  Ideal.Quotient.mk _ Polynomial.X

theorem monicQuadX_rel (p q : R) :
    (monicQuadX p q) ^ 2 + algebraMap R (MonicQuadQuot p q) p * monicQuadX p q +
      algebraMap R (MonicQuadQuot p q) q = 0 := by
  have hmem : (Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q : R[X]) ∈
      Ideal.span {(Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q : R[X])} :=
    Ideal.subset_span (Set.mem_singleton _)
  have hzero : Ideal.Quotient.mk
      (Ideal.span {(Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q : R[X])})
      (Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_add, map_add, map_pow, map_mul] at hzero
  exact hzero

/-- First root `(-p + d) / 2` of `X ^ 2 + p X + q`, where `d ^ 2 = p ^ 2 - 4 * q = a ^ 2 + ε`. -/
def monicQuadRootPlus (h2 : IsUnit (2 : R)) (p : R) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) : R :=
  invTwo h2 * (-p + nilSqrtPerturb h2 ha hε (Commute.all a ε))

/-- Second root `(-p - d) / 2` of `X ^ 2 + p X + q`, where `d ^ 2 = p ^ 2 - 4 * q = a ^ 2 + ε`. -/
def monicQuadRootMinus (h2 : IsUnit (2 : R)) (p : R) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) : R :=
  invTwo h2 * (-p - nilSqrtPerturb h2 ha hε (Commute.all a ε))

theorem monicQuadRootPlus_add_minus (h2 : IsUnit (2 : R)) (p : R) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) :
    monicQuadRootPlus h2 p ha hε + monicQuadRootMinus h2 p ha hε = -p := by
  unfold monicQuadRootPlus monicQuadRootMinus
  set d := nilSqrtPerturb h2 ha hε (Commute.all a ε)
  calc
    invTwo h2 * (-p + d) + invTwo h2 * (-p - d) = (invTwo h2 * 2) * (-p) := by ring
    _ = -p := by rw [invTwo_mul_two, one_mul]

theorem monicQuadRootPlus_sub_minus (h2 : IsUnit (2 : R)) (p : R) {a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) :
    monicQuadRootPlus h2 p ha hε - monicQuadRootMinus h2 p ha hε =
      nilSqrtPerturb h2 ha hε (Commute.all a ε) := by
  unfold monicQuadRootPlus monicQuadRootMinus
  set d := nilSqrtPerturb h2 ha hε (Commute.all a ε)
  calc
    invTwo h2 * (-p + d) - invTwo h2 * (-p - d) = (invTwo h2 * 2) * d := by ring
    _ = d := by rw [invTwo_mul_two, one_mul]

theorem monicQuadRootPlus_mul_minus (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadRootPlus h2 p ha hε * monicQuadRootMinus h2 p ha hε = q := by
  unfold monicQuadRootPlus monicQuadRootMinus
  have hd : (nilSqrtPerturb h2 ha hε (Commute.all a ε)) ^ 2 = p ^ 2 - 4 * q := by
    rw [nilSqrtPerturb_sq, hΔ]
  set d := nilSqrtPerturb h2 ha hε (Commute.all a ε)
  calc
    invTwo h2 * (-p + d) * (invTwo h2 * (-p - d))
        = (invTwo h2) ^ 2 * (p ^ 2 - d ^ 2) := by ring
    _ = (invTwo h2) ^ 2 * (p ^ 2 - (p ^ 2 - 4 * q)) := by rw [hd]
    _ = (invTwo h2 * 2) ^ 2 * q := by ring
    _ = q := by rw [invTwo_mul_two, one_pow, one_mul]

theorem monicQuadRootPlus_eval (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    (monicQuadRootPlus h2 p ha hε) ^ 2 + p * monicQuadRootPlus h2 p ha hε + q = 0 := by
  set r₁ := monicQuadRootPlus h2 p ha hε
  set r₂ := monicQuadRootMinus h2 p ha hε
  have hsum : p = -(r₁ + r₂) := by
    rw [monicQuadRootPlus_add_minus, neg_neg]
  have hprod : q = r₁ * r₂ := (monicQuadRootPlus_mul_minus h2 ha hε hΔ).symm
  rw [hsum, hprod]; ring

theorem monicQuadRootMinus_eval (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    (monicQuadRootMinus h2 p ha hε) ^ 2 + p * monicQuadRootMinus h2 p ha hε + q = 0 := by
  set r₁ := monicQuadRootPlus h2 p ha hε
  set r₂ := monicQuadRootMinus h2 p ha hε
  have hsum : p = -(r₁ + r₂) := by
    rw [monicQuadRootPlus_add_minus, neg_neg]
  have hprod : q = r₁ * r₂ := (monicQuadRootPlus_mul_minus h2 ha hε hΔ).symm
  rw [hsum, hprod]; ring

/-- Positive orthogonal idempotent `d⁻¹ * ([X] - r₋)` in `MonicQuadQuot p q`. -/
def monicQuadIdempPlus (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) : MonicQuadQuot p q :=
  algebraMap R (MonicQuadQuot p q)
      (↑(nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)).unit⁻¹ : R) *
    (monicQuadX p q - algebraMap R (MonicQuadQuot p q) (monicQuadRootMinus h2 p ha hε))

/-- Negative orthogonal idempotent `d⁻¹ * (r₊ - [X])` in `MonicQuadQuot p q`. -/
def monicQuadIdempMinus (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) : MonicQuadQuot p q :=
  algebraMap R (MonicQuadQuot p q)
      (↑(nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)).unit⁻¹ : R) *
    (algebraMap R (MonicQuadQuot p q) (monicQuadRootPlus h2 p ha hε) - monicQuadX p q)

theorem monicQuadIdempPlus_add_minus (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) :
    monicQuadIdempPlus h2 (p := p) (q := q) ha hε +
      monicQuadIdempMinus h2 (p := p) (q := q) ha hε = 1 := by
  unfold monicQuadIdempPlus monicQuadIdempMinus
  set hb := nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)
  set r₁ := monicQuadRootPlus h2 p ha hε
  set r₂ := monicQuadRootMinus h2 p ha hε
  calc
    algebraMap R _ (↑hb.unit⁻¹ : R) * (monicQuadX p q - algebraMap R _ r₂) +
        algebraMap R _ (↑hb.unit⁻¹ : R) * (algebraMap R _ r₁ - monicQuadX p q)
        = algebraMap R _ (↑hb.unit⁻¹ : R) * algebraMap R _ (r₁ - r₂) := by
          rw [map_sub]; ring
    _ = algebraMap R _ ((↑hb.unit⁻¹ : R) * nilSqrtPerturb h2 ha hε (Commute.all a ε)) := by
          rw [monicQuadRootPlus_sub_minus, ← map_mul]
    _ = 1 := by rw [hb.val_inv_mul, map_one]

theorem monicQuadIdempPlus_mul_minus (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadIdempPlus h2 (p := p) (q := q) ha hε *
      monicQuadIdempMinus h2 (p := p) (q := q) ha hε = 0 := by
  unfold monicQuadIdempPlus monicQuadIdempMinus
  set r₁ := monicQuadRootPlus h2 p ha hε
  set r₂ := monicQuadRootMinus h2 p ha hε
  have hsum : r₁ + r₂ = -p := monicQuadRootPlus_add_minus h2 p ha hε
  have hprod : r₁ * r₂ = q := monicQuadRootPlus_mul_minus h2 ha hε hΔ
  have hfac :
      (monicQuadX p q - algebraMap R _ r₂) * (algebraMap R _ r₁ - monicQuadX p q) = 0 := by
    have hrel := monicQuadX_rel p q
    calc
      (monicQuadX p q - algebraMap R _ r₂) * (algebraMap R _ r₁ - monicQuadX p q)
          = -((monicQuadX p q) ^ 2 - algebraMap R _ (r₁ + r₂) * monicQuadX p q +
              algebraMap R _ (r₁ * r₂)) := by
            rw [map_add, map_mul]; ring
      _ = -((monicQuadX p q) ^ 2 + algebraMap R _ p * monicQuadX p q + algebraMap R _ q) := by
            rw [hsum, hprod, map_neg]; ring
      _ = 0 := by rw [hrel, neg_zero]
  set dInv := algebraMap R (MonicQuadQuot p q)
    (↑(nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)).unit⁻¹ : R)
  calc
    dInv * (monicQuadX p q - algebraMap R _ r₂) * (dInv * (algebraMap R _ r₁ - monicQuadX p q))
        = dInv ^ 2 * ((monicQuadX p q - algebraMap R _ r₂) *
            (algebraMap R _ r₁ - monicQuadX p q)) := by ring
    _ = 0 := by rw [hfac, mul_zero]

theorem monicQuadIdempMinus_mul_plus (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadIdempMinus h2 (p := p) (q := q) ha hε *
      monicQuadIdempPlus h2 (p := p) (q := q) ha hε = 0 := by
  rw [mul_comm]
  exact monicQuadIdempPlus_mul_minus h2 ha hε hΔ

theorem monicQuadIdempPlus_mul_self (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadIdempPlus h2 (p := p) (q := q) ha hε *
      monicQuadIdempPlus h2 (p := p) (q := q) ha hε =
      monicQuadIdempPlus h2 (p := p) (q := q) ha hε := by
  set ep := monicQuadIdempPlus h2 (p := p) (q := q) ha hε
  set em := monicQuadIdempMinus h2 (p := p) (q := q) ha hε
  calc
    ep * ep = ep * (ep + em) - ep * em := by ring
    _ = ep := by
      rw [monicQuadIdempPlus_add_minus, mul_one, monicQuadIdempPlus_mul_minus h2 ha hε hΔ, sub_zero]

theorem monicQuadIdempMinus_mul_self (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadIdempMinus h2 (p := p) (q := q) ha hε *
      monicQuadIdempMinus h2 (p := p) (q := q) ha hε =
      monicQuadIdempMinus h2 (p := p) (q := q) ha hε := by
  set ep := monicQuadIdempPlus h2 (p := p) (q := q) ha hε
  set em := monicQuadIdempMinus h2 (p := p) (q := q) ha hε
  calc
    em * em = em * (ep + em) - em * ep := by ring
    _ = em := by
      rw [monicQuadIdempPlus_add_minus, mul_one, monicQuadIdempMinus_mul_plus h2 ha hε hΔ, sub_zero]

/-- Forward `R`-algebra homomorphism `MonicQuadQuot p q →ₐ[R] R × R` sending
`[X] ↦ (r₊, r₋)`. -/
def monicQuadraticCRTToFun (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    MonicQuadQuot p q →ₐ[R] R × R :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q : R[X])})
    (Polynomial.aeval (monicQuadRootPlus h2 p ha hε, monicQuadRootMinus h2 p ha hε))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      rw [map_mul, map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C]
      have h0 :
          ((monicQuadRootPlus h2 p ha hε, monicQuadRootMinus h2 p ha hε) : R × R) ^ 2 +
            algebraMap R (R × R) p *
              (monicQuadRootPlus h2 p ha hε, monicQuadRootMinus h2 p ha hε) +
            algebraMap R (R × R) q = 0 := by
        ext
        · exact monicQuadRootPlus_eval h2 ha hε hΔ
        · exact monicQuadRootMinus_eval h2 ha hε hΔ
      rw [h0, zero_mul])

theorem monicQuadraticCRTToFun_X (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadraticCRTToFun h2 ha hε hΔ (monicQuadX p q) =
      (monicQuadRootPlus h2 p ha hε, monicQuadRootMinus h2 p ha hε) :=
  (liftₐ_mk _ _ _ Polynomial.X).trans (Polynomial.aeval_X _)

/-- Inverse `R`-algebra homomorphism `R × R →ₐ[R] MonicQuadQuot p q`. -/
def monicQuadraticCRTInvFun (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    R × R →ₐ[R] MonicQuadQuot p q where
  toFun v :=
    algebraMap R (MonicQuadQuot p q) v.1 * monicQuadIdempPlus h2 ha hε +
      algebraMap R (MonicQuadQuot p q) v.2 * monicQuadIdempMinus h2 ha hε
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, map_one, one_mul]
    exact monicQuadIdempPlus_add_minus h2 ha hε
  map_mul' v w := by
    set ep := monicQuadIdempPlus h2 (p := p) (q := q) ha hε
    set em := monicQuadIdempMinus h2 (p := p) (q := q) ha hε
    have hpp : ep * ep = ep := monicQuadIdempPlus_mul_self h2 ha hε hΔ
    have hmm : em * em = em := monicQuadIdempMinus_mul_self h2 ha hε hΔ
    have hpm : ep * em = 0 := monicQuadIdempPlus_mul_minus h2 ha hε hΔ
    have hmp : em * ep = 0 := monicQuadIdempMinus_mul_plus h2 ha hε hΔ
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc
      algebraMap R _ v.1 * algebraMap R _ w.1 * ep +
          algebraMap R _ v.2 * algebraMap R _ w.2 * em
          = algebraMap R _ v.1 * algebraMap R _ w.1 * (ep * ep) +
              algebraMap R _ v.1 * algebraMap R _ w.2 * (ep * em) +
              algebraMap R _ v.2 * algebraMap R _ w.1 * (em * ep) +
              algebraMap R _ v.2 * algebraMap R _ w.2 * (em * em) := by
            rw [hpp, hmm, hpm, hmp]; ring
      _ = (algebraMap R _ v.1 * ep + algebraMap R _ v.2 * em) *
            (algebraMap R _ w.1 * ep + algebraMap R _ w.2 * em) := by ring
  map_zero' := by simp
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  commutes' r := by
    change algebraMap R _ r * monicQuadIdempPlus h2 ha hε +
        algebraMap R _ r * monicQuadIdempMinus h2 ha hε = algebraMap R _ r
    rw [← mul_add, monicQuadIdempPlus_add_minus, mul_one]

/-- Explicit CRT algebra equivalence for any monic quadratic `X ^ 2 + C p * X + C q` whose
discriminant `p ^ 2 - 4 * q = a ^ 2 + ε` is a unit square plus a nilpotent perturbation:
`R[X] ⧸ Ideal.span {X ^ 2 + C p * X + C q} ≃ₐ[R] R × R`. -/
def monicQuadraticCRTSplit (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    MonicQuadQuot p q ≃ₐ[R] R × R :=
  AlgEquiv.ofAlgHom (monicQuadraticCRTToFun h2 ha hε hΔ) (monicQuadraticCRTInvFun h2 ha hε hΔ)
    (by
      ext1 v
      simp only [AlgHom.comp_apply, AlgHom.id_apply, monicQuadraticCRTInvFun, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul, AlgHom.commutes]
      set hb := nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)
      have hep : monicQuadraticCRTToFun h2 ha hε hΔ
          (monicQuadIdempPlus h2 (p := p) (q := q) ha hε) = (1, 0) := by
        unfold monicQuadIdempPlus
        rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, monicQuadraticCRTToFun_X]
        ext
        · change (↑hb.unit⁻¹ : R) * (monicQuadRootPlus h2 p ha hε -
            monicQuadRootMinus h2 p ha hε) = 1
          rw [monicQuadRootPlus_sub_minus, hb.val_inv_mul]
        · change (↑hb.unit⁻¹ : R) * (monicQuadRootMinus h2 p ha hε -
            monicQuadRootMinus h2 p ha hε) = 0
          rw [sub_self, mul_zero]
      have hem : monicQuadraticCRTToFun h2 ha hε hΔ
          (monicQuadIdempMinus h2 (p := p) (q := q) ha hε) = (0, 1) := by
        unfold monicQuadIdempMinus
        rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, monicQuadraticCRTToFun_X]
        ext
        · change (↑hb.unit⁻¹ : R) * (monicQuadRootPlus h2 p ha hε -
            monicQuadRootPlus h2 p ha hε) = 0
          rw [sub_self, mul_zero]
        · change (↑hb.unit⁻¹ : R) * (monicQuadRootPlus h2 p ha hε -
            monicQuadRootMinus h2 p ha hε) = 1
          rw [monicQuadRootPlus_sub_minus, hb.val_inv_mul]
      rw [hep, hem]
      ext <;> simp)
    (by
      apply quotient_algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change monicQuadraticCRTInvFun h2 ha hε hΔ
        (monicQuadraticCRTToFun h2 ha hε hΔ (monicQuadX p q)) = monicQuadX p q
      rw [monicQuadraticCRTToFun_X]
      change algebraMap R _ (monicQuadRootPlus h2 p ha hε) *
          monicQuadIdempPlus h2 (p := p) (q := q) ha hε +
        algebraMap R _ (monicQuadRootMinus h2 p ha hε) *
          monicQuadIdempMinus h2 (p := p) (q := q) ha hε = monicQuadX p q
      unfold monicQuadIdempPlus monicQuadIdempMinus
      set hb := nilSqrtPerturb_isUnit h2 ha hε (Commute.all a ε)
      set r₁ := monicQuadRootPlus h2 p ha hε
      set r₂ := monicQuadRootMinus h2 p ha hε
      calc
        algebraMap R _ r₁ *
            (algebraMap R _ (↑hb.unit⁻¹ : R) * (monicQuadX p q - algebraMap R _ r₂)) +
          algebraMap R _ r₂ *
            (algebraMap R _ (↑hb.unit⁻¹ : R) * (algebraMap R _ r₁ - monicQuadX p q))
            = algebraMap R _ ((↑hb.unit⁻¹ : R) * (r₁ - r₂)) * monicQuadX p q := by
              rw [map_mul, map_sub]; ring
        _ = monicQuadX p q := by
              rw [monicQuadRootPlus_sub_minus, hb.val_inv_mul, map_one, one_mul])

theorem monicQuadraticCRTSplit_mk_X (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) :
    monicQuadraticCRTSplit h2 ha hε hΔ (monicQuadX p q) =
      (monicQuadRootPlus h2 p ha hε, monicQuadRootMinus h2 p ha hε) :=
  monicQuadraticCRTToFun_X h2 ha hε hΔ

/-- The Galois / conjugation involution `[X] ↦ -p - [X]` on `MonicQuadQuot p q`. -/
def monicQuadraticInvolutionHom (p q : R) : MonicQuadQuot p q →ₐ[R] MonicQuadQuot p q :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q : R[X])})
    (Polynomial.aeval (-algebraMap R (MonicQuadQuot p q) p - monicQuadX p q))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      rw [map_mul, map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C]
      have h0 :
          (-algebraMap R (MonicQuadQuot p q) p - monicQuadX p q) ^ 2 +
            algebraMap R (MonicQuadQuot p q) p *
              (-algebraMap R (MonicQuadQuot p q) p - monicQuadX p q) +
            algebraMap R (MonicQuadQuot p q) q = 0 := by
        calc
          (-algebraMap R (MonicQuadQuot p q) p - monicQuadX p q) ^ 2 +
              algebraMap R (MonicQuadQuot p q) p *
                (-algebraMap R (MonicQuadQuot p q) p - monicQuadX p q) +
              algebraMap R (MonicQuadQuot p q) q
              = (monicQuadX p q) ^ 2 + algebraMap R (MonicQuadQuot p q) p * monicQuadX p q +
                  algebraMap R (MonicQuadQuot p q) q := by ring
          _ = 0 := monicQuadX_rel p q
      rw [h0, zero_mul])

theorem monicQuadraticInvolutionHom_X (p q : R) :
    monicQuadraticInvolutionHom p q (monicQuadX p q) =
      -algebraMap R (MonicQuadQuot p q) p - monicQuadX p q :=
  (liftₐ_mk _ _ _ Polynomial.X).trans (Polynomial.aeval_X _)

theorem monicQuadraticInvolutionHom_comp_self (p q : R) :
    (monicQuadraticInvolutionHom p q).comp (monicQuadraticInvolutionHom p q) =
      AlgHom.id R (MonicQuadQuot p q) := by
  apply quotient_algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  change monicQuadraticInvolutionHom p q (monicQuadraticInvolutionHom p q (monicQuadX p q)) =
    monicQuadX p q
  rw [monicQuadraticInvolutionHom_X, map_sub, map_neg, AlgHom.commutes,
    monicQuadraticInvolutionHom_X]
  ring

/-- The `R`-algebra conjugation involution `[X] ↦ -p - [X]` on `MonicQuadQuot p q`. -/
def monicQuadraticInvolution (p q : R) : MonicQuadQuot p q ≃ₐ[R] MonicQuadQuot p q :=
  AlgEquiv.ofAlgHom (monicQuadraticInvolutionHom p q) (monicQuadraticInvolutionHom p q)
    (monicQuadraticInvolutionHom_comp_self p q) (monicQuadraticInvolutionHom_comp_self p q)

/-- The conjugation involution `[X] ↦ -p - [X]` corresponds under `monicQuadraticCRTSplit` to
swapping the two `R` factors. -/
theorem monicQuadraticCRTSplit_involution (h2 : IsUnit (2 : R)) {p q a ε : R} (ha : IsUnit a)
    (hε : IsNilpotent ε) (hΔ : p ^ 2 - 4 * q = a ^ 2 + ε) (z : MonicQuadQuot p q) :
    monicQuadraticCRTSplit h2 ha hε hΔ (monicQuadraticInvolution p q z) =
      (monicQuadraticCRTSplit h2 ha hε hΔ z).swap := by
  have heq :
      (monicQuadraticCRTSplit h2 ha hε hΔ).toAlgHom.comp (monicQuadraticInvolution p q).toAlgHom =
        (prodSwapAlgHom R).comp (monicQuadraticCRTSplit h2 ha hε hΔ).toAlgHom := by
    apply quotient_algHom_ext
    simp only [AlgHom.comp_apply]
    change monicQuadraticCRTToFun h2 ha hε hΔ (monicQuadraticInvolutionHom p q (monicQuadX p q)) =
      (monicQuadraticCRTToFun h2 ha hε hΔ (monicQuadX p q)).swap
    rw [monicQuadraticInvolutionHom_X, map_sub, map_neg, AlgHom.commutes,
      monicQuadraticCRTToFun_X]
    have hsum := monicQuadRootPlus_add_minus h2 p ha hε
    ext
    · change -p - monicQuadRootPlus h2 p ha hε = monicQuadRootMinus h2 p ha hε
      rw [← hsum]; ring
    · change -p - monicQuadRootMinus h2 p ha hε = monicQuadRootPlus h2 p ha hε
      rw [← hsum]; ring
  exact AlgHom.congr_fun heq z

end QuadraticCRT

end ExoticS4.NilpotentSquareRoot
