/-
Paper X, Proposition 5.3: the root lifts used when testing the degree after a collision.
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Dynamics.Newton

/-!
# Root lifts at a collision (X l.2970-2974, 3001-3006)

In the proof of Proposition 5.3 of paper X ("Testing the degree after collision", X l.2970-2974)
each source root of a discriminant is mapped to "the lift agreeing with this root at
coincidence". The paper asserts that the lift is unique at every nilpotent order, because twice a
discriminant root is a unit, and that for `d_j² = D_j` the lift for `D_i` is
`d_j (1 + (D_i - D_j)/D_j)^{1/2}`, expanded by the finite binomial series. For two successive
collisions the root prescriptions agree by uniqueness of the lifts (X l.3001-3006).

This file proves the underlying scalar statement. Let `R` be a commutative ring in which `2` is
a unit, `d ∈ R` a unit, and `D' ∈ R` with `D' - d²` nilpotent.

* `rootLift d D'` is defined by Newton's iteration for `X² - D'` from `d`. By `rootLift_spec`
  it squares to `D'` and is congruent to `d` modulo nilpotents. By `eq_rootLift` and
  `existsUnique_sq_eq_and_isNilpotent_sub` it is the only such square root
  (`eq_of_sq_eq_of_isNilpotent_sub` is the paper's uniqueness argument).
* `rootLift_eq_binomialSqrt`: the lift equals the paper's formula
  `d (1 + (D' - d²)/d²)^{1/2}`, where the square root is the finite binomial expansion
  `binomialSqrt`. Its coefficients `binom(1/2, m + 1) = (-1)^m C_m / 2^{2m+1}` come from the
  Catalan numbers, and the identity `binomialSqrt_sq` reduces to the Catalan recursion
  (`catalanAltSum_add_mul_sq`).
* `rootLift_neg`: changing the source root by a sign changes the lift by the same sign.
* `rootLift_rootLift`: lifting in two successive collisions gives the direct lift.
* `map_rootLift`: lifts commute with ring homomorphisms, for example base change and reduction.
* `rootLift_sq_self`: at coincidence the lift is the root itself.

**Scope.** This is only the scalar lemma behind the root prescriptions. The categorical
statement of Proposition 5.3 (the common-list comparison, the orthogonal target categories, the
degree test at `t = 0`, and the restoring of denominators) is not formalized here.
-/

@[expose] public section

namespace ExoticS4.CollisionRootLift

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The polynomial `X² - D'` whose roots are the square roots of the discriminant `D'`. -/
noncomputable def sqPoly (D' : R) : R[X] := X ^ 2 - C D'

/-- The lift of the root `d` to the discriminant `D'`: Newton's iteration for `X² - D'` started
at `d`, run for the nilpotency class of `D' - d²` steps. Under the hypotheses of `rootLift_spec`
it is the unique square root of `D'` congruent to `d` modulo nilpotents. -/
noncomputable def rootLift (d D' : R) : R :=
  (sqPoly D').newtonMap^[nilpotencyClass (D' - d ^ 2)] d

/-- Evaluating `X² - D'`. -/
theorem aeval_sqPoly (D' x : R) : aeval x (sqPoly D') = x ^ 2 - D' := by
  simp [sqPoly]

/-- The derivative of `X² - D'` evaluates to `2x`, a unit at a unit root when `2` is a unit. -/
theorem aeval_derivative_sqPoly (D' x : R) : aeval x (derivative (sqPoly D')) = 2 * x := by
  simp [sqPoly]
  ring

/-- **Uniqueness of the lift** (X l.2971-2972): two square roots of the same element that are
both congruent to a unit `d` modulo nilpotents agree, since twice a root is a unit. -/
theorem eq_of_sq_eq_of_isNilpotent_sub {d e₁ e₂ : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hsq : e₁ ^ 2 = e₂ ^ 2) (h₁ : IsNilpotent (e₁ - d)) (h₂ : IsNilpotent (e₂ - d)) :
    e₁ = e₂ := by
  have hsum : IsUnit (e₁ + e₂) := by
    rw [show e₁ + e₂ = 2 * d + ((e₁ - d) + (e₂ - d)) by ring]
    exact ((Commute.all _ _).isNilpotent_add h₁ h₂).isUnit_add_left_of_commute
      (htwo.mul hd) (Commute.all _ _)
  refine sub_eq_zero.mp (hsum.mul_right_eq_zero.mp ?_)
  linear_combination hsq

/-- **Existence of the lift** (X l.2970-2975): if `2` and `d` are units and `D' - d²` is
nilpotent, then `rootLift d D'` is a square root of `D'` congruent to `d` modulo nilpotents. -/
theorem rootLift_spec {d D' : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) :
    rootLift d D' ^ 2 = D' ∧ IsNilpotent (rootLift d D' - d) := by
  have h : IsNilpotent (aeval d (sqPoly D')) := by
    rw [aeval_sqPoly, ← neg_sub]; exact hD.neg
  have h' : IsUnit (aeval d (derivative (sqPoly D'))) := by
    rw [aeval_derivative_sqPoly]; exact htwo.mul hd
  refine ⟨?_, isNilpotent_iterate_newtonMap_sub_of_isNilpotent h _⟩
  have hdvd := aeval_pow_two_pow_dvd_aeval_iterate_newtonMap h h' (nilpotencyClass (D' - d ^ 2))
  have h0 : (-(D' - d ^ 2)) ^ nilpotencyClass (D' - d ^ 2) = 0 := by
    rw [neg_pow, pow_nilpotencyClass hD, mul_zero]
  rw [aeval_sqPoly, aeval_sqPoly, ← neg_sub, pow_eq_zero_of_le (Nat.lt_two_pow_self).le h0,
    zero_dvd_iff, sub_eq_zero] at hdvd
  exact hdvd

/-- The lift is the unique square root of `D'` congruent to `d` modulo nilpotents. -/
theorem eq_rootLift {d D' e : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) (he : e ^ 2 = D') (hed : IsNilpotent (e - d)) :
    e = rootLift d D' :=
  have hl := rootLift_spec htwo hd hD
  eq_of_sq_eq_of_isNilpotent_sub htwo hd (he.trans hl.1.symm) hed hl.2

/-- Existence and uniqueness together: there is exactly one square root of `D'` congruent to
`d` modulo nilpotents, namely `rootLift d D'` (X l.2970-2972). -/
theorem existsUnique_sq_eq_and_isNilpotent_sub {d D' : R} (htwo : IsUnit (2 : R))
    (hd : IsUnit d) (hD : IsNilpotent (D' - d ^ 2)) :
    ∃! e : R, e ^ 2 = D' ∧ IsNilpotent (e - d) :=
  ⟨rootLift d D', rootLift_spec htwo hd hD, fun _ he => eq_rootLift htwo hd hD he.1 he.2⟩

/-- The lift is a unit: it is the unit `d` plus a nilpotent. -/
theorem isUnit_rootLift {d D' : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) : IsUnit (rootLift d D') := by
  rw [show rootLift d D' = d + (rootLift d D' - d) by ring]
  exact (rootLift_spec htwo hd hD).2.isUnit_add_left_of_commute hd (Commute.all _ _)

/-- At coincidence the lift is the root itself: `rootLift d (d²) = d`. This holds in every
commutative ring, since a root of `X² - d²` is a fixed point of the Newton map. -/
@[simp] theorem rootLift_sq_self (d : R) : rootLift d (d ^ 2) = d :=
  Function.iterate_fixed
    (isFixedPt_newtonMap_of_aeval_eq_zero (by rw [aeval_sqPoly, sub_self])) _

/-- **A root change acts by sign**: replacing the source root `d` by `-d` (the choice at
X l.2971) replaces the lift by its negative. -/
theorem rootLift_neg {d D' : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) : rootLift (-d) D' = -rootLift d D' := by
  have hl := rootLift_spec htwo hd hD
  refine (eq_rootLift htwo hd.neg (by rwa [neg_sq]) (by rw [neg_sq, hl.1]) ?_).symm
  rw [show -rootLift d D' - -d = -(rootLift d D' - d) by ring]
  exact hl.2.neg

/-- **Successive collisions** (X l.3001-3006): lifting `d` first to `D'` and then to `D''` gives
the direct lift of `d` to `D''`, by uniqueness of the lifts. -/
theorem rootLift_rootLift {d D' D'' : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) (hD' : IsNilpotent (D'' - D')) :
    rootLift (rootLift d D') D'' = rootLift d D'' := by
  have hl := rootLift_spec htwo hd hD
  have hD'' : IsNilpotent (D'' - rootLift d D' ^ 2) := by rwa [hl.1]
  have hll := rootLift_spec htwo (isUnit_rootLift htwo hd hD) hD''
  have hdD'' : IsNilpotent (D'' - d ^ 2) := by
    rw [show D'' - d ^ 2 = (D'' - D') + (D' - d ^ 2) by ring]
    exact (Commute.all _ _).isNilpotent_add hD' hD
  refine eq_rootLift htwo hd hdD'' hll.1 ?_
  rw [show rootLift (rootLift d D') D'' - d =
    (rootLift (rootLift d D') D'' - rootLift d D') + (rootLift d D' - d) by ring]
  exact (Commute.all _ _).isNilpotent_add hll.2 hl.2

/-- **Naturality**: ring homomorphisms carry lifts to lifts. -/
theorem map_rootLift (f : R →+* S) {d D' : R} (htwo : IsUnit (2 : R)) (hd : IsUnit d)
    (hD : IsNilpotent (D' - d ^ 2)) : f (rootLift d D') = rootLift (f d) (f D') := by
  have hl := rootLift_spec htwo hd hD
  have htwo' : IsUnit (2 : S) := by
    have := htwo.map f
    rwa [map_ofNat] at this
  refine eq_rootLift htwo' (hd.map f) (by simpa using hD.map f) (by rw [← map_pow, hl.1]) ?_
  simpa using hl.2.map f

/-! ### The finite binomial expansion -/

/-- The alternating truncated Catalan sum `∑_{m < N} (-1)^m C_m t^m`. -/
def catalanAltSum (t : R) (N : ℕ) : R :=
  ∑ m ∈ Finset.range N, (-1) ^ m * (catalan m : R) * t ^ m

/-- The same sum as an integer polynomial. -/
noncomputable def catalanAltPoly (N : ℕ) : ℤ[X] :=
  ∑ m ∈ Finset.range N, C ((-1) ^ m * (catalan m : ℤ)) * X ^ m

/-- The coefficients of `catalanAltPoly N`. -/
theorem coeff_catalanAltPoly (N k : ℕ) :
    (catalanAltPoly N).coeff k = if k < N then (-1) ^ k * (catalan k : ℤ) else 0 := by
  simp only [catalanAltPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- Evaluating `catalanAltPoly N` at `t` gives the alternating Catalan sum. -/
theorem aeval_catalanAltPoly (t : R) (N : ℕ) :
    aeval t (catalanAltPoly N) = catalanAltSum t N := by
  simp [catalanAltPoly, catalanAltSum]

/-- The Catalan recursion `C_{n+1} = ∑_{i+j=n} C_i C_j` modulo `X^N`, with alternating signs. -/
theorem X_pow_dvd_catalanAltPoly (N : ℕ) :
    X ^ N ∣ catalanAltPoly N + X * catalanAltPoly N ^ 2 - 1 := by
  rw [X_pow_dvd_iff]
  intro k hk
  rcases k with - | n
  · simp [coeff_catalanAltPoly, hk]
  · have hsum : ∑ ij ∈ Finset.antidiagonal n,
        (catalanAltPoly N).coeff ij.1 * (catalanAltPoly N).coeff ij.2 =
          (-1) ^ n * (catalan (n + 1) : ℤ) := by
      rw [catalan_succ', Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hij' := Finset.mem_antidiagonal.mp hij
      have h1 : ij.1 < N := by omega
      have h2 : ij.2 < N := by omega
      simp only [coeff_catalanAltPoly, h1, h2, ite_true, ← hij', pow_add]
      push_cast
      ring
    rw [coeff_sub, coeff_add, coeff_X_mul, coeff_one, pow_two, coeff_mul, hsum]
    simp only [coeff_catalanAltPoly, hk, ite_true, Nat.succ_ne_zero, ite_false]
    ring

/-- For nilpotent `t` with `t^N = 0`, the truncated alternating Catalan sum `w` solves
`w + t w² = 1`, the functional equation of the Catalan generating function at `-t`. -/
theorem catalanAltSum_add_mul_sq {t : R} {N : ℕ} (ht : t ^ N = 0) :
    catalanAltSum t N + t * catalanAltSum t N ^ 2 = 1 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_catalanAltPoly N
  have h := congrArg (aeval t) hq
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, aeval_catalanAltPoly,
    ht, zero_mul] at h
  exact sub_eq_zero.mp h

/-- The paper's finite binomial expansion of `(1 + x)^{1/2}`, given `half` with `2 * half = 1`:
`1 + 2 t w` with `t = x/4` and `w` the alternating Catalan sum of `t`. Expanded, this is
`∑_k binom(1/2, k) x^k`, since `binom(1/2, m + 1) = (-1)^m C_m / 2^{2m+1}`. -/
def binomialSqrt (half x : R) (N : ℕ) : R :=
  1 + 2 * (half ^ 2 * x) * catalanAltSum (half ^ 2 * x) N

/-- The finite binomial expansion squares to `1 + x` once `x^N = 0` (X l.2973-2974). -/
theorem binomialSqrt_sq {half x : R} {N : ℕ} (hhalf : 2 * half = 1) (hx : x ^ N = 0) :
    binomialSqrt half x N ^ 2 = 1 + x := by
  have ht : (half ^ 2 * x) ^ N = 0 := by rw [mul_pow, hx, mul_zero]
  have h := catalanAltSum_add_mul_sq ht
  have h4 : 4 * half ^ 2 = 1 := by linear_combination (2 * half + 1) * hhalf
  unfold binomialSqrt
  linear_combination 4 * (half ^ 2 * x) * h + x * h4

/-- The finite binomial expansion is congruent to `1` modulo the nilpotent `x`. -/
theorem isNilpotent_binomialSqrt_sub_one {half x : R} (hx : IsNilpotent x) (N : ℕ) :
    IsNilpotent (binomialSqrt half x N - 1) := by
  rw [show binomialSqrt half x N - 1 =
    x * (2 * half ^ 2 * catalanAltSum (half ^ 2 * x) N) by unfold binomialSqrt; ring]
  exact (Commute.all _ _).isNilpotent_mul_right hx

/-- **The lift formula** (X l.2973-2974): the lift is `d (1 + (D' - d²)/d²)^{1/2}`, with the
square root expanded by the finite binomial series. Here `dinv` is the inverse of `d`, `half`
that of `2`, and `N` any exponent killing `(D' - d²)/d²`. -/
theorem rootLift_eq_binomialSqrt {d D' dinv half : R} {N : ℕ} (hdinv : d * dinv = 1)
    (hhalf : 2 * half = 1) (hx : ((D' - d ^ 2) * dinv ^ 2) ^ N = 0) :
    rootLift d D' = d * binomialSqrt half ((D' - d ^ 2) * dinv ^ 2) N := by
  have htwo : IsUnit (2 : R) := IsUnit.of_mul_eq_one _ hhalf
  have hd : IsUnit d := IsUnit.of_mul_eq_one _ hdinv
  have hD : IsNilpotent (D' - d ^ 2) := by
    rw [show D' - d ^ 2 = d ^ 2 * ((D' - d ^ 2) * dinv ^ 2) by
      linear_combination (-(D' - d ^ 2) * (d * dinv + 1)) * hdinv]
    exact (Commute.all _ _).isNilpotent_mul_left ⟨N, hx⟩
  refine (eq_rootLift htwo hd hD ?_ ?_).symm
  · rw [mul_pow, binomialSqrt_sq hhalf hx]
    linear_combination ((D' - d ^ 2) * (d * dinv + 1)) * hdinv
  · rw [show d * binomialSqrt half ((D' - d ^ 2) * dinv ^ 2) N - d =
      d * (binomialSqrt half ((D' - d ^ 2) * dinv ^ 2) N - 1) by ring]
    exact (Commute.all _ _).isNilpotent_mul_left
      (isNilpotent_binomialSqrt_sub_one ⟨N, hx⟩ N)

end ExoticS4.CollisionRootLift
