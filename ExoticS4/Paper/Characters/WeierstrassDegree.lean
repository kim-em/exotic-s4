module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.ComputeDegree

/-!
# Degree of the Weierstrass invariant quotient

This is the polynomial degree bound in X 1254–1256, after trivializing the fundamental
line bundle on the affine base chart.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters

variable {k : Type*} [Field k]

private theorem ratFunc_degree_le_of_polynomials {p q : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    let r := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q
    max r.num.natDegree r.denom.natDegree ≤ d := by
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hp0 : p = 0
  · simp [hp0]
  exact max_le
    ((natDegree_le_of_dvd (RatFunc.num_div_dvd p hq0) hp0).trans hp)
    ((natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq0).trans hq)

private theorem degree_bound {I J : k[X]} {n : ℕ}
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n) :
    (1728 * (4 * I ^ 3)).natDegree ≤ 12 * n ∧ (4 * I ^ 3 - J ^ 2).natDegree ≤ 12 * n := by
  constructor <;> compute_degree
  all_goals omega

/-- If the Weierstrass invariants `I` and `J` have polynomial representatives of degrees at
most `4 * n` and `6 * n`, the degree of their `j`-quotient is at most `12 * n`
(X 1254–1256). The reduction of the fraction can only lower the bound. -/
theorem weierstrass_j_degree_le {I J : k[X]} {n : ℕ}
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n) :
    let j := algebraMap k[X] (RatFunc k) (1728 * (4 * I ^ 3)) /
      algebraMap k[X] (RatFunc k) (4 * I ^ 3 - J ^ 2)
    max j.num.natDegree j.denom.natDegree ≤ 12 * n := by
  exact ratFunc_degree_le_of_polynomials (degree_bound hI hJ).1 (degree_bound hI hJ).2

private theorem ratFunc_degree_lt_of_common_dvd {p q r : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr : ¬ IsUnit r) (hrp : r ∣ p) (hrq : r ∣ q) :
    let x := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q
    max x.num.natDegree x.denom.natDegree < d := by
  obtain ⟨p', rfl⟩ := hrp
  obtain ⟨q', rfl⟩ := hrq
  have hr0 := left_ne_zero_of_mul hp0
  have hrpos : 0 < r.natDegree := by
    by_contra! hn
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    have hc : r.coeff 0 ≠ 0 := fun h ↦ hr0 (he.trans (h ▸ C_0))
    exact hr (he.symm ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  rw [natDegree_mul hr0 (right_ne_zero_of_mul hp0)] at hp
  rw [natDegree_mul hr0 (right_ne_zero_of_mul hq0)] at hq
  dsimp
  rw [map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hr0)]
  exact (ratFunc_degree_le_of_polynomials (d := d - 1) (by omega) (by omega)).trans_lt (by omega)

/-- Attaining positive degree `12 * n` forces the two polynomial invariants to have no
common zero at a finite place (X 1254–1256). -/
theorem isCoprime_of_weierstrass_j_degree_eq {I J : k[X]} {n : ℕ}
    (hn : 0 < n) (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n)
    (hdeg : let j := algebraMap k[X] (RatFunc k) (1728 * (4 * I ^ 3)) /
        algebraMap k[X] (RatFunc k) (4 * I ^ 3 - J ^ 2)
      max j.num.natDegree j.denom.natDegree = 12 * n) : IsCoprime I J := by
  let p := 1728 * (4 * I ^ 3)
  let q := 4 * I ^ 3 - J ^ 2
  let j := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q
  change max j.num.natDegree j.denom.natDegree = 12 * n at hdeg
  have hp : p ≠ 0 := by
    intro hp
    simp [j, hp] at hdeg
    omega
  have hq : q ≠ 0 := by
    intro hq
    simp [j, hq] at hdeg
    omega
  rw [← isRelPrime_iff_isCoprime]
  intro r hrI hrJ
  by_contra hr
  have hdI : r ∣ 4 * I ^ 3 := dvd_mul_of_dvd_right (dvd_pow hrI (by decide)) _
  have hdp : r ∣ p := dvd_mul_of_dvd_right hdI _
  have hdq : r ∣ q := dvd_sub hdI (dvd_pow hrJ (by decide))
  have hlt := ratFunc_degree_lt_of_common_dvd (degree_bound hI hJ).1 (degree_bound hI hJ).2
    hp hq hr hdp hdq
  exact (ne_of_lt hlt) hdeg

/-- Attaining degree `12 * n` implies that at least one polynomial invariant attains
its degree bound at infinity (X 1254–1256). -/
theorem weierstrass_degree_eq_or_of_j_degree_eq {I J : k[X]} {n : ℕ}
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n)
    (hdeg : let j := algebraMap k[X] (RatFunc k) (1728 * (4 * I ^ 3)) /
        algebraMap k[X] (RatFunc k) (4 * I ^ 3 - J ^ 2)
      max j.num.natDegree j.denom.natDegree = 12 * n) :
    I.natDegree = 4 * n ∨ J.natDegree = 6 * n := by
  by_contra! h
  have hp : (1728 * (4 * I ^ 3)).natDegree ≤ 12 * n - 1 := by
    compute_degree
    omega
  have hq : (4 * I ^ 3 - J ^ 2).natDegree ≤ 12 * n - 1 := by
    compute_degree
    omega
  have hj := ratFunc_degree_le_of_polynomials hp hq
  dsimp only at hj hdeg
  omega

end ExoticS4.Characters
