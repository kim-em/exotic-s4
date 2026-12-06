module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic.LinearCombination

/-!
# The discriminant of the double-twist character curve

The quadratic equation (3.4) in the reciprocal trace coordinate has discriminant
`A² + (Cₙ − A)²`, up to a square denominator, where `A = (X − 2) Sₙ₋₁`.
Over the algebraic closure its two factors are `P_b = Cₙ − b A`, with `b = 1 ± i`.
The Chebyshev norm identity shows that these factors are coprime. A differential
identity for each factor bounds the degree of any square divisor `g² ∣ P_b` by
`deg(g) ≤ 1`. Since the two factors span `Cₙ` over the constants, at least one
has degree at least `|n|`. Its squarefree part therefore has degree at least `|n| − 2`.
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Characters.DoubleTwist

noncomputable section

variable {k : Type*} [Field k]

private abbrev axial (n : ℤ) : k[X] := (X - 2) * Chebyshev.S k (n - 1)

private abbrev branch (n : ℤ) (b : k) : k[X] :=
  Chebyshev.C k n - Polynomial.C b * axial n

private theorem cheb_norm (n : ℤ) :
    Chebyshev.C k n ^ 2 - (X ^ 2 - 4) * Chebyshev.S k (n - 1) ^ 2 = 4 := by
  have h := Chebyshev.S_sq_add_S_sq k (n - 1)
  rw [sub_add_cancel] at h
  rw [Chebyshev.C_eq_S_sub_X_mul_S]
  linear_combination 4 * h

variable [CharZero k]

private theorem cheb_derivative (n : ℤ) :
    derivative (Chebyshev.C k n) = n * Chebyshev.S k (n - 1) := by
  let : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  rw [Chebyshev.C_eq_two_mul_T_comp_half_mul_X, Chebyshev.S_eq_U_comp_half_mul_X,
    derivative_mul, derivative_comp, Chebyshev.T_derivative_eq_U]
  simp only [derivative_ofNat, zero_mul, zero_add, derivative_C_mul_X, mul_comp, intCast_comp]
  have h : (2 : k[X]) * Polynomial.C (⅟ (2 : k)) = 1 := by
    rw [← map_ofNat (Polynomial.C : k →+* k[X]) 2, ← map_mul, mul_invOf_self, map_one]
  linear_combination (n * (Chebyshev.U k (n - 1)).comp (Polynomial.C ⅟2 * X)) * h

private theorem axial_derivative {n : ℤ} (hn : n ≠ 0) :
    (X ^ 2 - 4) * derivative (axial (k := k) n) =
      (X - 2) * (2 * Chebyshev.S k (n - 1) + (n : k[X]) * Chebyshev.C k n) := by
  have hU : Chebyshev.S k (n - 1) ≠ 0 := by
    intro h
    have h' := congrArg (Polynomial.eval (2 : k)) h
    rw [Chebyshev.S_eval_two, eval_zero] at h'
    exact hn (by exact_mod_cast (show (n : k) = 0 by push_cast at h'; linear_combination h'))
  have h := congrArg (derivative (R := k)) (cheb_norm (k := k) n)
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
    cheb_derivative, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, sub_zero, map_ofNat] at h
  have h' : (X ^ 2 - 4) * derivative (Chebyshev.S k (n - 1)) =
      (n : k[X]) * Chebyshev.C k n - X * Chebyshev.S k (n - 1) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : k[X]) ≠ 0 by norm_num) hU)
    linear_combination -h
  simp only [axial, derivative_mul, derivative_sub, derivative_X, derivative_ofNat, sub_zero,
    one_mul]
  linear_combination (X - 2) * h'

/-- Every common divisor of one branch factor and its derivative divides the product
of the axial factor and a polynomial of degree at most one. -/
private theorem branch_derivative {n : ℤ} (hn : n ≠ 0) (b : k) :
    (X ^ 2 - 4) * derivative (branch n b) + Polynomial.C b * (n : k[X]) * (X - 2) * branch n b =
      axial n * ((n : k[X]) * (X + 2) - 2 * Polynomial.C b -
        Polynomial.C b ^ 2 * (n : k[X]) * (X - 2)) := by
  simp only [branch, derivative_sub, cheb_derivative, derivative_C_mul]
  linear_combination (norm := (simp only [axial]; ring))
    -Polynomial.C b * axial_derivative (k := k) hn

private theorem coprime_axial_branch (n : ℤ) (b : k) : IsCoprime (axial n) (branch n b) := by
  have hlin : IsCoprime (X - 2) (Chebyshev.C k n) := by
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := (2 : k)) (p := Chebyshev.C k n)
    rw [Chebyshev.C_eval_two] at hq
    simp only [map_ofNat] at hq
    let c : k[X] := Polynomial.C (2 : k)⁻¹
    have hc : c * 2 = 1 := by
      change Polynomial.C (2 : k)⁻¹ * 2 = 1
      rw [← map_ofNat (Polynomial.C : k →+* k[X]) 2, ← map_mul, inv_mul_cancel₀ (by norm_num),
        map_one]
    exact ⟨-c * q, c, by linear_combination c * hq + hc⟩
  have hS : IsCoprime (Chebyshev.S k (n - 1)) (Chebyshev.C k n) := by
    let c : k[X] := Polynomial.C (4 : k)⁻¹
    have hc : c * 4 = 1 := by
      change Polynomial.C (4 : k)⁻¹ * 4 = 1
      rw [← map_ofNat (Polynomial.C : k →+* k[X]) 4, ← map_mul, inv_mul_cancel₀ (by norm_num),
        map_one]
    refine ⟨-c * (X ^ 2 - 4) * Chebyshev.S k (n - 1), c * Chebyshev.C k n, ?_⟩
    linear_combination c * cheb_norm (k := k) n + hc
  obtain ⟨u, v, huv⟩ : IsCoprime (axial n) (Chebyshev.C k n) := hlin.mul_left hS
  exact ⟨u + v * Polynomial.C b, v, by simp only [branch]; linear_combination huv⟩

private theorem coprime_branches (n : ℤ) {a b : k} (hab : a ≠ b) :
    IsCoprime (branch n a) (branch n b) := by
  obtain ⟨u, v, huv⟩ := coprime_axial_branch n a
  let c : k[X] := Polynomial.C (a - b)⁻¹
  have hc : c * (Polynomial.C a - Polynomial.C b) = 1 := by
    change Polynomial.C (a - b)⁻¹ * (Polynomial.C a - Polynomial.C b) = 1
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one]
  refine ⟨v - u * c, u * c, ?_⟩
  linear_combination (norm := (simp only [branch]; ring)) huv + u * axial n * hc

private theorem natDegree_square_divisor_le_one {n : ℤ} (hn : n ≠ 0) {b : k} (hb : b ^ 2 ≠ 1)
    {g : k[X]} (hg : g ^ 2 ∣ branch n b) : g.natDegree ≤ 1 := by
  obtain ⟨q, hq⟩ := hg
  have hgP : g ∣ branch n b := ⟨g * q, by rw [hq]; ring⟩
  have hgd : g ∣ derivative (branch n b) := by
    rw [hq, derivative_mul, derivative_pow]
    exact ⟨2 * derivative g * q + g * derivative q, by norm_num [map_ofNat]; ring⟩
  let L : k[X] := Polynomial.C ((n : k) * (1 - b ^ 2)) * X +
    Polynomial.C (2 * (n : k) - 2 * b + 2 * b ^ 2 * n)
  have hL : g ∣ axial n * L := by
    have h := dvd_add (dvd_mul_of_dvd_right hgd (X ^ 2 - 4))
      (dvd_mul_of_dvd_right hgP (Polynomial.C b * (n : k[X]) * (X - 2)))
    rw [branch_derivative hn] at h
    convert h using 1
    simp only [L, map_add, map_sub, map_mul, map_one, map_pow, map_intCast, map_ofNat]
    ring
  have hgA := (coprime_axial_branch n b).symm.of_isCoprime_of_dvd_left hgP
  have hdeg : L.natDegree = 1 := by
    dsimp only [L]
    rw [natDegree_add_C, natDegree_C_mul_X]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (sub_ne_zero.mpr hb.symm)
  have hL0 : L ≠ 0 := by intro h; simp [h] at hdeg
  exact (natDegree_le_of_dvd (hgA.dvd_of_dvd_mul_left hL) hL0).trans hdeg.le

omit [CharZero k] in
/-- The normalized power-trace polynomial has degree `|n|` in odd characteristic
as well as characteristic zero (X 1088–1090, 1507–1511). -/
theorem natDegree_chebyshevC [NeZero (2 : k)] (n : ℤ) :
    (Chebyshev.C k n).natDegree = n.natAbs := by
  let : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne 2)
  have hhalf : (⅟(2 : k)) ≠ 0 := by rw [invOf_eq_inv]; exact inv_ne_zero (NeZero.ne 2)
  rw [Chebyshev.C_eq_two_mul_T_comp_half_mul_X,
    ← map_ofNat (Polynomial.C : k →+* k[X]) 2, natDegree_C_mul (NeZero.ne 2),
    natDegree_comp, Chebyshev.natDegree_T, natDegree_C_mul_X _ hhalf, mul_one]

private theorem degree_le_max_branch (n : ℤ) {a b : k} (hab : a ≠ b) :
    n.natAbs ≤ max (branch n a).natDegree (branch n b).natDegree := by
  have h : Polynomial.C (b - a) * Chebyshev.C k n =
      Polynomial.C b * branch n a - Polynomial.C a * branch n b := by
    simp only [branch, map_sub]
    ring
  calc
    n.natAbs = (Polynomial.C (b - a) * Chebyshev.C k n).natDegree := by
      rw [natDegree_C_mul (sub_ne_zero.mpr hab.symm), natDegree_chebyshevC]
    _ ≤ _ := h ▸ (natDegree_sub_le _ _).trans
      (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))

private theorem branch_ne_zero (n : ℤ) (b : k) : branch n b ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (2 : k)) h
  simp [branch, axial, Chebyshev.C_eval_two] at he

private theorem sq_ne_one_of_shift {b : k} (h : (b - 1) ^ 2 = -1) : b ^ 2 ≠ 1 := by
  intro hb
  rcases sq_eq_one_iff.mp hb with rfl | rfl <;> norm_num at h

/-- After removal of a square factor, the double-twist discriminant has degree
at least `|n| - 2`. This lower bound suffices to exclude a rational parametrization. -/
theorem exists_squarefree_discriminant [IsAlgClosed k] {n : ℤ} (hn : n ≠ 0) :
    ∃ g f : k[X], g ≠ 0 ∧ Squarefree f ∧ n.natAbs ≤ f.natDegree + 2 ∧
      ((X - 2) * Chebyshev.S k (n - 1)) ^ 2 +
        (Chebyshev.C k n - (X - 2) * Chebyshev.S k (n - 1)) ^ 2 = g ^ 2 * f := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by decide)
  let a := 1 + i
  let b := 1 - i
  have ha : a ^ 2 ≠ 1 := sq_ne_one_of_shift (by simpa [a] using hi)
  have hb : b ^ 2 ≠ 1 := sq_ne_one_of_shift (by simpa [b] using hi)
  have hab : a ≠ b := by
    intro he
    have h2 : (2 : k) * i = 0 := by dsimp only [a, b] at he; linear_combination he
    have h0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [h0] at hi
    norm_num at hi
  obtain ⟨e, f, hef, hf⟩ := exists_sq_mul_squarefree (branch n a)
  obtain ⟨d, h, hdh, hh⟩ := exists_sq_mul_squarefree (branch n b)
  have ha0 := branch_ne_zero n a
  have hb0 := branch_ne_zero n b
  rw [← hef, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 2 ≠ 0)] at ha0
  rw [← hdh, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 2 ≠ 0)] at hb0
  have he2 := natDegree_square_divisor_le_one hn ha (show e ^ 2 ∣ branch n a from ⟨f, hef.symm⟩)
  have hd2 := natDegree_square_divisor_le_one hn hb (show d ^ 2 ∣ branch n b from ⟨h, hdh.symm⟩)
  have hcop := coprime_branches n hab
  rw [← hef, ← hdh] at hcop
  refine ⟨e * d, f * h, mul_ne_zero ha0.1 hb0.1,
    squarefree_mul_iff.mpr ⟨hcop.of_mul_left_right.of_mul_right_right.isRelPrime, hf, hh⟩, ?_, ?_⟩
  · have hm := degree_le_max_branch n hab
    rw [← hef, ← hdh, natDegree_mul (pow_ne_zero _ ha0.1) ha0.2,
      natDegree_mul (pow_ne_zero _ hb0.1) hb0.2, natDegree_pow, natDegree_pow] at hm
    rw [natDegree_mul ha0.2 hb0.2]
    omega
  · have hi' := congrArg (Polynomial.C : k →+* k[X]) hi
    simp only [map_pow, map_neg, map_one] at hi'
    change axial n ^ 2 + (Chebyshev.C k n - axial n) ^ 2 = _
    calc
      _ = branch n a * branch n b := by
        simp only [branch, a, b, map_add, map_sub, map_one]
        linear_combination axial n ^ 2 * hi'
      _ = _ := by rw [← hef, ← hdh]; ring

end

end ExoticS4.Characters.DoubleTwist
