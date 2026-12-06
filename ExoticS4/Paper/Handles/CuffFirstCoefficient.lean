module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Laurent.Roots
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The first diagonal coefficient of a regular cuff jet -/

public section

namespace ExoticS4.Handles

open Matrix TrivSqZeroExt
open scoped LaurentPolynomial

/-- In an eigenbasis for the constant cuff, a change of basis reducing to the
identity diagonalizes its first jet (X l.5492–5494, 5625–5626). -/
theorem cuffFirstJet_diagonalize {K : Type*} [Field K] {a b : K} (hab : a ≠ b)
    (A : Matrix (Fin 2) (Fin 2) (DualNumber K))
    (h₀ : A.map fst = !![a, 0; 0, b]) :
    ∃ P : Matrix (Fin 2) (Fin 2) (DualNumber K), P.det = 1 ∧ P.map fst = 1 ∧
      P * A = diagonal (fun i => A i i) * P := by
  refine ⟨!![1, inr ((A 0 1).snd / (a - b)); inr ((A 1 0).snd / (b - a)), 1], ?_, ?_, ?_⟩
  · simp [det_fin_two, -DualNumber.inr_eq_smul_eps]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, -DualNumber.inr_eq_smul_eps]
  · have hc (i j : Fin 2) : (A i j).fst = (!![a, 0; 0, b] : Matrix _ _ K) i j :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) h₀
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply TrivSqZeroExt.ext <;> simp [Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply, hc, -DualNumber.inr_eq_smul_eps]
    all_goals field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr (Ne.symm hab)]; ring

/-- The determinant-one equation makes the two normalized diagonal coefficients
opposite, and a nonzero first squared trace makes their common magnitude nonzero
(X l.5620–5635). The constant cuff is written in its eigenbasis. -/
theorem cuffFirstJet_nonzero_diagonal {K : Type*} [Field K] {a b : K} (hab : a * b = 1)
    (A : Matrix (Fin 2) (Fin 2) (DualNumber K)) (h₀ : A.map fst = !![a, 0; 0, b])
    (hdet : A.det = 1) (htrace : (A.trace ^ 2).snd ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ b * (A 0 0).snd = d ∧ a * (A 1 1).snd = -d := by
  have hc (i j : Fin 2) : (A i j).fst = (!![a, 0; 0, b] : Matrix _ _ K) i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) h₀
  have hsum : a * (A 1 1).snd + b * (A 0 0).snd = 0 := by
    simpa [det_fin_two, DualNumber.snd_mul, hc, mul_comm b] using
      congrArg (fun x : DualNumber K => x.snd) hdet
  refine ⟨b * (A 0 0).snd, ?_, rfl, eq_neg_of_add_eq_zero_left hsum⟩
  intro hd
  have h00 := (mul_eq_zero.mp hd).resolve_left (right_ne_zero_of_mul_eq_one hab)
  have h11 := (mul_eq_zero.mp (show a * (A 1 1).snd = 0 from by
    simpa [hd] using hsum)).resolve_left (left_ne_zero_of_mul_eq_one hab)
  exact htrace (by simp [trace_fin_two, pow_two, h00, h11])

/-- A Frobenius power beyond the truncation removes the positive entries of a
cuff in its diagonal frame (X l.5625–5627). The parameter need only be nilpotent
of the indicated order, so this also applies to a truncated series ring. -/
theorem cuffJet_diagonal_frobenius {R : Type*} [CommRing R] {p n s : ℕ}
    [Fact p.Prime] [CharP R p] (t : R) (ht : t ^ s = 0) (hs : s ≤ p ^ n)
    (constant positive : Fin 2 → R) :
    (diagonal (fun i => constant i + t * positive i)) ^ (p ^ n) =
      diagonal (fun i => constant i ^ (p ^ n)) := by
  rw [diagonal_pow]
  congr 1
  funext i
  simp [add_pow_char_pow, mul_pow, pow_eq_zero_of_le hs ht]

/-- The powers of the surviving constant cuff are dense in its diagonal torus
when its constant eigenvalue has infinite order (X l.5626–5631). A positive
power of that eigenvalue can be used, in particular the Frobenius power. -/
theorem cuffConstantTorus_dense {K : Type*} [Field K] (a : Kˣ) (ha : ¬ IsOfFinOrder a)
    {e : ℕ} (he : 0 < e) (f : K[T;T⁻¹])
    (hf : ∀ m : ℕ, f.smeval ((a ^ e) ^ m) = 0) : f = 0 := by
  have hinj : Function.Injective (fun m : ℕ => (a ^ e) ^ m) := fun m n h =>
    Nat.eq_of_mul_eq_mul_left he (injective_pow_iff_not_isOfFinOrder.mpr ha
      (by simpa only [pow_mul] using h))
  exact f.eq_zero_of_infinite_smeval_eq_zero ((Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨m, rfl⟩
    exact hf m))

end ExoticS4.Handles
