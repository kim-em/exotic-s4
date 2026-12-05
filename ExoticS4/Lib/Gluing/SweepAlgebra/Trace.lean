module

public import Mathlib

/-!
# Rank-two trace algebra for sweeps

The algebra of F:4.4 (F l.2461-2464, 2609-2619) and F:5.2 (l.3095-3112).
These are identities in explicit coefficient rings, not constructions of geometric sweeps.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

variable {R : Type*} [CommRing R]

/-- The polarized rank-two identity of F:4.4, with cyclic invariance and normalization.
For geometric sweeps these three properties must be proved by the cyclic insertion movie.
No realization by a representation is included in this definition. -/
structure RankTwoTrace (Γ : Type*) [Group Γ] (R : Type*) [CommRing R] where
  /-- The rank-two trace function satisfying the polarized identity (F l.2609-2619). -/
  trace : Γ → R
  one : trace 1 = 2
  cyclic : ∀ a b, trace (a * b) = trace (b * a)
  polarized : ∀ a b c,
    trace a * trace b * trace c - trace a * trace (b * c) -
      trace b * trace (c * a) - trace c * trace (a * b) +
      trace (a * b * c) + trace (a * c * b) = 0

namespace RankTwoTrace

variable {Γ : Type*} [Group Γ] (T : RankTwoTrace Γ R)

/-- Cyclic invariance gives invariance under changing the basepoint of a loop. -/
theorem conjugate (a b : Γ) : T.trace (a * b * a⁻¹) = T.trace b := by
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using T.cyclic (a * b) a⁻¹

/-- F l.2612: the determinant numerator, avoiding any division by two. -/
def twiceDet (b : Γ) : R := T.trace b ^ 2 - T.trace (b * b)

/-- F l.2613-2615: Cayley--Hamilton recurrence from the polarized identity.
The multiplied form is valid even when two is not invertible. -/
theorem recurrence_twice (a b : Γ) :
    2 * T.trace (a * b * b) =
      2 * T.trace b * T.trace (a * b) - T.twiceDet b * T.trace a := by
  have h := T.polarized a b b
  simp only [T.cyclic b a, twiceDet] at *
  linear_combination h

section TwoInvertible

variable [Invertible (2 : R)]

/-- The determinant of an abstract rank-two trace, F l.2612. -/
def det (b : Γ) : R := ⅟(2 : R) * T.twiceDet b

theorem two_mul_det (b : Γ) : 2 * T.det b = T.twiceDet b := by
  simp [det, ← mul_assoc]

/-- The ordinary sweep recurrence when two is invertible. -/
theorem recurrence (a b : Γ) :
    T.trace (a * b * b) = T.trace b * T.trace (a * b) - T.det b * T.trace a := by
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  simpa only [mul_sub, ← mul_assoc, T.two_mul_det] using T.recurrence_twice a b

/-- The same recurrence with the repeated letter on the left. -/
theorem recurrence_left (a b : Γ) :
    T.trace (a * a * b) = T.trace a * T.trace (a * b) - T.det a * T.trace b := by
  simpa only [mul_assoc, T.cyclic (a * a) b, ← mul_assoc, T.cyclic b a]
    using T.recurrence b a

/-- F l.2615-2618: determinants extracted from the polarized traces multiply.
This is an abstract trace-algebra result, without a representation hypothesis. -/
theorem det_mul (a b : Γ) : T.det (a * b) = T.det a * T.det b := by
  have h := T.polarized a b (a * b)
  rw [T.cyclic b (a * b), T.cyclic (a * b) a] at h
  simp only [← mul_assoc] at h
  rw [T.recurrence a b, T.recurrence (a * a) b, T.recurrence_left a b] at h
  have ha := T.two_mul_det a
  have hab := T.two_mul_det (a * b)
  simp only [twiceDet, ← mul_assoc] at ha hab
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  linear_combination hab - T.det b * ha - h

theorem det_one : T.det 1 = 1 := by
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  rw [T.two_mul_det]
  simp only [twiceDet, mul_one, T.one]
  ring

/-- The determinants are units, with inverse indexed by the inverse word. -/
theorem det_mul_inv (g : Γ) : T.det g * T.det g⁻¹ = 1 := by
  rw [← T.det_mul, mul_inv_cancel, T.det_one]

theorem det_isUnit (g : Γ) : IsUnit (T.det g) :=
  isUnit_iff_exists_inv.mpr ⟨T.det g⁻¹, T.det_mul_inv g⟩

/-- F l.2618-2619: the paired sweep is the squared trace divided by determinant,
expressed without division in the original coefficient ring. -/
theorem paired_mul_det (g : Γ) :
    (T.trace g * T.trace g⁻¹) * T.det g = T.trace g ^ 2 := by
  have h := T.recurrence g⁻¹ g
  simp only [inv_mul_cancel, one_mul, T.one] at h
  linear_combination T.trace g * h

end TwoInvertible

end RankTwoTrace

open Matrix

/-- F l.2462-2464: every rank-two matrix trace satisfies the polarized identity.
No determinant-one or invertibility hypothesis is needed. -/
theorem matrix_polarized (A B C : Matrix (Fin 2) (Fin 2) R) :
    A.trace * B.trace * C.trace - A.trace * (B * C).trace -
      B.trace * (C * A).trace - C.trace * (A * B).trace +
      (A * B * C).trace + (A * C * B).trace = 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- F l.2612: the determinant extracted from traces is the ordinary determinant. -/
theorem matrix_twiceDet (A : Matrix (Fin 2) (Fin 2) R) :
    A.trace ^ 2 - (A * A).trace = 2 * A.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- F l.2613-2615: matrix version of the sweep recurrence. -/
theorem matrix_recurrence (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B * B).trace = B.trace * (A * B).trace - B.det * A.trace := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The explicit algebraic model for the unpaired sweep of a group representation. -/
def matrixTrace {Γ : Type*} [Group Γ]
    (ρ : Γ →* (Matrix (Fin 2) (Fin 2) R)ˣ) : RankTwoTrace Γ R where
  trace g := (ρ g).val.trace
  one := by simp
  cyclic a b := by simpa using Matrix.trace_mul_comm (ρ a).val (ρ b).val
  polarized a b c := by simpa using matrix_polarized (ρ a).val (ρ b).val (ρ c).val

/-- The abstract determinant agrees with the ordinary matrix determinant. -/
theorem matrixTrace_det {Γ : Type*} [Group Γ] [Invertible (2 : R)]
    (ρ : Γ →* (Matrix (Fin 2) (Fin 2) R)ˣ) (g : Γ) :
    (matrixTrace ρ).det g = (ρ g).val.det := by
  simp [RankTwoTrace.det, RankTwoTrace.twiceDet, matrixTrace,
    matrix_twiceDet, ← mul_assoc]

end ExoticS4.SweepAlgebra
