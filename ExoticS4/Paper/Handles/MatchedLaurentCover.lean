module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic

/-!
# Nonsquareness of the generic matching discriminant

The Laurent parametrization of the second conic in X 1177–1185 gives the
discriminant of X 6129 as a Laurent polynomial in its parameter. Clearing the
square of that parameter gives the quartic with coefficients in X 1222–1223.
-/

public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open Polynomial

variable {K : Type*} [Field K]

private theorem exists_polynomial_square (p : K[X])
    (h : IsSquare (algebraMap K[X] (RatFunc K) p)) :
    ∃ r : K[X], r ^ 2 = p := by
  obtain ⟨s, hs⟩ := h
  have hs' : s ^ 2 = algebraMap K[X] (RatFunc K) p := by
    simpa only [pow_two] using hs.symm
  obtain ⟨r, hr⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := K[X]) (K := RatFunc K) (by decide : 0 < 2)
      (hs'.symm ▸ isIntegral_algebraMap (x := p))
  exact ⟨r, (IsFractionRing.injective K[X] (RatFunc K)) (by rw [map_pow, hr, hs'])⟩

/-- A quadratic polynomial with nonzero discriminant is nonsquare in the rational
function field. This applies to the discriminants of the monic conic equations
from X 6124–6126. -/
theorem not_isSquare_conicQuadratic (a b c : K) (h : b ^ 2 ≠ 4 * a * c) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) (C a * X ^ 2 + C b * X + C c)) := by
  intro hs
  obtain ⟨r, hr⟩ := exists_polynomial_square _ hs
  have hdeg : (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 := by
    compute_degree
  rw [← hr, natDegree_pow] at hdeg
  have h2 : r.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have he (i : ℕ) : (r ^ 2).coeff i = (C a * X ^ 2 + C b * X + C c).coeff i :=
    congrArg (fun f : K[X] => f.coeff i) hr
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  simp only [pow_two r, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_add, coeff_C] at e0 e1 e2
  norm_num [Finset.sum_range_succ, coeff_X_pow, coeff_X, h2] at e0 e1 e2
  apply h
  rw [← e0, ← e1, ← e2]
  ring

private theorem quartic_coefficient_identity_of_square (p : K[X])
    (hp : p.natDegree ≤ 4) (hs : IsSquare (algebraMap K[X] (RatFunc K) p)) :
    p.coeff 4 * p.coeff 1 ^ 2 = p.coeff 0 * p.coeff 3 ^ 2 := by
  obtain ⟨r, rfl⟩ := exists_polynomial_square p hs
  have hr : r.natDegree ≤ 2 := by
    rw [natDegree_pow] at hp
    omega
  have h3 : r.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h4 : r.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [h3, h4]
  ring

/-- Over the Laurent parametrization of the second conic, the discriminant of the
third matching equation is nonsquare (X l.1177–1185, 1222–1223, 6127–6129).

Here `q,r` are the two meridian eigenvalues, `B` is the value of
`(X-qY)(X-rY)`, and `A` is the value of `x²-4` in the first conic's function field. -/
theorem not_isSquare_matchingDiscriminant [CharZero K]
    (q r A B : K) (hqr : q ≠ r) (htr : q + r ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    let U := RatFunc.X (K := K)
    let X₁ := (RatFunc.C (q * B) / U - RatFunc.C r * U) / RatFunc.C (q - r)
    let Y := (RatFunc.C B / U - U) / RatFunc.C (q - r)
    ¬ IsSquare (RatFunc.C A * (X₁ ^ 2 - 4) + 4 * (Y - 2)) := by
  let α := -r / (q - r)
  let β := q * B / (q - r)
  let γ := -1 / (q - r)
  let ε := B / (q - r)
  let F : K[X] := C (A * α ^ 2) * X ^ 4 + C (4 * γ) * X ^ 3 +
    C (2 * A * α * β - 4 * A - 8) * X ^ 2 + C (4 * ε) * X + C (A * β ^ 2)
  have hF : F.natDegree ≤ 4 := by
    dsimp only [F]
    compute_degree
  dsimp only
  intro h
  have hqr' : RatFunc.C q - RatFunc.C r ≠ 0 := by
    rw [← map_sub]
    exact (_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr hqr)
  have hcast :
      algebraMap K[X] (RatFunc K) F =
        RatFunc.X ^ 2 * (RatFunc.C A *
          (((RatFunc.C (q * B) / RatFunc.X - RatFunc.C r * RatFunc.X) /
            RatFunc.C (q - r)) ^ 2 - 4) +
          4 * ((RatFunc.C B / RatFunc.X - RatFunc.X) / RatFunc.C (q - r) - 2)) := by
    simp only [F, α, β, γ, ε, map_add, map_sub, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_div₀, map_neg, map_one, map_ofNat]
    field_simp [RatFunc.X_ne_zero, hqr']
    ring
  have hs : IsSquare (algebraMap K[X] (RatFunc K) F) := by
    rw [hcast]
    exact (show IsSquare (RatFunc.X ^ 2) from ⟨_, pow_two _⟩).mul h
  have he := quartic_coefficient_identity_of_square F hF hs
  simp only [F, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at he
  norm_num at he
  have hdiff : q * q ≠ r * r := by
    intro hsq
    exact (mul_ne_zero (sub_ne_zero.mpr hqr) htr) (by linear_combination hsq)
  apply hdiff
  dsimp only [α, β, γ, ε] at he
  field_simp [sub_ne_zero.mpr hqr] at he
  simpa only [pow_two] using he.symm

end ExoticS4.Handles.MatchedArcs
