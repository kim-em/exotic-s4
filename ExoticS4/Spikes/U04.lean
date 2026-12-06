import ExoticS4.Paper.Characters.Generic
import Mathlib.Data.ZMod.Basic

/-!
# The degree and a pants face for the prime pair 7 and 13

The peripheral values of R09 specialize the matching parameters in X 1171–1185,
1229–1252. On the first conic the cuff traces `x,y,c` are those of `a,b,ab`.
-/

namespace ExoticS4.Spikes.U04

open Polynomial ListPoly
open Characters.Generic

local notation "F" => ZMod 41
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private def params : Params F := Params.ofField 2 2 39 31

/-- The first conic's trace numerators at the R09 specialization (X 1177–1185). -/
theorem conic_coordinates :
    xT params = ofList F [24, 5, 27] ∧ yT params = ofList F [12, 37, 13] := by
  constructor <;>
    (simp only [xT, yT, sub_eq_add_neg, neg_mul_eq_neg_mul, ← map_neg,
    show params.x₀ = 5 by decide +kernel, show params.y₀ = 37 by decide +kernel,
    show -params.e = 27 by decide +kernel, show -(params.q * params.e) = 13 by decide +kernel,
    show params.q ^ 2 * params.e * params.b = 24 by decide +kernel,
    show params.q * params.e * params.b = 12 by decide +kernel,
      ofList_cons, ofList_nil, Int.cast_ofNat, mul_zero, add_zero]; ring)

/-- Simple, disjoint zeros of the cleared cuff discriminants on bar 03 (X 1494–1500,
1595–1603). Their orders at these points separate the square classes of the two cuffs. -/
theorem cuff_discriminant_tests :
    let a := xT params ^ 2 - 4 * (X : F[X]) ^ 2
    let b := yT params ^ 2 - 4 * (X : F[X]) ^ 2
    a.eval 24 = 0 ∧ a.derivative.eval 24 = 3 ∧ b.eval 24 = 35 ∧
      b.eval 3 = 0 ∧ b.derivative.eval 3 = 31 ∧ a.eval 3 = 30 := by
  norm_num [conic_coordinates.1, conic_coordinates.2, ofList, derivative_sub, derivative_mul,
    derivative_pow, eval_sub, eval_add, eval_mul, eval_pow]
  decide +kernel

private def aCoeffs : List ℤ := [2, 35, 5, 24, 32]
private def bCoeffs : List ℤ := [7, 25, 11]
private def p₂Coeffs : List ℤ := [24, 35, 11, 39, 11, 15, 6]

private theorem ap_eq : Ap params = ofList F aCoeffs := by
  calc
    _ = ofList F (addL (mulL [24, 5, 27] [24, 5, 27]) [0, 0, -4]) := by
      simp only [Ap, conic_coordinates.1, ofList_addL, ofList_mulL, pow_two]
      norm_num [ofList, map_neg, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem bp_eq : Bp params = ofList F bCoeffs := by
  calc
    _ = ofList F (smulL 4 [12, 37, 13]) := by
      have h41 : (41 : F[X]) = 0 := CharP.cast_eq_zero _ 41
      simp only [Bp, conic_coordinates.2, ofList_smulL,
        show params.Hi = 4 by decide +kernel,
        show (params.Q + params.Qi) ^ 2 - 4 = 33 by decide +kernel,
        Int.cast_ofNat, map_ofNat]
      linear_combination -X * h41
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem p₂_eq : P₂ params = ofList F p₂Coeffs := by
  calc
    _ = ofList F (addL (addL (smulL 31 (mulL aCoeffs bCoeffs))
        (mulL [0, -4] aCoeffs)) [0, 0, 0, -8]) := by
      simp only [P₂, ap_eq, bp_eq, ofList_addL, ofList_smulL, ofList_mulL,
        show -2 * params.Q ^ 2 * params.E ^ 2 = 31 by decide +kernel, Int.cast_ofNat]
      norm_num [ofList, map_neg, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private def iCoeffs : List ℤ := [8, 0, 16, 39, 8, 14, 33, 18, 5, 19, 38, 39, 21]
private def jCoeffs : List ℤ := [30, 0, 18, 21, 30, 1, 22, 6, 33, 1, 20, 18, 32, 9, 34, 13, 30, 10, 12]

private theorem i_eq : iPoly params = ofList F iCoeffs := by
  calc
    _ = ofList F (addL (addL (smulL 13 (mulL (mulL aCoeffs aCoeffs) (mulL bCoeffs bCoeffs)))
        (mulL [0, 0, 0, 0, 0, 35] bCoeffs)) (mulL p₂Coeffs p₂Coeffs)) := by
      simp only [iPoly, ap_eq, bp_eq, p₂_eq, ofList_addL, ofList_smulL, ofList_mulL,
        show 12 * params.Q ^ 4 * params.E ^ 4 = 13 by decide +kernel,
        show 48 * params.Q ^ 2 * params.E ^ 2 = 35 by decide +kernel, Int.cast_ofNat]
      norm_num [ofList, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem j_eq : jPoly params = ofList F jCoeffs := by
  calc
    _ = ofList F (addL (addL
        (smulL 37 (mulL (mulL (mulL aCoeffs aCoeffs) (mulL bCoeffs bCoeffs)) p₂Coeffs))
        (mulL [0, 0, 0, 0, 0, 1]
          (addL (smulL (-23) (mulL p₂Coeffs bCoeffs))
            (smulL (-62) (mulL aCoeffs (mulL bCoeffs bCoeffs))))))
        (smulL (-2) (mulL p₂Coeffs (mulL p₂Coeffs p₂Coeffs)))) := by
      simp only [jPoly, ap_eq, bp_eq, p₂_eq, ofList_addL, ofList_smulL, ofList_mulL,
        show 72 * params.Q ^ 4 * params.E ^ 4 = 37 by decide +kernel,
        show 144 * params.Q ^ 2 * params.E ^ 2 = 23 by decide +kernel,
        show 432 * params.Q ^ 2 * params.E ^ 4 = 35 by decide +kernel,
        show 432 * params.Q ^ 6 * params.E ^ 4 = 27 by decide +kernel,
        neg_mul, map_neg, Int.cast_ofNat, Int.cast_neg]
      norm_num [ofList, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem coprime_invariants : IsCoprime (iPoly params) (jPoly params) := by
  refine ⟨ofList F [19, 23, 14, 32, 13, 39, 31, 28, 4, 29, 21, 34, 16, 4, 34, 24, 8, 32],
    ofList F [10, 13, 2, 34, 24, 19, 2, 37, 8, 21, 38, 26], ?_⟩
  have hone : (1 : F[X]) = ofList F [1] := by simp
  rw [i_eq, j_eq, ← ofList_mulL, ← ofList_mulL, ← ofList_addL, hone]
  exact ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

/-- The characteristic-41 peripheral specialization for primes 7 and 13 has the nonzero
quartic open test of X 1229–1252. -/
theorem specialization_in_open : disc params ≠ 0 := by
  have hi : (iPoly params).coeff 12 ≠ 0 := by rw [i_eq, coeff_ofList]; decide +kernel
  have hj : (jPoly params).coeff 18 ≠ 0 := by rw [j_eq, coeff_ofList]; decide +kernel
  have hdi := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iPoly_le params) hi
  have hdj := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jPoly_le params) hj
  unfold disc
  refine mul_ne_zero (mul_ne_zero hi hj) ?_
  rw [← hdi, ← hdj]
  exact fun h => (resultant_eq_zero_iff.mp h).2 coprime_invariants

/-- The Jacobian invariant at the R09 specialization has degree 36 in the first conic parameter
(X 1217–1252). This degree is the input to the two-form argument. -/
theorem specialization_j_degree :
    let j := Characters.External.jInvariant (2 : F) 2 39 31
    max j.num.natDegree j.denom.natDegree = 36 := by
  obtain ⟨_, hn, hd⟩ := j_degree_of_disc_ne_zero (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) specialization_in_open
  simpa only [hn] using max_eq_left hd

end ExoticS4.Spikes.U04
