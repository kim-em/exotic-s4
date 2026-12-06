import ExoticS4.Paper.Characters.External
import ExoticS4.Paper.Characters.Generic
import ExoticS4.Paper.Characters.WeierstrassDegree
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Laurent bounds for the matching invariants

Clearing the powers of the base coordinate in the conic formulas gives the bounded
polynomial representatives in X 1221–1233. This calculation uses the matrix entries
directly and applies to every parameter tuple in the degree hypothesis.
-/

open Polynomial
open scoped Matrix

namespace ExoticS4.Characters.External

open ExoticS4.Certificate hiding X

variable {k : Type*} [Field k]

private noncomputable def conicNumerator (q h : k) (i : Fin 2) : k[X] :=
  C (![x₀ q h, y₀ q h] i) * X + C ((M q)⁻¹ i 0) * X ^ 2 + C ((M q)⁻¹ i 1 * b q h)

private noncomputable def conicANumerator (q h : k) : k[X] :=
  conicNumerator q h 0 ^ 2 - 4 * X ^ 2

private noncomputable def conicBNumerator (q Q h H' : k) : k[X] :=
  C H'⁻¹ * (conicNumerator q h 1 - 2 * X) - C (tr Q ^ 2 - 4) * X

private noncomputable def middleNumerator (q Q h H' : k) : k[X] :=
  C (2 * α Q * β Q) * conicANumerator q h * conicBNumerator q Q h H' -
    4 * X * conicANumerator q h - 8 * X ^ 3

/-- The Laurent representative `T⁶ I` on the finite base chart (X 1229–1233). -/
noncomputable def matchingI (q Q h H' : k) : k[X] :=
  let a := conicANumerator q h
  let b := conicBNumerator q Q h H'
  C (12 * α Q ^ 2 * β Q ^ 2) * a ^ 2 * b ^ 2 - C (48 * γ Q * ε Q) * X ^ 5 * b +
    middleNumerator q Q h H' ^ 2

/-- The Laurent representative `T⁹ J₄` on the finite base chart (X 1229–1233). -/
noncomputable def matchingJ (q Q h H' : k) : k[X] :=
  let a := conicANumerator q h
  let b := conicBNumerator q Q h H'
  let c := middleNumerator q Q h H'
  C (72 * α Q ^ 2 * β Q ^ 2) * a ^ 2 * b ^ 2 * c +
    X ^ 5 * (C (144 * γ Q * ε Q) * c * b -
      C (432 * (α Q ^ 2 * ε Q ^ 2 + β Q ^ 2 * γ Q ^ 2)) * a * b ^ 2) - 2 * c ^ 3

private theorem conicNumerator_degree (q h : k) (i : Fin 2) :
    (conicNumerator q h i).natDegree ≤ 2 := by
  unfold conicNumerator
  compute_degree

private theorem conicANumerator_degree (q h : k) : (conicANumerator q h).natDegree ≤ 4 := by
  unfold conicANumerator
  compute_degree
  have := conicNumerator_degree q h 0
  omega

private theorem conicBNumerator_degree (q Q h H' : k) :
    (conicBNumerator q Q h H').natDegree ≤ 2 := by
  unfold conicBNumerator
  compute_degree
  have := conicNumerator_degree q h 1
  omega

private theorem middleNumerator_degree (q Q h H' : k) :
    (middleNumerator q Q h H').natDegree ≤ 6 := by
  unfold middleNumerator
  compute_degree
  have := conicANumerator_degree q h
  have := conicBNumerator_degree q Q h H'
  omega

/-- The finite Laurent representative of `I` has degree at most 12 (X 1229–1233). -/
theorem matchingI_natDegree_le (q Q h H' : k) : (matchingI q Q h H').natDegree ≤ 12 := by
  unfold matchingI
  dsimp only
  compute_degree
  have := conicANumerator_degree q h
  have := conicBNumerator_degree q Q h H'
  have := middleNumerator_degree q Q h H'
  omega

/-- The finite Laurent representative of `J₄` has degree at most 18 (X 1229–1233). -/
theorem matchingJ_natDegree_le (q Q h H' : k) : (matchingJ q Q h H').natDegree ≤ 18 := by
  unfold matchingJ
  dsimp only
  compute_degree
  have := conicANumerator_degree q h
  have := conicBNumerator_degree q Q h H'
  have := middleNumerator_degree q Q h H'
  omega

variable {F : Type*} [Field F] (φ : k →+* F)

private theorem map_inv_entry (q : k) (i j : Fin 2) :
    φ ((M q)⁻¹ i j) = (M (φ q))⁻¹ i j := by
  have hM : (M q).map φ = M (φ q) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, map_inv₀]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A i j)
    ((Matrix.map_nonsing_inv φ (M q)).trans (congrArg Inv.inv hM))

private theorem eval_conicNumerator (q h : k) {t : F} (ht : t ≠ 0) (i : Fin 2) :
    (conicNumerator q h i).eval₂ φ t = t * xy (φ q) (φ h) t i := by
  simp only [conicNumerator, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
    xy, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_mul, map_inv_entry]
  have hc : φ (![x₀ q h, y₀ q h] i) = ![x₀ (φ q) (φ h), y₀ (φ q) (φ h)] i := by
    fin_cases i <;> simp [x₀, y₀, tr, map_div₀, map_inv₀, map_ofNat]
  rw [hc]
  have hb : φ (b q h) = b (φ q) (φ h) := by
    simp only [b, x₀, y₀, tr, map_sub, map_add, map_pow, map_mul, map_inv₀, map_div₀, map_ofNat]
  rw [hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ht]
  ring

private theorem eval_conicANumerator (q h : k) {t : F} (ht : t ≠ 0) :
    (conicANumerator q h).eval₂ φ t = t ^ 2 * A (φ q) (φ h) t := by
  simp only [conicANumerator, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat,
    eval_conicNumerator φ q h ht, A, x]
  ring

private theorem eval_conicBNumerator (q Q h H' : k) {t : F} (ht : t ≠ 0) :
    (conicBNumerator q Q h H').eval₂ φ t = t * B (φ q) (φ Q) (φ h) (φ H') t := by
  simp only [conicBNumerator, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_ofNat,
    eval_conicNumerator φ q h ht, B, y, map_sub, map_inv₀, map_ofNat]
  have htr : φ (tr Q) = tr (φ Q) := by
    simp only [tr, map_add, map_inv₀]
  rw [map_pow, htr, div_eq_mul_inv]
  ring

/-- Evaluation of the finite Laurent representative of `I` after any field extension,
away from zero on the base (X 1229–1233). -/
theorem eval_matchingI (q Q h H' : k) {t : F} (ht : t ≠ 0) :
    (matchingI q Q h H').eval₂ φ t = t ^ 6 * invI (φ q) (φ Q) (φ h) (φ H') t := by
  simp only [matchingI, middleNumerator, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X, eval₂_ofNat, eval_conicANumerator φ q h ht,
    eval_conicBNumerator φ q Q h H' ht, invI, quarticI, a₄, a₃, a₂, a₁, a₀,
    α, β, γ, ε, map_mul, map_pow, map_inv_entry, map_ofNat]
  ring

/-- Evaluation of the finite Laurent representative of `J₄` after any field extension,
away from zero on the base (X 1229–1233). -/
theorem eval_matchingJ (q Q h H' : k) {t : F} (ht : t ≠ 0) :
    (matchingJ q Q h H').eval₂ φ t = t ^ 9 * invJ (φ q) (φ Q) (φ h) (φ H') t := by
  simp only [matchingJ, middleNumerator, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X, eval₂_ofNat, eval_conicANumerator φ q h ht,
    eval_conicBNumerator φ q Q h H' ht, invJ, quarticJ, a₄, a₃, a₂, a₁, a₀,
    α, β, γ, ε, map_mul, map_pow, map_add, map_inv_entry, map_ofNat]
  ring

set_option maxHeartbeats 800000 in
/-- Degree 36 forces coprimality on the finite chart and saturation of at least one of
the degree bounds at infinity (X 1229–1252). -/
theorem matchingI_J_of_degree {q Q h H' : k}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36) :
    IsCoprime (matchingI q Q h H') (matchingJ q Q h H') ∧
      ((matchingI q Q h H').natDegree = 12 ∨ (matchingJ q Q h H').natDegree = 18) := by
  have hdegree : let j := algebraMap k[X] (RatFunc k) (1728 * (4 * matchingI q Q h H' ^ 3)) /
        algebraMap k[X] (RatFunc k) (4 * matchingI q Q h H' ^ 3 - matchingJ q Q h H' ^ 2)
      max j.num.natDegree j.denom.natDegree = 12 * 3 := by
    have hI := eval_matchingI (RatFunc.C (K := k)) q Q h H' RatFunc.X_ne_zero
    have hJ := eval_matchingJ (RatFunc.C (K := k)) q Q h H' RatFunc.X_ne_zero
    rw [← eval_map, Generic.eval_map_C_X] at hI hJ
    simp only [map_mul, map_ofNat, map_pow, map_sub, hI, hJ]
    have heq :
        1728 * (4 * (RatFunc.X ^ 6 *
          invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X) ^ 3) /
        (4 * (RatFunc.X ^ 6 *
          invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X) ^ 3 -
          (RatFunc.X ^ 9 *
          invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X) ^ 2) =
        jInvariant q Q h H' := by
      unfold jInvariant
      generalize invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X = i
      generalize invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X = j
      rw [show 1728 * (4 * (RatFunc.X ^ 6 * i) ^ 3) =
        RatFunc.X ^ 18 * (1728 * (4 * i ^ 3)) by ring]
      rw [show 4 * (RatFunc.X ^ 6 * i) ^ 3 - (RatFunc.X ^ 9 * j) ^ 2 =
        RatFunc.X ^ 18 * (4 * i ^ 3 - j ^ 2) by ring]
      exact mul_div_mul_left _ _ (pow_ne_zero _ RatFunc.X_ne_zero)
    simpa only [heq] using hdeg
  exact ⟨isCoprime_of_weierstrass_j_degree_eq (by decide)
    (matchingI_natDegree_le q Q h H') (matchingJ_natDegree_le q Q h H') hdegree,
    weierstrass_degree_eq_or_of_j_degree_eq
      (matchingI_natDegree_le q Q h H') (matchingJ_natDegree_le q Q h H') hdegree⟩

end ExoticS4.Characters.External
