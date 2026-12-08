module

public import ExoticS4.Paper.Characters.MatchingLaurent
public import ExoticS4.Paper.Characters.WeierstrassChart

/-!
# Regular mixed coefficients of the matching surface

The two normalizations of the short equation give all the place tests required by the
rational-family argument in X 1253–1265 and 1308–1309.
-/

@[expose] public section

open TauCeti Polynomial
open ExoticS4.Certificate hiding X

namespace ExoticS4.Characters.External

variable {k L F : Type*} [Field k] [Field L] [Field F]
  [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
  [IsAlgClosed k] [CharZero L]

private theorem normalized_matching_mixed_ord_nonneg
    (P : Place L F) (d c : Derivation k F F) {r x y i j : F}
    (hr : Transcendental k r) (hrInt : 0 ≤ P.ord r)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    (hi : i ≠ 0) (hj : j ≠ 0) (hΔ : 4 * i ^ 3 - j ^ 2 ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j)) (p q : k[X])
    (hp : aeval r p = r ^ 6 * i) (hq : aeval r q = r ^ 9 * j)
    (hunit : P.ord (aeval r p) = 0 ∨ P.ord (aeval r q) = 0) :
    0 ≤ P.ord (mixedDerivation d c r x / (r ^ 2 * y)) := by
  let := Algebra.charZero_of_charZero L F
  let A : k[X] := -27 * X ^ 2 * p
  let B : k[X] := -27 * X ^ 3 * q
  have hA : aeval r A = -27 * r ^ 8 * i := by
    simp only [A, map_mul, map_neg, map_ofNat, map_pow, aeval_X, hp]
    ring
  have hB : aeval r B = -27 * r ^ 12 * j := by
    simp only [B, map_mul, map_neg, map_ofNat, map_pow, aeval_X, hq]
    ring
  have ha : aeval r A ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne_zero)) hi
  have hb : aeval r B ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne_zero)) hj
  have hcoeff (n : ℕ) : P.ord ((-27 : F) * r ^ n) = n * P.ord r := by
    rw [P.ord_mul (by norm_num) (pow_ne_zero _ hr.ne_zero), Place.ord_neg,
      ← map_ofNat (algebraMap L F) 27, P.ord_algebraMap, zero_add, P.ord_pow]
  have haOrd : P.valuation.addVal (aeval r A) =
      (↑(2 * P.ord r + P.ord (aeval r p)) : WithTop ℤ) := by
    rw [place_addVal_eq_ord P _ ha]
    simp only [A, map_mul, map_neg, map_ofNat, map_pow, aeval_X]
    rw [P.ord_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne_zero))
      (by rw [hp]; exact mul_ne_zero (pow_ne_zero _ hr.ne_zero) hi), hcoeff]
    rfl
  have hbOrd : P.valuation.addVal (aeval r B) =
      (↑(3 * P.ord r + P.ord (aeval r q)) : WithTop ℤ) := by
    rw [place_addVal_eq_ord P _ hb]
    simp only [B, map_mul, map_neg, map_ofNat, map_pow, aeval_X]
    rw [P.ord_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne_zero))
      (by rw [hq]; exact mul_ne_zero (pow_ne_zero _ hr.ne_zero) hj), hcoeff]
    rfl
  have hcurve' : (r ^ 6 * y) ^ 2 =
      (r ^ 4 * x) ^ 3 + aeval r A * (r ^ 4 * x) + aeval r B := by
    rw [hA, hB]
    linear_combination r ^ 12 * hcurve
  have hΔ' : 4 * (aeval r A) ^ 3 + 27 * (aeval r B) ^ 2 ≠ 0 := by
    rw [hA, hB, show 4 * (-27 * r ^ 8 * i) ^ 3 + 27 * (-27 * r ^ 12 * j) ^ 2 =
      (-27) ^ 3 * r ^ 24 * (4 * i ^ 3 - j ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne_zero)) hΔ
  have hh := weierstrass_chart_mixed_ord_nonneg P d c hr hrInt
    (mul_ne_zero (pow_ne_zero _ hr.ne_zero) hy) hd hc A B hΔ' hcurve' ?_ ?_
  · have heq : mixedDerivation d c r (r ^ 4 * x) / (r ^ 6 * y) =
        mixedDerivation d c r x / (r ^ 2 * y) := by
      let D := mixedDerivation d c r
      change D (r ^ 4 * x) / (r ^ 6 * y) = D x / (r ^ 2 * y)
      simp only [D.leibniz, D.leibniz_pow, show D r = 0 from mixedDerivation_self d c r,
        smul_eq_mul]
      field_simp [hr.ne_zero, hy]
      ring
    rwa [heq] at hh
  · intro h0
    rw [haOrd, hbOrd, h0, mul_zero, mul_zero, zero_add, zero_add]
    exact hunit.elim (fun h ↦ Or.inl (by rw [h]; rfl)) (fun h ↦ Or.inr (by rw [h]; rfl))
  · intro _
    rw [haOrd, hbOrd]
    have hp0 := ord_aeval_over_base_nonneg P hrInt p
    have hq0 := ord_aeval_over_base_nonneg P hrInt q
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (show 2 * P.ord r ≤ 2 * P.ord r + P.ord (aeval r p) by omega)
    · exact_mod_cast (show 3 * P.ord r ≤ 3 * P.ord r + P.ord (aeval r q) by omega)
    · rcases hunit with h | h
      · exact Or.inl (by rw [h, add_zero])
      · exact Or.inr (by rw [h, add_zero])

/-- The covariant differential coefficient is integral at a place whose two parameter
derivations preserve the local ring (X 1257–1265). -/
theorem matching_covariant_mixed_ord_nonneg
    (P : Place L F) (d c : Derivation k F F) {q Q h H' : k} {t x y i j : F}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36)
    (ht : Transcendental k t)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    (hi : i ≠ 0) (hj : j ≠ 0) (hΔ : 4 * i ^ 3 - j ^ 2 ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j))
    (hI : i = invI (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t)
    (hJ : j = invJ (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t) :
    0 ≤ P.ord (mixedDerivation d c t x / y) := by
  let p := matchingI q Q h H'
  let q₄ := matchingJ q Q h H'
  have hp : aeval t p = t ^ 6 * i := by
    rw [hI]
    exact eval_matchingI (algebraMap k F) q Q h H' ht.ne_zero
  have hq : aeval t q₄ = t ^ 9 * j := by
    rw [hJ]
    exact eval_matchingJ (algebraMap k F) q Q h H' ht.ne_zero
  obtain ⟨hcop, htop⟩ := matchingI_J_of_degree hdeg
  by_cases hpos : 0 ≤ P.ord t
  · have hunit := ord_aeval_eq_zero_or_of_isCoprime P hpos hcop
      (hp ▸ mul_ne_zero (pow_ne_zero _ ht.ne_zero) hi)
      (hq ▸ mul_ne_zero (pow_ne_zero _ ht.ne_zero) hj)
    have hm := normalized_matching_mixed_ord_nonneg P d c ht hpos hd hc hi hj hΔ hy hcurve
      p q₄ hp hq hunit
    have heq : mixedDerivation d c t x / y = t ^ 2 * (mixedDerivation d c t x / (t ^ 2 * y)) := by
      field_simp [ht.ne_zero, hy]
    rw [heq]
    by_cases hD : mixedDerivation d c t x = 0
    · simp [hD]
    have hquot := div_ne_zero hD (mul_ne_zero (pow_ne_zero 2 ht.ne_zero) hy)
    rw [P.ord_mul (pow_ne_zero _ ht.ne_zero) hquot, P.ord_pow]
    omega
  have hv : 0 < P.ord t⁻¹ := by rw [P.ord_inv]; omega
  have ht' : Transcendental k t⁻¹ := fun h ↦ ht (IsAlgebraic.inv_iff.mp h)
  let p' := reflect 12 p
  let q' := reflect 18 q₄
  have hp' : aeval t⁻¹ p' = t⁻¹ ^ 6 * i := by
    have he := aeval_reflect_inv_mul_pow ht.ne_zero (matchingI_natDegree_le q Q h H')
    change aeval t⁻¹ p' * t ^ 12 = aeval t p at he
    rw [hp] at he
    calc
      _ = t ^ 6 * i / t ^ 12 := (eq_div_iff (pow_ne_zero _ ht.ne_zero)).mpr he
      _ = _ := by field_simp [ht.ne_zero]
  have hq' : aeval t⁻¹ q' = t⁻¹ ^ 9 * j := by
    have he := aeval_reflect_inv_mul_pow ht.ne_zero (matchingJ_natDegree_le q Q h H')
    change aeval t⁻¹ q' * t ^ 18 = aeval t q₄ at he
    rw [hq] at he
    calc
      _ = t ^ 9 * j / t ^ 18 := (eq_div_iff (pow_ne_zero _ ht.ne_zero)).mpr he
      _ = _ := by field_simp [ht.ne_zero]
  have hunit : P.ord (aeval t⁻¹ p') = 0 ∨ P.ord (aeval t⁻¹ q') = 0 := by
    rcases htop with h | h
    · left
      change p.natDegree = 12 at h
      apply ord_aeval_over_base_eq_zero P hv
      change (reflect 12 p).coeff 0 ≠ 0
      rw [coeff_reflect, revAt_zero, ← h]
      exact leadingCoeff_ne_zero.mpr (fun hz ↦ by simp [hz] at h)
    · right
      change q₄.natDegree = 18 at h
      apply ord_aeval_over_base_eq_zero P hv
      change (reflect 18 q₄).coeff 0 ≠ 0
      rw [coeff_reflect, revAt_zero, ← h]
      exact leadingCoeff_ne_zero.mpr (fun hz ↦ by simp [hz] at h)
  have hm := normalized_matching_mixed_ord_nonneg P d c ht' hv.le hd hc hi hj hΔ hy hcurve
    p' q' hp' hq' hunit
  have heq : mixedDerivation d c t⁻¹ x / (t⁻¹ ^ 2 * y) = -(mixedDerivation d c t x / y) := by
    rw [mixedDerivation_inv, smul_apply, smul_eq_mul]
    field_simp [ht.ne_zero, hy]
  rwa [heq, Place.ord_neg] at hm

end ExoticS4.Characters.External
