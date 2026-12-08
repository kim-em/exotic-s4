module

public import ExoticS4.Paper.Characters.MixedDerivation
public import ExoticS4.Paper.Characters.WeierstrassPlace

/-!
# Mixed regularity on a short Weierstrass chart

This supplies the placewise derivative hypotheses for the short Weierstrass estimates
in X 1253–1265, including at singular fibres.
-/

@[expose] public section

open TauCeti Polynomial

namespace ExoticS4.Characters

variable {k L F : Type*} [Field k] [Field L] [Field F]
  [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]

/-- Evaluation at an integral coordinate is integral over the constant field. -/
theorem ord_aeval_over_base_nonneg (P : Place L F) {t : F} (ht : 0 ≤ P.ord t) (p : k[X]) :
    0 ≤ P.ord (aeval t p) := by
  rw [← aeval_map_algebraMap L]
  exact ord_aeval_nonneg P ht _

/-- The constant term detects units at a positive-order input. -/
theorem ord_aeval_over_base_eq_zero (P : Place L F) {t : F} (ht : 0 < P.ord t) {p : k[X]}
    (hp : p.coeff 0 ≠ 0) : P.ord (aeval t p) = 0 := by
  rw [← aeval_map_algebraMap L]
  apply ord_aeval_eq_zero P ht
  rw [coeff_map]
  exact (_root_.map_ne_zero _).mpr hp

private theorem ord_base_constant (P : Place L F) (a : k) :
    P.ord (algebraMap k F a) = 0 := by
  rw [IsScalarTower.algebraMap_apply k L F, P.ord_algebraMap]

private theorem ord_exists_sub_constant [IsAlgClosed k] (P : Place L F) {t : F}
    {p : k[X]} (ht : Transcendental k t) (h : 0 < P.ord (aeval t p)) :
    ∃ a : k, 0 < P.ord (t - algebraMap k F a) := by
  by_contra! hn
  have hp : p ≠ 0 := fun hp ↦ by simp [hp] at h
  have hpV : aeval t p ≠ 0 :=
    fun hz ↦ hp ((transcendental_iff_injective.mp ht) (hz.trans (map_zero _).symm))
  have hprod (s : Multiset k) (hnz : aeval t (s.map (X - C ·)).prod ≠ 0) :
      P.ord (aeval t (s.map (X - C ·)).prod) ≤ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C] at hnz ⊢
      rw [P.ord_mul (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz)]
      exact add_nonpos (hn a) (ih (right_ne_zero_of_mul hnz))
  conv at h => enter [2, 2]; rw [(IsAlgClosed.splits p).eq_prod_roots]
  have hnz : aeval t (p.roots.map (X - C ·)).prod ≠ 0 :=
    fun hz ↦ hpV (by rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, hz, mul_zero])
  rw [map_mul, aeval_C, P.ord_mul ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hp)) hnz,
    ord_base_constant, zero_add] at h
  exact (not_lt.mpr (hprod _ hnz)) h

/-- Coprime polynomials have at least one unit evaluation on the integral chart. -/
theorem ord_aeval_eq_zero_or_of_isCoprime (P : Place L F) {t : F}
    (ht : 0 ≤ P.ord t) {i j : k[X]} (hcop : IsCoprime i j)
    (hi : aeval t i ≠ 0) (hj : aeval t j ≠ 0) :
    P.ord (aeval t i) = 0 ∨ P.ord (aeval t j) = 0 := by
  let v := P.valuation.addVal
  by_contra! hn
  have hi' : 0 < P.ord (aeval t i) := lt_of_le_of_ne (ord_aeval_over_base_nonneg P ht i) hn.1.symm
  have hj' : 0 < P.ord (aeval t j) := lt_of_le_of_ne (ord_aeval_over_base_nonneg P ht j) hn.2.symm
  have hiV : 0 < v (aeval t i) := by
    rw [show v (aeval t i) = _ from place_addVal_eq_ord P _ hi]
    exact_mod_cast hi'
  have hjV : 0 < v (aeval t j) := by
    rw [show v (aeval t j) = _ from place_addVal_eq_ord P _ hj]
    exact_mod_cast hj'
  obtain ⟨p, q, hbez⟩ := hcop
  have heq := congrArg (aeval t) hbez
  simp only [map_add, map_mul, map_one] at heq
  have hv (p : k[X]) : 0 ≤ v (aeval t p) :=
    (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P ht p)
  have hlt : 0 < v (aeval t p * aeval t i + aeval t q * aeval t j) :=
    v.map_lt_add (by rw [v.map_mul]; exact hiV.trans_le (le_add_of_nonneg_left (hv p)))
      (by rw [v.map_mul]; exact hjV.trans_le (le_add_of_nonneg_left (hv q)))
  rw [heq, v.map_one] at hlt
  exact (lt_irrefl 0) hlt

private theorem addVal_nat_zero [CharZero L] (P : Place L F) {n : ℕ} (hn : n ≠ 0) :
    P.valuation.addVal (n : F) = 0 := by
  let : CharZero F := Algebra.charZero_of_charZero L F
  rw [place_addVal_eq_ord P _ (Nat.cast_ne_zero.mpr hn), ← map_natCast (algebraMap L F),
    P.ord_algebraMap]
  rfl

private theorem addVal_discriminant_pos [CharZero L] (P : Place L F) {a b x y : F}
    (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hx : 0 ≤ P.valuation.addVal x) (ha : 0 ≤ P.valuation.addVal a)
    (hy : 0 < P.valuation.addVal y) (hq : 0 < P.valuation.addVal (3 * x ^ 2 + a)) :
    0 < P.valuation.addVal (4 * a ^ 3 + 27 * b ^ 2) := by
  let v := P.valuation.addVal
  let q := 3 * x ^ 2 + a
  have heq : 4 * a ^ 3 + 27 * b ^ 2 =
      q ^ 2 * (4 * a + 3 * x ^ 2) + (27 * y ^ 2) * (y ^ 2 - 2 * (x ^ 3 + a * x)) := by
    dsimp only [q]
    linear_combination -27 * (b + y ^ 2 - x ^ 3 - a * x) * hcurve
  rw [heq]
  have hn (n : ℕ) (hn : n ≠ 0) : v (n : F) = 0 := addVal_nat_zero P hn
  have hpow {f : F} (hf : 0 ≤ v f) (n : ℕ) : 0 ≤ v (f ^ n) := by
    rw [v.map_pow]
    exact nsmul_nonneg hf _
  have hmul {f g : F} (hf : 0 ≤ v f) (hg : 0 ≤ v g) : 0 ≤ v (f * g) := by
    rw [v.map_mul]
    exact add_nonneg hf hg
  have h1 : 0 ≤ v (4 * a + 3 * x ^ 2) := v.map_le_add
    (hmul (show 0 ≤ v (4 : F) from (hn 4 (by decide)).ge) ha)
    (hmul (show 0 ≤ v (3 : F) from (hn 3 (by decide)).ge) (hpow hx 2))
  have h2 : 0 ≤ v (y ^ 2 - 2 * (x ^ 3 + a * x)) := by
    rw [sub_eq_add_neg]
    apply v.map_le_add (hpow hy.le 2)
    rw [v.map_neg]
    exact hmul (show 0 ≤ v (2 : F) from (hn 2 (by decide)).ge)
      (v.map_le_add (hpow hx 3) (hmul ha hx))
  apply v.map_lt_add
  · rw [v.map_mul, v.map_pow, two_nsmul]
    exact hq.trans_le ((le_add_of_nonneg_right hq.le).trans (le_add_of_nonneg_right h1))
  · rw [v.map_mul, v.map_mul, show v (27 : F) = 0 from hn 27 (by decide),
      zero_add, v.map_pow, two_nsmul]
    exact hy.trans_le ((le_add_of_nonneg_right hy.le).trans (le_add_of_nonneg_right h2))

/-- At a regular value of the base coordinate, the local Weierstrass estimates imply
regularity of the mixed differential coefficient (X 1253–1265). -/
theorem weierstrass_chart_mixed_ord_nonneg [IsAlgClosed k] [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y : F} (ht : Transcendental k t)
    (htInt : 0 ≤ P.ord t) (hy : y ≠ 0)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    (A B : k[X])
    (hΔ : 4 * (aeval t A) ^ 3 + 27 * (aeval t B) ^ 2 ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + aeval t A * x + aeval t B)
    (hunit : P.ord t = 0 → P.valuation.addVal (aeval t A) = 0 ∨ P.valuation.addVal (aeval t B) = 0)
    (hzero : 0 < P.ord t → (↑(2 * P.ord t) : WithTop ℤ) ≤ P.valuation.addVal (aeval t A) ∧
      (↑(3 * P.ord t) : WithTop ℤ) ≤ P.valuation.addVal (aeval t B) ∧
      (P.valuation.addVal (aeval t A) = ↑(2 * P.ord t) ∨
        P.valuation.addVal (aeval t B) = ↑(3 * P.ord t))) :
    0 ≤ P.ord (mixedDerivation d c t x / y) := by
  let v := P.valuation.addVal
  let D := mixedDerivation d c t
  let a := aeval t A
  let b := aeval t B
  have haInt : 0 ≤ v a := (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P htInt A)
  have hbInt : 0 ≤ v b := (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P htInt B)
  have hD (p : k[X]) : D (aeval t p) = 0 := by
    rw [D.map_aeval, show D t = 0 from mixedDerivation_self d c t, smul_zero]
  have h2 : v (2 : F) = 0 := addVal_nat_zero P (n := 2) (by decide)
  have h3 : v (3 : F) = 0 := addVal_nat_zero P (n := 3) (by decide)
  have h6 : v (6 : F) = 0 := addVal_nat_zero P (n := 6) (by decide)
  have hdrop : v x - 1 ≤ v (D x) := by
    have h := mixedDerivation_addVal_bound P d c hd hc t x
    calc
      v x - 1 = v x + (↑(-1 : ℤ) : WithTop ℤ) := by rw [sub_eq_add_neg]; rfl
      _ ≤ v x + (↑(P.ord t - 1) : WithTop ℤ) := by gcongr; omega
      _ ≤ _ := h
  apply (place_addVal_nonneg_iff P _).mp
  change 0 ≤ v (D x / y)
  by_cases hx : v x < 0
  · exact weierstrass_differential_nonneg_of_abscissa_pole v D hcurve hy hx haInt hbInt hdrop
  have hxInt := le_of_not_gt hx
  rcases eq_or_lt_of_le htInt with ht0 | htpos
  · by_cases hdisc : 0 < v (4 * a ^ 3 + 27 * b ^ 2)
    · have hdeval : aeval t (4 * A ^ 3 + 27 * B ^ 2) = 4 * a ^ 3 + 27 * b ^ 2 := by
        simp only [a, b, map_add, map_mul, map_pow, map_ofNat]
      have hv := place_addVal_eq_ord P _ hΔ
      rw [show v (4 * a ^ 3 + 27 * b ^ 2) = _ from hv, ← hdeval] at hdisc
      obtain ⟨s, hs⟩ := ord_exists_sub_constant P ht (by exact_mod_cast hdisc)
      have hkeep (f : F) : v f ≤ v (D f) := by
        rw [show D = mixedDerivation d c (t - algebraMap k F s) from
          (mixedDerivation_sub_constant d c t s).symm]
        have hs' : (0 : WithTop ℤ) ≤ (↑(P.ord (t - algebraMap k F s) - 1) : WithTop ℤ) := by
          exact_mod_cast (show 0 ≤ P.ord (t - algebraMap k F s) - 1 by omega)
        exact (le_add_of_nonneg_right hs').trans (mixedDerivation_addVal_bound P d c hd hc _ f)
      exact weierstrass_differential_nonneg_of_unit_coefficient v D (hD A) (hD B)
        hcurve hy h2 h3 h6 haInt hbInt (hunit ht0.symm) hdrop (fun _ ↦ ⟨hkeep _, hkeep _, hkeep _⟩)
    · have hDInt (f : F) (hf : 0 ≤ v f) : 0 ≤ v (D f) :=
        (place_addVal_nonneg_iff P _).mpr (mixedDerivation_ord_nonneg P d c hd hc htInt
          ((place_addVal_nonneg_iff P _).mp hf))
      have hyInt : 0 ≤ v y := by
        by_contra! hn
        have hsum : 0 ≤ v (x ^ 3 + a * x + b) := by
          apply v.map_le_add _ hbInt
          apply v.map_le_add
          · rw [v.map_pow]
            exact nsmul_nonneg hxInt _
          · rw [v.map_mul]
            exact add_nonneg haInt hxInt
        rw [← hcurve, v.map_pow, two_nsmul] at hsum
        have hh : v y + v y ≤ v y := by simpa only [zero_add] using add_le_add_left hn.le (v y)
        exact (not_lt_of_ge hsum) (hh.trans_lt hn)
      by_cases hy0 : v y = 0
      · exact weierstrass_differential_nonneg_of_unit_ordinate v D hy0 (hDInt x hxInt)
      have hqInt : 0 ≤ v (3 * x ^ 2 + a) := by
        apply v.map_le_add _ haInt
        rw [v.map_mul, h3, zero_add, v.map_pow]
        exact nsmul_nonneg hxInt _
      by_cases hq0 : v (3 * x ^ 2 + a) = 0
      · exact weierstrass_differential_nonneg_of_unit_slope v D (hD A) (hD B)
          hcurve hy hq0 h2 (hDInt y hyInt)
      exact False.elim (hdisc (addVal_discriminant_pos P hcurve hxInt haInt
        (lt_of_le_of_ne hyInt (Ne.symm hy0)) (lt_of_le_of_ne hqInt (Ne.symm hq0))))
  · obtain ⟨ha, hb, hsharp⟩ := hzero htpos
    exact weierstrass_differential_nonneg_at_base_zero v D htpos (hD A) (hD B) hcurve hy hxInt
      h2 h3 h6 ha hb hsharp
      (mixedDerivation_addVal_bound P d c hd hc _ _)
      (mixedDerivation_addVal_bound P d c hd hc _ _)
      (mixedDerivation_addVal_bound P d c hd hc _ _)

end ExoticS4.Characters
