module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local valuation estimates on a Weierstrass chart

The mixed differential in the matching-family pole test is computed by a
derivation that kills the base coordinate. The lemmas below establish
regularity of its coefficient in several local cases.
-/

public section

namespace ExoticS4.Characters

variable {K R : Type*} [Field K] [CommRing R] [Algebra R K]
variable (v : AddValuation K (WithTop ℤ)) (D : Derivation R K K)

private theorem valuation_div_nonneg {z y : K} (hy : y ≠ 0) (h : v y ≤ v z) :
    0 ≤ v (z / y) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [v.map_div]
  lift v z to ℤ using v.ne_top_iff.mpr hz with a ha
  lift v y to ℤ using v.ne_top_iff.mpr hy with b hb
  exact_mod_cast sub_nonneg.mpr (by exact_mod_cast h : b ≤ a)

private theorem weierstrass_derivative_eq {A B x y : K}
    (hA : D A = 0) (hB : D B = 0) (h : y ^ 2 = x ^ 3 + A * x + B) :
    (3 * x ^ 2 + A) * D x = 2 * y * D y := by
  have hd := congrArg D h
  simp only [map_add, D.leibniz_pow, D.leibniz, hA, hB, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, pow_one, mul_zero, add_zero, Nat.cast_ofNat] at hd
  linear_combination -hd

private theorem weierstrass_slope_derivative_eq {A x : K} (hA : D A = 0) :
    D (3 * x ^ 2 + A) = 6 * x * D x := by
  have h3 : D (3 : K) = 0 := by simpa using D.map_natCast 3
  simp only [map_add, D.leibniz, D.leibniz_pow, hA, h3, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, pow_one, mul_zero, add_zero, Nat.cast_ofNat]
  ring

/-- An integral normalized Weierstrass chart with a unit ordinate has a regular
differential coefficient whenever the derivative of the abscissa is integral. -/
theorem weierstrass_differential_nonneg_of_unit_ordinate {x y : K}
    (hy : v y = 0) (hdx : 0 ≤ v (D x)) : 0 ≤ v (D x / y) := by
  apply valuation_div_nonneg v
  · intro h
    simp [h] at hy
  · exact hy ▸ hdx

/-- When the slope is a unit, differentiating the equation expresses the
differential coefficient in terms of the derivative of the ordinate. -/
theorem weierstrass_differential_nonneg_of_unit_slope {A B x y : K}
    (hA : D A = 0) (hB : D B = 0) (h : y ^ 2 = x ^ 3 + A * x + B) (hy : y ≠ 0)
    (hQ : v (3 * x ^ 2 + A) = 0) (h2 : v (2 : K) = 0) (hdy : 0 ≤ v (D y)) :
    0 ≤ v (D x / y) := by
  apply valuation_div_nonneg v hy
  have hv := congrArg v (weierstrass_derivative_eq D hA hB h)
  simp only [v.map_mul, hQ, h2, zero_add] at hv
  rw [hv]
  exact le_add_of_nonneg_right hdy

/-- At a singular finite nonzero base fibre, coprimality makes the abscissa a
unit. The two differentiated identities give complementary estimates: use
the slope derivative when the slope has larger order than the ordinate,
and use the ordinate derivative in the other case. -/
theorem weierstrass_differential_nonneg_of_unit_abscissa {A B x y : K}
    (hA : D A = 0) (hB : D B = 0) (h : y ^ 2 = x ^ 3 + A * x + B) (hy : y ≠ 0)
    (hx : v x = 0) (h2 : v (2 : K) = 0) (h6 : v (6 : K) = 0)
    (hdy : v y ≤ v (D y)) (hdQ : v (3 * x ^ 2 + A) ≤ v (D (3 * x ^ 2 + A))) :
    0 ≤ v (D x / y) := by
  apply valuation_div_nonneg v hy
  have hD := weierstrass_slope_derivative_eq D (x := x) hA
  rw [hD, v.map_mul, v.map_mul, h6, hx, zero_add, zero_add] at hdQ
  by_cases hle : v y ≤ v (3 * x ^ 2 + A)
  · exact hle.trans hdQ
  have hfin : v (3 * x ^ 2 + A) ≠ ⊤ := ne_top_of_lt (lt_of_not_ge hle)
  have he := congrArg v (weierstrass_derivative_eq D hA hB h)
  simp only [v.map_mul, h2, zero_add] at he
  apply (WithTop.add_le_add_iff_left hfin).mp
  rw [he]
  exact add_le_add (le_of_not_ge hle) hdy

/-- At a pole of the abscissa in an integral Weierstrass chart, the cubic term
has strictly least order. The ordinate therefore has order three halves that
of the abscissa, which offsets the loss of at most one order under derivation. -/
theorem weierstrass_differential_nonneg_of_abscissa_pole {A B x y : K}
    (h : y ^ 2 = x ^ 3 + A * x + B) (hy : y ≠ 0) (hx : v x < 0)
    (hA : 0 ≤ v A) (hB : 0 ≤ v B) (hdx : v x - 1 ≤ v (D x)) :
    0 ≤ v (D x / y) := by
  apply valuation_div_nonneg v hy
  have hxfin := ne_top_of_lt hx
  lift v x to ℤ using hxfin with m hm
  lift v y to ℤ using v.ne_top_iff.mpr hy with n hn
  have hmneg : m < 0 := by exact_mod_cast hx
  have h3m : (↑(3 * m) : WithTop ℤ) < m := by exact_mod_cast (by omega : 3 * m < m)
  have hcub : v (x ^ 3) = (↑(3 * m) : WithTop ℤ) := by
    rw [v.map_pow, ← hm, ← WithTop.coe_nsmul, nsmul_eq_mul]
    simp
  have hAx : v (x ^ 3) < v (A * x) := by
    rw [hcub, v.map_mul, ← hm]
    exact h3m.trans_le (le_add_of_nonneg_left hA)
  have hxb : v (x ^ 3) < v B := by rw [hcub]; exact h3m.trans (hx.trans_le hB)
  have he := congrArg v h
  rw [add_assoc, v.map_add_eq_of_lt_left (v.map_lt_add hAx hxb), hcub,
    v.map_pow, ← hn, ← WithTop.coe_nsmul, nsmul_eq_mul] at he
  have hmn : 2 * n = 3 * m := by exact_mod_cast he
  calc
    (n : WithTop ℤ) ≤ (↑(m - 1) : WithTop ℤ) := by exact_mod_cast (by omega : n ≤ m - 1)
    _ ≤ v (D x) := by exact_mod_cast hdx

private theorem derivative_order_bounds {A B x y : K} {e m n d : ℤ}
    (hA : D A = 0) (hB : D B = 0) (h : y ^ 2 = x ^ 3 + A * x + B)
    (hx : v x = m) (hy : v y = n) (hd : v (D x) = d)
    (h2 : v (2 : K) = 0) (h6 : v (6 : K) = 0)
    (hdy : v y + (↑(e - 1) : WithTop ℤ) ≤ v (D y))
    (hdQ : v (3 * x ^ 2 + A) + (↑(e - 1) : WithTop ℤ) ≤ v (D (3 * x ^ 2 + A))) :
    ∃ a : ℤ, v (3 * x ^ 2 + A) = a ∧ a + e - 1 ≤ m + d ∧ 2 * n + e - 1 ≤ a + d := by
  rw [weierstrass_slope_derivative_eq D hA, v.map_mul, v.map_mul, h6, zero_add, hx, hd,
    ← WithTop.coe_add] at hdQ
  have ha : v (3 * x ^ 2 + A) ≠ ⊤ := by
    intro ht
    rw [ht, WithTop.top_add] at hdQ
    simp at hdQ
  lift v (3 * x ^ 2 + A) to ℤ using ha with a ha'
  have he := congrArg v (weierstrass_derivative_eq D hA hB h)
  simp only [v.map_mul, h2, hy, hd, ← ha', zero_add, ← WithTop.coe_add] at he
  rw [hy, ← WithTop.coe_add] at hdy
  have hsum : (↑(n + (e - 1) + n) : WithTop ℤ) ≤ (↑(a + d) : WithTop ℤ) := by
    rw [WithTop.coe_add, he, add_comm (n : WithTop ℤ)]
    exact add_le_add_left hdy _
  refine ⟨a, rfl, ?_, ?_⟩
  · have hh : a + (e - 1) ≤ m + d := by exact_mod_cast hdQ
    omega
  · have hh : n + (e - 1) + n ≤ a + d := by exact_mod_cast hsum
    omega

/-- At the zero of a normalized base chart, if the Weierstrass coefficients
have orders at least twice and three times the base order, with at least one
bound attained, the mixed differential coefficient is integral. The derivative
bounds are those obtained by fixing a uniformizer in the parameter chart. -/
theorem weierstrass_differential_nonneg_at_base_zero {A B x y : K} {e : ℤ}
    (he : 0 < e) (hA : D A = 0) (hB : D B = 0) (h : y ^ 2 = x ^ 3 + A * x + B)
    (hy : y ≠ 0) (hx : 0 ≤ v x)
    (h2 : v (2 : K) = 0) (h3 : v (3 : K) = 0) (h6 : v (6 : K) = 0)
    (hAv : (↑(2 * e) : WithTop ℤ) ≤ v A) (hBv : (↑(3 * e) : WithTop ℤ) ≤ v B)
    (hsharp : v A = ↑(2 * e) ∨ v B = ↑(3 * e))
    (hdx : v x + (↑(e - 1) : WithTop ℤ) ≤ v (D x))
    (hdy : v y + (↑(e - 1) : WithTop ℤ) ≤ v (D y))
    (hdQ : v (3 * x ^ 2 + A) + (↑(e - 1) : WithTop ℤ) ≤ v (D (3 * x ^ 2 + A))) :
    0 ≤ v (D x / y) := by
  apply valuation_div_nonneg v hy
  by_cases hd : D x = 0
  · simp [hd]
  have hx0 : x ≠ 0 := by
    intro hx0
    exact hd (by simp [hx0])
  lift v x to ℤ using v.ne_top_iff.mpr hx0 with m hm
  lift v y to ℤ using v.ne_top_iff.mpr hy with n hn
  lift v (D x) to ℤ using v.ne_top_iff.mpr hd with d hd'
  have hm0 : 0 ≤ m := by exact_mod_cast hx
  have hdmin : m + (e - 1) ≤ d := by exact_mod_cast hdx
  have hv : (↑(2 * n) : WithTop ℤ) = v (x ^ 3 + A * x + B) := by
    rw [← h, v.map_pow, ← hn, ← WithTop.coe_nsmul, nsmul_eq_mul]
    simp
  have hcub : v (x ^ 3) = (↑(3 * m) : WithTop ℤ) := by
    rw [v.map_pow, ← hm, ← WithTop.coe_nsmul, nsmul_eq_mul]
    simp
  have hprod : (↑(2 * e + m) : WithTop ℤ) ≤ v (A * x) := by
    rw [v.map_mul, ← hm, WithTop.coe_add]
    exact add_le_add_left hAv _
  suffices n ≤ d by exact_mod_cast this
  rcases lt_trichotomy m e with hme | rfl | hem
  · have hlt : v (x ^ 3) < v (A * x + B) := by
      rw [hcub]
      apply v.map_lt_add
      · exact (WithTop.coe_lt_coe.mpr (by omega : 3 * m < 2 * e + m)).trans_le hprod
      · exact (WithTop.coe_lt_coe.mpr (by omega : 3 * m < 3 * e)).trans_le hBv
    rw [add_assoc, v.map_add_eq_of_lt_left hlt, hcub] at hv
    have hh : 2 * n = 3 * m := by exact_mod_cast hv
    omega
  · obtain ⟨a, _, h1, h2⟩ := derivative_order_bounds v D (e := m) hA hB h hm.symm hn.symm hd'.symm
      h2 h6 (by simpa only [← hn] using hdy) hdQ
    omega
  · by_cases hb : v B = (↑(3 * e) : WithTop ℤ)
    · have hlt : v B < v (x ^ 3 + A * x) := by
        rw [hb]
        apply v.map_lt_add
        · rw [hcub]; exact_mod_cast (by omega : 3 * e < 3 * m)
        · exact (WithTop.coe_lt_coe.mpr (by omega : 3 * e < 2 * e + m)).trans_le hprod
      rw [v.map_add_eq_of_lt_right hlt, hb] at hv
      have hh : 2 * n = 3 * e := by exact_mod_cast hv
      omega
    · have ha := hsharp.resolve_right hb
      have hq : v (3 * x ^ 2 + A) = (↑(2 * e) : WithTop ℤ) := by
        rw [v.map_add_eq_of_lt_right, ha]
        rw [ha, v.map_mul, h3, zero_add, v.map_pow, ← hm, ← WithTop.coe_nsmul, nsmul_eq_mul]
        exact_mod_cast (by omega : 2 * e < 2 * m)
      have hlow : (↑(3 * e) : WithTop ℤ) ≤ v (x ^ 3 + A * x + B) := by
        apply v.map_le_add _ hBv
        apply v.map_le_add
        · rw [hcub]; exact_mod_cast (by omega : 3 * e ≤ 3 * m)
        · exact (WithTop.coe_le_coe.mpr (by omega : 3 * e ≤ 2 * e + m)).trans hprod
      rw [← hv] at hlow
      have hne : 3 * e ≤ 2 * n := by exact_mod_cast hlow
      obtain ⟨a, hqa, _, hbnd⟩ := derivative_order_bounds v D (e := e) hA hB h
        hm.symm hn.symm hd'.symm h2 h6 (by simpa only [← hn] using hdy) hdQ
      have heq : 2 * e = a := by rw [hq] at hqa; exact_mod_cast hqa
      omega

/-- If the normalized Weierstrass coefficients are integral and one is a unit,
then the mixed differential has no pole. At integral abscissae, it suffices
that the derivation does not lower the orders of the abscissa, ordinate, and
slope. At an abscissa pole it may lower the order by one. -/
theorem weierstrass_differential_nonneg_of_unit_coefficient {A B x y : K}
    (hA : D A = 0) (hB : D B = 0) (h : y ^ 2 = x ^ 3 + A * x + B) (hy : y ≠ 0)
    (h2 : v (2 : K) = 0) (h3 : v (3 : K) = 0) (h6 : v (6 : K) = 0)
    (hAv : 0 ≤ v A) (hBv : 0 ≤ v B) (hunit : v A = 0 ∨ v B = 0)
    (hdx : v x - 1 ≤ v (D x))
    (hD : 0 ≤ v x → v x ≤ v (D x) ∧ v y ≤ v (D y) ∧
      v (3 * x ^ 2 + A) ≤ v (D (3 * x ^ 2 + A))) :
    0 ≤ v (D x / y) := by
  by_cases hx : v x < 0
  · exact weierstrass_differential_nonneg_of_abscissa_pole v D h hy hx hAv hBv hdx
  have hx0 := le_of_not_gt hx
  obtain ⟨hDx, hDy, hDQ⟩ := hD hx0
  by_cases hxunit : v x = 0
  · exact weierstrass_differential_nonneg_of_unit_abscissa v D hA hB h hy hxunit h2 h6 hDy hDQ
  have hxpos := lt_of_le_of_ne hx0 (Ne.symm hxunit)
  by_cases hyunit : v y = 0
  · exact weierstrass_differential_nonneg_of_unit_ordinate v D hyunit (hx0.trans hDx)
  have hy0 : 0 ≤ v y := by
    by_contra! hneg
    have hsum : 0 ≤ v (x ^ 3 + A * x + B) := by
      apply v.map_le_add _ hBv
      apply v.map_le_add
      · rw [v.map_pow, three_nsmul]
        exact add_nonneg hx0 (add_nonneg hx0 hx0)
      · rw [v.map_mul]
        exact add_nonneg hAv hx0
    rw [← h, v.map_pow, two_nsmul] at hsum
    have hh : v y + v y ≤ v y := by simpa only [zero_add] using add_le_add_left hneg.le (v y)
    exact (not_lt_of_ge hsum) (hh.trans_lt hneg)
  by_cases hQunit : v (3 * x ^ 2 + A) = 0
  · exact weierstrass_differential_nonneg_of_unit_slope v D hA hB h hy hQunit h2 (hy0.trans hDy)
  have hypos := lt_of_le_of_ne hy0 (Ne.symm hyunit)
  have pos_add {r s : WithTop ℤ} (hr : 0 < r) (hs : 0 ≤ s) : 0 < r + s :=
    hr.trans_le (le_add_of_nonneg_right hs)
  have hxsq : 0 < v (3 * x ^ 2) := by
    rw [v.map_mul, h3, zero_add, v.map_pow, two_nsmul]
    exact pos_add hxpos hxpos.le
  have hQpos : 0 < v (3 * x ^ 2 + A) :=
    lt_of_le_of_ne (v.map_le_add hxsq.le hAv) (fun heq ↦ hQunit heq.symm)
  have hApos : 0 < v A := by
    have heq : A = (3 * x ^ 2 + A) - 3 * x ^ 2 := by ring
    rw [heq, sub_eq_add_neg]
    apply v.map_lt_add hQpos
    simpa only [v.map_neg] using hxsq
  have hBpos : 0 < v B := by
    have heq : B = y ^ 2 - (x ^ 3 + A * x) := by linear_combination -h
    rw [heq, sub_eq_add_neg]
    apply v.map_lt_add
    · rw [v.map_pow, two_nsmul]
      exact pos_add hypos hypos.le
    · rw [v.map_neg]
      apply v.map_lt_add
      · rw [v.map_pow, three_nsmul]
        exact pos_add hxpos (add_nonneg hx0 hx0)
      · rw [v.map_mul]
        exact pos_add hApos hxpos.le
  exact (hunit.elim hApos.ne' hBpos.ne').elim

/-- Scaling to the normalized chart multiplies the differential coefficient by
the inverse square of the base coordinate. The coefficient on the original
chart is therefore regular whenever both the normalized coefficient and the
base coordinate are integral. -/
theorem weierstrass_differential_nonneg_of_scaled {t x y : K}
    (ht : t ≠ 0) (hy : y ≠ 0) (hDt : D t = 0) (hvt : 0 ≤ v t)
    (hscaled : 0 ≤ v (D (t ^ 4 * x) / (t ^ 6 * y))) :
    0 ≤ v (D x / y) := by
  have hscale : D (t ^ 4 * x) = t ^ 4 * D x := by
    simp only [D.leibniz, D.leibniz_pow, hDt, smul_zero, mul_zero, add_zero, smul_eq_mul]
  have hcoeff : D x / y = t ^ 2 * (D (t ^ 4 * x) / (t ^ 6 * y)) := by
    rw [hscale]
    field_simp
  rw [hcoeff, v.map_mul, v.map_pow, two_nsmul]
  exact add_nonneg (add_nonneg hvt hvt) hscaled

end ExoticS4.Characters
