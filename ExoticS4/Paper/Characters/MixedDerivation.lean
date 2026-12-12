module

public import ExoticS4.Paper.Characters.MatchingSpreading
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.RingTheory.Valuation.ToAdditive

/-!
# Orders of mixed derivations

The alternating product of two derivations preserving a valuation ring loses at most
one order from the product of the arguments. This provides the local ramification
factor for the two-form in X 1257–1265.
-/

@[expose] public section

open TauCeti Polynomial

namespace ExoticS4.Characters

variable {L F : Type*} [Field L] [Field F] [Algebra L F]
  {k : Type*} [Field k] [Algebra k F]

/-- The determinant with first coordinate `t`, as a derivation over the ground field. -/
noncomputable def mixedDerivation (d c : Derivation k F F) (t : F) : Derivation k F F :=
  d t • c - c t • d

@[simp] theorem mixedDerivation_apply (d c : Derivation k F F) (t f : F) :
    mixedDerivation d c t f = d t * c f - c t * d f := rfl

/-- The mixed derivation fixes its first coordinate. -/
theorem mixedDerivation_self (d c : Derivation k F F) (t : F) :
    mixedDerivation d c t t = 0 := by
  simp [mul_comm]

/-- Translating the base coordinate by a ground-field constant preserves the mixed derivation. -/
theorem mixedDerivation_sub_constant (d c : Derivation k F F) (t : F) (a : k) :
    mixedDerivation d c (t - algebraMap k F a) = mixedDerivation d c t := by
  ext f
  simp

/-- Changing to the inverse base coordinate transforms the mixed derivation by its derivative. -/
theorem mixedDerivation_inv (d c : Derivation k F F) (t : F) :
    mixedDerivation d c t⁻¹ = -t⁻¹ ^ 2 • mixedDerivation d c t := by
  ext f
  simp only [mixedDerivation_apply, Derivation.leibniz_inv, smul_eq_mul,
    smul_apply]
  ring

variable (P : Place L F)

/-- A polynomial with coefficients in the constant field preserves integrality. -/
theorem ord_aeval_nonneg {t : F} (ht : 0 ≤ P.ord t) (p : L[X]) :
    0 ≤ P.ord (aeval t p) :=
  P.mem_integers_iff_ord_nonneg.mp
    (P.adjoin_le_integers_iff.mpr (P.mem_integers_iff_ord_nonneg.mpr ht) _
      (p.aeval_mem_adjoin_singleton L t))

/-- At a positive-order input, a polynomial with nonzero constant term evaluates to a unit. -/
theorem ord_aeval_eq_zero {t : F} (ht : 0 < P.ord t) {p : L[X]}
    (hp : p.coeff 0 ≠ 0) : P.ord (aeval t p) = 0 := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  rw [← X_mul_divX_add p, map_add, map_mul, aeval_X, aeval_C]
  let v := aeval t p.divX
  have hv : 0 ≤ P.ord v := ord_aeval_nonneg P ht.le _
  by_cases hv0 : v = 0
  · simp [show aeval t p.divX = 0 from hv0, P.ord_algebraMap]
  rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero ht0 hv0) ((_root_.map_ne_zero _).mpr hp),
    P.ord_mul ht0 hv0, P.ord_algebraMap, min_eq_right (by omega)]
  rw [P.ord_mul ht0 hv0, P.ord_algebraMap]
  omega

private theorem derivation_aeval_integral {d : Derivation k F F} {t : F}
    (ht : t ∈ P.integers) (hd : d t ∈ P.integers)
    (hc : ∀ a : L, d (algebraMap L F a) ∈ P.integers) (p : L[X]) :
    d (aeval t p) ∈ P.integers := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact P.integers.toSubring.add_mem hp hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      d.leibniz, d.leibniz_pow, smul_eq_mul]
    exact P.integers.toSubring.add_mem
      (P.integers.toSubring.mul_mem (P.algebraMap_mem_integers a)
        (P.integers.nsmul_mem (P.integers.toSubring.mul_mem (P.integers.pow_mem ht _) hd) _))
      (P.integers.toSubring.mul_mem (P.integers.pow_mem ht _) (hc a))

theorem derivation_ord_nonneg_of_chart {d : Derivation k F F} {t : F}
    (ht : 0 ≤ P.ord t) (hd : 0 ≤ P.ord (d t))
    (hc : ∀ a : L, 0 ≤ P.ord (d (algebraMap L F a)))
    (hquot : ∀ f, 0 ≤ P.ord f →
      ∃ p q : L[X], aeval t q ≠ 0 ∧ P.ord (aeval t q) = 0 ∧ f = aeval t p / aeval t q)
    (f : F) (hf : 0 ≤ P.ord f) : 0 ≤ P.ord (d f) := by
  obtain ⟨p, q, hq, hqOrd, rfl⟩ := hquot f hf
  have hqInv : (aeval t q)⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, hqOrd, neg_zero]
  have hev (s : L[X]) : aeval t s ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (ord_aeval_nonneg P ht s)
  have hder (s : L[X]) : d (aeval t s) ∈ P.integers :=
    derivation_aeval_integral P (P.mem_integers_iff_ord_nonneg.mpr ht)
      (P.mem_integers_iff_ord_nonneg.mpr hd)
      (fun a ↦ P.mem_integers_iff_ord_nonneg.mpr (hc a)) s
  apply P.mem_integers_iff_ord_nonneg.mp
  rw [div_eq_mul_inv, d.leibniz, d.leibniz_inv]
  let R := P.integers.toSubring
  exact R.add_mem (R.mul_mem (hev _) (R.mul_mem (R.neg_mem (R.pow_mem hqInv _)) (hder _)))
    (R.mul_mem hqInv (hder _))

/-- The mixed derivation preserves the valuation ring when the first coordinate is integral. -/
theorem mixedDerivation_ord_nonneg (d c : Derivation k F F)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    {t f : F} (ht : 0 ≤ P.ord t) (hf : 0 ≤ P.ord f) :
    0 ≤ P.ord (mixedDerivation d c t f) := by
  simp only [← P.mem_integers_iff_ord_nonneg] at hd hc ht hf ⊢
  exact P.integers.toSubring.sub_mem (P.integers.toSubring.mul_mem (hd t ht) (hc f hf))
    (P.integers.toSubring.mul_mem (hc t ht) (hd f hf))

/-- The mixed determinant loses at most one order from the sum of the argument orders.
The terms differentiating the uniformizer in both arguments cancel (X 1257–1265). -/
theorem mixedDerivation_ord_bound (d c : Derivation k F F)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    {t f : F} (hmix : mixedDerivation d c t f ≠ 0) :
    P.ord t + P.ord f - 1 ≤ P.ord (mixedDerivation d c t f) := by
  have ht : t ≠ 0 := fun h ↦ hmix (by simp [h])
  have hf : f ≠ 0 := fun h ↦ hmix (by simp [h])
  obtain ⟨π, hπ, hπOrd⟩ := P.exists_ne_zero_ord_eq 1
  have hu := P.isUniformizer_iff_ord_eq_one.mpr hπOrd
  obtain ⟨u, htu⟩ := P.exists_eq_zpow_mul_unit hu ht
  obtain ⟨v, hfv⟩ := P.exists_eq_zpow_mul_unit hu hf
  set e := P.ord t
  set m := P.ord f
  let r : F := (u : P.integers)
  let s : F := (v : P.integers)
  change t = π ^ e * r at htu
  change f = π ^ m * s at hfv
  let b := π * mixedDerivation d c r s +
    (e : F) * r * mixedDerivation d c π s + (m : F) * s * mixedDerivation d c r π
  have hfactor : mixedDerivation d c t f = (π ^ e * π ^ m / π) * b := by
    rw [htu, hfv]
    simp only [b, mixedDerivation_apply, d.leibniz, c.leibniz, d.leibniz_zpow, c.leibniz_zpow,
      smul_eq_mul, zsmul_eq_mul, zpow_sub₀ hπ, zpow_one]
    field_simp [hπ]
    ring
  have hreg : 0 ≤ P.ord b := by
    have hπ0 : 0 ≤ P.ord π := by omega
    have hr : 0 ≤ P.ord r := P.mem_integers_iff_ord_nonneg.mp (u : P.integers).property
    have hs : 0 ≤ P.ord s := P.mem_integers_iff_ord_nonneg.mp (v : P.integers).property
    have he (n : ℤ) : (n : F) ∈ P.integers := by
      rw [← map_intCast (algebraMap L F)]
      exact P.algebraMap_mem_integers _
    simp only [← P.mem_integers_iff_ord_nonneg] at hπ0 hr hs ⊢
    have hm x y hx hy := P.mem_integers_iff_ord_nonneg.mpr
      (mixedDerivation_ord_nonneg P d c hd hc (t := x) (f := y)
        (P.mem_integers_iff_ord_nonneg.mp hx) (P.mem_integers_iff_ord_nonneg.mp hy))
    let R := P.integers.toSubring
    exact R.add_mem (R.add_mem (R.mul_mem hπ0 (hm r s hr hs))
      (R.mul_mem (R.mul_mem (he e) hr) (hm π s hπ0 hs)))
      (R.mul_mem (R.mul_mem (he m) hs) (hm r π hr hπ0))
  rw [hfactor] at hmix ⊢
  rw [P.ord_mul (left_ne_zero_of_mul hmix) (right_ne_zero_of_mul hmix),
    P.ord_div (mul_ne_zero (zpow_ne_zero _ hπ) (zpow_ne_zero _ hπ)) hπ,
    P.ord_mul (zpow_ne_zero _ hπ) (zpow_ne_zero _ hπ), P.ord_zpow, P.ord_zpow, hπOrd]
  omega


/-- The additive valuation equals the place order away from zero. -/
theorem place_addVal_eq_ord (f : F) (hf : f ≠ 0) :
    P.valuation.addVal f = (P.ord f : WithTop ℤ) :=
  Valuation.addVal_eq_coe.mpr (P.valuation_eq_exp_neg_ord hf)

/-- Nonnegativity of the additive valuation agrees with the place regularity test. -/
theorem place_addVal_nonneg_iff (f : F) :
    0 ≤ P.valuation.addVal f ↔ 0 ≤ P.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [place_addVal_eq_ord P f hf]
  exact_mod_cast (Iff.rfl : 0 ≤ P.ord f ↔ 0 ≤ P.ord f)

/-- The mixed order bound including the value at zero, as needed by the local
Weierstrass estimates. -/
theorem mixedDerivation_addVal_bound (d c : Derivation k F F)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f)) (t f : F) :
    P.valuation.addVal f + (↑(P.ord t - 1) : WithTop ℤ) ≤
      P.valuation.addVal (mixedDerivation d c t f) := by
  by_cases hm : mixedDerivation d c t f = 0
  · simp [hm]
  have hf : f ≠ 0 := fun h ↦ hm (by simp [h])
  rw [place_addVal_eq_ord P f hf, place_addVal_eq_ord P _ hm, ← WithTop.coe_add, WithTop.coe_le_coe]
  have := mixedDerivation_ord_bound P d c hd hc hm
  omega

section RationalParameter

variable {L : Type*} [Field L] [Algebra k L]

/-- The parameter derivative sends the parameter to one. -/
@[simp] theorem parameterDerivation_X : parameterDerivation L RatFunc.X = 1 := by
  change (kaehlerBasisRatFunc L).coord () (KaehlerDifferential.D L (RatFunc L) RatFunc.X) = 1
  rw [← kaehlerBasisRatFunc_apply L (), Module.Basis.coord_apply, Module.Basis.repr_self]
  exact Finsupp.single_eq_same

@[simp] theorem parameterDerivation_C (a : L) : parameterDerivation L (RatFunc.C a) = 0 := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (parameterDerivation L).map_algebraMap a

private theorem aeval_ratFunc_X (p : L[X]) :
    aeval RatFunc.X p = algebraMap L[X] (RatFunc L) p := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

private theorem finite_chart_quotient {p : L[X]} (hp : Irreducible p)
    (f : RatFunc L) (hf : 0 ≤ (Place.adicOfIrreducible hp).ord f) :
    ∃ n d : L[X], aeval (RatFunc.X : RatFunc L) d ≠ 0 ∧
      (Place.adicOfIrreducible hp).ord (aeval RatFunc.X d) = 0 ∧
      f = aeval RatFunc.X n / aeval RatFunc.X d := by
  refine ⟨f.num, f.denom, ?_, ?_, ?_⟩
  · rw [aeval_ratFunc_X]
    exact RatFunc.algebraMap_ne_zero f.denom_ne_zero
  · rw [aeval_ratFunc_X]
    exact Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd hp
      (fun h ↦ (not_lt.mpr hf) ((Place.ord_adicOfIrreducible_neg_iff hp).mpr h))
  · simpa only [aeval_ratFunc_X] using (RatFunc.num_div_denom f).symm

/-- Evaluate the degree-`n` reversal in the inverse chart. -/
theorem aeval_reflect_inv_mul_pow {t : F} (ht : t ≠ 0)
    {p : k[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    aeval t⁻¹ (reflect n p) * t ^ n = aeval t p := by
  let := invertibleOfNonzero ht
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap k F) t n p hp
  simpa only [aeval_def, invOf_eq_inv] using h

private theorem infinity_chart_quotient (f : RatFunc L) (hf : 0 ≤ (Place.infty L).ord f) :
    ∃ p q : L[X], aeval (RatFunc.X : RatFunc L)⁻¹ q ≠ 0 ∧
      (Place.infty L).ord (aeval (RatFunc.X : RatFunc L)⁻¹ q) = 0 ∧
      f = aeval (RatFunc.X : RatFunc L)⁻¹ p / aeval (RatFunc.X : RatFunc L)⁻¹ q := by
  let n := f.denom.natDegree
  have hn : f.num.natDegree ≤ n := by
    rw [Place.ord_infty, RatFunc.intDegree] at hf
    omega
  have hnum := aeval_reflect_inv_mul_pow (F := RatFunc L) RatFunc.X_ne_zero hn
  have hden := aeval_reflect_inv_mul_pow (F := RatFunc L) (p := f.denom) RatFunc.X_ne_zero le_rfl
  rw [aeval_ratFunc_X] at hnum hden
  have hq : aeval (RatFunc.X : RatFunc L)⁻¹ (reflect n f.denom) ≠ 0 :=
    left_ne_zero_of_mul (hden ▸ RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  refine ⟨reflect n f.num, reflect n f.denom, hq, ?_, ?_⟩
  · apply ord_aeval_eq_zero
    · rw [Place.ord_infty_inv_X]
      decide
    · rw [coeff_reflect, revAt_le (Nat.zero_le n), Nat.sub_zero]
      exact leadingCoeff_ne_zero.mpr f.denom_ne_zero
  · calc
      f = algebraMap L[X] (RatFunc L) f.num / algebraMap L[X] (RatFunc L) f.denom :=
        (RatFunc.num_div_denom f).symm
      _ = _ := by
        rw [← hnum, ← hden]
        exact mul_div_mul_right _ _ (pow_ne_zero n RatFunc.X_ne_zero)

private theorem derivation_ord_nonneg_finite {d : Derivation k (RatFunc L) (RatFunc L)}
    {p : L[X]} (hp : Irreducible p) (hd : 0 ≤ (Place.adicOfIrreducible hp).ord (d RatFunc.X))
    (hc : ∀ a : L, 0 ≤ (Place.adicOfIrreducible hp).ord (d (RatFunc.C a))) :
    ∀ f, 0 ≤ (Place.adicOfIrreducible hp).ord f → 0 ≤ (Place.adicOfIrreducible hp).ord (d f) := by
  apply derivation_ord_nonneg_of_chart _ (t := RatFunc.X) _ hd _ (finite_chart_quotient hp)
  · exact (Place.adicOfIrreducible hp).mem_integers_iff_ord_nonneg.mp
      (Place.X_mem_integers_adicOfIrreducible hp)
  · simpa only [RatFunc.algebraMap_eq_C] using hc

private theorem derivation_ord_nonneg_infty {d : Derivation k (RatFunc L) (RatFunc L)}
    (hd : 0 ≤ (Place.infty L).ord (d RatFunc.X⁻¹))
    (hc : ∀ a : L, 0 ≤ (Place.infty L).ord (d (RatFunc.C a))) :
    ∀ f, 0 ≤ (Place.infty L).ord f → 0 ≤ (Place.infty L).ord (d f) := by
  apply derivation_ord_nonneg_of_chart _ (t := RatFunc.X⁻¹) _ hd _ infinity_chart_quotient
  · rw [Place.ord_infty_inv_X]
    decide
  · simpa only [RatFunc.algebraMap_eq_C] using hc

/-- Coefficient derivations preserve the valuation ring at every finite parameter place. -/
theorem coefficientDerivation_ord_nonneg_finite (δ : Derivation k L L)
    {p : L[X]} (hp : Irreducible p) :
    ∀ f, 0 ≤ (Place.adicOfIrreducible hp).ord f →
      0 ≤ (Place.adicOfIrreducible hp).ord (coefficientDerivation δ f) := by
  apply derivation_ord_nonneg_finite hp
  · simp
  · intro a
    rw [coefficientDerivation_C, ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap]

/-- Parameter differentiation preserves the valuation ring at every finite parameter place. -/
theorem parameterDerivation_ord_nonneg_finite {p : L[X]} (hp : Irreducible p) :
    ∀ f, 0 ≤ (Place.adicOfIrreducible hp).ord f →
      0 ≤ (Place.adicOfIrreducible hp).ord (parameterDerivation L f) := by
  apply derivation_ord_nonneg_finite (k := L) hp <;> simp

/-- Coefficient derivations preserve the valuation ring at infinity. -/
theorem coefficientDerivation_ord_nonneg_infty (δ : Derivation k L L) :
    ∀ f, 0 ≤ (Place.infty L).ord f →
      0 ≤ (Place.infty L).ord (coefficientDerivation δ f) := by
  apply derivation_ord_nonneg_infty
  · simp [Derivation.leibniz_inv]
  · intro a
    rw [coefficientDerivation_C, ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap]

/-- Differentiation in the inverse parameter, `-τ² ∂/∂τ`, preserves the ring at infinity. -/
theorem inverseParameterDerivation_ord_nonneg :
    ∀ f, 0 ≤ (Place.infty L).ord f →
      0 ≤ (Place.infty L).ord ((-(RatFunc.X : RatFunc L) ^ 2 • parameterDerivation L) f) := by
  apply derivation_ord_nonneg_infty (k := L)
  · simp [Derivation.leibniz_inv, smul_apply, smul_eq_mul, RatFunc.X_ne_zero]
  · intro a
    simp [smul_apply]

end RationalParameter

end ExoticS4.Characters
