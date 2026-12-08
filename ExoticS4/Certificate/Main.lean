module

public import ExoticS4.Certificate.Quartic
public import ExoticS4.Certificate.Data
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum

/-!
# The numerical certificate of Proposition 3.2

## What the paper does

In the proof of Proposition 3.2 ("The obstruction to rational variation") the matching surface
is fibred over the `T`-line with generic fibre the double cover `(UZ)² = F(U)` of the `U`-line,
where `F` is a binary quartic over `k(T)` with coefficients `(a₄, a₃, a₂, a₁, a₀)`. The paper
needs the function `J₄² / I³` of the quartic invariants to have degree 36 in `T`. It observes
that `i = T⁶ I` and `j₄ = T⁹ J₄` are polynomials of degrees at most 12 and 18, that it suffices
for both bounds to be attained and for `i`, `j₄` to be coprime, and that these are open
conditions on the parameters `(q, Q, h, H')`, so that one specialisation suffices. The
certificate is the specialisation `(q, Q, h, H') = (2, 3, 1, 2)`, further reduced modulo 101:
the paper prints `x, y, B`, the coefficients of `i, j₄` modulo 101, and the degrees and leading
coefficients of the Euclidean algorithm for `j₄, i` modulo 101.

## What is formalised here

Starting from the paper's *defining formulas* (file `ExoticS4.Certificate.Quartic`), not from
the printed lists:

* `first_conic`, `second_conic`: for all parameters, the two conic parametrisations satisfy
  equations (3.6).
* `quartic_eq`: for all parameters, `U² ((x² - 4)(X² - 4) + 4(Y - 2))` is the quartic with the
  coefficients `(α²A, 4γ, 2αβAB - 4A - 8, 4εB, β²AB²)` listed in the paper.
* `spec_x`, `spec_y`, `spec_B`: the displayed values of `x, y, B` at `(2, 3, 1, 2)`, over any
  field in which `2` and `3` are invertible.
* `certificate_char_zero`: over `ℚ(T)`, `T⁶ I` and `T⁹ J₄` are explicit polynomials of degrees
  12 and 18, coprime in `ℚ[T]`; hence `J₄² / I³` has degree 36 and `4I³ - J₄² ≠ 0`.
* `certificate_mod_101`: the same over `𝔽₁₀₁(T)`, where the two polynomials are exactly the
  coefficient lists printed in the paper.
* `reduction_mod_101`: the printed lists are the reductions modulo 101 of the polynomials over
  `ℚ` (whose denominators are products of powers of 2 and 3).
* `euclid_certificate`: the Euclidean remainder sequence modulo 101 has the degrees and leading
  coefficients printed in the paper.

The coprimality over `ℚ` is proved directly by a Bézout identity with integer coefficients, so
the step "coprime modulo 101, with leading coefficients nonzero modulo 101, implies coprime
over `ℚ`" is not needed (and is not formalised).

All explicit polynomial identities are checked by the kernel (`decide +kernel` on integer
coefficient lists, via `ExoticS4.Certificate.ListPoly`) or by `ring`. No `native_decide`.

## What is *not* formalised

This certifies only the sentence "A specialization of the quartic invariants ... Consequently
`J₄² / I³` has degree 36" *at the specialisation* `(q, Q, h, H') = (2, 3, 1, 2)`. Outside the
formalisation remain:

* that the generic fibre of the matching surface over the `T`-line *is* the double cover
  `(UZ)² = F(U)` (we check the algebra of `F`, not the geometry of (3.7));
* for generic parameters: the pole-order bounds making `T⁶ I`, `T⁹ J₄` polynomials of degrees
  at most 12 and 18, and the semicontinuity argument ("these are open conditions, so a single
  specialization will do") passing from the specialisation to a nonempty Zariski open set of
  `(c, h, C, H')`, including the remark about replacing `q` or `Q` by its inverse;
* everything downstream: that `4I³ - J₄² ≠ 0` gives genus one, Weil's formula for the Jacobian,
  `j = 1728 · 4I³ / (4I³ - J₄²)`, the inequality `12 χ(𝒪) ≥ deg j = 36` on the Jacobian elliptic
  surface, `p_g > 0`, the pullback of a two-form, and the conclusion that the matching surface
  is not uniruled;
* part (3) of Proposition 3.2 (good reductions).
-/

@[expose] public section

open Polynomial

namespace ExoticS4.Certificate

open ListPoly

noncomputable section

variable {K : Type*} [Field K]

/-! ### The specialisation `(q, Q, h, H') = (2, 3, 1, 2)` -/

section Specialisation

theorem two_sq_ne_one (h3 : (3 : K) ≠ 0) : (2 : K) ^ 2 ≠ 1 := by
  intro h; apply h3; linear_combination h

theorem three_sq_ne_one (h2 : (2 : K) ≠ 0) : (3 : K) ^ 2 ≠ 1 := by
  intro h; apply pow_ne_zero 3 h2; linear_combination h

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

theorem spec_x' {T : K} (hT : T ≠ 0) :
    x 2 1 T = -T / 3 - 2 ^ 3 / 3 ^ 2 - 13 ^ 2 / (3 ^ 3 * T) := by
  rw [x_eq h2 (two_sq_ne_one h3)]
  have h9 : (9 : K) ≠ 0 := by have := pow_ne_zero 2 h3; norm_num at this; exact this
  have h81 : (81 : K) ≠ 0 := by have := pow_ne_zero 4 h3; norm_num at this; exact this
  have e1 : (4 : K) - (2 + 2⁻¹) ^ 2 = -(3 ^ 2 / 2 ^ 2) := by field_simp; ring
  have e2 : (2 : K) ^ 2 - 1 = 3 := by ring
  simp only [b, x₀, y₀, tr, e1, e2]
  field_simp
  ring

theorem spec_y' {T : K} (hT : T ≠ 0) :
    y 2 1 T = -2 * T / 3 - 2 * 5 / 3 ^ 2 - 13 ^ 2 / (2 * 3 ^ 3 * T) := by
  rw [y_eq h2 (two_sq_ne_one h3)]
  have h9 : (9 : K) ≠ 0 := by have := pow_ne_zero 2 h3; norm_num at this; exact this
  have h81 : (81 : K) ≠ 0 := by have := pow_ne_zero 4 h3; norm_num at this; exact this
  have e1 : (4 : K) - (2 + 2⁻¹) ^ 2 = -(3 ^ 2 / 2 ^ 2) := by field_simp; ring
  have e2 : (2 : K) ^ 2 - 1 = 3 := by ring
  simp only [b, x₀, y₀, tr, e1, e2]
  field_simp
  ring

theorem spec_B' {T : K} (hT : T ≠ 0) :
    B 2 3 1 2 T = -T / 3 - 2 * 13 / 3 - 13 ^ 2 / (2 ^ 2 * 3 ^ 3 * T) := by
  simp only [B, spec_y' h2 h3 hT, tr]
  field_simp
  ring

theorem spec_I {T : K} (hT : T ≠ 0) :
    (Di : K) * (T ^ 6 * invI 2 3 1 2 T) = (ofList K iZ).eval T := by
  have h31 := three_sq_ne_one h2
  simp only [invI, quarticI, a₄, a₃, a₂, a₁, a₀, A, α_eq h3 h31, β_eq h3 h31, γ_eq h3 h31,
    ε_eq h3 h31, spec_x' h2 h3 hT, spec_B' h2 h3 hT]
  simp only [iZ, Di, eval_ofList_cons, ofList_nil, eval_zero]
  have e8 : (3 : K) ^ 2 - 1 = 2 ^ 3 := by norm_num
  rw [e8]
  push_cast
  field_simp
  ring

theorem spec_J {T : K} (hT : T ≠ 0) :
    (Dj : K) * (T ^ 9 * invJ 2 3 1 2 T) = (ofList K jZ).eval T := by
  have h31 := three_sq_ne_one h2
  simp only [invJ, quarticJ, a₄, a₃, a₂, a₁, a₀, A, α_eq h3 h31, β_eq h3 h31, γ_eq h3 h31,
    ε_eq h3 h31, spec_x' h2 h3 hT, spec_B' h2 h3 hT]
  simp only [jZ, Dj, eval_ofList_cons, ofList_nil, eval_zero]
  have e8 : (3 : K) ^ 2 - 1 = 2 ^ 3 := by norm_num
  rw [e8]
  push_cast
  field_simp
  ring

/-- The displayed formula `x = -T/3 - 8/9 - 169/(27T)` of the paper. -/
theorem spec_x {T : K} (hT : T ≠ 0) : x 2 1 T = -T / 3 - 8 / 9 - 169 / (27 * T) := by
  rw [spec_x' h2 h3 hT]; norm_num

/-- The displayed formula `y = -2T/3 - 10/9 - 169/(54T)` of the paper. -/
theorem spec_y {T : K} (hT : T ≠ 0) : y 2 1 T = -2 * T / 3 - 10 / 9 - 169 / (54 * T) := by
  rw [spec_y' h2 h3 hT]; norm_num

/-- The displayed formula `B = -T/3 - 26/3 - 169/(108T)` of the paper. -/
theorem spec_B {T : K} (hT : T ≠ 0) : B 2 3 1 2 T = -T / 3 - 26 / 3 - 169 / (108 * T) := by
  rw [spec_B' h2 h3 hT]; norm_num

omit h2 h3 in
theorem natCast_Di_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (Di : K) ≠ 0 := by
  simp only [Di, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)

omit h2 h3 in
theorem natCast_Dj_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (Dj : K) ≠ 0 := by
  simp only [Dj, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)

end Specialisation

/-! ### Passing to the rational function field `F(T)` -/

section RatFunc

variable {F : Type*} [Field F]

theorem eval_ofList_ratFunc (l : List ℤ) :
    (ofList (RatFunc F) l).eval RatFunc.X = algebraMap F[X] (RatFunc F) (ofList F l) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem ratFunc_natCast_ne_zero {n : ℕ} (h : (n : F) ≠ 0) : (n : RatFunc F) ≠ 0 := by
  have := (map_ne_zero (algebraMap F (RatFunc F))).mpr h
  simpa using this

variable (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {i j : F[X]}
  (hi : ofList F iZ = C (Di : F) * i) (hj : ofList F jZ = C (Dj : F) * j)
include h2 h3

include hi in
/-- If `i ∈ F[T]` is the polynomial with `Di * i = iZ`, then `T⁶ I = i` in `F(T)`. -/
theorem X_pow_mul_invI :
    (RatFunc.X : RatFunc F) ^ 6 * invI 2 3 1 2 RatFunc.X = algebraMap F[X] (RatFunc F) i := by
  have h2' : (2 : RatFunc F) ≠ 0 := mod_cast ratFunc_natCast_ne_zero (n := 2) (mod_cast h2)
  have h3' : (3 : RatFunc F) ≠ 0 := mod_cast ratFunc_natCast_ne_zero (n := 3) (mod_cast h3)
  have key := spec_I h2' h3' (RatFunc.X_ne_zero (K := F))
  rw [eval_ofList_ratFunc, hi, map_mul, RatFunc.algebraMap_C, map_natCast] at key
  exact mul_left_cancel₀ (natCast_Di_ne_zero h2' h3') key

include hj in
/-- If `j ∈ F[T]` is the polynomial with `Dj * j = jZ`, then `T⁹ J₄ = j` in `F(T)`. -/
theorem X_pow_mul_invJ :
    (RatFunc.X : RatFunc F) ^ 9 * invJ 2 3 1 2 RatFunc.X = algebraMap F[X] (RatFunc F) j := by
  have h2' : (2 : RatFunc F) ≠ 0 := mod_cast ratFunc_natCast_ne_zero (n := 2) (mod_cast h2)
  have h3' : (3 : RatFunc F) ≠ 0 := mod_cast ratFunc_natCast_ne_zero (n := 3) (mod_cast h3)
  have key := spec_J h2' h3' (RatFunc.X_ne_zero (K := F))
  rw [eval_ofList_ratFunc, hj, map_mul, RatFunc.algebraMap_C, map_natCast] at key
  exact mul_left_cancel₀ (natCast_Dj_ne_zero h2' h3') key

include hi hj in
theorem invJ_sq_div_invI_cube :
    invJ 2 3 1 2 (RatFunc.X : RatFunc F) ^ 2 / invI 2 3 1 2 (RatFunc.X : RatFunc F) ^ 3 =
      algebraMap F[X] (RatFunc F) (j ^ 2) / algebraMap F[X] (RatFunc F) (i ^ 3) := by
  rw [map_pow, map_pow, ← X_pow_mul_invI h2 h3 hi, ← X_pow_mul_invJ h2 h3 hj, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_div_mul_left _ _ (pow_ne_zero _ RatFunc.X_ne_zero)]

omit h2 h3 in
/-- For coprime polynomials `p, q` the fraction `p / q` is in lowest terms, so the degrees of
its numerator and denominator are those of `p` and `q`. -/
theorem natDegree_num_denom_of_isCoprime {p q : F[X]} (h : IsCoprime p q) (hq : q ≠ 0) :
    (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q).num.natDegree = p.natDegree ∧
    (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q).denom.natDegree =
      q.natDegree := by
  set x := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q with hx
  have e : x.num * q = p * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hx
  have cop := x.isCoprime_num_denom
  have a1 : x.num ∣ p := cop.dvd_of_dvd_mul_right (Dvd.intro q e)
  have a2 : p ∣ x.num := h.dvd_of_dvd_mul_right (Dvd.intro _ e.symm)
  have b1 : x.denom ∣ q := cop.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ e.symm)
  have b2 : q ∣ x.denom := h.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ e)
  exact ⟨natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd a1 a2)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd b1 b2))⟩

include hi hj in
/-- If `i`, `j` are coprime of degrees 12 and 18, then `J₄² / I³ ∈ F(T)` in lowest terms has
numerator and denominator of degree 36, i.e. it is a rational function of degree 36. -/
theorem degree_invJ_sq_div_invI_cube (hc : IsCoprime i j) (hdi : i.natDegree = 12)
    (hdj : j.natDegree = 18) :
    (invJ 2 3 1 2 (RatFunc.X : RatFunc F) ^ 2 /
      invI 2 3 1 2 (RatFunc.X : RatFunc F) ^ 3).num.natDegree = 36 ∧
    (invJ 2 3 1 2 (RatFunc.X : RatFunc F) ^ 2 /
      invI 2 3 1 2 (RatFunc.X : RatFunc F) ^ 3).denom.natDegree = 36 := by
  have hi0 : i ≠ 0 := by rintro rfl; simp at hdi
  rw [invJ_sq_div_invI_cube h2 h3 hi hj]
  have := natDegree_num_denom_of_isCoprime (hc.symm.pow (m := 2) (n := 3)) (pow_ne_zero 3 hi0)
  simpa [natDegree_pow, hdi, hdj] using this

include hi hj in
/-- If `i`, `j` are coprime and `i` is nonconstant, then `4I³ - J₄² ≠ 0` in `F(T)`: the quartic
`F(U)` over `F(T)` has nonzero discriminant. -/
theorem four_invI_cube_sub_invJ_sq_ne_zero (hc : IsCoprime i j) (hdi : i.natDegree = 12) :
    4 * invI 2 3 1 2 (RatFunc.X : RatFunc F) ^ 3 -
      invJ 2 3 1 2 (RatFunc.X : RatFunc F) ^ 2 ≠ 0 := by
  intro h0
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have e : algebraMap F[X] (RatFunc F) (4 * i ^ 3) = algebraMap F[X] (RatFunc F) (j ^ 2) := by
    rw [map_mul, map_pow, map_pow, ← X_pow_mul_invI h2 h3 hi, ← X_pow_mul_invJ h2 h3 hj]
    simp only [map_ofNat]
    linear_combination (RatFunc.X : RatFunc F) ^ 18 * h0
  have e' : 4 * i ^ 3 = j ^ 2 := RatFunc.algebraMap_injective F e
  have hdvd : i ∣ j ^ 2 := ⟨4 * i ^ 2, by rw [← e']; ring⟩
  have hu : IsUnit i := (hc.pow_right (n := 2)).isUnit_of_dvd' dvd_rfl hdvd
  have := natDegree_eq_zero_of_isUnit hu
  omega

end RatFunc

/-! ### The polynomials over `ℚ` and over `𝔽₁₀₁` -/

/-- The polynomial `i = T⁶ I ∈ ℚ[T]` for the specialisation `(q, Q, h, H') = (2, 3, 1, 2)`. -/
def iQ : ℚ[X] := C (1 / (Di : ℚ)) * ofList ℚ iZ

/-- The polynomial `j₄ = T⁹ J₄ ∈ ℚ[T]` for the specialisation `(q, Q, h, H') = (2, 3, 1, 2)`. -/
def jQ : ℚ[X] := C (1 / (Dj : ℚ)) * ofList ℚ jZ

/-- The polynomial over `𝔽₁₀₁` with the coefficients printed in the paper for `i`. -/
def iBar : (ZMod 101)[X] := ofDesc (ZMod 101) i101

/-- The polynomial over `𝔽₁₀₁` with the coefficients printed in the paper for `j₄`. -/
def jBar : (ZMod 101)[X] := ofDesc (ZMod 101) j101

instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem ofList_iZ_rat : ofList ℚ iZ = C ((Di : ℕ) : ℚ) * iQ := by
  rw [iQ, ← mul_assoc, ← C_mul, mul_one_div_cancel (by norm_num [Di]), C_1, one_mul]

theorem ofList_jZ_rat : ofList ℚ jZ = C ((Dj : ℕ) : ℚ) * jQ := by
  rw [jQ, ← mul_assoc, ← C_mul, mul_one_div_cancel (by norm_num [Dj]), C_1, one_mul]

theorem zmod_natCast_eq_zero : ((101 : ℕ) : ZMod 101) = 0 := ZMod.natCast_self 101

/-- The integer polynomial `Di * i` reduces modulo 101 to `Di` times the printed polynomial. -/
theorem ofList_iZ_zmod : ofList (ZMod 101) iZ = C ((Di : ℕ) : ZMod 101) * iBar := by
  rw [iBar, ofDesc, ← Int.cast_natCast, ← ofList_smulL]
  exact ofList_eq_of_eqModL _ zmod_natCast_eq_zero (by decide +kernel)

/-- The integer polynomial `Dj * j₄` reduces modulo 101 to `Dj` times the printed polynomial. -/
theorem ofList_jZ_zmod : ofList (ZMod 101) jZ = C ((Dj : ℕ) : ZMod 101) * jBar := by
  rw [jBar, ofDesc, ← Int.cast_natCast, ← ofList_smulL]
  exact ofList_eq_of_eqModL _ zmod_natCast_eq_zero (by decide +kernel)

theorem zmod_intCast_ne_zero {a : ℤ} (h : a % 101 ≠ 0) : ((a : ℤ) : ZMod 101) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => h (Int.emod_eq_zero_of_dvd hd)

/-! ### Degrees -/

theorem natDegree_iQ : iQ.natDegree = 12 := by
  rw [iQ, natDegree_C_mul (by norm_num [Di])]
  exact natDegree_ofList ℚ (l := iZ) (d := 12) rfl
    (Int.cast_ne_zero.mpr (by decide))

theorem natDegree_jQ : jQ.natDegree = 18 := by
  rw [jQ, natDegree_C_mul (by norm_num [Dj])]
  exact natDegree_ofList ℚ (l := jZ) (d := 18) rfl
    (Int.cast_ne_zero.mpr (by decide))

theorem natDegree_iBar : iBar.natDegree = 12 :=
  natDegree_ofList _ (l := i101.reverse) (d := 12) rfl (zmod_intCast_ne_zero (by decide))

theorem natDegree_jBar : jBar.natDegree = 18 :=
  natDegree_ofList _ (l := j101.reverse) (d := 18) rfl (zmod_intCast_ne_zero (by decide))

theorem leadingCoeff_iBar : iBar.leadingCoeff = 85 := by
  rw [iBar, ofDesc, leadingCoeff_ofList _ (l := i101.reverse) (d := 12) rfl
    (zmod_intCast_ne_zero (by decide))]
  rfl

theorem leadingCoeff_jBar : jBar.leadingCoeff = 33 := by
  rw [jBar, ofDesc, leadingCoeff_ofList _ (l := j101.reverse) (d := 18) rfl
    (zmod_intCast_ne_zero (by decide))]
  rfl

/-! ### Coprimality -/

/-- Bézout certificate modulo 101. -/
theorem bezout_zmod :
    ofList (ZMod 101) bezU * iBar + ofList (ZMod 101) bezV * jBar = 1 := by
  have h1 : (1 : (ZMod 101)[X]) = ofList (ZMod 101) [1] := by simp
  rw [iBar, jBar, ofDesc, ofDesc, ← ofList_mulL, ← ofList_mulL, ← ofList_addL, h1]
  exact ofList_eq_of_eqModL _ zmod_natCast_eq_zero (by decide +kernel)

/-- The printed polynomials are coprime in `𝔽₁₀₁[T]`. -/
theorem isCoprime_iBar_jBar : IsCoprime iBar jBar := ⟨_, _, bezout_zmod⟩

/-- Bézout certificate over `ℤ` (hence over `ℚ`) for `Di * i` and `Dj * j₄`. -/
theorem bezout_rat :
    ofList ℚ bezS * ofList ℚ iZ + ofList ℚ bezT * ofList ℚ jZ = C ((bezN : ℤ) : ℚ) := by
  have h1 : C ((bezN : ℤ) : ℚ) = ofList ℚ [bezN] := by simp
  rw [← ofList_mulL, ← ofList_mulL, ← ofList_addL, h1]
  exact ofList_eq_of_eqL _ (by decide +kernel)

/-- The polynomials `i`, `j₄` are coprime in `ℚ[T]`. -/
theorem isCoprime_iQ_jQ : IsCoprime iQ jQ := by
  have hN : ((bezN : ℤ) : ℚ) ≠ 0 := by rw [bezN]; norm_num
  have h : IsCoprime (ofList ℚ iZ) (ofList ℚ jZ) :=
    ⟨C (1 / ((bezN : ℤ) : ℚ)) * ofList ℚ bezS, C (1 / ((bezN : ℤ) : ℚ)) * ofList ℚ bezT, by
      rw [mul_assoc, mul_assoc, ← mul_add, bezout_rat, ← C_mul, one_div_mul_cancel hN, C_1]⟩
  rw [iQ, jQ, isCoprime_mul_unit_left_left (isUnit_C.mpr (by norm_num [Di])),
    isCoprime_mul_unit_left_right (isUnit_C.mpr (by norm_num [Dj]))]
  exact h

/-! ### The Euclidean algorithm modulo 101 -/

/-- The remainder sequence of the Euclidean algorithm: `r₀ = a`, `r₁ = b`,
`rₖ₊₂ = rₖ % rₖ₊₁`. -/
def euclidSeq {F : Type*} [Field F] (a b : F[X]) : ℕ → F[X]
  | 0 => a
  | 1 => b
  | k + 2 => euclidSeq a b k % euclidSeq a b (k + 1)

theorem mod_eq_of_eq_mul_add {F : Type*} [Field F] {a b q r : F[X]} (h : a = q * b + r)
    (hdeg : r.degree < b.degree) : a % b = r := by
  have hb : b ≠ 0 := by rintro rfl; simp at hdeg
  rw [Polynomial.mod_eq_of_dvd_sub (p₂ := r) ⟨q, by rw [h]; ring⟩]
  exact (mod_eq_self_iff hb).mpr hdeg

/-- The `k`-th entry of the certified remainder sequence. -/
def euclidRk (k : ℕ) : List ℤ := euclidR.getD k []

theorem euclidR_division : ∀ k < 13, eqModL 101 (euclidRk k)
    (addL (mulL (euclidQ.getD k []) (euclidRk (k + 1))) (euclidRk (k + 2))) = true := by
  decide +kernel

theorem euclidR_leading : ∀ k < 13, (euclidRk (k + 1)).length = (12 - k) + 1 ∧
    (euclidRk (k + 1)).getD (12 - k) 0 = euclidLeading.getD k 0 ∧
    euclidLeading.getD k 0 % 101 ≠ 0 := by
  decide +kernel

theorem natDegree_euclidRk {k : ℕ} (hk : k < 13) :
    (ofList (ZMod 101) (euclidRk (k + 1))).natDegree = 12 - k :=
  have ⟨h1, h2, h3⟩ := euclidR_leading k hk
  natDegree_ofList _ h1 (zmod_intCast_ne_zero (h2 ▸ h3))

theorem leadingCoeff_euclidRk {k : ℕ} (hk : k < 13) :
    (ofList (ZMod 101) (euclidRk (k + 1))).leadingCoeff =
      ((euclidLeading.getD k 0 : ℤ) : ZMod 101) := by
  have ⟨h1, h2, h3⟩ := euclidR_leading k hk
  rw [leadingCoeff_ofList _ h1 (zmod_intCast_ne_zero (h2 ▸ h3)), h2]

theorem euclidSeq_eq : ∀ k ≤ 13,
    euclidSeq jBar iBar k = ofList (ZMod 101) (euclidRk k) ∧
    euclidSeq jBar iBar (k + 1) = ofList (ZMod 101) (euclidRk (k + 1)) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨e0, e1⟩ := ih (by omega)
    refine ⟨e1, ?_⟩
    rw [euclidSeq, e0, e1]
    apply mod_eq_of_eq_mul_add (q := ofList (ZMod 101) (euclidQ.getD k []))
    · rw [← ofList_mulL, ← ofList_addL]
      exact ofList_eq_of_eqModL _ zmod_natCast_eq_zero (euclidR_division k (by omega))
    · rcases Nat.lt_or_ge k 12 with h | h
      · apply degree_lt_degree
        rw [natDegree_euclidRk (k := k + 1) (by omega), natDegree_euclidRk (k := k) (by omega)]
        omega
      · obtain rfl : k = 12 := by omega
        have hne : ofList (ZMod 101) (euclidRk 13) ≠ 0 := by
          rw [← leadingCoeff_ne_zero, leadingCoeff_euclidRk (k := 12) (by omega)]
          exact zmod_intCast_ne_zero (by decide)
        rw [show euclidRk 14 = [] from rfl, ofList_nil, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hne)

/-- **The Euclidean algorithm of the paper.** Starting with `j₄, i` modulo 101, the remainders
from `i` onward have degrees `12, 11, …, 0` and the leading coefficients
`85, 57, 17, 70, 26, 75, 64, 5, 31, 58, 93, 49, 75` printed in the paper; the next remainder
vanishes. -/
theorem euclid_certificate :
    (∀ k < 13, (euclidSeq jBar iBar (k + 1)).natDegree = 12 - k ∧
      (euclidSeq jBar iBar (k + 1)).leadingCoeff = ((euclidLeading.getD k 0 : ℤ) : ZMod 101)) ∧
    euclidSeq jBar iBar 14 = 0 := by
  refine ⟨fun k hk => ?_, (euclidSeq_eq 13 le_rfl).2⟩
  rw [(euclidSeq_eq k (by omega)).2]
  exact ⟨natDegree_euclidRk hk, leadingCoeff_euclidRk hk⟩

/-! ### Summary theorems -/

/-- **Reduction modulo 101.** The polynomials `i, j₄ ∈ ℚ[T]` have denominators `Di = 2¹² 3¹⁴`
and `Dj = 2¹⁷ 3²¹`, which are units modulo 101; the integer polynomials `Di * i`, `Dj * j₄`
(coefficient lists `iZ`, `jZ`) reduce modulo 101 to `Di` and `Dj` times the polynomials whose
coefficients are printed in the paper. In other words: the printed lists are the reductions of
`i`, `j₄` modulo 101. -/
theorem reduction_mod_101 :
    (ofList ℤ iZ).map (Int.castRingHom ℚ) = C ((Di : ℕ) : ℚ) * iQ ∧
    (ofList ℤ jZ).map (Int.castRingHom ℚ) = C ((Dj : ℕ) : ℚ) * jQ ∧
    (ofList ℤ iZ).map (Int.castRingHom (ZMod 101)) = C ((Di : ℕ) : ZMod 101) * iBar ∧
    (ofList ℤ jZ).map (Int.castRingHom (ZMod 101)) = C ((Dj : ℕ) : ZMod 101) * jBar ∧
    ((Di : ℕ) : ZMod 101) ≠ 0 ∧ ((Dj : ℕ) : ZMod 101) ≠ 0 := by
  have h2 : (2 : ZMod 101) ≠ 0 := by decide
  have h3 : (3 : ZMod 101) ≠ 0 := by decide
  simp only [ofList_map]
  exact ⟨ofList_iZ_rat, ofList_jZ_rat, ofList_iZ_zmod, ofList_jZ_zmod,
    natCast_Di_ne_zero h2 h3, natCast_Dj_ne_zero h2 h3⟩

/-- **The certificate of Proposition 3.2 in characteristic zero.**

Let `I, J₄ ∈ ℚ(T)` be the invariants of the binary quartic `F(U)` of the paper at the
specialisation `(q, Q, h, H') = (2, 3, 1, 2)`. Then

* `T⁶ I = i` and `T⁹ J₄ = j₄` for explicit polynomials `i = iQ`, `j₄ = jQ` in `ℚ[T]`;
* `deg i = 12` and `deg j₄ = 18` (the degree bounds are attained);
* `i` and `j₄` are coprime in `ℚ[T]`;
* consequently `J₄² / I³`, written in lowest terms, has numerator and denominator of degree 36,
  i.e. it has degree 36 as a rational function of `T`;
* `4I³ - J₄² ≠ 0`, i.e. the quartic `F(U)` has nonzero discriminant. -/
theorem certificate_char_zero :
    (RatFunc.X : RatFunc ℚ) ^ 6 * invI 2 3 1 2 RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) iQ ∧
    (RatFunc.X : RatFunc ℚ) ^ 9 * invJ 2 3 1 2 RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) jQ ∧
    iQ.natDegree = 12 ∧ jQ.natDegree = 18 ∧ IsCoprime iQ jQ ∧
    (invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 2 /
      invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3).num.natDegree = 36 ∧
    (invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 2 /
      invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3).denom.natDegree = 36 ∧
    4 * invI 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 3 -
      invJ 2 3 1 2 (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have hd := degree_invJ_sq_div_invI_cube h2 h3 ofList_iZ_rat ofList_jZ_rat isCoprime_iQ_jQ
    natDegree_iQ natDegree_jQ
  exact ⟨X_pow_mul_invI h2 h3 ofList_iZ_rat, X_pow_mul_invJ h2 h3 ofList_jZ_rat, natDegree_iQ,
    natDegree_jQ, isCoprime_iQ_jQ, hd.1, hd.2,
    four_invI_cube_sub_invJ_sq_ne_zero h2 h3 ofList_iZ_rat ofList_jZ_rat isCoprime_iQ_jQ
      natDegree_iQ⟩

/-- **The certificate of Proposition 3.2 in characteristic 101, as printed in the paper.**

Let `I, J₄ ∈ 𝔽₁₀₁(T)` be the invariants of the binary quartic `F(U)` of the paper, computed
in characteristic 101 from the same formulas at `(q, Q, h, H') = (2, 3, 1, 2)`. Then

* `T⁶ I = iBar` and `T⁹ J₄ = jBar`, where `iBar`, `jBar ∈ 𝔽₁₀₁[T]` have the coefficient lists
  `(85, 12, 91, 90, 95, 24, 23, 10, 48, 63, 72, 8, 22)` and
  `(33, 26, 59, 82, 57, 1, 45, 98, 16, 62, 96, 56, 65, 97, 57, 61, 0, 42, 77)` printed in the
  paper (leading coefficient first);
* they have degrees 12 and 18, with leading coefficients 85 and 33;
* they are coprime in `𝔽₁₀₁[T]`;
* consequently `J₄² / I³ ∈ 𝔽₁₀₁(T)` has degree 36, and `4I³ - J₄² ≠ 0`.

See `reduction_mod_101` for the statement that `iBar`, `jBar` are the reductions of the
characteristic-zero polynomials, and `euclid_certificate` for the printed Euclidean data. -/
theorem certificate_mod_101 :
    (RatFunc.X : RatFunc (ZMod 101)) ^ 6 * invI 2 3 1 2 RatFunc.X =
      algebraMap (ZMod 101)[X] (RatFunc (ZMod 101)) iBar ∧
    (RatFunc.X : RatFunc (ZMod 101)) ^ 9 * invJ 2 3 1 2 RatFunc.X =
      algebraMap (ZMod 101)[X] (RatFunc (ZMod 101)) jBar ∧
    iBar = ofDesc (ZMod 101) [85, 12, 91, 90, 95, 24, 23, 10, 48, 63, 72, 8, 22] ∧
    jBar = ofDesc (ZMod 101)
      [33, 26, 59, 82, 57, 1, 45, 98, 16, 62, 96, 56, 65, 97, 57, 61, 0, 42, 77] ∧
    iBar.natDegree = 12 ∧ jBar.natDegree = 18 ∧
    iBar.leadingCoeff = 85 ∧ jBar.leadingCoeff = 33 ∧
    IsCoprime iBar jBar ∧
    (invJ 2 3 1 2 (RatFunc.X : RatFunc (ZMod 101)) ^ 2 /
      invI 2 3 1 2 (RatFunc.X : RatFunc (ZMod 101)) ^ 3).num.natDegree = 36 ∧
    (invJ 2 3 1 2 (RatFunc.X : RatFunc (ZMod 101)) ^ 2 /
      invI 2 3 1 2 (RatFunc.X : RatFunc (ZMod 101)) ^ 3).denom.natDegree = 36 ∧
    4 * invI 2 3 1 2 (RatFunc.X : RatFunc (ZMod 101)) ^ 3 -
      invJ 2 3 1 2 (RatFunc.X : RatFunc (ZMod 101)) ^ 2 ≠ 0 := by
  have h2 : (2 : ZMod 101) ≠ 0 := by decide
  have h3 : (3 : ZMod 101) ≠ 0 := by decide
  have hd := degree_invJ_sq_div_invI_cube h2 h3 ofList_iZ_zmod ofList_jZ_zmod isCoprime_iBar_jBar
    natDegree_iBar natDegree_jBar
  exact ⟨X_pow_mul_invI h2 h3 ofList_iZ_zmod, X_pow_mul_invJ h2 h3 ofList_jZ_zmod, rfl, rfl,
    natDegree_iBar, natDegree_jBar, leadingCoeff_iBar, leadingCoeff_jBar, isCoprime_iBar_jBar,
    hd.1, hd.2,
    four_invI_cube_sub_invJ_sq_ne_zero h2 h3 ofList_iZ_zmod ofList_jZ_zmod isCoprime_iBar_jBar
      natDegree_iBar⟩

end

end ExoticS4.Certificate
