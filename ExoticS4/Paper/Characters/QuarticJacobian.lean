module

public import ExoticS4.Paper.Characters.QuarticFiber
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination

/-!
# The explicit map from a binary quartic to its Weierstrass curve

The Hessian and sextic covariant provide coordinates over the original coefficient field
for the map used in X 1248–1250 and 1257–1260.
-/

@[expose] public section

open Polynomial TauCeti
open scoped IntermediateField

namespace ExoticS4.Characters.QuarticFiber

variable {R : Type*} [CommRing R]

/-- The dehomogenized Hessian, normalized as `3(f')² - 4 f f''` (X 1257–1259). -/
noncomputable def hessian (f : BinaryQuartic R) : R[X] :=
  C (3 * f 1 ^ 2 - 8 * f 0 * f 2) * X ^ 4 +
  C (4 * f 1 * f 2 - 24 * f 0 * f 3) * X ^ 3 +
  C (4 * f 2 ^ 2 - 6 * f 1 * f 3 - 48 * f 0 * f 4) * X ^ 2 +
  C (4 * f 2 * f 3 - 24 * f 1 * f 4) * X +
  C (3 * f 3 ^ 2 - 8 * f 2 * f 4)

/-- The Hessian at a root of the quartic is three times the square of the derivative
(X 1257–1259). -/
theorem hessian_eq_derivative (f : BinaryQuartic R) :
    hessian f = 3 * f.dehomogenize.derivative ^ 2 -
      4 * f.dehomogenize * f.dehomogenize.derivative.derivative := by
  simp only [hessian, BinaryQuartic.dehomogenize_def, derivative_add, derivative_mul,
    derivative_C, derivative_ofNat, derivative_X_pow, derivative_X, derivative_zero,
    zero_mul, zero_add, C_mul, C_sub, C_pow, C_ofNat, pow_one, Nat.reduceSub, Nat.cast_ofNat,
    mul_one]
  ring

/-- The dehomogenized sextic covariant in the chosen Hessian normalization (X 1257–1259). -/
noncomputable def sextic (f : BinaryQuartic R) : R[X] :=
  f.dehomogenize * (hessian f).derivative - f.dehomogenize.derivative * hessian f

/-- The syzygy for the two covariants. Its scalings give the coefficients `-27 I` and
`-27 J₄` in the short Weierstrass equation of X 1248–1250. -/
theorem covariant_identity (f : BinaryQuartic R) :
    3 * sextic f ^ 2 = hessian f ^ 3 -
      48 * C f.invI * hessian f * f.dehomogenize ^ 2 - 64 * C f.invJ * f.dehomogenize ^ 3 := by
  simp only [sextic, hessian, BinaryQuartic.dehomogenize_def, BinaryQuartic.invI_def,
    BinaryQuartic.invJ_def, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
    derivative_X, zero_mul, zero_add, mul_one]
  simp only [C_mul, C_sub, C_pow, C_ofNat, C_add, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

theorem natDegree_hessian_le (f : BinaryQuartic R) : (hessian f).natDegree ≤ 4 := by
  unfold hessian
  compute_degree

variable {K : Type*} [Field K] [CharZero K]

theorem isCoprime_hessian {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    IsCoprime (hessian f) f.dehomogenize := by
  have hp := (BinaryQuartic.disc_ne_zero_iff.mp hf).2
  change IsCoprime f.dehomogenize f.dehomogenize.derivative at hp
  have hthree : IsCoprime f.dehomogenize (C (3 : K)) :=
    ⟨0, C (3 : K)⁻¹, by simp [← C_mul, (by norm_num : (3 : K) ≠ 0)]⟩
  obtain ⟨r, s, hrs⟩ := hthree.mul_right (hp.pow_right (n := 2))
  refine ⟨s, r + s * 4 * f.dehomogenize.derivative.derivative, ?_⟩
  rw [hessian_eq_derivative]
  simp only [C_ofNat] at hrs
  linear_combination hrs

/-- The first Weierstrass coordinate, as a rational function of the coordinate on the
quartic's base line (X 1257–1259). -/
noncomputable def jacobianX (f : BinaryQuartic K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (C (3 / 4) * hessian f) /
    algebraMap K[X] (RatFunc K) f.dehomogenize

/-- The first coordinate has degree four on the coordinate line. In the cubic chart, the
quartic Hessian has nonzero leading coefficient at infinity (X 1257–1259). -/
theorem jacobianX_degree {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    max (jacobianX f).num.natDegree (jacobianX f).denom.natDegree = 4 := by
  classical
  have hq := (BinaryQuartic.disc_ne_zero_iff.mp hf).2.ne_zero
  have hscale : IsUnit (3 / 4 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hc : IsCoprime (C (3 / 4 : K)) f.dehomogenize :=
    ⟨C (3 / 4 : K)⁻¹, 0, by simp [← C_mul]⟩
  have hcop := hc.mul_left (isCoprime_hessian hf)
  have hgcd : gcd (C (3 / 4) * hessian f) f.dehomogenize = 1 := by
    rw [← normalize_gcd, normalize_eq_one]
    exact hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hunit : IsUnit f.dehomogenize.leadingCoeff⁻¹ :=
    (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq)).inv
  simp only [jacobianX, RatFunc.num_div, RatFunc.denom_div _ hq, hgcd, EuclideanDomain.div_one,
    natDegree_C_mul_of_isUnit hunit, natDegree_C_mul_of_isUnit hscale]
  by_cases ha : f 0 = 0
  · have hb : f 1 ≠ 0 := by
      intro hb
      have hle := BinaryQuartic.natDegree_dehomogenize_le_two ha hb
      have hge := (BinaryQuartic.disc_ne_zero_iff.mp hf).1
      omega
    have hcoeff : (hessian f).coeff 4 = 3 * f 1 ^ 2 := by
      simp only [hessian, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, ha]
      norm_num
    have hdegree := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_hessian_le f)
      (hcoeff.symm ▸ mul_ne_zero (by norm_num : (3 : K) ≠ 0) (pow_ne_zero 2 hb))
    rw [hdegree, max_eq_left f.natDegree_dehomogenize_le]
  · rw [BinaryQuartic.natDegree_dehomogenize_eq_four ha,
      max_eq_right (natDegree_hessian_le f)]

/-- The Hessian and sextic coordinates give a point of the short Weierstrass equation
over every field of definition of the quartic point (X 1248–1250 and 1257–1259). -/
theorem covariant_point {F : Type*} [Field F] [Algebra K F]
    (ρ : K[X] →ₐ[K] F) (f : BinaryQuartic K) {w : F}
    (hw : w ≠ 0) (h : w ^ 2 = ρ f.dehomogenize) :
    ((9 / 8 : F) * ρ (sextic f) / w ^ 3) ^ 2 =
      ((3 / 4 : F) * ρ (hessian f) / w ^ 2) ^ 3 -
        27 * algebraMap K F f.invI * ((3 / 4 : F) * ρ (hessian f) / w ^ 2) -
        27 * algebraMap K F f.invJ := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  have hcov := congrArg ρ (covariant_identity f)
  simp only [map_mul, map_sub, map_pow, map_ofNat, ← Polynomial.algebraMap_eq,
    AlgHom.commutes, ← h] at hcov
  field_simp [hw]
  linear_combination 1728 * hcov

/-- Along the fibre, differentiating the Hessian quotient gives the sextic coordinate
times `2/(3w)`. This is the coefficient of the pullback two-form in X 1257–1260. -/
theorem covariant_differential {F : Type*} [Field F] [Algebra K F]
    (f : BinaryQuartic K) (δ : Derivation K F F) {u w : F} (hw : w ≠ 0)
    (h : w ^ 2 = aeval u f.dehomogenize) :
    δ (3 / 4 * aeval u (hessian f) / w ^ 2) =
      (2 / 3 / w) * (9 / 8 * aeval u (sextic f) / w ^ 3) * δ u := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  have hconstant : δ (3 / 4 : F) = 0 := by
    simpa only [map_div₀, map_ofNat] using δ.map_algebraMap (3 / 4 : K)
  rw [h, δ.leibniz_div, δ.leibniz, hconstant]
  simp only [smul_eq_mul, mul_zero, add_zero, δ.map_aeval, sextic, map_sub, map_mul]
  rw [← h]
  field_simp [hw]
  ring

theorem jacobianX_transcendental {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    Transcendental K (jacobianX f) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  simpa [hc] using jacobianX_degree hf

/-- The polynomial on the right-hand side of the Jacobian equation (X 1248–1250). -/
noncomputable def jacobianCubic (f : BinaryQuartic K) : K[X] :=
  X ^ 3 - C (27 * f.invI) * X - C (27 * f.invJ)

theorem natDegree_jacobianCubic (f : BinaryQuartic K) :
    (jacobianCubic f).natDegree = 3 := by
  unfold jacobianCubic
  compute_degree <;> norm_num

/-- The Jacobian equation, regarded as a quadratic over the first coordinate (X 1248–1250). -/
noncomputable def jacobianEquation (f : BinaryQuartic K) : (RatFunc K)[X] :=
  X ^ 2 - C (algebraMap K[X] (RatFunc K) (jacobianCubic f))

theorem irreducible_jacobianEquation (f : BinaryQuartic K) :
    Irreducible (jacobianEquation f) := by
  unfold jacobianEquation
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hord := congrArg (Place.infty K).ord hb
  simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_polynomial,
    natDegree_jacobianCubic] at hord
  omega

/-- The function field of the displayed short Weierstrass equation (X 1248–1250). -/
abbrev JacobianFunctionField (f : BinaryQuartic K) := AdjoinRoot (jacobianEquation f)

instance (f : BinaryQuartic K) : Fact (Irreducible (jacobianEquation f)) :=
  ⟨irreducible_jacobianEquation f⟩

theorem finrank_jacobianFunctionField (f : BinaryQuartic K) :
    Module.finrank (RatFunc K) (JacobianFunctionField f) = 2 := by
  exact finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow_sub_C _)

variable {f : BinaryQuartic K} [Fact (Irreducible (equation f))]

/-- Polynomials in the base coordinate as functions on the quartic cover. -/
noncomputable def polynomialToCover (f : BinaryQuartic K) :
    K[X] →ₐ[K] FunctionField f :=
  (IsScalarTower.toAlgHom K (RatFunc K) (FunctionField f)).comp
    (IsScalarTower.toAlgHom K K[X] (RatFunc K))

/-- The second Weierstrass coordinate on the quartic cover (X 1257–1259). -/
noncomputable def jacobianY (f : BinaryQuartic K) [Fact (Irreducible (equation f))] :
    FunctionField f :=
  9 / 8 * polynomialToCover f (sextic f) / root f ^ 3

/-- The two covariant coordinates satisfy the short Weierstrass equation (X 1248–1250,
1257–1259). -/
theorem jacobianY_sq (hf : f.disc ≠ 0) :
    jacobianY f ^ 2 =
      aeval (algebraMap (RatFunc K) (FunctionField f) (jacobianX f)) (jacobianCubic f) := by
  have hroot : root f ^ 2 = polynomialToCover f f.dehomogenize := root_sq f
  have hw : root f ≠ 0 := by
    intro hw
    have hzero : polynomialToCover f f.dehomogenize = polynomialToCover f 0 := by
      simpa [hw] using hroot.symm
    have hinj : Function.Injective (polynomialToCover f) :=
      (algebraMap (RatFunc K) (FunctionField f)).injective.comp (RatFunc.algebraMap_injective K)
    exact (BinaryQuartic.disc_ne_zero_iff.mp hf).2.ne_zero (hinj hzero)
  have hx : algebraMap (RatFunc K) (FunctionField f) (jacobianX f) =
      3 / 4 * polynomialToCover f (hessian f) / root f ^ 2 := by
    rw [jacobianX, map_div₀ (algebraMap (RatFunc K) (FunctionField f)), hroot]
    change polynomialToCover f (C (3 / 4) * hessian f) / polynomialToCover f f.dehomogenize = _
    rw [map_mul, ← Polynomial.algebraMap_eq, AlgHom.commutes, map_div₀, map_ofNat, map_ofNat]
  rw [hx]
  simpa only [jacobianY, jacobianCubic, map_sub, map_pow, map_mul, aeval_X, aeval_C,
    map_ofNat] using covariant_point (polynomialToCover f) f hw hroot

/-- The rational function field on the first Weierstrass coordinate, which is transcendental
(X 1257–1259). -/
noncomputable def jacobianXEquiv (hf : f.disc ≠ 0) :
    RatFunc K ≃ₐ[K] K⟮jacobianX f⟯ :=
  RatFunc.algEquivOfTranscendental (jacobianX f) (jacobianX_transcendental hf)

/-- Rational functions of the first Weierstrass coordinate as functions on the quartic cover
(X 1257–1259). -/
noncomputable def jacobianXHom (hf : f.disc ≠ 0) :
    RatFunc K →ₐ[K] FunctionField f :=
  ((IsScalarTower.toAlgHom K (RatFunc K) (FunctionField f)).comp
    K⟮jacobianX f⟯.val).comp (jacobianXEquiv hf).toAlgHom

theorem jacobianXHom_eval (hf : f.disc ≠ 0) (p : K[X]) :
    jacobianXHom hf (algebraMap K[X] (RatFunc K) p) =
      aeval (algebraMap (RatFunc K) (FunctionField f) (jacobianX f)) p := by
  simp only [jacobianXHom, AlgHom.comp_apply, jacobianXEquiv, AlgEquiv.coe_toAlgHom,
    RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl

/-- The explicit map of X 1257–1259 on the generic function fields, over the original coefficient
field. -/
noncomputable def jacobianEmbedding (hf : f.disc ≠ 0) :
    JacobianFunctionField f →ₐ[K] FunctionField f :=
  AdjoinRoot.liftAlgHom (jacobianEquation f) (jacobianXHom hf) (jacobianY f) (by
    simp only [jacobianEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      AlgHom.coe_toRingHom, jacobianXHom_eval hf, jacobianY_sq hf, sub_self])

theorem jacobianEmbedding_apply_base (hf : f.disc ≠ 0) (z : RatFunc K) :
    jacobianEmbedding hf (algebraMap (RatFunc K) (JacobianFunctionField f) z) =
      jacobianXHom hf z :=
  AdjoinRoot.liftAlgHom_of ..

/-- The embedding sends the first coordinate to the Hessian quotient (X 1257–1259). -/
theorem jacobianEmbedding_X (hf : f.disc ≠ 0) :
    jacobianEmbedding hf (algebraMap (RatFunc K) (JacobianFunctionField f) RatFunc.X) =
      algebraMap (RatFunc K) (FunctionField f) (jacobianX f) := by
  rw [jacobianEmbedding_apply_base, ← RatFunc.algebraMap_X, jacobianXHom_eval, aeval_X]

/-- The embedding sends the second coordinate to the sextic quotient (X 1257–1259). -/
theorem jacobianEmbedding_Y (hf : f.disc ≠ 0) :
    jacobianEmbedding hf (AdjoinRoot.root (jacobianEquation f)) = jacobianY f :=
  AdjoinRoot.liftAlgHom_root ..

/-- The explicit embedding makes the quartic function field a degree-four extension of the
Weierstrass function field (X 1257–1260). -/
theorem jacobianEmbedding_finrank (hf : f.disc ≠ 0) :
    letI := (jacobianEmbedding hf).toRingHom.toAlgebra
    Module.finrank (JacobianFunctionField f) (FunctionField f) = 4 := by
  let : Algebra (JacobianFunctionField f) (FunctionField f) :=
    (jacobianEmbedding hf).toRingHom.toAlgebra
  let A := K⟮jacobianX f⟯
  let e : RatFunc K ≃ₐ[K] A := jacobianXEquiv hf
  let : Algebra A (JacobianFunctionField f) :=
    ((algebraMap (RatFunc K) (JacobianFunctionField f)).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  let : Module A (JacobianFunctionField f) := Algebra.toModule
  let : SMul A (JacobianFunctionField f) := Algebra.toSMul
  let : SMul A (FunctionField f) := Algebra.toSMul
  have hAE : Module.finrank A (JacobianFunctionField f) = 2 :=
    (Algebra.finrank_eq_of_equiv_equiv (S₀ := JacobianFunctionField f)
      e.symm.toRingEquiv (RingEquiv.refl (JacobianFunctionField f))
      (RingHom.ext fun _ ↦ rfl)).trans (finrank_jacobianFunctionField f)
  have hAF : Module.finrank A (FunctionField f) = 8 := by
    rw [← Module.finrank_mul_finrank A (RatFunc K) (FunctionField f),
      RatFunc.finrank_eq_max_natDegree, jacobianX_degree hf, finrank_eq_two hf]
  let : IsScalarTower A (JacobianFunctionField f) (FunctionField f) :=
    IsScalarTower.of_algebraMap_eq (R := A) fun a ↦ by
      change algebraMap (RatFunc K) (FunctionField f) (a : RatFunc K) =
        jacobianEmbedding hf (algebraMap (RatFunc K) (JacobianFunctionField f) (e.symm a))
      rw [jacobianEmbedding_apply_base]
      change algebraMap (RatFunc K) (FunctionField f) (a : RatFunc K) =
        algebraMap (RatFunc K) (FunctionField f) (↑(e (e.symm a)) : RatFunc K)
      rw [e.apply_symm_apply]
  have hrank := Module.finrank_mul_finrank A (JacobianFunctionField f) (FunctionField f)
  rw [hAE, hAF] at hrank
  omega

/-- The degree-four map is separable in characteristic zero (X 1259–1260). -/
theorem jacobianEmbedding_isSeparable (hf : f.disc ≠ 0) :
    letI := (jacobianEmbedding hf).toRingHom.toAlgebra
    Algebra.IsSeparable (JacobianFunctionField f) (FunctionField f) := by
  let : Algebra (JacobianFunctionField f) (FunctionField f) :=
    (jacobianEmbedding hf).toRingHom.toAlgebra
  let : FiniteDimensional (JacobianFunctionField f) (FunctionField f) :=
    Module.finite_of_finrank_pos (by rw [jacobianEmbedding_finrank hf]; decide)
  let : CharZero (JacobianFunctionField f) :=
    Algebra.charZero_of_charZero K (JacobianFunctionField f)
  infer_instance

end ExoticS4.Characters.QuarticFiber
