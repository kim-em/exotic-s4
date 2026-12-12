import ExoticS4.Paper.Manifold.CompanionPhaseLoops
import ExoticS4.Paper.Manifold.CompanionPolynomial
import TauCeti.Topology.Circle.FreeLoop

/-!
# Winding of the defining polynomial on the original transverse contour

On either side of the Clifford torus one of the two monomials dominates
in modulus. Shrinking the smaller term preserves the normalized direction.
The angular degrees on the two sides differ by exactly one.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionPolynomial

open CompanionGeometricPresentation

private abbrev Radius := Ioo (0 : ℝ) 1
private abbrev R : ℝ := cliffordRadius

private theorem radius_pos : 0 < R := cliffordRadius.property.1

private theorem radius_sq : R ^ 2 = 1 / 2 := by
  change ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private abbrev upperCoefficient (p : ℕ) (r : Radius) : ℝ := (r.val / R) ^ p
private abbrev lowerCoefficient (r : Radius) : ℝ := (√(1 - r.val ^ 2) / R) ^ 2

private theorem lowerRadius_pos (r : Radius) : 0 < √(1 - r.val ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [r.property.1, r.property.2])

private theorem relativeRadius (r : Radius) :
    √(1 - r.val ^ 2) < R ↔ R < r.val := by
  rw [← sq_lt_sq₀ (lowerRadius_pos r).le radius_pos.le, ← sq_lt_sq₀ radius_pos.le r.property.1.le,
    Real.sq_sqrt (by nlinarith [r.property.1, r.property.2] : 0 ≤ 1 - r.val ^ 2)]
  constructor <;> intro h <;> linarith [radius_sq]

private theorem relativeRadius' (r : Radius) :
    R < √(1 - r.val ^ 2) ↔ r.val < R := by
  rw [← sq_lt_sq₀ radius_pos.le (lowerRadius_pos r).le, ← sq_lt_sq₀ r.property.1.le radius_pos.le,
    Real.sq_sqrt (by nlinarith [r.property.1, r.property.2] : 0 ≤ 1 - r.val ^ 2)]
  constructor <;> intro h <;> linarith [radius_sq]

private def phasePower (c : Circle) (n : ℤ) : C(Circle, Circle) :=
  ⟨fun z ↦ c * (z * (-1 : Circle)) ^ n, by fun_prop⟩

private theorem phasePower_degree (c : Circle) (n : ℤ) : (phasePower c n).circleDegree = n := by
  have he : phasePower c n = Circle.freeLoopHomotopyEquiv.symm (n, c * (-1 : Circle) ^ n) := by
    ext z : 1
    change c * (z * (-1 : Circle)) ^ n = (c * (-1 : Circle) ^ n) * z ^ n
    rw [mul_zpow]
    ac_rfl
  rw [he, ContinuousMap.circleDegree_freeLoopHomotopyEquiv_symm]

private theorem polynomial_angular (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : r ≠ cliffordRadius) (z : Circle) :
    spherePolynomial p (transverseAngularMap p hp r hr z) =
      (upperCoefficient p r : ℂ) * (phasePower 1 (-(p : ℤ)) z : ℂ) -
        (lowerCoefficient r : ℂ) * (phasePower 1 (-(2 * (p / 2 : ℕ) : ℤ)) z : ℂ) := by
  rw [show spherePolynomial p (transverseAngularMap p hp r hr z) =
    polynomial p (companionComplexCoordinates (transverseAngularMap p hp r hr z)) by rfl,
    transverseAngularMap_apply, companionTransverseChart_coordinates]
  simp only [polynomial, one_pow, one_mul, Complex.real_smul, phasePower, ContinuousMap.coe_mk,
    Circle.coe_zpow, Circle.coe_mul, Circle.coe_inv]
  push_cast
  let w : ℂ := ((z * (-1 : Circle) : Circle) : ℂ)
  change ((r.val : ℂ) * w⁻¹ / (R : ℂ)) ^ p -
      ((√(1 - r.val ^ 2) : ℝ) * (w ^ (-(p / 2 : ℕ) : ℤ)) / (R : ℂ)) ^ 2 =
    ((r.val : ℂ) / (R : ℂ)) ^ p * w ^ (-(p : ℤ)) -
      ((√(1 - r.val ^ 2) : ℝ) / (R : ℂ)) ^ 2 * w ^ (-(2 * (p / 2 : ℕ) : ℤ))
  have he : -(2 * (p / 2 : ℕ) : ℤ) = (-(p / 2 : ℕ) : ℤ) * (2 : ℤ) := by ring
  rw [he, zpow_mul, zpow_ofNat, mul_div_right_comm,
    mul_div_right_comm (↑(√(1 - r.val ^ 2)) : ℂ), mul_pow, mul_pow]
  simp only [zpow_neg, zpow_natCast, inv_pow]

private theorem dominant_degree (d f g : C(Circle, Circle)) (a b : ℝ)
    (hb : 0 ≤ b) (ha : b < a)
    (hd : ∀ z, (d z : ℂ) =
      ((a : ℂ) * (f z : ℂ) - (b : ℂ) * (g z : ℂ)) / ‖(a : ℂ) * (f z : ℂ) - (b : ℂ) * (g z : ℂ)‖) :
    d.circleDegree = f.circleDegree := by
  let P (q : I × Circle) : ℂ :=
    (a : ℂ) * (f q.2 : ℂ) - (((1 - q.1.val) * b : ℝ) : ℂ) * (g q.2 : ℂ)
  have hP (q : I × Circle) : P q ≠ 0 := by
    intro hq
    have h := congrArg norm (sub_eq_zero.mp hq)
    have hnon : 0 ≤ (1 - q.1.val) * b := mul_nonneg (sub_nonneg.mpr q.1.property.2) hb
    have hle : (1 - q.1.val) * b ≤ b := by
      exact mul_le_of_le_one_left hb (by linarith [q.1.property.1])
    change ‖(a : ℂ) * (f q.2 : ℂ)‖ = ‖(((1 - q.1.val) * b : ℝ) : ℂ) * (g q.2 : ℂ)‖ at h
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, Circle.norm_coe,
      mul_one, mul_one, Real.norm_of_nonneg (hb.trans ha.le), Real.norm_of_nonneg hnon] at h
    linarith
  let H : C(I × Circle, Circle) := normalizeToSphere P (by unfold P; fun_prop) hP
  have hH (q : I × Circle) : (H q : ℂ) = P q / ‖P q‖ := by
    change ((normalizeToSphere P _ _ q : Metric.sphere (0 : ℂ) 1) : ℂ) = _
    rw [coe_normalizeToSphere_apply, NormedSpace.normalize, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_eq_div]
  refine ContinuousMap.Homotopic.circleDegree_eq ⟨{
    toContinuousMap := H
    map_zero_left := fun z ↦ Subtype.ext ?_
    map_one_left := fun z ↦ Subtype.ext ?_
  }⟩
  · change (H (0,z) : ℂ) = (d z : ℂ)
    rw [hH, hd]
    simp [P]
  · change (H (1,z) : ℂ) = (f z : ℂ)
    rw [hH]
    have hapos : 0 < a := hb.trans_lt ha
    have he : P (1,z) = (a : ℂ) * (f z : ℂ) := by simp [P]
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hapos.le, Circle.norm_coe, mul_one,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hapos.ne')]

private theorem angular_degree_high (p : ℕ) (hp : Odd p) (r : Radius) (hr : R < r.val) :
    ((direction p hp).comp
      (transverseAngularMap p hp r (fun e ↦ hr.ne' (congrArg Subtype.val e)))).circleDegree = -(p : ℤ) := by
  have hp0 : p ≠ 0 := by obtain ⟨m, hm⟩ := hp; omega
  let U := upperCoefficient p r
  let L := lowerCoefficient r
  have hU : 1 < U := by
    simpa only [one_pow] using pow_lt_pow_left₀ ((one_lt_div radius_pos).2 hr) zero_le_one hp0
  have hL : L < 1 := pow_lt_one₀ (div_nonneg (lowerRadius_pos r).le radius_pos.le)
    ((div_lt_one radius_pos).2 ((relativeRadius r).2 hr)) (by decide)
  refine (dominant_degree _ (phasePower 1 (-(p : ℤ))) (phasePower 1 (-(2 * (p / 2 : ℕ) : ℤ)))
    U L (sq_nonneg _) (hL.trans hU) (fun z ↦ ?_)).trans (phasePower_degree _ _)
  rw [ContinuousMap.comp_apply, direction_apply, polynomial_angular]

private theorem angular_degree_low (p : ℕ) (hp : Odd p) (r : Radius) (hr : r.val < R) :
    ((direction p hp).comp
      (transverseAngularMap p hp r (fun e ↦ hr.ne (congrArg Subtype.val e)))).circleDegree =
        -(2 * (p / 2 : ℕ) : ℤ) := by
  have hp0 : p ≠ 0 := by obtain ⟨m, hm⟩ := hp; omega
  let U := upperCoefficient p r
  let L := lowerCoefficient r
  have hU : U < 1 := pow_lt_one₀ (div_nonneg r.property.1.le radius_pos.le)
    ((div_lt_one radius_pos).2 hr) hp0
  have hL : 1 < L := by
    simpa only [one_pow] using pow_lt_pow_left₀
      ((one_lt_div radius_pos).2 ((relativeRadius' r).2 hr)) zero_le_one (n := 2) (by decide)
  refine (dominant_degree _ (phasePower (-1) (-(2 * (p / 2 : ℕ) : ℤ))) (phasePower (-1) (-(p : ℤ)))
    L U (pow_nonneg (div_nonneg r.property.1.le radius_pos.le) _) (hU.trans hL) (fun z ↦ ?_)).trans (phasePower_degree _ _)
  rw [ContinuousMap.comp_apply, direction_apply, polynomial_angular]
  have he : (L : ℂ) * (phasePower (-1) (-(2 * (p / 2 : ℕ) : ℤ)) z : ℂ) -
        (U : ℂ) * (phasePower (-1) (-(p : ℤ)) z : ℂ) =
      (U : ℂ) * (phasePower 1 (-(p : ℤ)) z : ℂ) -
        (L : ℂ) * (phasePower 1 (-(2 * (p / 2 : ℕ) : ℤ)) z : ℂ) := by
    simp only [phasePower, ContinuousMap.coe_mk, Circle.coe_mul, Circle.coe_one,
      Circle.coe_zpow, one_mul, Circle.coe_neg, neg_mul]
    ring
  rw [he]

private theorem degree_basedAngular (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    let f := transverseAngularMap p hp r hr
    let A := transverseRadialAccess p hp r hr
    Circle.degree ((KnotBar.basedLoop A (Circle.expLoop.map f.continuous)).map
      (direction p hp).continuous) = ((direction p hp).comp f).circleDegree := by
  dsimp only
  rw [KnotBar.basedLoop, Path.map_trans, Path.map_trans, ← Path.map_symm]
  let a := (transverseRadialAccess p hp r hr).map (direction p hp).continuous
  let q := (Circle.expLoop.map (transverseAngularMap p hp r hr).continuous).map (direction p hp).continuous
  have hc : Circle.degree ((a.trans q).trans a.symm) = Circle.degree q := by
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
    rw [← Circle.angleChange_eq_degree_mul, ← Circle.angleChange_eq_degree_mul,
      Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_symm]
    ring
  exact hc.trans (((direction p hp).comp (transverseAngularMap p hp r hr)).circleDegree_eq_degree q
    (fun t ↦ by change (direction p hp) (transverseAngularMap p hp r hr (Circle.expLoop t)) = _;
                rw [Circle.expLoop_apply, unitToCircle_apply]; rfl)).symm

/-- The original transverse contour has positive winding in the polynomial direction. -/
theorem degree_direction_transverseContour (p : ℕ) (hp : Odd p) (lo hi : Radius)
    (hlo : lo.val < R) (hhi : R < hi.val) :
    Circle.degree ((transverseContour p hp lo hi hlo hhi).map (direction p hp).continuous) = 1 := by
  rw [transverseContour, Path.map_trans, ← Path.map_symm, Circle.degree_trans, Circle.degree_symm,
    lowPhaseLoop_eq_basedAngular, highPhaseLoop_eq_basedAngular,
    degree_basedAngular, degree_basedAngular, angular_degree_low p hp lo hlo, angular_degree_high p hp hi hhi]
  obtain ⟨m, hm⟩ := hp
  omega

/-- Winding through the normalized original companion polynomial as a based homomorphism. -/
def winding (p : ℕ) (hp : Odd p) (x : CompanionComplement p hp) :
    FundamentalGroup (CompanionComplement p hp) x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupMulEquiv (direction p hp x)).toMonoidHom.comp
    (FundamentalGroup.map (direction p hp) x)

theorem winding_fromPath (p : ℕ) (hp : Odd p) {x : CompanionComplement p hp} (q : Path x x) :
    winding p hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      ofAdd (Circle.degree (q.map (direction p hp).continuous)) := by
  change Circle.fundamentalGroupMulEquiv (direction p hp x)
    (FundamentalGroup.map (direction p hp) x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) = _
  rw [FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]

end ExoticS4.KnotBar.Satellite.CompanionPolynomial
