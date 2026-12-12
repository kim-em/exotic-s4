import ExoticS4.Paper.Manifold.CompanionTransverseProduct
import ExoticS4.Paper.Manifold.CompanionHeegaardSides

/-!
# A defining polynomial for the actual companion curve

Rescale both complex sphere coordinates by the Clifford radius. In those
coordinates the companion is the zero set of the torus-knot polynomial.
Its direction gives a circle-valued map on the original complement.
-/

open TauCeti Set Topology Metric Complex
open scoped Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionPolynomial

private abbrev R : ℝ := cliffordRadius

private theorem radius_pos : 0 < R := cliffordRadius.property.1

private theorem radius_sq : R ^ 2 = 1 / 2 := by
  change ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem radius_ne_zero : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr radius_pos.ne'

/-- The companion curve is defined by this polynomial in the unscaled complex coordinates. -/
def polynomial (p : ℕ) (q : ℂ × ℂ) : ℂ := (q.1 / (R : ℂ)) ^ p - (q.2 / (R : ℂ)) ^ 2

/-- The defining polynomial restricted to the original round companion sphere. -/
def spherePolynomial (p : ℕ) : C(CompanionSphere, ℂ) :=
  ⟨fun x ↦ polynomial p (companionComplexCoordinates x), by
    have h : Continuous (polynomial p) := by unfold polynomial; fun_prop
    exact h.comp companionComplexCoordinates.continuous⟩

private theorem polynomial_cliffordPoint (p : ℕ) (q : Circle × Circle) :
    spherePolynomial p (cliffordPoint q) = ((q.1 : ℂ) ^ p - (q.2 : ℂ) ^ 2) := by
  change polynomial p (companionComplexCoordinates (cliffordPoint q)) = _
  rw [companionComplexCoordinates_cliffordPoint]
  unfold polynomial
  simp only [Complex.real_smul]
  change ((R : ℂ) * (q.1 : ℂ) / (R : ℂ)) ^ p -
    ((R : ℂ) * (q.2 : ℂ) / (R : ℂ)) ^ 2 = _
  rw [mul_div_cancel_left₀ _ radius_ne_zero, mul_div_cancel_left₀ _ radius_ne_zero]

private theorem circle_slope (p : ℕ) (hp : Odd p) (u v : Circle)
    (h : u ^ p = v ^ 2) : ∃ w : Circle, w ^ (2 : ℕ) = u ∧ w ^ p = v := by
  obtain ⟨m, hm⟩ := hp
  let w := v / u ^ m
  have hw : w ^ (2 : ℕ) = u := by
    dsimp [w]
    rw [div_pow, ← pow_mul, ← h, hm, mul_comm 2 m, pow_succ]
    simp
  refine ⟨w, hw, ?_⟩
  rw [hm, pow_succ, pow_mul, hw]
  simp [w]

/-- The polynomial vanishes precisely on the originally parametrized companion knot. -/
theorem spherePolynomial_eq_zero_iff (p : ℕ) (hp : Odd p) (x : CompanionSphere) :
    spherePolynomial p x = 0 ↔ x ∈ range (companionKnot p hp) := by
  constructor
  · intro hx
    let a := (companionComplexCoordinates x).1
    let b := (companionComplexCoordinates x).2
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := companionComplexCoordinates_sq x
    have he : (a / (R : ℂ)) ^ p = (b / (R : ℂ)) ^ 2 := sub_eq_zero.mp hx
    have hn : (‖a‖ / R) ^ p = (‖b‖ / R) ^ 2 := by
      simpa [norm_pow, norm_div, abs_of_pos radius_pos] using congrArg norm he
    have hp0 : p ≠ 0 := by obtain ⟨m, h⟩ := hp; omega
    have hr : ‖a‖ = R := by
      rcases lt_trichotomy ‖a‖ R with ha | ha | ha
      · have hasq := (sq_lt_sq₀ (norm_nonneg a) radius_pos.le).2 ha
        have hb : R < ‖b‖ := (sq_lt_sq₀ radius_pos.le (norm_nonneg b)).1 (by linarith [radius_sq])
        have hl := pow_lt_one₀ (div_nonneg (norm_nonneg a) radius_pos.le)
          ((div_lt_one radius_pos).2 ha) hp0
        have hg : 1 < (‖b‖ / R) ^ 2 := by
          simpa only [one_pow] using
            (pow_lt_pow_left₀ ((one_lt_div radius_pos).2 hb) zero_le_one (n := 2) (by decide))
        rw [hn] at hl
        exact (not_lt_of_ge hg.le hl).elim
      · exact ha
      · have hasq := (sq_lt_sq₀ radius_pos.le (norm_nonneg a)).2 ha
        have hb : ‖b‖ < R := (sq_lt_sq₀ (norm_nonneg b) radius_pos.le).1 (by linarith [radius_sq])
        have hg : 1 < (‖a‖ / R) ^ p := by
          simpa only [one_pow] using
            (pow_lt_pow_left₀ ((one_lt_div radius_pos).2 ha) zero_le_one hp0)
        have hl := pow_lt_one₀ (div_nonneg (norm_nonneg b) radius_pos.le)
          ((div_lt_one radius_pos).2 hb) (n := 2) (by decide)
        rw [hn] at hg
        exact (not_lt_of_ge hg.le hl).elim
    have hs : ‖b‖ = R := by
      have hh : ‖b‖ ^ 2 = R ^ 2 := by rw [hr] at hab; linarith [radius_sq]
      exact le_antisymm ((sq_le_sq₀ (norm_nonneg b) radius_pos.le).1 hh.le)
        ((sq_le_sq₀ radius_pos.le (norm_nonneg b)).1 hh.ge)
    obtain ⟨⟨u,v⟩, huv⟩ := (mem_range_cliffordPoint_iff x).2 (hr.trans hs.symm)
    have hzero : spherePolynomial p (cliffordPoint (u,v)) = 0 := by rwa [huv]
    rw [polynomial_cliffordPoint] at hzero
    have hpow : u ^ p = v ^ (2 : ℕ) := by
      apply Subtype.ext
      simpa only [Circle.coe_pow] using sub_eq_zero.mp hzero
    obtain ⟨w, hw, hwp⟩ := circle_slope p hp u v hpow
    exact ⟨w, by rw [← cliffordPoint_knot, hw, hwp, huv]⟩
  · rintro ⟨z, rfl⟩
    rw [← cliffordPoint_knot, polynomial_cliffordPoint, Circle.coe_pow, Circle.coe_pow,
      ← pow_mul, ← pow_mul, mul_comm 2 p, sub_self]

/-- The normalized defining polynomial on the original companion complement. -/
def direction (p : ℕ) (hp : Odd p) : C(CompanionComplement p hp, Circle) :=
  normalizeToSphere ((spherePolynomial p).comp (ContinuousMap.subtypeVal _))
    (ContinuousMap.continuous _) (fun x ↦ mt (spherePolynomial_eq_zero_iff p hp x.val).1 x.property)

theorem direction_apply (p : ℕ) (hp : Odd p) (x : CompanionComplement p hp) :
    (direction p hp x : ℂ) = spherePolynomial p x / ‖spherePolynomial p x‖ := by
  rw [direction]
  change ((normalizeToSphere _ _ _ x : sphere (0 : ℂ) 1) : ℂ) = _
  rw [coe_normalizeToSphere_apply, NormedSpace.normalize, Complex.real_smul, ofReal_inv, inv_mul_eq_div]
  rfl

end ExoticS4.KnotBar.Satellite.CompanionPolynomial
