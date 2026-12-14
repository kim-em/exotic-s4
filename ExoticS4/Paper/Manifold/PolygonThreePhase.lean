import ExoticS4.Paper.Manifold.PolygonThreeStripOverlap
import ExoticS4.Paper.Manifold.BarFortyFiveMarking

/-!
# Phase normalization for polygon 3

The actual pants shears factor into monomials, constant rotations, and
phases of complex numbers in the right half-plane. The translated outer
fiber coordinate at seam 5 also has such a factor. After removing the
variable factors, the matched phases around row 3 return by a constant
rotation (X l.636–648, 658–669, and 682–706).
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.PolygonThree

open PolygonCap PantsShear

private theorem phase_neg (z : ℂ) : phase (-z) = -phase z := by
  simp only [phase, norm_neg, neg_div]

/-- At the zero leg of seam 2, the second factor of the actual pants
shear contains a rotation by `(-1)^b` (X l.636–648 and Figure 3). -/
theorem multiplier_at_zero_leg (a b : ℤ) (u : Circle) {r : ℝ} (hr : 0 < r) :
    PantsShear.multiplier a b ((r : ℂ) * ↑u) =
      (u : ℂ) ^ a * (-1 : ℂ) ^ b * phase (1 - (r : ℂ) * ↑u) ^ b := by
  rw [PantsShear.multiplier, phase_pos_mul hr, mul_assoc, ← mul_zpow,
    ← neg_eq_neg_one_mul, ← phase_neg, neg_sub]

/-- At the one leg of seam 2, the other factor is a phase near 1
(X l.636–648 and Figure 3). -/
theorem multiplier_at_one_leg (a b : ℤ) (u : Circle) {r : ℝ} (hr : 0 < r) :
    PantsShear.multiplier a b (1 + (r : ℂ) * ↑u) =
      phase (1 + (r : ℂ) * ↑u) ^ a * (u : ℂ) ^ b := by
  rw [PantsShear.multiplier, add_sub_cancel_left, phase_pos_mul hr]

private theorem polar_sub_const (u : Circle) {r : ℝ} (hr : 0 < r) (d : ℝ) :
    (r : ℂ) * ↑u - (d : ℂ) =
      ((r : ℂ) * ↑u) * (1 - ((d / r : ℝ) : ℂ) * ↑(u⁻¹)) := by
  rw [Complex.ofReal_div, Circle.coe_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Circle.coe_ne_zero u]

/-- At an external pants leg both puncture phases have the same monomial
factor (X l.636–648 and Figure 3). -/
theorem multiplier_at_external_leg (a b : ℤ) (u : Circle) {r : ℝ} (hr : 0 < r) :
    PantsShear.multiplier a b ((r : ℂ) * ↑u) =
      (u : ℂ) ^ (a + b) * phase (1 - ((1 / r : ℝ) : ℂ) * ↑(u⁻¹)) ^ b := by
  have he : (r : ℂ) * ↑u - 1 =
      ((r : ℂ) * ↑u) * (1 - ((1 / r : ℝ) : ℂ) * ↑(u⁻¹)) := by
    simpa only [Complex.ofReal_one] using polar_sub_const u hr 1
  rw [PantsShear.multiplier, phase_pos_mul hr, he, phase_mul ((r : ℂ) * ↑u),
    phase_pos_mul hr, mul_zpow, zpow_add₀ (Circle.coe_ne_zero u), mul_assoc]

private theorem outerFiberMap_polar (u : Circle) {r : ℝ} (hr : 0 < r) :
    outerFiberMap ((r : ℂ) * ↑u) = ((r + 2 : ℝ) : ℂ) * ↑u := by
  have hn : ‖(r : ℂ) * ↑u‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [outerFiberMap, hn, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-- At seam 5 the translated stationary fiber has a separate half-turn.
The remaining factor is the phase of `1 - 2/(r+2) * u⁻¹`
(X l.633–648 and Figure 3). -/
theorem stationaryFiber_phase_at_seamFive (u : Circle) {r : ℝ} (hr : 0 < r) :
    phase (seamFiveFiberMap ((r : ℂ) * ↑u)) =
      -(u : ℂ) * phase (1 - ((2 / (r + 2) : ℝ) : ℂ) * ↑(u⁻¹)) := by
  have hr' : 0 < r + 2 := by positivity
  rw [seamFiveFiberMap, outerFiberMap_polar u hr, ← neg_sub]
  rw [show ((r + 2 : ℝ) : ℂ) * ↑u - 2 =
    (((r + 2 : ℝ) : ℂ) * ↑u) * (1 - ((2 / (r + 2) : ℝ) : ℂ) * ↑(u⁻¹)) by
      simpa only [Complex.ofReal_ofNat] using polar_sub_const u hr' 2]
  rw [phase_neg, phase_mul, phase_pos_mul hr', neg_mul]

private theorem residual_ne_zero (r : ℝ) (hr : |r| < 1) (u : Circle) :
    1 + (r : ℂ) * ↑u ≠ 0 := by
  intro h
  have he : (r : ℂ) * ↑u = -1 := eq_neg_of_add_eq_zero_right h
  have hn := congrArg norm he
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    norm_neg, norm_one] at hn
  exact hr.ne hn

/-- The variable phase in each leg formula contracts to 1 by scaling its
coefficient. This keeps the constant rotations of the leg formulas
(X l.702–706). -/
def residualPhase (r : ℝ) (hr : |r| < 1) (t : I) (u : Circle) : Circle :=
  circlePhase (1 + ((r * t.val : ℝ) : ℂ) * ↑u) (residual_ne_zero _ (by
    rw [abs_mul, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_right (abs_nonneg r) t.property.2).trans_lt hr) u)

theorem continuous_residualPhase (r : ℝ) (hr : |r| < 1) :
    Continuous (fun q : I × Circle ↦ residualPhase r hr q.1 q.2) := by
  let f (q : I × Circle) : ℂ := 1 + ((r * q.1.val : ℝ) : ℂ) * ↑q.2
  have hf : Continuous f := by
    unfold f
    fun_prop
  apply Continuous.subtype_mk
  apply contDiffOn_phase.continuousOn.comp_continuous hf
  exact fun q ↦ residual_ne_zero _ (by
    rw [abs_mul, abs_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_right (abs_nonneg r) q.1.property.2).trans_lt hr) q.2

theorem residualPhase_zero (r : ℝ) (hr : |r| < 1) (u : Circle) :
    residualPhase r hr 0 u = 1 := by
  apply Circle.ext
  simp [residualPhase, circlePhase, phase]

theorem residualPhase_one (r : ℝ) (hr : |r| < 1) (u : Circle) :
    (residualPhase r hr 1 u : ℂ) = phase (1 + (r : ℂ) * ↑u) := by
  simp [residualPhase, circlePhase]

/-- The native self cuff identifies the two circle parameters on the
marked legs with opposite positive pants phases (X l.649–669). -/
theorem selfCuff_marked_leg_coordinates (M : GenusTwoMarking) (i : Fin 2) (t : I) :
    M.pantsChart i (M.cuffCollar i.castSucc (Circle.expLoop t, -1)) =
      (1 / 4 : ℂ) * ↑(Circle.expLoop t) ∧
    M.pantsChart i (M.cuffCollar i.castSucc (Circle.expLoop t, 1)) =
      1 + (1 / 4 : ℂ) * ↑((Circle.expLoop t)⁻¹) := by
  have h₀ := M.pants_leg_collar i 0 t
  have h₁ := M.pants_leg_collar i 1 (unitInterval.symm t)
  have ht₀ := M.pants_target i ▸ legLoop_mem 0 t
  have ht₁ := M.pants_target i ▸ legLoop_mem 1 (unitInterval.symm t)
  change (M.pantsChart i).symm (legLoop 0 t) =
    M.cuffCollar i.castSucc (Circle.expLoop t, -1) at h₀
  change (M.pantsChart i).symm (legLoop 1 (unitInterval.symm t)) =
    M.cuffCollar i.castSucc (Circle.expLoop (unitInterval.symm (unitInterval.symm t)), 1) at h₁
  rw [unitInterval.symm_symm] at h₁
  rw [← h₀, ← h₁, (M.pantsChart i).right_inv ht₀, (M.pantsChart i).right_inv ht₁]
  change 0 + ((1 / 4 : ℝ) : ℂ) * ↑(Circle.expLoop t) = _ ∧
    1 + ((1 / 4 : ℝ) : ℂ) * ↑(Circle.expLoop (unitInterval.symm t)) = _
  rw [show Circle.expLoop (unitInterval.symm t) = _ from StandardMarking.expLoop_reverse t]
  norm_num

/-- At both normalized external legs the marked cuff coordinates are
those of the native bar, before applying the seam-four reversal
(X l.633–669). -/
theorem externalCuff_marked_leg_coordinates (M : GenusTwoMarking) (t : I) :
    M.pantsChart 0 (M.cuffCollar 2 (Circle.expLoop t, -1)) =
      2 * ↑((Circle.expLoop t)⁻¹) ∧
    M.pantsChart 1 (M.cuffCollar 2 (Circle.expLoop t, 1)) =
      2 * ↑(Circle.expLoop t) := by
  have h₀ := M.pants_leg_collar 0 2 t
  have h₁ := M.pants_leg_collar 1 2 (unitInterval.symm t)
  have ht₀ := M.pants_target 0 ▸ legLoop_mem 2 t
  have ht₁ := M.pants_target 1 ▸ legLoop_mem 2 (unitInterval.symm t)
  change (M.pantsChart 0).symm (legLoop 2 t) =
    M.cuffCollar 2 (Circle.expLoop t, -1) at h₀
  change (M.pantsChart 1).symm (legLoop 2 (unitInterval.symm t)) =
    M.cuffCollar 2 (Circle.expLoop (unitInterval.symm (unitInterval.symm t)), 1) at h₁
  rw [unitInterval.symm_symm] at h₁
  rw [← h₀, ← h₁, (M.pantsChart 0).right_inv ht₀, (M.pantsChart 1).right_inv ht₁]
  change 0 + ((2 : ℝ) : ℂ) * ↑(Circle.expLoop (unitInterval.symm t)) = _ ∧
    0 + ((2 : ℝ) : ℂ) * ↑(Circle.expLoop (unitInterval.symm (unitInterval.symm t))) = _
  rw [unitInterval.symm_symm,
    show Circle.expLoop (unitInterval.symm t) = _ from StandardMarking.expLoop_reverse t]
  norm_num

/-- The normalized seam-2 self-match identifies the two physical circle
coordinates. The positive leg at 1 reverses the self-cuff phase relative
to the leg at 0 (X l.633–648 and Figure 3). -/
def normalizedSelfMatch (b : ℤ) (p : Torus) : Torus :=
  ((-1 : Circle) ^ b * p.1, p.2⁻¹)

/-- The normalized external match from 2|5 to 2|4 uses the reversed
seam-4 collar and the half-turn in the translated seam-5 fiber
(X l.633–648 and Figure 3). -/
def normalizedExternalMatch (p : Torus) : Torus :=
  ((-1 : Circle) * p.1, p.2⁻¹)

/-- The two normal circle coordinates of the self-match agree after
contracting the variable factors in the actual leg shears
(X l.633–648 and Figure 3). -/
theorem normalizedSelfMatch_coordinates (a b : ℤ) (h : a + b = 0) (p : Torus) :
    (p.1 * p.2 ^ a * (-1 : Circle) ^ b, p.2) =
      ((normalizedSelfMatch b p).1 * (normalizedSelfMatch b p).2 ^ b,
        ((normalizedSelfMatch b p).2)⁻¹) := by
  have ha : a = -b := by omega
  apply Prod.ext
  · dsimp [normalizedSelfMatch]
    rw [ha, zpow_neg, inv_zpow]
    ac_rfl
  · exact (inv_inv p.2).symm

/-- The matching coordinates of the external strip agree after removing
the variable factors. The two external exponents are respectively `-1`
and `1`, as in the zero-twist transport for bar 45
(X l.633–648 and Figure 3). -/
theorem normalizedExternalMatch_coordinates (p : Torus) :
    (p.2 * ((-1 : Circle) * p.1⁻¹) ^ (1 : ℤ), (-1 : Circle) * p.1⁻¹) =
      (((normalizedExternalMatch p).2)⁻¹ * (normalizedExternalMatch p).1 ^ (-1 : ℤ),
        ((normalizedExternalMatch p).1)⁻¹) := by
  have hn : ((-1 : Circle)⁻¹) = -1 := by
    apply Circle.ext
    simp
  simp [normalizedExternalMatch, mul_comm]

/-- With variable phases contracted, the row-3 return is a translation by
`((-1)^(b+1),1)` on the actual two circle factors (X l.682–706). -/
theorem normalizedRowThree_return (b : ℤ) (p : Torus) :
    normalizedExternalMatch (normalizedSelfMatch b p) = ((-1 : Circle) ^ (b + 1) * p.1, p.2) := by
  simp only [normalizedExternalMatch, normalizedSelfMatch, zpow_add, zpow_one, inv_inv]
  exact Prod.ext (by ac_rfl) rfl

/-- The smooth inverse translation, stationary for parameter at most zero
and for parameter at least one (X l.702–706). -/
def rowThreePhaseCorrection (b : ℤ) (t : ℝ) (p : Torus) : Torus :=
  (Circle.exp (-((b + 1 : ℤ) : ℝ) * Real.pi * Real.smoothTransition t) * p.1, p.2)

theorem rowThreePhaseCorrection_smooth (b : ℤ) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (fun q : ℝ × Torus ↦ rowThreePhaseCorrection b q.1 q.2) := by
  have hd : ContDiff ℝ ∞ (fun t : ℝ ↦
      -((b + 1 : ℤ) : ℝ) * Real.pi * Real.smoothTransition t) :=
    contDiff_const.mul Real.smoothTransition.contDiff
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Torus ↦ -((b + 1 : ℤ) : ℝ) * Real.pi * Real.smoothTransition q.1) :=
    hd.contMDiff.comp contMDiff_fst
  have he := contMDiff_circleExp.comp ha
  exact (he.mul (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)

theorem rowThreePhaseCorrection_of_nonpos (b : ℤ) {t : ℝ} (ht : t ≤ 0) (p : Torus) :
    rowThreePhaseCorrection b t p = p := by
  simp [rowThreePhaseCorrection, Real.smoothTransition.zero_of_nonpos ht]

theorem rowThreePhaseCorrection_of_one_le (b : ℤ) {t : ℝ} (ht : 1 ≤ t) (p : Torus) :
    rowThreePhaseCorrection b t (normalizedExternalMatch (normalizedSelfMatch b p)) = p := by
  have hπ : Circle.exp Real.pi = (-1 : Circle) := Circle.ext (by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rfl)
  rw [normalizedRowThree_return, rowThreePhaseCorrection, Real.smoothTransition.one_of_one_le ht,
    mul_one, ← Int.cast_neg, Circle.exp_intCast_mul, hπ, zpow_neg]
  simp

end ExoticS4.KnotBar.PolygonThree
