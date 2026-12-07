/-
Boundary degrees of the explicit smooth pants shears.
-/
module

public import ExoticS4.Paper.Manifold.PantsShear
public import TauCeti.Topology.Circle.Degree

/-!
# Boundary winding numbers of the pants shears

The marked positive legs of the planar pants `ℂ ∖ {0,1}` are small counterclockwise
circles about `0` and `1`, and a clockwise large circle about both. This is the convention
in which the three product sections sum to zero. We compute the actual `Circle.degree`
of the multiplier of `PantsShear` on these loops (X l.636–648).
-/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.PantsShear

/-- The circle-valued phase of a nonzero complex number. -/
noncomputable def circlePhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨phase z, mem_sphere_zero_iff_norm.mpr (norm_phase hz)⟩

/-- Taking directions of a closed complex curve avoiding zero gives a circle loop. -/
noncomputable def phaseLoop {z : ℂ} (γ : Path z z) (hγ : ∀ t, γ t ≠ 0) :
    Path (circlePhase z (γ.source ▸ hγ 0)) (circlePhase z (γ.source ▸ hγ 0)) where
  toFun t := circlePhase (γ t) (hγ t)
  continuous_toFun := by
    exact (contDiffOn_phase.continuousOn.comp_continuous γ.continuous hγ).subtype_mk _
  source' := by
    apply Circle.ext
    simp [circlePhase]
  target' := by
    apply Circle.ext
    simp [circlePhase]

/-- A positive real dilation does not change the phase of a unit complex number. -/
theorem phase_pos_mul {r : ℝ} (hr : 0 < r) (u : Circle) :
    phase ((r : ℂ) * u) = u := by
  simp [phase, abs_of_pos hr, hr.ne', mul_div_cancel_left₀]

theorem phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  simp only [phase, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem phase_div (z w : ℂ) : phase (z / w) = phase z / phase w := by
  simp only [phase, norm_div, Complex.ofReal_div, div_div_div_comm]

/-- A complex circle parametrized counterclockwise, with arbitrary center and radius. -/
noncomputable def circleLoop (c : ℂ) (r : ℝ) : Path (c + r) (c + r) where
  toFun t := c + (r : ℂ) * (Circle.expLoop t : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A circle has its prescribed radius at every point. -/
theorem norm_circleLoop_sub (c : ℂ) (r : ℝ) (t : I) :
    ‖circleLoop c r t - c‖ = |r| := by
  change ‖c + (r : ℂ) * (Circle.expLoop t : ℂ) - c‖ = |r|
  simp only [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- A circle misses the origin if its center is not at distance equal to its radius. -/
theorem circleLoop_ne_zero {c : ℂ} {r : ℝ} (h : ‖c‖ ≠ |r|) (t : I) :
    circleLoop c r t ≠ 0 := by
  intro hz
  have hn := norm_circleLoop_sub c r t
  exact h (by simpa [hz] using hn)

/-- Normalizing a positively scaled unit circle preserves its degree. -/
theorem degree_phaseLoop_center {r : ℝ} (hr : 0 < r) :
    Circle.degree (phaseLoop (circleLoop 0 r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using hr.ne))) = 1 := by
  apply (Circle.degree_congr _ Circle.expLoop _).trans Circle.degree_expLoop
  intro t
  apply Circle.ext
  change phase (0 + (r : ℂ) * (Circle.expLoop t : ℂ)) = _
  simpa only [zero_add] using phase_pos_mul hr (Circle.expLoop t)

/-- A circle enclosing the origin has phase degree one. -/
theorem degree_phaseLoop_inside {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ < r) :
    Circle.degree (phaseLoop (circleLoop c r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using hc.ne))) = 1 := by
  apply Eq.trans _ (degree_phaseLoop_center hr)
  apply Circle.degree_eq_of_norm_sub_lt (z := circleLoop c r) (w := circleLoop 0 r)
    _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro t
  change ‖c + (r : ℂ) * (Circle.expLoop t : ℂ) -
    (0 + (r : ℂ) * (Circle.expLoop t : ℂ))‖ < ‖0 + (r : ℂ) * (Circle.expLoop t : ℂ)‖
  simpa only [zero_add, add_sub_cancel_right, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hc

/-- A circle not enclosing the origin has phase degree zero. -/
theorem degree_phaseLoop_outside {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : r < ‖c‖) :
    Circle.degree (phaseLoop (circleLoop c r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using hc.ne.symm))) = 0 := by
  have hc0 : c ≠ 0 := norm_pos_iff.mp (hr.trans hc)
  apply Eq.trans _ (Circle.degree_refl (circlePhase c hc0))
  apply Circle.degree_eq_of_norm_sub_lt (z := circleLoop c r) (w := fun _ ↦ c)
    _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact fun t ↦ by simpa only [norm_circleLoop_sub, abs_of_pos hr] using hc

/-- Translation of a closed curve by minus one. -/
noncomputable def subOneLoop {z : ℂ} (γ : Path z z) : Path (z - 1) (z - 1) :=
  γ.map (continuous_id.sub continuous_const)

/-- The circle loop of the actual shear multiplier on a curve in the pants. -/
noncomputable def multiplierLoop (a b : ℤ) {z : ℂ} (γ : Path z z)
    (h₀ : ∀ t, γ t ≠ 0) (h₁ : ∀ t, γ t - 1 ≠ 0) :=
  ((phaseLoop γ h₀).map (continuous_zpow a)).mul
    ((phaseLoop (subOneLoop γ) h₁).map (continuous_zpow b))

/-- The bundled loop is the multiplier of the merged smooth shear, pointwise. -/
theorem coe_multiplierLoop (a b : ℤ) {z : ℂ} (γ : Path z z)
    (h₀ : ∀ t, γ t ≠ 0) (h₁ : ∀ t, γ t - 1 ≠ 0) (t : I) :
    (multiplierLoop a b γ h₀ h₁ t : ℂ) = multiplier a b (γ t) := rfl

/-- Degrees add under the monomial multiplier, including negative exponents. -/
theorem degree_multiplierLoop (a b : ℤ) {z : ℂ} (γ : Path z z)
    (h₀ : ∀ t, γ t ≠ 0) (h₁ : ∀ t, γ t - 1 ≠ 0) :
    Circle.degree (multiplierLoop a b γ h₀ h₁) =
      a * Circle.degree (phaseLoop γ h₀) +
      b * Circle.degree (phaseLoop (subOneLoop γ) h₁) := by
  simp only [multiplierLoop, Circle.degree_mul, Circle.degree_map_zpow]

/-- The three positive boundary loops, bundled with their starting points. -/
noncomputable def legData : Fin 3 → Σ z : ℂ, Path z z :=
  ![⟨0 + (1/4 : ℝ), circleLoop 0 (1/4)⟩,
    ⟨1 + (1/4 : ℝ), circleLoop 1 (1/4)⟩,
    ⟨0 + (2 : ℝ), (circleLoop 0 2).symm⟩]

/-- The chosen starting points of the three positive boundary loops. -/
noncomputable def legBase (r : Fin 3) : ℂ := (legData r).1

/-- Positive pants legs: two small counterclockwise circles and a clockwise outer circle. -/
noncomputable def legLoop (r : Fin 3) : Path (legBase r) (legBase r) := (legData r).2

/-- Translation commutes with the affine circle parametrization. -/
theorem circleLoop_sub (c d : ℂ) (r : ℝ) (t : I) :
    circleLoop c r t - d = circleLoop (c - d) r t := by
  change c + (r : ℂ) * (Circle.expLoop t : ℂ) - d =
    (c - d) + (r : ℂ) * (Circle.expLoop t : ℂ)
  ring

/-- Radius tests put the whole circle in the pants. -/
theorem circleLoop_mem {c : ℂ} {r : ℝ} (h₀ : ‖c‖ ≠ |r|) (h₁ : ‖c - 1‖ ≠ |r|)
    (t : I) : circleLoop c r t ∈ pants := by
  refine ⟨circleLoop_ne_zero h₀ t, sub_ne_zero.mp ?_⟩
  simpa only [circleLoop_sub] using circleLoop_ne_zero h₁ t

/-- Each chosen boundary loop avoids both punctures of the pants. -/
theorem legLoop_mem (r : Fin 3) (t : I) : legLoop r t ∈ pants := by
  fin_cases r
  · exact circleLoop_mem (by norm_num) (by norm_num) t
  · exact circleLoop_mem (by norm_num) (by norm_num) t
  · exact circleLoop_mem (by norm_num) (by norm_num) (unitInterval.symm t)

/-- Phase degree depends only on the pointwise complex curve, irrespective of basepoints. -/
theorem degree_phaseLoop_congr {z w : ℂ} (γ : Path z z) (δ : Path w w)
    (hγ : ∀ t, γ t ≠ 0) (hδ : ∀ t, δ t ≠ 0) (h : ∀ t, γ t = δ t) :
    Circle.degree (phaseLoop γ hγ) = Circle.degree (phaseLoop δ hδ) := by
  apply Circle.degree_congr
  exact fun t ↦ Circle.ext (congrArg phase (h t))

/-- Reversing a complex loop reverses its phase degree. -/
theorem degree_phaseLoop_symm {z : ℂ} (γ : Path z z) (hγ : ∀ t, γ t ≠ 0) :
    Circle.degree (phaseLoop γ.symm (fun t ↦ hγ (unitInterval.symm t))) =
      -Circle.degree (phaseLoop γ hγ) := by
  apply Eq.trans _ (Circle.degree_symm (phaseLoop γ hγ))
  exact Circle.degree_congr _ _ (fun _ ↦ rfl)

/-- Translation by minus one subtracts one from the center in the degree computation. -/
theorem degree_phaseLoop_subOne_circle {c : ℂ} {r : ℝ} (h : ‖c - 1‖ ≠ |r|) :
    Circle.degree (phaseLoop (subOneLoop (circleLoop c r))
      (fun t hz ↦ circleLoop_ne_zero h t ((circleLoop_sub c 1 r t).symm.trans hz))) =
      Circle.degree (phaseLoop (circleLoop (c - 1) r) (circleLoop_ne_zero h)) := by
  apply degree_phaseLoop_congr
  exact fun t ↦ circleLoop_sub c 1 r t

/-- Translation commutes with reversing a loop. -/
@[simp] theorem subOneLoop_symm {z : ℂ} (γ : Path z z) :
    subOneLoop γ.symm = (subOneLoop γ).symm := rfl

/-- The winding of the first phase factor on the three positive pants legs. -/
theorem degree_leg_zero (r : Fin 3) :
    Circle.degree (phaseLoop (legLoop r) (fun t ↦ (legLoop_mem r t).1)) =
      (![1, 0, -1] : Fin 3 → ℤ) r := by
  fin_cases r
  · exact degree_phaseLoop_center (by norm_num)
  · exact degree_phaseLoop_outside (by norm_num) (by norm_num)
  · change Circle.degree (phaseLoop (circleLoop 0 2).symm _) = -1
    exact (degree_phaseLoop_symm (circleLoop 0 2) (circleLoop_ne_zero (by norm_num))).trans
      (congrArg Neg.neg (degree_phaseLoop_center (by norm_num)))

/-- The winding of the second phase factor on the three positive pants legs. -/
theorem degree_leg_one (r : Fin 3) :
    Circle.degree (phaseLoop (subOneLoop (legLoop r))
      (fun t ↦ sub_ne_zero.mpr (legLoop_mem r t).2)) =
      (![0, 1, -1] : Fin 3 → ℤ) r := by
  fin_cases r
  · exact (degree_phaseLoop_subOne_circle (by norm_num)).trans
      (degree_phaseLoop_outside (by norm_num) (by norm_num))
  · apply Eq.trans (degree_phaseLoop_subOne_circle (by norm_num))
    exact degree_phaseLoop_inside (by norm_num) (by norm_num)
  · change Circle.degree (phaseLoop (subOneLoop (circleLoop 0 2).symm) _) = -1
    apply (degree_phaseLoop_symm (subOneLoop (circleLoop 0 2))
      (fun t hz ↦ circleLoop_ne_zero (by norm_num : ‖(0 : ℂ) - 1‖ ≠ |(2 : ℝ)|) t
        ((circleLoop_sub 0 1 2 t).symm.trans hz))).trans
    exact congrArg Neg.neg ((degree_phaseLoop_subOne_circle (by norm_num)).trans
      (degree_phaseLoop_inside (by norm_num) (by norm_num)))

/-- The multiplier restricted to one of the three positive boundary legs. -/
noncomputable def boundaryLoop (a b : ℤ) (r : Fin 3) :=
  multiplierLoop a b (legLoop r) (fun t ↦ (legLoop_mem r t).1)
    (fun t ↦ sub_ne_zero.mpr (legLoop_mem r t).2)

/-- **Boundary degrees of the smooth attaching shear** (X l.644–646).
The third leg runs clockwise, so its degree is minus the sum of the finite degrees. -/
theorem degree_boundaryLoop (a b : ℤ) (r : Fin 3) :
    Circle.degree (boundaryLoop a b r) = boundaryExponent a b r := by
  change Circle.degree (multiplierLoop a b (legLoop r) _ _) = _
  rw [degree_multiplierLoop, degree_leg_zero, degree_leg_one]
  fin_cases r <;> simp [boundaryExponent, sub_eq_add_neg]

/-- Every zero-sum triple is the degree triple of one explicit smooth pants shear.
This is the extension step in X l.644–646, now for actual loop degrees. -/
theorem exists_shear_degrees (d : Fin 3 → ℤ) (hd : ∑ r, d r = 0) :
    ∃ a b : ℤ, ∀ r, Circle.degree (boundaryLoop a b r) = d r := by
  refine ⟨d 0, d 1, ?_⟩
  intro r
  rw [degree_boundaryLoop]
  have hd' : d 0 + d 1 + d 2 = 0 := by simpa [Fin.sum_univ_succ, add_assoc] using hd
  fin_cases r <;> simp [boundaryExponent]
  omega

/-- Changing section coefficients without changing their Euler sum is realized by the
actual boundary degrees of a smooth fiberwise shear (X l.636–646). -/
theorem exists_coefficientChange_shear (h h' : Fin 3 → ℤ)
    (he : ∑ r, h r = ∑ r, h' r) :
    ∃ a b : ℤ, ∀ r, Circle.degree (boundaryLoop a b r) = h r - h' r :=
  exists_shear_degrees _ (coefficientChange_sum h h' he)

/-- A reference coefficient choice carrying the whole relative Euler number on the outer leg.
The difference from any other choice has zero sum; the reference itself is not a degree triple. -/
def referenceCoefficient (e : ℤ) : Fin 3 → ℤ := ![0, 0, e]

/-- The reference has the required Euler sum. -/
theorem referenceCoefficient_sum (e : ℤ) : ∑ r, referenceCoefficient e r = e := by
  simp [referenceCoefficient, Fin.sum_univ_succ]

/-- The chosen `h_ir` are reachable from a reference marking of the same Euler number by
smooth attaching shears with the proved boundary winding numbers (X l.636–648). -/
theorem sectionCoefficient_shear (i : Fin 8) :
    ∃ a b : ℤ, ∀ r, Circle.degree (boundaryLoop a b r) =
      sectionCoefficient i r - referenceCoefficient (seamEulerNumber i) r :=
  exists_coefficientChange_shear _ _
    ((sectionCoefficient_sum i).trans (referenceCoefficient_sum _).symm)

end ExoticS4.KnotBar.PantsShear
