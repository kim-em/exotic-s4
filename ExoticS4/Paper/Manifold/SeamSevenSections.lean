/-
Geometric corner sections and meridian slopes for seam 7.
-/
module

public import ExoticS4.Paper.Manifold.SeamSeven
public import TauCeti.Topology.Circle.Degree

/-!
# The corner section of seam 7

Paper X l.540–543 chooses `x₁₁` with `2x₁₁ - x₇` equal to the filling meridian,
and specifies `x₁₁ = x₇ + x₀` on the corner collar. We realize these identities by actual
circle-parametrized maps in the constructed filling block. Their coordinate winding
numbers are proved with `Circle.degree`, rather than assigned integer labels.

The comparison with all three geometric leg sections and the relative Euler number of
Table 1 (X l.564–595) remains open.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

/-- A slope on a coordinate torus of the actual filling block. -/
noncomputable def cornerSlope (a b : ℤ) (u : Circle) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((u : ℂ) ^ a * q.1, (u : ℂ) ^ b * q.2)

/-- Every slope stays on the same coordinate torus, hence inside the filling block. -/
theorem cornerSlope_mem (a b : ℤ) (u : Circle) {q : ℂ × ℂ} (hq : q ∈ fillSet) :
    cornerSlope a b u q ∈ fillSet := by
  simpa [cornerSlope, fillSet, norm_mul, norm_zpow] using hq

/-- The circle-parametrized slope in the filling block. -/
noncomputable def cornerSlopePoint (a b : ℤ) (u : Circle) (q : fillBlock) : fillBlock :=
  ⟨cornerSlope a b u q, cornerSlope_mem a b u q.property⟩

/-- The actual closed curve of the chosen slope, based at any filling point. -/
noncomputable def cornerSlopeLoop (a b : ℤ) (q : fillBlock) : Path q q where
  toFun t := cornerSlopePoint a b (Circle.expLoop t) q
  continuous_toFun := by
    have hc : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtypeVal
    exact (((hc.comp ((continuous_zpow a).comp Circle.expLoop.continuous)).mul
      (continuous_const : Continuous fun _ : I ↦ (q : ℂ × ℂ).1)).prodMk
        ((hc.comp ((continuous_zpow b).comp Circle.expLoop.continuous)).mul
          (continuous_const : Continuous fun _ : I ↦ (q : ℂ × ℂ).2))).subtype_mk _
  source' := Subtype.ext (by simp [cornerSlopePoint, cornerSlope])
  target' := Subtype.ext (by simp [cornerSlopePoint, cornerSlope])

/-- The normalized coordinate loop associated with an integer exponent. -/
noncomputable def cornerExponentLoop (a : ℤ) : Path ((1 : Circle) ^ a) ((1 : Circle) ^ a) :=
  Circle.expLoop.map (continuous_zpow a)

/-- Winding numbers of the coordinate loops, in the actual `Circle.degree` invariant. -/
theorem degree_cornerExponentLoop (a : ℤ) : Circle.degree (cornerExponentLoop a) = a := by
  simp [cornerExponentLoop, Circle.degree_map_zpow, Circle.degree_expLoop]

/-- The first exponent is the normalized α-coordinate of the actual filling loop. -/
theorem cornerSlopeLoop_alpha (a b : ℤ) (q : fillBlock)
    (hα : (q : ℂ × ℂ).1 ≠ 0) (t : I) :
    ((cornerSlopeLoop a b q t : fillBlock) : ℂ × ℂ).1 / (q : ℂ × ℂ).1 =
      (cornerExponentLoop a t : ℂ) := by
  simp [cornerSlopeLoop, cornerSlopePoint, cornerSlope, cornerExponentLoop,
    div_eq_mul_inv, mul_assoc, hα]

/-- The annular filling coordinate never vanishes. -/
theorem fillBlock_beta_ne_zero (q : fillBlock) : (q : ℂ × ℂ).2 ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) q.property.2.1)

/-- The second exponent is the normalized β-coordinate of the actual filling loop. -/
theorem cornerSlopeLoop_beta (a b : ℤ) (q : fillBlock) (t : I) :
    ((cornerSlopeLoop a b q t : fillBlock) : ℂ × ℂ).2 / (q : ℂ × ℂ).2 =
      (cornerExponentLoop b t : ℂ) := by
  simp [cornerSlopeLoop, cornerSlopePoint, cornerSlope, cornerExponentLoop,
    div_eq_mul_inv, mul_assoc, fillBlock_beta_ne_zero]

/-- On the actual corner torus, section 11 is `x₇ + x₀` (X l.542–543).
Here `(0,1)` is the local q-meridian in the filling coordinates. -/
theorem corner_section_eleven (u : Circle) (q : fillBlock) :
    cornerSlopePoint 1 (-1) u q =
      seamSevenFillRotate u (cornerSlopePoint 0 1 u q) := by
  exact Subtype.ext (by simp [cornerSlopePoint, cornerSlope, seamSevenFillRotate,
    seamSevenRotate, pow_two, mul_assoc])

/-- Twice section 11 equals regular fiber plus meridian, as actual torus maps
(X l.540–543), giving the geometric relation `2x₁₁ - x₇ = meridian`. -/
theorem corner_section_eleven_meridian (u : Circle) (q : fillBlock) :
    cornerSlopePoint 1 (-1) u (cornerSlopePoint 1 (-1) u q) =
      cornerSlopePoint 1 0 u (seamSevenFillRotate u q) := by
  exact Subtype.ext (by simp [cornerSlopePoint, cornerSlope, seamSevenFillRotate,
    seamSevenRotate, pow_two, mul_assoc])

/-- The corner meridian bounds an explicit disk in the actual filling block. -/
noncomputable def cornerMeridianDisk (q : fillBlock) :
    C(Metric.closedBall (0 : ℂ) 1, fillBlock) where
  toFun z := ⟨((z : ℂ) * (q : ℂ × ℂ).1, (q : ℂ × ℂ).2),
    ⟨by
      simpa only [norm_mul, one_mul] using
        (mul_le_mul_of_nonneg_right
          (show ‖(z : ℂ)‖ ≤ 1 from by
            simpa only [Metric.mem_closedBall, dist_zero_right] using z.property)
          (norm_nonneg (q : ℂ × ℂ).1)).trans_lt (by simpa only [one_mul] using q.property.1),
      q.property.2⟩⟩
  continuous_toFun :=
    ((continuous_subtypeVal.mul continuous_const).prodMk continuous_const).subtype_mk _

/-- The disk restricts on its boundary to the declared meridian loop. -/
theorem cornerMeridianDisk_boundary (q : fillBlock) (u : Circle) :
    cornerMeridianDisk q ⟨(u : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ =
      cornerSlopePoint 1 0 u q := by
  exact Subtype.ext (by simp [cornerMeridianDisk, cornerSlopePoint, cornerSlope])

/-- The local orbit coordinate of seam 7 in the corner chart. -/
def cornerOrbit (q : ℂ × ℂ) : ℂ := q.1 ^ 2 * q.2

/-- The orbit coordinate is invariant under the actual regular-fiber rotation. -/
theorem cornerOrbit_rotate (u : Circle) (q : ℂ × ℂ) :
    cornerOrbit (seamSevenRotate u q) = cornerOrbit q :=
  add_left_cancel (congrArg Prod.fst (fillInv_seamSevenRotate u q))

/-- The q-meridian projects once onto the punctured orbit disk. -/
theorem cornerOrbit_qMeridian (u : Circle) (q : ℂ × ℂ) :
    cornerOrbit (cornerSlope 0 1 u q) = (u : ℂ) * cornerOrbit q := by
  simp [cornerOrbit, cornerSlope, mul_left_comm]

/-- Section 11 projects once around the orbit leg, so is a geometric section there
(X l.540–543). This is a pointwise identity of the constructed coordinates. -/
theorem cornerOrbit_sectionEleven (u : Circle) (q : fillBlock) :
    cornerOrbit (cornerSlopePoint 1 (-1) u q) = (u : ℂ) * cornerOrbit q :=
  (congrArg (fun p : fillBlock ↦ cornerOrbit (p : ℂ × ℂ))
    (corner_section_eleven u q)).trans
      ((cornerOrbit_rotate u (cornerSlopePoint 0 1 u q)).trans
        (cornerOrbit_qMeridian u q))

/-- The filling meridian projects with degree two onto the orbit leg (X l.515–519). -/
theorem cornerOrbit_meridian (u : Circle) (q : ℂ × ℂ) :
    cornerOrbit (cornerSlope 1 0 u q) = (u : ℂ) ^ 2 * cornerOrbit q := by
  simp [cornerOrbit, cornerSlope, mul_pow, mul_assoc]

end ExoticS4.KnotBar
