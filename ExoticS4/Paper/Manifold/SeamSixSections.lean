/-
The exceptional core and its geometric section in seam 6.
-/
module

public import ExoticS4.Paper.Manifold.SeamSix
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Topology.Circle.Degree

/-!
# The exceptional fiber of seam 6

Paper X l.508–513 and l.540–543: the B-end half-turn has an exceptional fiber of order
two. In the actual collar coordinates of `SeamSix.lean`, the regular fiber has weights
`(1,2)`, section 10 has weights `(1,1)`, and the meridian has weights `(1,0)`.
We work in a smaller solid-torus neighborhood of the exceptional core so that all slope
curves avoid the exchanged holes. These are local geometric statements in `OSpace`;
comparison with the global Table 1 markings and all three Euler legs remains separate.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

attribute [local instance] finrank_real_complex_fact'

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ ↦ contDiff_mul.contDiffOn⟩

/-- A solid torus times an interval around the exceptional B-end core. -/
def seamSixCoreBlock : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{q | q.2 ∈ baseEndAnnulus 0 ∧ ‖q.1‖ ^ 2 < (1 / 4 : ℝ) * ‖q.2‖},
    ((baseEndAnnulus 0).isOpen.preimage continuous_snd).inter
      (isOpen_lt ((continuous_norm.comp continuous_fst).pow 2)
        (continuous_const.mul (continuous_norm.comp continuous_snd)))⟩

/-- This entire solid-torus neighborhood lies in the actual collar range. -/
theorem seamSixCoreBlock_subset : (seamSixCoreBlock : Set (ℂ × ℂ)) ⊆ seamSixSet := by
  intro q hq
  refine ⟨hq.1, ?_, ?_⟩
  · exact fun h ↦
      let hn : ‖q.1‖ ^ 2 = ‖q.2‖ := by simpa only [norm_pow] using congrArg norm h
      by nlinarith [hq.2, norm_nonneg q.2]
  · nlinarith [hq.2, norm_nonneg q.2]

/-- Every core-neighborhood point is in the range of the actual `OSpace` chart. -/
theorem seamSixCore_mem_target (q : seamSixCoreBlock) :
    (q : ℂ × ℂ) ∈ seamSixChart.target :=
  seamSixChart_target_eq.symm ▸ seamSixCoreBlock_subset q.property

/-- Inclusion of the exceptional-core neighborhood into the constructed manifold. -/
noncomputable def seamSixCoreInO (q : seamSixCoreBlock) : OSpace := seamSixChart.symm q

/-- The chart inclusion identifies no extra points in the solid torus. -/
theorem seamSixCoreInO_injective : Function.Injective seamSixCoreInO :=
  fun x y h ↦ Subtype.ext
    (seamSixChart.symm.injOn (seamSixCore_mem_target x) (seamSixCore_mem_target y) h)

/-- The exceptional-core inclusion is smooth in the constructed manifold. -/
theorem contMDiff_seamSixCoreInO :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSixCoreInO :=
  seamSixChart_smooth.2.comp_contMDiff contMDiff_subtypeVal seamSixCore_mem_target

/-- A torus slope in half-turn coordinates. -/
noncomputable def seamSixSlope (a b : ℤ) (u : Circle) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((u : ℂ) ^ a * q.1, (u : ℂ) ^ b * q.2)

/-- Every torus slope preserves this smaller solid-torus neighborhood. -/
theorem seamSixSlope_mem (a b : ℤ) (u : Circle) {q : ℂ × ℂ}
    (hq : q ∈ seamSixCoreBlock) : seamSixSlope a b u q ∈ seamSixCoreBlock := by
  simpa [seamSixSlope, seamSixCoreBlock, baseEndAnnulus, norm_mul, norm_zpow,
    zpow_ne_zero b u.coe_ne_zero] using hq

/-- The actual slope curve in the exceptional-core neighborhood. -/
noncomputable def seamSixSlopePoint (a b : ℤ) (u : Circle)
    (q : seamSixCoreBlock) : seamSixCoreBlock :=
  ⟨seamSixSlope a b u q, seamSixSlope_mem a b u q.property⟩

/-- Closed loops of the chosen slopes in the actual smooth collar. -/
noncomputable def seamSixSlopeLoop (a b : ℤ) (q : seamSixCoreBlock) : Path q q where
  toFun t := seamSixSlopePoint a b (Circle.expLoop t) q
  continuous_toFun :=
    let hc : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtypeVal
    (((hc.comp ((continuous_zpow a).comp Circle.expLoop.continuous)).mul
      (continuous_const : Continuous fun _ : I ↦ (q : ℂ × ℂ).1)).prodMk
        ((hc.comp ((continuous_zpow b).comp Circle.expLoop.continuous)).mul
          (continuous_const : Continuous fun _ : I ↦ (q : ℂ × ℂ).2))).subtype_mk _
  source' := Subtype.ext (by simp [seamSixSlopePoint, seamSixSlope])
  target' := Subtype.ext (by simp [seamSixSlopePoint, seamSixSlope])

/-- The regular fiber has weights `(1,2)`: it goes twice around B (X (2.1)). -/
noncomputable def seamSixCoreRotate (u : Circle) (q : seamSixCoreBlock) : seamSixCoreBlock :=
  seamSixSlopePoint 1 2 u q

/-- Circle multiplication is the regular-fiber action law. -/
theorem seamSixCoreRotate_mul (u v : Circle) (q : seamSixCoreBlock) :
    seamSixCoreRotate (u * v) q = seamSixCoreRotate u (seamSixCoreRotate v q) :=
  Subtype.ext (by simp [seamSixCoreRotate, seamSixSlopePoint, seamSixSlope, mul_pow,
    mul_left_comm, mul_comm])

/-- Identity rotation. -/
@[simp] theorem seamSixCoreRotate_one (q : seamSixCoreBlock) : seamSixCoreRotate 1 q = q :=
  Subtype.ext (by simp [seamSixCoreRotate, seamSixSlopePoint, seamSixSlope])

/-- The stabilizer of a core point consists of the two square roots of unity. -/
theorem seamSixSlope_core_stabilizer (u : Circle) {w : ℂ} (hw : w ≠ 0) :
    seamSixSlope 1 2 u (0, w) = (0, w) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  simp [seamSixSlope, mul_eq_right₀ hw, ← sq_eq_one_iff]

/-- Away from the exceptional core the regular-fiber action is free. -/
theorem seamSixCoreRotate_free (u : Circle) (q : seamSixCoreBlock)
    (hq : (q : ℂ × ℂ).1 ≠ 0) (h : seamSixCoreRotate u q = q) : u = 1 := by
  apply Circle.coe_eq_one.mp
  exact (mul_eq_right₀ hq).mp (by
    simpa only [seamSixCoreRotate, seamSixSlopePoint, seamSixSlope, zpow_one] using
      congrArg (fun p : seamSixCoreBlock ↦ (p : ℂ × ℂ).1) h)

/-- A point of the actual exceptional core. -/
def seamSixCorePoint (w : ℂ) (hw : w ∈ baseEndAnnulus 0) : seamSixCoreBlock :=
  ⟨(0, w), hw, by
    simpa using (mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (show 0 < ‖w‖ from by simpa only [sub_zero] using hw.1))⟩

/-- Order two is verified after mapping into `OSpace`, using the chart's injectivity. -/
theorem seamSixExceptional_stabilizer (u : Circle) (w : ℂ)
    (hw : w ∈ baseEndAnnulus 0) :
    seamSixCoreInO (seamSixCoreRotate u (seamSixCorePoint w hw)) =
      seamSixCoreInO (seamSixCorePoint w hw) ↔
        (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  simpa only [seamSixCoreInO_injective.eq_iff, Subtype.ext_iff, seamSixCoreRotate,
    seamSixSlopePoint, seamSixCorePoint] using
      seamSixSlope_core_stabilizer u (baseEndAnnulus_zero_avoids hw).1

/-- Section 10 satisfies `2x₁₀ = x₆ + meridian` as actual torus maps
(X l.540–543). -/
theorem seamSix_section_ten_meridian (u : Circle) (q : seamSixCoreBlock) :
    seamSixSlopePoint 1 1 u (seamSixSlopePoint 1 1 u q) =
      seamSixSlopePoint 1 0 u (seamSixCoreRotate u q) :=
  Subtype.ext (by simp [seamSixSlopePoint, seamSixSlope, seamSixCoreRotate,
    pow_two, mul_assoc])

/-- The orbit coordinate on the half-turn collar; zero is the cone point. -/
noncomputable def seamSixOrbit (q : ℂ × ℂ) : ℂ := q.1 ^ 2 / q.2

/-- A regular fiber leaves the orbit coordinate fixed. -/
theorem seamSixOrbit_regular (u : Circle) (q : ℂ × ℂ) :
    seamSixOrbit (seamSixSlope 1 2 u q) = seamSixOrbit q := by
  simpa only [seamSixOrbit, seamSixSlope, zpow_one, zpow_ofNat, pow_one, mul_pow] using
    mul_div_mul_left (q.1 ^ 2) q.2 (pow_ne_zero 2 u.coe_ne_zero)

/-- Section 10 projects once around the exceptional orbit leg. -/
theorem seamSixOrbit_sectionTen (u : Circle) (q : ℂ × ℂ) :
    seamSixOrbit (seamSixSlope 1 1 u q) = (u : ℂ) * seamSixOrbit q :=
  calc
    _ = ((u : ℂ) * ((u : ℂ) * q.1 ^ 2)) / ((u : ℂ) * q.2) := by
      simp [seamSixOrbit, seamSixSlope, pow_two, mul_left_comm, mul_comm]
    _ = ((u : ℂ) * q.1 ^ 2) / q.2 := mul_div_mul_left _ _ u.coe_ne_zero
    _ = (u : ℂ) * seamSixOrbit q := mul_div_assoc _ _ _

/-- The solid-torus meridian projects twice around the exceptional orbit leg. -/
theorem seamSixOrbit_meridian (u : Circle) (q : ℂ × ℂ) :
    seamSixOrbit (seamSixSlope 1 0 u q) = (u : ℂ) ^ 2 * seamSixOrbit q := by
  simp [seamSixOrbit, seamSixSlope, mul_pow, div_eq_mul_inv, mul_assoc]

/-- Normalized coordinate loops for measuring the actual slope winding. -/
noncomputable def seamSixExponentLoop (a : ℤ) : Path ((1 : Circle) ^ a) ((1 : Circle) ^ a) :=
  Circle.expLoop.map (continuous_zpow a)

/-- The coordinate winding numbers are computed with `Circle.degree`. -/
theorem degree_seamSixExponentLoop (a : ℤ) : Circle.degree (seamSixExponentLoop a) = a := by
  simp [seamSixExponentLoop, Circle.degree_map_zpow, Circle.degree_expLoop]

/-- The first exponent is the normalized coordinate of the actual slope loop. -/
theorem seamSixSlopeLoop_first (a b : ℤ) (q : seamSixCoreBlock)
    (hz : (q : ℂ × ℂ).1 ≠ 0) (t : I) :
    ((seamSixSlopeLoop a b q t : seamSixCoreBlock) : ℂ × ℂ).1 / (q : ℂ × ℂ).1 =
      (seamSixExponentLoop a t : ℂ) := by
  simp [seamSixSlopeLoop, seamSixSlopePoint, seamSixSlope, seamSixExponentLoop,
    div_eq_mul_inv, mul_assoc, hz]

/-- The second exponent is the normalized base coordinate of the actual slope loop. -/
theorem seamSixSlopeLoop_second (a b : ℤ) (q : seamSixCoreBlock) (t : I) :
    ((seamSixSlopeLoop a b q t : seamSixCoreBlock) : ℂ × ℂ).2 / (q : ℂ × ℂ).2 =
      (seamSixExponentLoop b t : ℂ) := by
  simp [seamSixSlopeLoop, seamSixSlopePoint, seamSixSlope, seamSixExponentLoop,
    div_eq_mul_inv, mul_assoc, (baseEndAnnulus_zero_avoids q.property.1).1]

/-- The orbit coordinate is the quotient `f²` in the first actual bundle block. -/
theorem seamSixOrbit_blockA (x : blockA) (hx : x ∈ seamSixBlockAChart.source) :
    seamSixOrbit (seamSixBlockAChart x) = (x : ℂ × ℂ).1 ^ 2 := by
  simp [seamSixOrbit, seamSixBlockAChart_apply, mul_pow, halfTurnRoot_sq,
    (baseEndAnnulus_zero_avoids ((seamSixBlockAChart_source x).mp hx).2).1]

/-- The same quotient coordinate in the second actual bundle block. -/
theorem seamSixOrbit_blockB (x : blockB) (hx : x ∈ seamSixBlockBChart.source) :
    seamSixOrbit (seamSixBlockBChart x) = (x : ℂ × ℂ).1 ^ 2 := by
  simp [seamSixOrbit, seamSixBlockBChart_apply, mul_pow, halfTurnRootB_sq,
    (baseEndAnnulus_zero_avoids ((seamSixBlockBChart_source x).mp hx).2).1]

/-- The orbit surface omits the exchanged pair of holes, at orbit value one. -/
theorem seamSixOrbit_ne_one {q : ℂ × ℂ} (hq : q ∈ seamSixSet) : seamSixOrbit q ≠ 1 :=
  fun h ↦ hq.2.1 ((div_eq_one_iff_eq (baseEndAnnulus_zero_avoids hq.1).1).mp h)

/-- The orbit coordinate has the disk radius expected from squaring the inner disk. -/
theorem seamSixOrbit_norm_lt {q : ℂ × ℂ} (hq : q ∈ seamSixSet) :
    ‖seamSixOrbit q‖ < (3 / 2 : ℝ) ^ 2 := by
  simpa only [seamSixOrbit, norm_div, norm_pow] using
    (div_lt_iff₀ (show 0 < ‖q.2‖ from by simpa only [sub_zero] using hq.1.1)).mpr hq.2.2

/-- Regular-fiber rotation on the full half-turn collar. -/
noncomputable def seamSixRotate (u : Circle) (q : ℂ × ℂ) : ℂ × ℂ := seamSixSlope 1 2 u q

/-- The regular fiber preserves the entire constructed collar, including its core. -/
theorem seamSixRotate_mem (u : Circle) {q : ℂ × ℂ} (hq : q ∈ seamSixSet) :
    seamSixRotate u q ∈ seamSixSet := by
  simpa [seamSixRotate, seamSixSlope, seamSixSet, baseEndAnnulus, norm_mul,
    norm_pow, mul_pow, pow_ne_zero 2 u.coe_ne_zero] using hq

/-- The full collar rotation is jointly smooth. -/
theorem contMDiff_seamSixRotate_joint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : Circle × (ℂ × ℂ) ↦ seamSixRotate p.1 p.2) :=
  let hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle ↦ (u : ℂ)) :=
    contMDiff_coe_sphere
  by simpa only [seamSixRotate, seamSixSlope, zpow_one, zpow_ofNat, pow_one,
    Pi.mul_apply, Function.comp_apply] using
    ((hc.comp contMDiff_fst).mul (contDiff_fst.contMDiff.comp contMDiff_snd)).prodMk_space
      (((hc.comp contMDiff_fst).pow 2).mul (contDiff_snd.contMDiff.comp contMDiff_snd))

/-- The action on the exceptional-core block is jointly smooth as well. -/
theorem contMDiff_seamSixCoreRotate_joint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : Circle × seamSixCoreBlock ↦ seamSixCoreRotate p.1 p.2) :=
  (ContMDiff.subtypeVal_comp_iff seamSixCoreBlock _).mp
    (contMDiff_seamSixRotate_joint.comp
      (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)))

/-- An explicit meridian disk in the actual exceptional-core block. -/
noncomputable def seamSixMeridianDisk (q : seamSixCoreBlock) :
    C(Metric.closedBall (0 : ℂ) 1, seamSixCoreBlock) where
  toFun z := ⟨((z : ℂ) * (q : ℂ × ℂ).1, (q : ℂ × ℂ).2), q.property.1, by
    simpa only [norm_mul, mul_pow, one_pow, one_mul] using
      (mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg (z : ℂ)) zero_le_one).mpr
          (show ‖(z : ℂ)‖ ≤ 1 from by
            simpa only [Metric.mem_closedBall, dist_zero_right] using z.property))
        (sq_nonneg ‖(q : ℂ × ℂ).1‖)).trans_lt
          (by simpa only [one_pow, one_mul] using q.property.2)⟩
  continuous_toFun :=
    ((continuous_subtypeVal.mul continuous_const).prodMk continuous_const).subtype_mk _

/-- The disk's boundary is exactly the meridian used in `2x₁₀-x₆`. -/
theorem seamSixMeridianDisk_boundary (q : seamSixCoreBlock) (u : Circle) :
    seamSixMeridianDisk q ⟨(u : ℂ), by simp [Metric.mem_closedBall, dist_zero_right]⟩ =
      seamSixSlopePoint 1 0 u q :=
  Subtype.ext (by simp [seamSixMeridianDisk, seamSixSlopePoint, seamSixSlope])

end ExoticS4.KnotBar
