/-
The rotating C-end collar and its exceptional fiber after corner filling.
-/
module

public import ExoticS4.Paper.Manifold.StationarySlots
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Seam 7 at the full-twist end

Paper X l.500–523: the rotating part over C is initially a product; filling the q-corner
with meridian `x₇ + 2x₀` creates an exceptional fiber of order two. We use the stationary
coordinates on the inner full-twist disk, and the actual corner coordinates
`f = 1 + α²β`, `w = 1 + α`. The regular-fiber rotation extends there with weights `(1,-2)`.
This is a coordinate construction in `OSpace`; no global Table 1 homology identification
or completed cable-collar classification is asserted.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

attribute [local instance] finrank_real_complex_fact'

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ ↦ contDiff_mul.contDiffOn⟩

/-- The inner rotating disk over C, before the corner is filled (X l.500–513). -/
def seamSevenRegion : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | ‖p.1 - 2‖ < 3 / 2 ∧ p.2 ∈ baseEndAnnulus 1},
    (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
      continuous_const).inter ((baseEndAnnulus 1).isOpen.preimage continuous_snd)⟩

/-- The full turn fixes the whole inner disk in both slit blocks. -/
theorem seamSevenRegion_fixed (w f : ℂ) (h : (f, w) ∈ seamSevenRegion) :
    pw (-1) w f = f := by
  simp only [pw, ite_eq_right (not_lt_of_ge (le_of_lt (baseEndAnnulus_one_re h.2))),
    neg_neg, fullTwist_one_eq_self (le_of_lt h.1), ite_self]

/-- Product coordinates for seam 7 before adding its exceptional fiber. -/
noncomputable def seamSevenProductChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  stationaryRegionOSpaceChart seamSevenRegion seamSevenRegion_fixed

/-- The exact target is the twice-punctured rotating disk times the C-end annulus. -/
theorem seamSevenProductChart_target :
    seamSevenProductChart.target =
      {f : ℂ | f ∉ punctures ∧ ‖f - 2‖ < 3 / 2} ×ˢ (baseEndAnnulus 1 : Set ℂ) := by
  simpa only [seamSevenProductChart, stationaryRegionOSpaceChart_target,
    stationaryRegionChart_target] using
    (Set.ext fun p : ℂ × ℂ ↦
      (show (p.1 ∉ punctures ∧ p ∈ seamSevenRegion ∧ p.2 ≠ 0 ∧ p.2 ≠ 1) ↔
        p ∈ {f : ℂ | f ∉ punctures ∧ ‖f - 2‖ < 3 / 2} ×ˢ
          (baseEndAnnulus 1 : Set ℂ) from
        ⟨fun h ↦ ⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩,
          fun h ↦ ⟨h.1.1, ⟨h.1.2, h.2⟩, baseEndAnnulus_one_avoids h.2⟩⟩))

/-- The product coordinates and their inverse are smooth. -/
theorem seamSevenProductChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenProductChart
      seamSevenProductChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamSevenProductChart.symm
      seamSevenProductChart.target :=
  ⟨contMDiffOn_stationaryRegionOSpaceChart _ _,
    contMDiffOn_stationaryRegionOSpaceChart_symm _ _⟩

/-- The small y-collar lies strictly in the full-twist disk. -/
theorem seamOneFiber_inner {f : ℂ} (hf : f ∈ seamOneFiber) : ‖f - 2‖ < 3 / 2 := by
  calc
    ‖f - 2‖ = ‖(f - 3) + 1‖ := congrArg norm (by ring)
    _ ≤ ‖f - 3‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 3 / 2 := by simpa only [norm_one] using
      (show ‖f - 3‖ + 1 < 3 / 2 by linarith [show ‖f - 3‖ < 1 / 4 from hf.2])

/-- Slot `1|7` has exactly the seam 7 inverse coordinates (X l.519–537). -/
theorem slotOneSevenChart_symm_eq_seamSeven (p : ℂ × ℂ)
    (hp : p ∈ (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotOneSevenChart.symm p =
      seamSevenProductChart.symm ((slotTranslation 3 1).symm p) :=
  smallSlotChart_symm_eq_region 3 1 slotOneSeven_fixed slotOneSeven_free
    seamSevenRegion seamSevenRegion_fixed p (slotTranslation_symm_mem 3 1 hp)
    ⟨seamOneFiber_inner (slotTranslation_symm_mem 3 1 hp).1,
      (slotTranslation_symm_mem 3 1 hp).2⟩

/-- The regular-fiber rotation in the corner block (X l.540–543).
The weights are forced by keeping `f = 1 + α²β` fixed. -/
noncomputable def seamSevenRotate (u : Circle) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((u : ℂ) * q.1, (u : ℂ)⁻¹ ^ 2 * q.2)

/-- The corner rotation preserves the solid torus times interval, including its core. -/
theorem seamSevenRotate_mem (u : Circle) {q : ℂ × ℂ} (hq : q ∈ fillSet) :
    seamSevenRotate u q ∈ fillSet := by
  simpa [seamSevenRotate, fillSet, norm_mul, norm_pow] using hq

/-- The identity circle element fixes every point. -/
@[simp] theorem seamSevenRotate_one (q : ℂ × ℂ) : seamSevenRotate 1 q = q := by
  simp [seamSevenRotate]

/-- The corner rotations compose according to circle multiplication. -/
theorem seamSevenRotate_mul (u v : Circle) (q : ℂ × ℂ) :
    seamSevenRotate (u * v) q = seamSevenRotate u (seamSevenRotate v q) := by
  simp [seamSevenRotate, mul_pow, mul_left_comm, mul_comm]

/-- The corner rotations are smooth, including at the exceptional core. -/
theorem contDiff_seamSevenRotate (u : Circle) : ContDiff ℝ ∞ (seamSevenRotate u) :=
  (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)

/-- The actual rotation of the filling block. -/
noncomputable def seamSevenFillRotate (u : Circle) (q : fillBlock) : fillBlock :=
  ⟨seamSevenRotate u q, seamSevenRotate_mem u q.property⟩

/-- The ambient circle law restricts to the filling block. -/
theorem seamSevenFillRotate_mul (u v : Circle) (q : fillBlock) :
    seamSevenFillRotate (u * v) q = seamSevenFillRotate u (seamSevenFillRotate v q) :=
  Subtype.ext (seamSevenRotate_mul u v q)

/-- Identity on the actual filling block. -/
@[simp] theorem seamSevenFillRotate_one (q : fillBlock) : seamSevenFillRotate 1 q = q :=
  Subtype.ext (seamSevenRotate_one q)

/-- Compatibility with the attaching formula: the regular fiber keeps `f` fixed and
rotates the C-end coordinate `w-1` once (X (2.1), l.508–513). -/
theorem fillInv_seamSevenRotate (u : Circle) (q : ℂ × ℂ) :
    fillInv (seamSevenRotate u q) = ((fillInv q).1, 1 + (u : ℂ) * q.1) := by
  simp only [fillInv, seamSevenRotate, mul_pow, Prod.mk.injEq, and_true, add_right_inj]
  rw [mul_mul_mul_comm]
  simp

/-- A circle rotation of the filling is a homeomorphism of its actual open block. -/
noncomputable def seamSevenFillHomeomorph (u : Circle) : fillBlock ≃ₜ fillBlock where
  toFun := seamSevenFillRotate u
  invFun := seamSevenFillRotate u⁻¹
  left_inv q := by simpa using (seamSevenFillRotate_mul u⁻¹ u q).symm
  right_inv q := by simpa using (seamSevenFillRotate_mul u u⁻¹ q).symm
  continuous_toFun := ((contDiff_seamSevenRotate u).continuous.comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((contDiff_seamSevenRotate u⁻¹).continuous.comp
    continuous_subtypeVal).subtype_mk _

/-- On the core, precisely the two square roots of unity stabilize a point. -/
theorem seamSevenRotate_core_stabilizer (u : Circle) {b : ℂ} (hb : b ≠ 0) :
    seamSevenRotate u (0, b) = (0, b) ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  simp [seamSevenRotate, mul_eq_right₀ hb, ← sq_eq_one_iff]

/-- Away from the core the fiber rotation is free. -/
theorem seamSevenRotate_free (u : Circle) {q : ℂ × ℂ} (hq : q.1 ≠ 0)
    (h : seamSevenRotate u q = q) : u = 1 :=
  Circle.coe_eq_one.mp ((mul_eq_right₀ hq).mp (congrArg Prod.fst h))

/-- Smoothness of the rotations on the actual filling block. -/
theorem contMDiff_seamSevenFillRotate (u : Circle) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (seamSevenFillRotate u) := by
  exact (ContMDiff.subtypeVal_comp_iff fillBlock (seamSevenFillRotate u)).mp
    ((contDiff_seamSevenRotate u).contMDiff.comp contMDiff_subtypeVal)

/-- A core point of the new solid torus (X l.514–523). -/
def seamSevenCorePoint (b : ℂ) (hb : 1 / 2 < ‖b‖ ∧ ‖b‖ < 2) : fillBlock :=
  ⟨(0, b), by exact ⟨by norm_num, hb⟩⟩

/-- The exceptional stabilizer is computed for points of `OSpace`, using the injectivity
of the actual filling inclusion, rather than in an unrelated lattice model. -/
theorem seamSevenExceptional_stabilizer (u : Circle) (b : ℂ)
    (hb : 1 / 2 < ‖b‖ ∧ ‖b‖ < 2) :
    OpenGlue.inr fillGlue (seamSevenFillRotate u (seamSevenCorePoint b hb)) =
      OpenGlue.inr fillGlue (seamSevenCorePoint b hb) ↔
        (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  exact OpenGlue.inr_eq_inr_iff.trans (Subtype.ext_iff.trans
    (seamSevenRotate_core_stabilizer u (norm_pos_iff.mp (lt_trans (by norm_num) hb.1))))

/-- Every non-core filling point lies over the C-end annulus. -/
theorem fillInv_mem_C (q : fillBlock) (hα : (q : ℂ × ℂ).1 ≠ 0) :
    (fillInv q).2 ∈ baseEndAnnulus 1 := by
  simpa [fillInv, baseEndAnnulus] using
    And.intro (norm_pos_iff.mpr hα) q.property.1

/-- In the attaching coordinates, non-core points lie in the small q-collar. -/
theorem fillInv_near_q (q : fillBlock) (hα : (q : ℂ × ℂ).1 ≠ 0) :
    ‖(fillInv q).1 - 1‖ < 1 / 8 ∧ (fillInv q).1 ≠ 1 ∧
      ‖(fillInv q).2 - 1‖ < 1 / 4 :=
  norm_sub_one_of_fillMap_mem (by simpa [fillInv] using hα)
    (by simpa only [fillMap_fillInv hα] using
      (show (q : ℂ × ℂ) ∈ fillSet from q.property))

/-- The attaching target is exactly the filling block minus its core. -/
theorem fillGlue_target_iff (q : fillBlock) :
    q ∈ fillGlue.target ↔ (q : ℂ × ℂ).1 ≠ 0 := by
  rw [fillGlue, OpenGlue.partialHomeomorph_target]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1), fun hα ↦
    ((Set.ext_iff.mp baseA_union_baseB (fillInv q).2).mpr
      (baseEndAnnulus_one_avoids (fillInv_mem_C q hα))).elim
      (fun hb ↦ Or.inl ⟨q.property, hα, hb⟩)
      (fun hb ↦ Or.inr ⟨q.property, hα, hb⟩)⟩

/-- The small q-collar stays inside the rotating disk. -/
theorem near_q_inner {f : ℂ} (hf : ‖f - 1‖ < 1 / 8) : ‖f - 2‖ < 3 / 2 := by
  calc
    ‖f - 2‖ = ‖(f - 1) - 1‖ := congrArg norm (by ring)
    _ ≤ ‖f - 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ < 3 / 2 := by simpa only [norm_one] using
      (show ‖f - 1‖ + 1 < 3 / 2 by linarith)

/-- The punctures are avoided throughout the small punctured q-collar. -/
theorem near_q_notMem_punctures {f : ℂ} (hf : ‖f - 1‖ < 1 / 8) (h1 : f ≠ 1) :
    f ∉ punctures := by
  rintro (rfl | rfl | rfl) <;> norm_num at *

/-- All of the non-core attaching region is inside the seam 7 product region. -/
theorem fillInv_mem_seamSevenRegion (q : fillBlock) (hα : (q : ℂ × ℂ).1 ≠ 0) :
    fillInv q ∈ seamSevenRegion :=
  ⟨near_q_inner (fillInv_near_q q hα).1, fillInv_mem_C q hα⟩

/-- The attaching coordinates avoid every omitted fiber point. -/
theorem fillInv_notMem_punctures (q : fillBlock) (hα : (q : ℂ × ℂ).1 ≠ 0) :
    (fillInv q).1 ∉ punctures :=
  near_q_notMem_punctures (fillInv_near_q q hα).1 (fillInv_near_q q hα).2.1

/-- On the corner overlap the inverse bundle chart is exactly the inverse filling chart. -/
theorem fillGlue_symm_eq_seamSeven (q : fillBlock) (hα : (q : ℂ × ℂ).1 ≠ 0) :
    fillGlue.symm q =
      (stationaryRegionChart seamSevenRegion seamSevenRegion_fixed).symm (fillInv q) := by
  rcases (Set.ext_iff.mp baseA_union_baseB (fillInv q).2).mpr
    (baseEndAnnulus_one_avoids (fillInv_mem_C q hα)) with hb | hb
  · exact (OpenGlue.partialHomeomorph_symm_left fillA fillB fill_hagree fill_hinj
      (show q ∈ fillA.target from ⟨q.property, hα, hb⟩)).trans
        ((congrArg (OpenGlue.inl bundleGlue)
          (Subtype.ext (Opens.restr_symm_apply (E := fillAmbient baseA isOpen_baseA)
            (show q ∈ fillA.target from ⟨q.property, hα, hb⟩)))).trans
          (stationaryRegionChart_symm_of_mem_baseA seamSevenRegion seamSevenRegion_fixed
            (fillInv q) (fillInv_notMem_punctures q hα) hb
              (fillInv_mem_seamSevenRegion q hα)).symm)
  · exact (OpenGlue.partialHomeomorph_symm_right fillA fillB fill_hagree fill_hinj
      (show q ∈ fillB.target from ⟨q.property, hα, hb⟩)).trans
        ((congrArg (OpenGlue.inr bundleGlue)
          (Subtype.ext (Opens.restr_symm_apply (E := fillAmbient baseB isOpen_baseB)
            (show q ∈ fillB.target from ⟨q.property, hα, hb⟩)))).trans
          (stationaryRegionChart_symm_of_mem_baseB seamSevenRegion seamSevenRegion_fixed
            (fillInv q) (fillInv_notMem_punctures q hα) hb
              (fillInv_mem_seamSevenRegion q hα)).symm)

/-- Exact overlap inside `OSpace`: no transition isotopy is inserted at the filling. -/
theorem seamSevenProductChart_symm_fillInv (q : fillBlock) (hα : (q : ℂ × ℂ).1 ≠ 0) :
    seamSevenProductChart.symm (fillInv q) = OpenGlue.inr fillGlue q := by
  exact (congrArg (OpenGlue.inl fillGlue) (fillGlue_symm_eq_seamSeven q hα).symm).trans
    (OpenGlue.inr_eq_inl ((fillGlue_target_iff q).mpr hα)).symm

/-- Joint smoothness in the circle parameter and the filling coordinates. -/
theorem contMDiff_seamSevenRotate_joint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : Circle × (ℂ × ℂ) ↦ seamSevenRotate p.1 p.2) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle ↦ (u : ℂ)) :=
    contMDiff_coe_sphere
  exact ((hc.comp contMDiff_fst).mul (contDiff_fst.contMDiff.comp contMDiff_snd)).prodMk_space
    (((hc.comp ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst)).pow 2).mul
      (contDiff_snd.contMDiff.comp contMDiff_snd))

/-- The circle action on the filling block is jointly smooth. -/
theorem contMDiff_seamSevenFillRotate_joint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : Circle × fillBlock ↦ seamSevenFillRotate p.1 p.2) :=
  (ContMDiff.subtypeVal_comp_iff fillBlock _).mp
    (contMDiff_seamSevenRotate_joint.comp
      (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)))

/-- The weighted rotation agrees exactly with regular-fiber rotation on the overlap,
as an equality of points in the constructed manifold `OSpace`. -/
theorem seamSevenProductChart_symm_rotate (u : Circle) (q : fillBlock)
    (hα : (q : ℂ × ℂ).1 ≠ 0) :
    seamSevenProductChart.symm ((fillInv q).1, 1 + (u : ℂ) * (q : ℂ × ℂ).1) =
      OpenGlue.inr fillGlue (seamSevenFillRotate u q) :=
  (congrArg seamSevenProductChart.symm (fillInv_seamSevenRotate u q).symm).trans
    (seamSevenProductChart_symm_fillInv (seamSevenFillRotate u q)
      (mul_ne_zero u.coe_ne_zero hα))

/-- The open region containing the rotating product piece and the new exceptional core.
Its global identification with a cable-seam collar is a separate obligation. -/
noncomputable def seamSevenFilledRegion : TopologicalSpace.Opens OSpace :=
  ⟨seamSevenProductChart.source ∪ Set.range (OpenGlue.inr fillGlue),
    seamSevenProductChart.open_source.union OpenGlue.isOpenEmbedding_inr.isOpen_range⟩

end ExoticS4.KnotBar
