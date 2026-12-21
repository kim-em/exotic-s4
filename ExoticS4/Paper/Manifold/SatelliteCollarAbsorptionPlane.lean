import ExoticS4.Paper.Manifold.SatelliteRetainedAnnulusRadial

/-! # Planar reparametrization for absorption of an annular collar

In an exterior collar, write the longitude coordinate as the real part
and the inward normal coordinate minus one as the imaginary part. The
attached product collar extends the rectangle `[-2,2] × [-1,1]` by the
rectangle `[-1/2,1/2] × [-2,-1]`. An explicit radial homeomorphism absorbs
this extension and fixes the remaining edges of the original rectangle
(X l.1445–1451). This is a local planar construction; applying it to the
actual compact complement requires the torus-collar comparison.
-/

open Set Topology Metric
open scoped Pointwise

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

/-- Radial function of the original longitude-normal rectangle
(X l.1445–1451). -/
def rectangleGauge (z : ℂ) : ℝ := max (|z.re| / 2) |z.im|

/-- Radial function of the narrow rectangle extended one unit outward
across the attaching annulus (X l.1445–1451). -/
def extendedGauge (z : ℂ) : ℝ := max (2 * |z.re|) (max z.im (-z.im / 2))

/-- Radial function of the union of the original rectangle and its
outward extension (X l.1445–1451). -/
def attachmentGauge (z : ℂ) : ℝ := min (rectangleGauge z) (extendedGauge z)

private theorem rectangleGauge_nonneg (z : ℂ) : 0 ≤ rectangleGauge z :=
  (abs_nonneg _).trans (le_max_right _ _)

private theorem extendedGauge_nonneg (z : ℂ) : 0 ≤ extendedGauge z :=
  (mul_nonneg (by norm_num) (abs_nonneg _)).trans (le_max_left _ _)

private theorem attachmentGauge_nonneg (z : ℂ) : 0 ≤ attachmentGauge z :=
  le_min (rectangleGauge_nonneg z) (extendedGauge_nonneg z)

private theorem rectangleGauge_zero_iff (z : ℂ) : rectangleGauge z = 0 ↔ z = 0 := by
  constructor
  · intro h
    dsimp only [rectangleGauge] at h
    exact Complex.ext
      (show z.re = 0 by
        linarith [le_max_left (|z.re| / 2) |z.im|, le_abs_self z.re, neg_le_abs z.re])
      (show z.im = 0 by
        linarith [le_max_right (|z.re| / 2) |z.im|, le_abs_self z.im, neg_le_abs z.im])
  · rintro rfl
    norm_num [rectangleGauge]

private theorem rectangleGauge_le_twice_extended (z : ℂ) :
    rectangleGauge z ≤ 2 * extendedGauge z := by
  dsimp only [rectangleGauge, extendedGauge]
  exact max_le (by
    linarith [le_max_left (2 * |z.re|) (max z.im (-z.im / 2)), abs_nonneg z.re]) (abs_le.mpr ⟨by
      linarith [le_max_right (2 * |z.re|) (max z.im (-z.im / 2)),
        le_max_right z.im (-z.im / 2)], by
      linarith [le_max_right (2 * |z.re|) (max z.im (-z.im / 2)),
        le_max_left z.im (-z.im / 2),
        show 0 ≤ max (2 * |z.re|) (max z.im (-z.im / 2)) from extendedGauge_nonneg z]⟩)

private theorem rectangleGauge_le_twice_attachment (z : ℂ) :
    rectangleGauge z ≤ 2 * attachmentGauge z := by
  rw [attachmentGauge, mul_min_of_nonneg _ _ (show (0 : ℝ) ≤ 2 by norm_num)]
  exact le_min (by linarith [rectangleGauge_nonneg z]) (rectangleGauge_le_twice_extended z)

private theorem rectangleGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < rectangleGauge z :=
  lt_of_le_of_ne (rectangleGauge_nonneg z) (Ne.symm (mt (rectangleGauge_zero_iff z).mp hz))

private theorem attachmentGauge_pos {z : ℂ} (hz : z ≠ 0) : 0 < attachmentGauge z := by
  linarith [rectangleGauge_le_twice_attachment z, rectangleGauge_pos hz]

private theorem continuous_rectangleGauge : Continuous rectangleGauge :=
  ((Complex.continuous_re.abs).div_const _).max Complex.continuous_im.abs

private theorem continuous_extendedGauge : Continuous extendedGauge :=
  (continuous_const.mul Complex.continuous_re.abs).max
    (Complex.continuous_im.max (Complex.continuous_im.neg.div_const _))

private theorem continuous_attachmentGauge : Continuous attachmentGauge :=
  continuous_rectangleGauge.min continuous_extendedGauge

private theorem rectangleGauge_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    rectangleGauge (r • z) = r * rectangleGauge z := by
  simp only [rectangleGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    abs_mul, abs_of_nonneg hr, ← mul_div_assoc, mul_max_of_nonneg _ _ hr]

private theorem extendedGauge_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    extendedGauge (r • z) = r * extendedGauge z := by
  simp only [extendedGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    abs_mul, abs_of_nonneg hr, neg_mul_eq_mul_neg, mul_div_assoc,
    mul_max_of_nonneg _ _ hr, mul_left_comm 2 r]

private theorem attachmentGauge_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    attachmentGauge (r • z) = r * attachmentGauge z := by
  simp only [attachmentGauge, rectangleGauge_smul hr, extendedGauge_smul hr,
    mul_min_of_nonneg _ _ hr]

/-- The explicit planar collar absorption. Each ray from the center of
the original rectangle is reparametrized by the ratio of the two displayed
radial functions (X l.1445–1451). -/
def absorb (z : ℂ) : ℂ := (attachmentGauge z / rectangleGauge z) • z

private def expand (z : ℂ) : ℂ := (rectangleGauge z / attachmentGauge z) • z

private theorem absorb_norm_le (z : ℂ) : ‖absorb z‖ ≤ ‖z‖ := by
  by_cases hz : z = 0
  · simp [absorb, hz]
  · exact (show ‖absorb z‖ = (attachmentGauge z / rectangleGauge z) * ‖z‖ by
      simp only [absorb, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (attachmentGauge_nonneg z) (rectangleGauge_nonneg z))]).trans_le
        (mul_le_of_le_one_left (norm_nonneg _)
          ((div_le_one (rectangleGauge_pos hz)).mpr (min_le_left _ _)))

private theorem expand_norm_le (z : ℂ) : ‖expand z‖ ≤ 2 * ‖z‖ := by
  by_cases hz : z = 0
  · simp [expand, hz]
  · exact (show ‖expand z‖ = (rectangleGauge z / attachmentGauge z) * ‖z‖ by
      simp only [expand, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (rectangleGauge_nonneg z) (attachmentGauge_nonneg z))]).trans_le
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ (attachmentGauge_pos hz)).mpr
          (rectangleGauge_le_twice_attachment z)) (norm_nonneg _))

/-- The planar absorption is continuous at the radial center as well as
on every nonzero ray (X l.1445–1451). -/
theorem continuous_absorb : Continuous absorb := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    exact fun ε hε ↦ ⟨ε, hε, fun {z} hz ↦ by
      simpa only [show absorb 0 = 0 by simp [absorb], dist_zero_right] using
        (absorb_norm_le z).trans_lt (by simpa only [dist_zero_right] using hz)⟩
  · exact (continuous_attachmentGauge.continuousAt.div continuous_rectangleGauge.continuousAt
      (rectangleGauge_pos hx).ne').smul continuousAt_id

private theorem continuous_expand : Continuous expand := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    exact fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {z} hz ↦ by
      have he : ‖expand z‖ < ε := by
        linarith [expand_norm_le z, show ‖z‖ < ε / 2 by simpa only [dist_zero_right] using hz]
      simpa only [show expand 0 = 0 by simp [expand], dist_zero_right] using he⟩
  · exact (continuous_rectangleGauge.continuousAt.div continuous_attachmentGauge.continuousAt
      (attachmentGauge_pos hx).ne').smul continuousAt_id

private theorem absorb_expand (z : ℂ) : absorb (expand z) = z := by
  by_cases hz : z = 0
  · simp [hz, absorb, expand]
  · simp only [absorb, expand,
      attachmentGauge_smul (div_nonneg (rectangleGauge_nonneg z) (attachmentGauge_nonneg z)),
      rectangleGauge_smul (div_nonneg (rectangleGauge_nonneg z) (attachmentGauge_nonneg z)),
      smul_smul]
    field_simp [(rectangleGauge_pos hz).ne', (attachmentGauge_pos hz).ne']
    exact one_smul ℝ z

private theorem expand_absorb (z : ℂ) : expand (absorb z) = z := by
  by_cases hz : z = 0
  · simp [hz, absorb, expand]
  · simp only [expand, absorb,
      attachmentGauge_smul (div_nonneg (attachmentGauge_nonneg z) (rectangleGauge_nonneg z)),
      rectangleGauge_smul (div_nonneg (attachmentGauge_nonneg z) (rectangleGauge_nonneg z)),
      smul_smul]
    field_simp [(rectangleGauge_pos hz).ne', (attachmentGauge_pos hz).ne']
    exact one_smul ℝ z

/-- Explicit radial homeomorphism of the plane used for annular collar
absorption. Its inverse is the reciprocal radial change (X l.1445–1451). -/
def planeHomeomorph : ℂ ≃ₜ ℂ where
  toFun := absorb
  invFun := expand
  left_inv := expand_absorb
  right_inv := absorb_expand
  continuous_toFun := continuous_absorb
  continuous_invFun := continuous_expand

/-- The radial function after absorption is the radial function of the
original collar attachment (X l.1445–1451). -/
theorem rectangleGauge_absorb (z : ℂ) : rectangleGauge (absorb z) = attachmentGauge z := by
  by_cases hz : z = 0
  · norm_num [hz, absorb, rectangleGauge, attachmentGauge, extendedGauge]
  · simp only [absorb,
      rectangleGauge_smul (div_nonneg (attachmentGauge_nonneg z) (rectangleGauge_nonneg z)),
      div_mul_cancel₀ _ (rectangleGauge_pos hz).ne']

/-- The original closed longitude-normal rectangle (X l.1445–1451). -/
def originalRectangle : Set ℂ := {z | |z.re| ≤ 2 ∧ |z.im| ≤ 1}

/-- The extra product collar across the meridional annulus, in the local
longitude-normal plane (X l.1445–1451). -/
def attachedRectangle : Set ℂ := {z | |z.re| ≤ 1 / 2 ∧ -2 ≤ z.im ∧ z.im ≤ -1}

private theorem rectangleGauge_le_one (z : ℂ) :
    rectangleGauge z ≤ 1 ↔ z ∈ originalRectangle := by
  simp only [rectangleGauge, max_le_iff, div_le_iff₀ (show (0 : ℝ) < 2 by norm_num),
    one_mul, originalRectangle, mem_ofPred_eq]

private theorem extendedGauge_le_one (z : ℂ) :
    extendedGauge z ≤ 1 ↔ |z.re| ≤ 1 / 2 ∧ -2 ≤ z.im ∧ z.im ≤ 1 := by
  simp only [extendedGauge, max_le_iff]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2.2], h.2.1⟩,
    fun h ↦ ⟨by linarith [h.1], h.2.2, by linarith [h.2.1]⟩⟩

/-- The attachment radial function describes exactly the union of the
original rectangle and the added collar rectangle (X l.1445–1451). -/
theorem attachmentGauge_le_one (z : ℂ) :
    attachmentGauge z ≤ 1 ↔ z ∈ originalRectangle ∪ attachedRectangle := by
  rw [attachmentGauge, min_le_iff, rectangleGauge_le_one, extendedGauge_le_one]
  exact ⟨fun hh ↦ hh.elim Or.inl (fun h ↦ (le_total (-1) z.im).elim
    (fun hy ↦ Or.inl ⟨by linarith [h.1], abs_le.mpr ⟨hy, h.2.2⟩⟩)
    (fun hy ↦ Or.inr ⟨h.1, h.2.1, hy⟩)),
    fun hh ↦ hh.elim Or.inl (fun h ↦ Or.inr ⟨h.1, h.2.1, by linarith [h.2.2]⟩)⟩

private theorem planeHomeomorph_mem_section (z : ℂ) :
    planeHomeomorph z ∈ originalRectangle ↔ z ∈ originalRectangle ∪ attachedRectangle := by
  rw [← rectangleGauge_le_one, show rectangleGauge (planeHomeomorph z) = attachmentGauge z
    from rectangleGauge_absorb z, attachmentGauge_le_one]

private theorem planeHomeomorph_image_section :
    planeHomeomorph '' (originalRectangle ∪ attachedRectangle) = originalRectangle := by
  apply Set.ext
  exact fun x ↦ ⟨fun ⟨z, hz, he⟩ ↦ he ▸ (planeHomeomorph_mem_section z).mpr hz,
    fun hx ↦ ⟨planeHomeomorph.symm x, (planeHomeomorph_mem_section _).mp (by
      simpa only [Homeomorph.apply_symm_apply] using hx), planeHomeomorph.apply_symm_apply x⟩⟩

/-- Absorb the outward rectangle by an explicit homeomorphism of the
closed planar sections, with their original subspace topologies
(X l.1445–1451). -/
def sectionHomeomorph : (originalRectangle ∪ attachedRectangle : Set ℂ) ≃ₜ originalRectangle :=
  (planeHomeomorph.image (originalRectangle ∪ attachedRectangle)).trans
    (Homeomorph.setCongr planeHomeomorph_image_section)

private theorem absorb_of_rectangle_le_extended {z : ℂ}
    (h : rectangleGauge z ≤ extendedGauge z) : absorb z = z := by
  by_cases hz : z = 0
  · simp [hz, absorb]
  · simp only [absorb, attachmentGauge, min_eq_left h,
      div_self (rectangleGauge_pos hz).ne', one_smul]

/-- The common boundary with the exterior outside the chosen collar
rectangle is fixed pointwise. This includes both endpoints of the
attaching annulus (X l.1445–1451). -/
theorem absorb_fixed_edges {z : ℂ} (hz : z ∈ originalRectangle)
    (he : |z.re| = 2 ∨ z.im = 1 ∨ z.im = -1 ∧ 1 / 2 ≤ |z.re|) : absorb z = z := by
  apply absorb_of_rectangle_le_extended
  exact ((rectangleGauge_le_one z).mpr hz).trans (he.elim
    (fun h ↦ by linarith [show 2 * |z.re| ≤ extendedGauge z from le_max_left _ _])
    (fun h ↦ h.elim
      (fun hy ↦ by linarith [show z.im ≤ extendedGauge z from
        (le_max_left _ _).trans (le_max_right _ _)])
      (fun hy ↦ by linarith [show 2 * |z.re| ≤ extendedGauge z from le_max_left _ _])))

/-- The inner face of the attached collar is carried to the original
boundary. Its longitude coordinate is divided by two, including both
endpoints (X l.1445–1451). -/
theorem absorb_inner_edge {x : ℝ} (hx : |x| ≤ 1 / 2) :
    absorb (Complex.mk x (-2)) = Complex.mk (x / 2) (-1) := by
  have hb : rectangleGauge (Complex.mk x (-2)) = 2 := by
    exact max_eq_right (by norm_num; linarith)
  have hp : extendedGauge (Complex.mk x (-2)) = 1 := by
    norm_num only [extendedGauge, neg_neg, max_eq_right (by norm_num : (-2 : ℝ) ≤ 1)]
    exact max_eq_right (by linarith)
  simp only [absorb, attachmentGauge, hb, hp, min_eq_right (show (1 : ℝ) ≤ 2 by norm_num)]
  exact Complex.ext (by simp [div_eq_mul_inv, mul_comm])
    (by norm_num [Complex.smul_im, smul_eq_mul])

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
