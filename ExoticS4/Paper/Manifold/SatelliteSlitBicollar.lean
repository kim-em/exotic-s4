import ExoticS4.Paper.Manifold.SatelliteCutRegions
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An external annular collar on the physical satellite boundary

For a fixed real coordinate `x` near the separating chord, normalize the imaginary
coordinate by the half-length `√(4−x²)` of the chord in the outer disk. The boundary
conditions in these coordinates are independent of `x`, on both end pants and both
outer annulus edges. This identifies the open chord slab with a product collar,
including all four corners of the wound circle (X l.652–656, 864–883).
-/

open Set Topology TopologicalSpace
open scoped unitInterval ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SeparatingSlit

private abbrev Axis := Ioo (1 / 4 : ℝ) (3 / 4)
private def mid : Axis := ⟨1 / 2, by norm_num⟩
private def height (x : ℝ) := √(4 - x ^ 2)
private theorem rad_pos (x : Axis) : 0 < 4 - x.val ^ 2 := by
  nlinarith [x.property.1, x.property.2,
    mul_pos (by linarith [x.property.1] : 0 < 2 + x.val) (by linarith [x.property.2] : 0 < 2 - x.val)]

private theorem height_pos (x : Axis) : 0 < height x := Real.sqrt_pos.mpr (rad_pos x)
private theorem height_sq (x : Axis) : height x ^ 2 = 4 - x.val ^ 2 := Real.sq_sqrt (rad_pos x).le

private def planar (x b : ℝ) : ℂ := ⟨x, height x * b⟩

private theorem abs_coord {x : Axis} {z : ℂ} (hz : z.re = x) :
    ‖z‖ ≤ 2 ↔ |z.im / height x| ≤ 1 := by
  rw [abs_div, abs_of_pos (height_pos x), div_le_one (height_pos x)]
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz] at he
  constructor
  · intro hn
    have hh : z.im ^ 2 ≤ height x ^ 2 := by
      nlinarith [height_sq x, norm_nonneg z, mul_nonneg (sub_nonneg.mpr hn) (by linarith [norm_nonneg z] : 0 ≤ 2 + ‖z‖)]
    exact abs_le_of_sq_le_sq hh (height_pos x).le
  · intro hb
    have hh := sq_le_sq.mpr (show |z.im| ≤ |height x| by simpa [abs_of_pos (height_pos x)] using hb)
    nlinarith [height_sq x, norm_nonneg z]

private theorem on_outer {x : Axis} {z : ℂ} (hz : z.re = x) :
    ‖z‖ = 2 ↔ |z.im / height x| = 1 := by
  rw [abs_div, abs_of_pos (height_pos x), div_eq_one_iff_eq (height_pos x).ne']
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz] at he
  constructor
  · intro hn
    have hh : z.im ^ 2 = height x ^ 2 := by nlinarith [height_sq x]
    simpa [abs_of_pos (height_pos x)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hh
  · intro hb
    have hh : z.im ^ 2 = height x ^ 2 := by rw [← sq_abs z.im, hb]
    nlinarith [height_sq x, norm_nonneg z]

private theorem avoids_inner (x : Axis) (z : ℂ) (hz : z.re = x) :
    1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖ := by
  have h₀ := Complex.re_le_norm z
  have h₁ := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
  rw [Complex.sub_re, hz, Complex.one_re] at h₁
  rw [hz] at h₀
  exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩

private theorem normalized (x : Axis) (b : ℝ) : (planar x b).im / height x = b :=
  mul_div_cancel_left₀ b (height_pos x).ne'

private theorem restore (x : Axis) (z : ℂ) (hz : z.re = x) :
    planar x (z.im / height x) = z :=
  Complex.ext hz.symm (by change height x * (z.im / height x) = z.im; field_simp [(height_pos x).ne'])

private def crossPoint (x : Axis) (b : ℝ) (hb : |b| ≤ 1) : Pants :=
  ⟨planar x b, (avoids_inner x _ rfl).1.le, (avoids_inner x _ rfl).2.le,
    (abs_coord (x := x) (z := planar x b) rfl).mpr ((normalized x b).symm ▸ hb)⟩

private theorem edge_iff (z : Pants) (t : I) (x : Axis) (hz : (z : ℂ).re = x) :
    (z,t) ∈ pantsProductBoundary ↔ t = 0 ∨ t = 1 ∨ |(z : ℂ).im / height x| = 1 := by
  change ((t = 0 ∨ t = 1 ∨ ‖(z : ℂ)‖ = _ ∨ ‖(z : ℂ)-1‖ = _) ∨ (z,t) ∈ range pantsAnnulus) ↔ _
  rw [mem_outerWall, on_outer hz]
  grind [(avoids_inner x z.val hz).1, (avoids_inner x z.val hz).2]

private abbrev Slice (x : Axis) := {q : pantsProductBoundary // realCoordinate q = x}
private def modelSlab : Set pantsProductBoundary := realCoordinate ⁻¹' (Ioo (1 / 4) (3 / 4))

private def shift {x : Axis} (y : Axis) (q : Slice x) : Slice y := by
  let z := q.val.val.1
  let b := (z.val).im / height x
  have hz : z.val.re = x := q.property
  have hb : |b| ≤ 1 := (abs_coord hz).mp z.property.2.2
  let a := crossPoint y b hb
  have he := (edge_iff z q.val.val.2 x hz).mp q.val.property
  have hq : (a, q.val.val.2) ∈ pantsProductBoundary := by
    apply (edge_iff a _ y rfl).mpr
    simpa only [a, crossPoint, normalized] using he
  exact ⟨⟨(a,q.val.val.2),hq⟩,rfl⟩

private theorem shift_back {x y : Axis} (q : Slice x) : shift x (shift y q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change planar x ((planar y _).im / height y) = _
  rw [normalized]
  exact restore x _ q.property

private theorem shift_self {x : Axis} (q : Slice x) : shift x q = q := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact Subtype.ext (restore x _ q.property)

private def slabAxis (q : modelSlab) : Axis := ⟨realCoordinate q.val, q.property⟩
private def slabSlice (q : modelSlab) : Slice (slabAxis q) := ⟨q.val,rfl⟩

private def slabEquiv : Slice mid × Axis ≃ₜ modelSlab where
  toFun a := ⟨(shift a.2 a.1).val, a.2.property⟩
  invFun q := (shift mid (slabSlice q), slabAxis q)
  left_inv a := Prod.ext (shift_back a.1) rfl
  right_inv q := by
    apply Subtype.ext
    exact congrArg (fun a : Slice (slabAxis q) ↦ a.val) (shift_back (y := mid) (slabSlice q))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun q : Slice mid × Axis ↦ planar q.2.val ((q.1.val.val.1.val).im / height mid))
      unfold planar height
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    · fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        change Continuous (fun q : modelSlab ↦ planar mid (q.val.val.1.val.im / height (realCoordinate q.val)))
        simp only [planar, Complex.mk_eq_add_mul_I]
        have ch : Continuous height := by unfold height; fun_prop
        fun_prop (disch := exact fun q ↦ (height_pos (slabAxis q)).ne')
      · fun_prop
    · exact (realCoordinate.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The real pants coordinate at signed collar height `t`. It ranges from one quarter to
three quarters and takes the value one half on the separating cuff. -/
def slitDepth (t : ℝ) : ℝ := (3 * Real.exp t + 1) / (4 * (Real.exp t + 1))

private theorem depth_mem (t : ℝ) : slitDepth t ∈ Ioo (1 / 4) (3 / 4) := by
  have ht := Real.exp_pos t
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

@[simp] theorem slitDepth_zero : slitDepth 0 = 1 / 2 := by norm_num [slitDepth]

/-- Signed collar height recovered from a real coordinate in the physical chord slab. -/
def slitSignedDepth (x : ℝ) := Real.log ((4 * x - 1) / (3 - 4 * x))

theorem slitSignedDepth_depth (t : ℝ) : slitSignedDepth (slitDepth t) = t := by
  unfold slitSignedDepth
  suffices (4 * slitDepth t - 1) / (3 - 4 * slitDepth t) = Real.exp t by rw [this, Real.log_exp]
  have h := (depth_mem t).2
  apply (div_eq_iff (by linarith : 3 - 4 * slitDepth t ≠ 0)).mpr
  unfold slitDepth
  field_simp
  ring

private theorem depth_right (x : Axis) : slitDepth (slitSignedDepth x) = x := by
  have h₀ : 0 < 4 * x.val - 1 := by linarith [x.property.1]
  have h₁ : 0 < 3 - 4 * x.val := by linarith [x.property.2]
  unfold slitDepth slitSignedDepth
  rw [Real.exp_log (div_pos h₀ h₁)]
  field_simp
  ring

theorem slitDepth_smooth : ContDiff ℝ ∞ slitDepth := by
  unfold slitDepth
  fun_prop (disch := intro t; positivity)

theorem slitSignedDepth_smooth : ContDiffOn ℝ ∞ slitSignedDepth (Ioo (1 / 4) (3 / 4)) := by
  apply ContDiffOn.log
  · apply ContDiffOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      change 3 - 4 * x ≠ 0
      linarith [hx.2]
  · intro x hx
    exact (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'

private def depthHomeomorph : ℝ ≃ₜ Axis where
  toFun t := ⟨slitDepth t, depth_mem t⟩
  invFun x := slitSignedDepth x
  left_inv := slitSignedDepth_depth
  right_inv x := Subtype.ext (depth_right x)
  continuous_toFun := slitDepth_smooth.continuous.subtype_mk _
  continuous_invFun := by
    unfold slitSignedDepth
    apply Continuous.log
    · exact ((continuous_const.mul continuous_subtypeVal).sub continuous_const).div
        (continuous_const.sub (continuous_const.mul continuous_subtypeVal)) fun x ↦ by
          change 3 - 4 * (x : ℝ) ≠ 0
          linarith [x.property.2]
    · intro x
      exact (div_pos (by linarith [x.property.1]) (by linarith [x.property.2])).ne'

/-- The smooth bounded axial coordinate used by both the separating and the strand collars. -/
def slitDepthHomeomorph : ℝ ≃ₜ Ioo (1/4 : ℝ) (3/4) := depthHomeomorph

theorem slitDepthHomeomorph_val (v : ℝ) : (slitDepthHomeomorph v).val = slitDepth v := rfl

theorem slitDepthHomeomorph_symm_apply (t : Ioo (1/4 : ℝ) (3/4)) :
    slitDepthHomeomorph.symm t = slitSignedDepth t.val := rfl

private def baseCircle : Circle ≃ₜ Slice mid :=
  modelCuff_closed.isEmbedding.toHomeomorph.trans (.setCongr modelCuff_range)

private def circleSlab : Circle × ℝ ≃ₜ modelSlab :=
  (baseCircle.prodCongr depthHomeomorph).trans slabEquiv

private theorem circleSlab_zero (u : Circle) : (circleSlab (u,0)).val = modelCuff u := by
  have he : depthHomeomorph 0 = mid := Subtype.ext slitDepth_zero
  change (shift (depthHomeomorph 0) (baseCircle u)).val = modelCuff u
  rw [he, shift_self]
  rfl

/-- The normalized pants-plane coordinates: chord position and signed fraction of chord height. -/
def slitPantsCoordinates (z : ℂ) : ℝ × ℝ := (z.re, z.im / height z.re)

/-- Reconstruct the native complex pants coordinate from its chord position and normalized height. -/
def slitPantsPoint (q : ℝ × ℝ) : ℂ := planar q.1 q.2

theorem slitPantsPoint_coordinates {z : ℂ} (hz : z.re ∈ Ioo (1 / 4) (3 / 4)) :
    slitPantsPoint (slitPantsCoordinates z) = z :=
  restore ⟨z.re,hz⟩ z rfl

theorem slitPantsCoordinates_point {q : ℝ × ℝ} (hq : q.1 ∈ Ioo (1 / 4) (3 / 4)) :
    slitPantsCoordinates (slitPantsPoint q) = q :=
  Prod.ext rfl (normalized ⟨q.1,hq⟩ q.2)

/-- The normalized coordinates are smooth throughout the native open pants slab. -/
theorem slitPantsCoordinates_smooth :
    ContDiffOn ℝ ∞ slitPantsCoordinates {z | z.re ∈ Ioo (1 / 4) (3 / 4)} := by
  have hh : ContDiffOn ℝ ∞ (fun z : ℂ ↦ height z.re) {z | z.re ∈ Ioo (1 / 4) (3 / 4)} := by
    apply ContDiffOn.sqrt
    · exact contDiffOn_const.sub (Complex.reCLM.contDiff.contDiffOn.pow 2)
    · exact fun z hz ↦ (rad_pos ⟨z.re,hz⟩).ne'
  exact Complex.reCLM.contDiff.contDiffOn.prodMk
    (Complex.imCLM.contDiff.contDiffOn.div hh fun z hz ↦ (height_pos ⟨z.re,hz⟩).ne')

/-- The inverse pants-plane formula is smooth on the entire corresponding vertical strip. -/
theorem slitPantsPoint_smooth :
    ContDiffOn ℝ ∞ slitPantsPoint {q | q.1 ∈ Ioo (1 / 4) (3 / 4)} := by
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ height q.1) {q | q.1 ∈ Ioo (1 / 4) (3 / 4)} := by
    apply ContDiffOn.sqrt
    · fun_prop
    · exact fun q hq ↦ (rad_pos ⟨q.1,hq⟩).ne'
  change ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (⟨q.1, height q.1 * q.2⟩ : ℂ)) _
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_fst).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.mul contDiffOn_snd)).mul contDiffOn_const)

open DrilledTube
variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The open chord slab in the wound physical surface. -/
def slitSlab : Opens (boundaryFaces p hp) :=
  ⟨(placementHomeomorph p hp n).symm ⁻¹' modelSlab, (isOpen_Ioo.preimage realCoordinate.continuous).preimage
      (placementHomeomorph p hp n).symm.continuous⟩

/-- Global cylinder coordinates on the open physical chord slab. -/
def slitSlabHomeomorph : Circle × ℝ ≃ₜ slitSlab p hp n :=
  circleSlab.trans (((placementHomeomorph p hp n).image modelSlab).trans
    (.setCongr ((placementHomeomorph p hp n).image_eq_preimage_symm modelSlab)))

private theorem inclusion_open : IsOpenEmbedding
    ((Subtype.val : slitSlab p hp n → boundaryFaces p hp) ∘ slitSlabHomeomorph p hp n) :=
  (slitSlab p hp n).isOpen.isOpenEmbedding_subtypeVal.comp (slitSlabHomeomorph p hp n).isOpenEmbedding

/-- An annular collar on the actual physical boundary with the whole cylinder as its source. -/
def slitCollar : OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  (inclusion_open p hp n).toOpenPartialHomeomorph _

@[simp] theorem slitCollar_source : (slitCollar p hp n).source = univ := rfl

theorem slitCollar_target : (slitCollar p hp n).target = (slitSlab p hp n : Set (boundaryFaces p hp)) := by
  rw [slitCollar, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  rw [(slitSlabHomeomorph p hp n).surjective.range_comp, Subtype.range_val]

/-- At height zero the physical collar is the original embedded cuff, point by point. -/
theorem slitCollar_zero (u : Circle) : (slitCollar p hp n (u, 0)).val = cuff p hp n u := by
  change placement p hp n (circleSlab (u,0)).val = _
  rw [circleSlab_zero]
  rfl

/-- Signed collar height recovers the explicit pants coordinate on the physical surface. -/
theorem slitCollar_coordinate (u : Circle) (t : ℝ) :
    realCoordinate ((placementHomeomorph p hp n).symm (slitCollar p hp n (u,t))) = slitDepth t := by
  change realCoordinate ((placementHomeomorph p hp n).symm
    (placementHomeomorph p hp n (circleSlab (u,t)).val)) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Along the collar only the real pants coordinate changes. Its normalized imaginary coordinate
and its interval height agree with those of the original cuff point at every signed depth. -/
theorem slitCollar_native (u : Circle) (t : ℝ) :
    let q := (placementHomeomorph p hp n).symm (slitCollar p hp n (u,t))
    (q.val.1 : ℂ) = slitPantsPoint (slitDepth t, (slitPantsCoordinates (modelCuff u).val.1).2) ∧
      q.val.2 = (modelCuff u).val.2 := by
  dsimp only
  have he : (placementHomeomorph p hp n).symm (slitCollar p hp n (u,t)) = (circleSlab (u,t)).val :=
    (placementHomeomorph p hp n).symm_apply_apply _
  rw [he]
  have hx : realCoordinate (modelCuff u) = (mid : ℝ) := (baseCircle u).property
  change (planar (slitDepth t) ((modelCuff u).val.1.val.im / height mid) =
    planar (slitDepth t) ((modelCuff u).val.1.val.im / height (realCoordinate (modelCuff u)))) ∧ _
  rw [hx]
  exact ⟨rfl,rfl⟩

/-- The open external collar misses both inner strand walls, including their end corners. -/
theorem slitCollar_avoids_innerWalls (u : Circle) (t : ℝ) :
    let q := (placementHomeomorph p hp n).symm (slitCollar p hp n (u,t))
    1 / 4 < ‖(q.val.1 : ℂ)‖ ∧ 1 / 4 < ‖(q.val.1 : ℂ) - 1‖ :=
  avoids_inner (depthHomeomorph t) _ (slitCollar_coordinate p hp n u t)

/-- The negative side of the annular collar is exactly its intersection with the zero-strand region. -/
theorem slitCollar_zeroRegion (u : Circle) (t : ℝ) :
    slitCollar p hp n (u,t) ∈ strandRegion p hp n false ↔ t < 0 := by
  change realCoordinate ((placementHomeomorph p hp n).symm (slitCollar p hp n (u,t))) < 1 / 2 ↔ _
  rw [slitCollar_coordinate, ← Real.exp_lt_one_iff, slitDepth, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The positive side of the same collar lies exactly in the one-strand region. -/
theorem slitCollar_oneRegion (u : Circle) (t : ℝ) :
    slitCollar p hp n (u,t) ∈ strandRegion p hp n true ↔ 0 < t := by
  change 1 / 2 < realCoordinate ((placementHomeomorph p hp n).symm (slitCollar p hp n (u,t))) ↔ _
  rw [slitCollar_coordinate, ← Real.one_lt_exp_iff, slitDepth, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end SeparatingSlit
end ExoticS4.KnotBar.Satellite.MarkedSatellite
