/-
The front and back disk collars in the empty-configuration annular model.
Blueprint-F §5.9 item 6(ii); X l.3211–3233.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Annular face placements in product coordinates

On `Circle × ℂ`, the real disk coordinate is the annular projection coordinate
and the imaginary coordinate is the projection height. Front and back collar
depths order the layers of an overlay in opposite directions in the same chart.
The reversed disk carries both transverse frame vectors by the same half-turn.
-/

@[expose] public noncomputable section

namespace ExoticS4.AnnularFaceCharts

/-- The height of the front boundary of the unit disk at projection coordinate `u`. -/
def boundaryHeight (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2)

/-- Enter the front face to depth `s` along the projection direction. -/
def front (u s : ℝ) : ℂ := ⟨u, boundaryHeight u - s⟩

/-- Enter the corresponding back face of the reversed disk to the same depth. -/
def back (u s : ℝ) : ℂ := ⟨-u, -boundaryHeight u + s⟩

/-- The two face charts are related by a rotation of the transverse disk. -/
@[simp] theorem back_eq_neg_front (u s : ℝ) : back u s = -front u s := by
  refine Complex.ext rfl ?_
  change -boundaryHeight u + s = -(boundaryHeight u - s)
  ring

/-- Projection to the diagram annulus in the chosen coordinates. -/
def project (p : Circle × ℂ) : Circle × ℝ := (p.1, p.2.re)

/-- Moving to a different front collar depth retains the annular projection. -/
@[simp] theorem project_front (x : Circle) (u s : ℝ) :
    project (x, front u s) = (x, u) := rfl

/-- Reversing the disk reverses the transverse coordinate of the projection. -/
@[simp] theorem project_back (x : Circle) (u s : ℝ) :
    project (x, back u s) = (x, -u) := rfl

/-- Front collar stacking gives overlay order at a common projected point. -/
theorem front_overlay_order {u s t : ℝ} (h : s < t) : (front u t).im < (front u s).im :=
  sub_lt_sub_left h _

/-- The same depth order in the reversed disk gives the opposite global height order. -/
theorem back_overlay_order {u s t : ℝ} (h : s < t) : (back u s).im < (back u t).im :=
  add_lt_add_right h (-boundaryHeight u)

/-- Points placed down the front collar to the diameter lie in the closed disk. -/
theorem front_normSq_le {u s : ℝ} (hu : u ^ 2 ≤ 1) (hs : 0 ≤ s)
    (ht : s ≤ boundaryHeight u) : Complex.normSq (front u s) ≤ 1 := by
  change u * u + (boundaryHeight u - s) * (boundaryHeight u - s) ≤ 1
  have hh : boundaryHeight u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hmul := mul_self_le_mul_self (sub_nonneg.mpr ht) (sub_le_self (boundaryHeight u) hs)
  nlinarith only [hh, hmul]

/-- The corresponding back collar also lies in the closed disk. -/
theorem back_normSq_le {u s : ℝ} (hu : u ^ 2 ≤ 1) (hs : 0 ≤ s)
    (ht : s ≤ boundaryHeight u) : Complex.normSq (back u s) ≤ 1 := by
  simpa only [back_eq_neg_front, Complex.normSq_neg] using front_normSq_le hu hs ht

/-- The derivative of the disk reversal preserves real orientation. -/
theorem reversal_det : LinearMap.det (-(LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = 1 := by
  rw [← neg_one_smul ℝ (LinearMap.id : ℂ →ₗ[ℝ] ℂ), LinearMap.det_smul, LinearMap.det_id,
    Complex.finrank_real_complex]
  norm_num

/-- Rotate the transverse disk and its normal frame through the same angle. -/
def rotate (t : ℝ) (z : ℂ) : ℂ := (Circle.exp (Real.pi * t) : ℂ) * z

/-- The frame starts at the original ordered pair. -/
@[simp] theorem rotate_zero (z : ℂ) : rotate 0 z = z := by
  simp [rotate]

/-- The frame ends at the pair on the reversed disk. -/
@[simp] theorem rotate_one (z : ℂ) : rotate 1 z = -z := by
  rw [rotate, mul_one, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]

/-- The normal-frame path is continuous. -/
theorem continuous_rotate (z : ℂ) : Continuous (fun t => rotate t z) :=
  (continuous_subtypeVal.comp (Circle.isCoveringMap_exp.continuous.comp
    (continuous_const.mul continuous_id))).mul continuous_const

/-- The rotation path preserves transverse lengths. -/
theorem norm_rotate (t : ℝ) (z : ℂ) : ‖rotate t z‖ = ‖z‖ := by
  rw [rotate, norm_mul, Circle.norm_coe, one_mul]

/-- The moving pair `(rotate t 1, rotate t I)` has oriented area one throughout. -/
theorem frame_det (t : ℝ) :
    (rotate t 1).re * (rotate t Complex.I).im -
      (rotate t 1).im * (rotate t Complex.I).re = 1 := by
  simp only [rotate, mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_sub, sub_neg_eq_add, mul_neg]
  exact Circle.normSq_coe _

/-- The front collar coordinates, extended to a shear of the whole coordinate plane. -/
def frontChart : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := front p.1 p.2
  invFun z := (z.re, boundaryHeight z.re - z.im)
  left_inv _ := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv _ := Complex.ext rfl (sub_sub_cancel _ _)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk ((Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_fst.pow 2))).sub continuous_snd))
  continuous_invFun := Complex.continuous_re.prodMk ((Real.continuous_sqrt.comp
    (continuous_const.sub (Complex.continuous_re.pow 2))).sub Complex.continuous_im)

/-- The inner face is the quarter-turn of the front chart. Its collar depth changes
radial position in the annular projection, as used for concentric placement. -/
theorem project_inner (x : Circle) (u s : ℝ) :
    project (x, Complex.I * front u s) = (x, s - boundaryHeight u) := by
  simp [project, front, Complex.mul_re, neg_sub]

/-- The opposite face changes radial position in the reversed direction. -/
theorem project_outer (x : Circle) (u s : ℝ) :
    project (x, Complex.I * back u s) = (x, boundaryHeight u - s) := by
  simp [project, back, Complex.mul_re, neg_add_eq_sub]

/-- Literal point placements can distinguish compression after overlay from overlay
at the original projection coordinate. Here the inner placement compresses a
copy of the unit disk into the left half of the ambient disk. -/
theorem inner_compression_moves_front_parallel (x : Circle) :
    project (x, (1 / 2 : ℝ) • (front 0 (1 / 4) - 1)) ≠
      project (x, front 0 (1 / 4)) := by
  intro h
  have h' := congrArg Prod.snd h
  norm_num [project, front, Complex.smul_re] at h'

/-- Interpolate from the original front placement to its inner compression.
This is used on front input disks above height `1 / 2`. The inner and outer
placements can be held fixed below height `1 / 4` (X l.3201–3209). -/
def frontPlacement (t : ℝ) (z : ℂ) : ℂ :=
  (1 - t / 2) • z - (t / 2) • (1 : ℂ)

/-- The initial front placement leaves the input fixed. -/
@[simp] theorem frontPlacement_zero (z : ℂ) : frontPlacement 0 z = z := by
  simp [frontPlacement]

/-- The terminal front placement agrees with the affine inner compression. -/
@[simp] theorem frontPlacement_one (z : ℂ) :
    frontPlacement 1 z = (1 / 2 : ℝ) • (z - 1) := by
  norm_num [frontPlacement, smul_sub]

/-- Joint continuity of the comparison, with the circle coordinate held fixed. -/
theorem continuous_frontPlacement : Continuous (fun p : ℝ × ℂ =>
    frontPlacement p.1 p.2) := by
  fun_prop [frontPlacement]

/-- The interpolation restricts to embeddings of the moving support. -/
theorem frontPlacement_injective {t : ℝ} (ht : t ≤ 1) :
    Function.Injective (frontPlacement t) := by
  exact fun _ _ h => smul_right_injective ℂ (show 1 - t / 2 ≠ 0 by linarith)
    (sub_left_inj.mp h)

/-- The moving support stays in the interior of the transverse disk. -/
theorem norm_frontPlacement_lt_one {t : ℝ} {z : ℂ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (hz : ‖z‖ < 1) :
    ‖frontPlacement t z‖ < 1 := by
  apply (norm_sub_le _ _).trans_lt
  simp only [norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1 - t / 2 by linarith), abs_of_nonneg (by linarith : 0 ≤ t / 2)]
  nlinarith [mul_pos (show 0 < 1 - t / 2 by linarith) (sub_pos.mpr hz)]

/-- Every point in the moving front support stays above the stationary inputs. -/
theorem frontPlacement_above {t : ℝ} {z : ℂ} (ht : t ≤ 1)
    (hz : 1 / 2 < z.im) : 1 / 4 < (frontPlacement t z).im := by
  simp only [frontPlacement, Complex.sub_im, Complex.smul_im, Complex.one_im, smul_zero, sub_zero]
  change 1 / 4 < (1 - t / 2) * z.im
  exact (show 1 / 4 ≤ (1 - t / 2) * (1 / 2) by linarith).trans_lt
    (mul_lt_mul_of_pos_left hz (by linarith))

/-- Both normal frame vectors are carried by the same positive dilation.
This is the real determinant of the linear part of `frontPlacement t`. -/
theorem frontPlacement_frame_det_pos {t : ℝ} (ht : t ≤ 1) :
    0 < LinearMap.det ((1 - t / 2) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) := by
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]
  exact pow_pos (by linarith) _

end ExoticS4.AnnularFaceCharts
