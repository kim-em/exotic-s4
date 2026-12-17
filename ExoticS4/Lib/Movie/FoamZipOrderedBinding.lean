module

public import ExoticS4.Lib.Movie.FoamZipRedDisk
public import ExoticS4.Lib.Movie.FoamSaddleRegularity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Local coordinates at the three facets of the zip

Absorbing the radial cutoff and the positive time factor gives smooth
ambient coordinates near the whole binding. In these coordinates the
two blue facets are opposite half planes and the red facet is the
perpendicular half plane. The actual chronological order and side
inequalities are retained (BHPW Figure 1, l.458–487).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology
open scoped ContDiff

/-- The open inner disk containing the complete red facet and binding. -/
def innerDisk : Set DiskPlane := {p | ‖p‖ ^ 2 < 1 / 2}

theorem isOpen_innerDisk : IsOpen innerDisk :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

theorem cutoff_pos_of_mem_innerDisk {p : DiskPlane} (hp : p ∈ innerDisk) :
    0 < cutoff (‖p‖ ^ 2) :=
  sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one
    (by change ‖p‖ ^ 2 < 1 / 2 at hp; linarith only [hp]))

theorem innerDisk_subset_webDisk : innerDisk ⊆ webDisk := by
  intro p hp
  change ‖p‖ ^ 2 < 1 / 2 at hp
  rw [webDisk, Metric.mem_closedBall, dist_zero_right]
  nlinarith only [hp, norm_nonneg p, sq_nonneg (‖p‖ - 1)]

/-- Radial rescaling on the open inner disk (BHPW l.458–487). -/
def radialCoordinate (p : DiskPlane) : DiskPlane :=
  (Real.sqrt (cutoff (‖p‖ ^ 2)))⁻¹ • p

/-- The scalar inverse already constructed on the diagonal gives
the inverse on every ray (BHPW l.458–487). -/
def radialInverse (q : DiskPlane) : DiskPlane :=
  Real.sqrt (cutoff (2 * (diagonalHomeomorph.symm (‖q‖ / Real.sqrt 2)) ^ 2)) • q

theorem contDiffAt_radialCoordinate {p : DiskPlane} (hp : p ∈ innerDisk) :
    ContDiffAt ℝ ∞ radialCoordinate p := by
  have h := (contDiff_cutoff.comp (contDiff_norm_sq ℝ)).contDiffAt (x := p)
  have hc := cutoff_pos_of_mem_innerDisk hp
  exact ((h.sqrt hc.ne').inv (Real.sqrt_pos.mpr hc).ne').smul contDiffAt_id

private theorem sq_div_sqrt_two (a : ℝ) : 2 * (a / Real.sqrt 2) ^ 2 = a ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem norm_sq_radialInverse (q : DiskPlane) :
    ‖radialInverse q‖ ^ 2 = 2 * (diagonalHomeomorph.symm (‖q‖ / Real.sqrt 2)) ^ 2 := by
  let x := diagonalHomeomorph.symm (‖q‖ / Real.sqrt 2)
  have hx : x ∈ diagonalInterval := diagonalHomeomorph.map_target trivial
  have he : diagonalCoordinate x = ‖q‖ / Real.sqrt 2 := diagonalHomeomorph.right_inv trivial
  have hs := congrArg (fun r : ℝ => r ^ 2) he
  simp only [diagonalCoordinate_sq] at hs
  rw [div_eq_iff (cutoff_diagonal_pos hx).ne'] at hs
  change ‖Real.sqrt (cutoff (2 * x ^ 2)) • q‖ ^ 2 = 2 * x ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (cutoff_nonneg _)]
  linear_combination -2 * hs - cutoff (2 * x ^ 2) * sq_div_sqrt_two ‖q‖

theorem radialInverse_mem_innerDisk (q : DiskPlane) : radialInverse q ∈ innerDisk := by
  change ‖radialInverse q‖ ^ 2 < 1 / 2
  rw [norm_sq_radialInverse]
  have hx : diagonalHomeomorph.symm (‖q‖ / Real.sqrt 2) ∈ diagonalInterval :=
    diagonalHomeomorph.map_target trivial
  exact (show ∀ x ∈ diagonalInterval, 2 * x ^ 2 < 1 / 2 from by
    intro x hx
    change -(1 / 2 : ℝ) < x ∧ x < 1 / 2 at hx
    nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]) _ hx

theorem rightInverse_radialInverse : RightInverse radialInverse radialCoordinate := by
  intro q
  have hp := cutoff_pos_of_mem_innerDisk (radialInverse_mem_innerDisk q)
  change (Real.sqrt (cutoff (‖radialInverse q‖ ^ 2)))⁻¹ •
    (Real.sqrt (cutoff (2 * (diagonalHomeomorph.symm (‖q‖ / Real.sqrt 2)) ^ 2)) • q) = q
  rw [← norm_sq_radialInverse, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_smul]

theorem leftInvOn_radialInverse : LeftInvOn radialInverse radialCoordinate innerDisk := by
  intro p hp
  have hs := sq_div_sqrt_two ‖p‖
  let x := ‖p‖ / Real.sqrt 2
  have hx0 : 0 ≤ x := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hx : x ∈ diagonalInterval := by
    change -(1 / 2 : ℝ) < x ∧ x < 1 / 2
    change 2 * x ^ 2 = ‖p‖ ^ 2 at hs
    change ‖p‖ ^ 2 < 1 / 2 at hp
    constructor <;> nlinarith only [hx0, hs, hp, sq_nonneg (x - 1 / 2)]
  have hr : ‖radialCoordinate p‖ / Real.sqrt 2 = diagonalCoordinate x := by
    rw [radialCoordinate, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), diagonalCoordinate, hs]
    simp only [x, div_eq_mul_inv]
    ring
  have hi : diagonalHomeomorph.symm (diagonalCoordinate x) = x :=
    diagonalHomeomorph.left_inv hx
  rw [radialInverse, hr, hi, hs, radialCoordinate, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (cutoff_pos_of_mem_innerDisk hp)).ne', one_smul]

theorem radialInverse_eq_of_norm_sq_lt {q : DiskPlane} (hq : ‖q‖ ^ 2 < 1 / 4) :
    radialInverse q = q := by
  have hq' : q ∈ innerDisk := hq.trans (by norm_num)
  have h : radialCoordinate q = q := by
    rw [radialCoordinate, cutoff_inner hq.le, Real.sqrt_one, inv_one, one_smul]
  convert leftInvOn_radialInverse hq' using 1
  rw [h]

theorem contDiff_radialInverse : ContDiff ℝ ∞ radialInverse := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q = 0
  · subst q
    apply (contDiffAt_id : ContDiffAt ℝ ∞ id (0 : DiskPlane)).congr_of_eventuallyEq
    have h : {p : DiskPlane | ‖p‖ ^ 2 < 1 / 4} ∈ 𝓝 (0 : DiskPlane) :=
      (isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds (by simp)
    filter_upwards [h] with p hp
    exact radialInverse_eq_of_norm_sq_lt hp
  · have hc : ContDiffAt ℝ ∞ (fun p : DiskPlane =>
        cutoff (2 * (diagonalHomeomorph.symm (‖p‖ / Real.sqrt 2)) ^ 2)) q := by
      exact contDiff_cutoff.contDiffAt.comp q (contDiffAt_const.mul
        ((contDiff_diagonalInverse.contDiffAt.comp q
          ((contDiffAt_norm ℝ hq).div_const _)).pow 2))
    have hp : 0 < cutoff (2 * (diagonalHomeomorph.symm (‖q‖ / Real.sqrt 2)) ^ 2) :=
      cutoff_diagonal_pos (diagonalHomeomorph.map_target trivial)
    exact (hc.sqrt hp.ne').smul contDiffAt_id

/-- The first coordinate runs along the binding, the second distinguishes
the blue sides, and the third has the sign of the saddle equation
(BHPW Figure 1, l.458–487). -/
def bindingCoordinates (z : DiskPlane × ℝ) : ℝ × ℝ × ℝ :=
  let p := radialCoordinate z.1
  let u := (p 0 + p 1) / (2 * redScale z.2)
  let v := (p 0 - p 1) / (2 * redScale z.2)
  (u, v, u ^ 2 - v ^ 2 - (2 * z.2 - 1))

/-- The inverse chart preserves the original height by the parabolic
equation (BHPW Figure 1, l.458–487). -/
def bindingCoordinatesInv (q : ℝ × ℝ × ℝ) : DiskPlane × ℝ :=
  let t := (1 + q.1 ^ 2 - q.2.1 ^ 2 - q.2.2) / 2
  (radialInverse !₂[redScale t * (q.1 + q.2.1), redScale t * (q.1 - q.2.1)], t)

theorem contDiffAt_bindingCoordinates {z : DiskPlane × ℝ} (hz : z.1 ∈ innerDisk) :
    ContDiffAt ℝ ∞ bindingCoordinates z := by
  have hr := (contDiffAt_radialCoordinate hz).comp z contDiff_fst.contDiffAt
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hr
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hr
  have hs : ContDiffAt ℝ ∞ (fun w : DiskPlane × ℝ => 2 * redScale w.2) z :=
    contDiffAt_const.mul (contDiff_redScale.contDiffAt.comp z contDiff_snd.contDiffAt)
  have hp : 2 * redScale z.2 ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 2) (redScale_pos _)).ne'
  have hu := (h0.add h1).div hs hp
  have hv := (h0.sub h1).div hs hp
  exact hu.prodMk (hv.prodMk ((hu.pow 2).sub (hv.pow 2) |>.sub
    ((contDiffAt_const.mul contDiff_snd.contDiffAt).sub contDiffAt_const)))

theorem contDiff_bindingCoordinatesInv : ContDiff ℝ ∞ bindingCoordinatesInv := by
  let t (q : ℝ × ℝ × ℝ) := (1 + q.1 ^ 2 - q.2.1 ^ 2 - q.2.2) / 2
  have ht : ContDiff ℝ ∞ t := by unfold t; fun_prop
  have hp : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (!₂[redScale (t q) * (q.1 + q.2.1), redScale (t q) * (q.1 - q.2.1)] : DiskPlane)) := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact (contDiff_redScale.comp ht).mul (contDiff_fst.add (contDiff_fst.comp contDiff_snd))
    · exact (contDiff_redScale.comp ht).mul (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))
  exact (contDiff_radialInverse.comp hp).prodMk ht

theorem bindingCoordinatesInv_left {z : DiskPlane × ℝ} (hz : z.1 ∈ innerDisk) :
    bindingCoordinatesInv (bindingCoordinates z) = z := by
  let p := radialCoordinate z.1
  let u := (p 0 + p 1) / (2 * redScale z.2)
  let v := (p 0 - p 1) / (2 * redScale z.2)
  let q := bindingCoordinates z
  let t := (1 + q.1 ^ 2 - q.2.1 ^ 2 - q.2.2) / 2
  have ht : t = z.2 := by
    change (1 + u ^ 2 - v ^ 2 - (u ^ 2 - v ^ 2 - (2 * z.2 - 1))) / 2 = z.2
    ring
  change (radialInverse !₂[redScale t * (u + v), redScale t * (u - v)], t) = z
  rw [ht]
  have hp : (!₂[redScale z.2 * (u + v), redScale z.2 * (u - v)] : DiskPlane) = p := by
    ext i
    have hs := (redScale_pos z.2).ne'
    fin_cases i <;> dsimp [u, v] <;> field_simp <;> ring
  exact Prod.ext ((congrArg radialInverse hp).trans (leftInvOn_radialInverse hz)) rfl

theorem bindingCoordinatesInv_right (q : ℝ × ℝ × ℝ) :
    bindingCoordinates (bindingCoordinatesInv q) = q := by
  let t := (1 + q.1 ^ 2 - q.2.1 ^ 2 - q.2.2) / 2
  let p : DiskPlane := !₂[redScale t * (q.1 + q.2.1), redScale t * (q.1 - q.2.1)]
  change bindingCoordinates (radialInverse p, t) = q
  have h := rightInverse_radialInverse p
  have hs := (redScale_pos t).ne'
  have hu : (p 0 + p 1) / (2 * redScale t) = q.1 := by dsimp [p]; field_simp; ring
  have hv : (p 0 - p 1) / (2 * redScale t) = q.2.1 := by dsimp [p]; field_simp; ring
  unfold bindingCoordinates
  dsimp only
  rw [h, hu, hv]
  exact Prod.ext rfl (Prod.ext rfl (by dsimp [t]; ring))

/-- The three half planes are expressed in one actual ambient chart
on a neighbourhood of the whole binding (BHPW Figure 1, l.458–487). -/
def bindingChart : OpenPartialHomeomorph (DiskPlane × ℝ) (ℝ × ℝ × ℝ) where
  toFun := bindingCoordinates
  invFun := bindingCoordinatesInv
  source := innerDisk ×ˢ univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := ⟨radialInverse_mem_innerDisk _, trivial⟩
  left_inv' _ hz := bindingCoordinatesInv_left hz.1
  right_inv' _ _ := bindingCoordinatesInv_right _
  open_source := isOpen_innerDisk.prod isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := fun _ hz =>
    (contDiffAt_bindingCoordinates hz.1).continuousAt.continuousWithinAt
  continuousOn_invFun := contDiff_bindingCoordinatesInv.continuous.continuousOn

/-- The denominator used in both transverse coordinate comparisons is
strictly positive throughout the chart (BHPW l.458–487). -/
theorem bindingCoordinates_side {z : DiskPlane × ℝ} (hz : z.1 ∈ innerDisk) :
    (bindingCoordinates z).2.1 =
      (z.1 0 - z.1 1) / (2 * redScale z.2 * Real.sqrt (cutoff (‖z.1‖ ^ 2))) := by
  have hs := (Real.sqrt_pos.mpr (cutoff_pos_of_mem_innerDisk hz)).ne'
  have ht := (redScale_pos z.2).ne'
  simp only [bindingCoordinates, radialCoordinate, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- The third chart coordinate has exactly the sign of the original
saddle defining equation (BHPW l.458–487). -/
theorem bindingCoordinates_equation {z : DiskPlane × ℝ} (hz : z.1 ∈ innerDisk) :
    (bindingCoordinates z).2.2 =
      equation z / (redScale z.2 ^ 2 * cutoff (‖z.1‖ ^ 2)) := by
  have hp := cutoff_pos_of_mem_innerDisk hz
  have hs := Real.sqrt_pos.mpr hp
  have ht := redScale_pos z.2
  have hu :
      ((radialCoordinate z.1 0 + radialCoordinate z.1 1) / (2 * redScale z.2)) ^ 2 -
        ((radialCoordinate z.1 0 - radialCoordinate z.1 1) / (2 * redScale z.2)) ^ 2 =
        z.1 0 * z.1 1 / (redScale z.2 ^ 2 * cutoff (‖z.1‖ ^ 2)) := by
    simp only [radialCoordinate, PiLp.smul_apply, smul_eq_mul]
    have hsq := Real.sq_sqrt hp.le
    field_simp [hs.ne', ht.ne', hp.ne']
    rw [hsq]
    ring
  change _ - (2 * z.2 - 1) = _
  rw [hu, equation, timeCoefficient, redScale_sq]
  have hpos := FoamCupModel.radialScale_pos ((4 * z.2 - 2) ^ 2)
  field_simp [hp.ne', hpos.ne']
  ring

private theorem sideDenominator_pos {z : DiskPlane × ℝ} (hz : z.1 ∈ innerDisk) :
    0 < 2 * redScale z.2 * Real.sqrt (cutoff (‖z.1‖ ^ 2)) :=
  mul_pos (mul_pos (by norm_num) (redScale_pos _))
    (Real.sqrt_pos.mpr (cutoff_pos_of_mem_innerDisk hz))

private theorem equationDenominator_pos {z : DiskPlane × ℝ} (hz : z.1 ∈ innerDisk) :
    0 < redScale z.2 ^ 2 * cutoff (‖z.1‖ ^ 2) :=
  mul_pos (pow_pos (redScale_pos _) _) (cutoff_pos_of_mem_innerDisk hz)

/-- The positive blue half plane in the binding chart occupies the
nonnegative second coordinate in the plane where the third vanishes
(BHPW Figure 1, l.458–487). -/
theorem bluePositive_iff_bindingCoordinates {z : DiskPlane × ℝ}
    (hz : z.1 ∈ innerDisk) (ht : z.2 ∈ Icc (0 : ℝ) 1) :
    z ∈ bluePositive ↔ (bindingCoordinates z).2.2 = 0 ∧ 0 ≤ (bindingCoordinates z).2.1 := by
  rw [bindingCoordinates_side hz, bindingCoordinates_equation hz]
  change ((equation z = 0 ∧ z.1 ∈ webDisk ∧ z.2 ∈ Icc (0 : ℝ) 1) ∧ z.1 1 ≤ z.1 0) ↔ _
  rw [div_eq_zero_iff, or_iff_left (equationDenominator_pos hz).ne',
    le_div_iff₀ (sideDenominator_pos hz), zero_mul, sub_nonneg]
  simp only [innerDisk_subset_webDisk hz, ht, and_true]

/-- The negative blue half plane is the opposite side of the binding
in the same coordinates (BHPW Figure 1, l.458–487). -/
theorem blueNegative_iff_bindingCoordinates {z : DiskPlane × ℝ}
    (hz : z.1 ∈ innerDisk) (ht : z.2 ∈ Icc (0 : ℝ) 1) :
    z ∈ blueNegative ↔ (bindingCoordinates z).2.2 = 0 ∧ (bindingCoordinates z).2.1 ≤ 0 := by
  rw [bindingCoordinates_side hz, bindingCoordinates_equation hz]
  change ((equation z = 0 ∧ z.1 ∈ webDisk ∧ z.2 ∈ Icc (0 : ℝ) 1) ∧ z.1 0 ≤ z.1 1) ↔ _
  rw [div_eq_zero_iff, or_iff_left (equationDenominator_pos hz).ne',
    div_le_iff₀ (sideDenominator_pos hz), zero_mul, sub_nonpos]
  simp only [innerDisk_subset_webDisk hz, ht, and_true]

/-- The binding is the common axis of the three half planes
(BHPW Figure 1, l.458–487). -/
theorem binding_iff_bindingCoordinates {z : DiskPlane × ℝ}
    (hz : z.1 ∈ innerDisk) (ht : z.2 ∈ Icc (0 : ℝ) 1) :
    z ∈ binding ↔ (bindingCoordinates z).2.2 = 0 ∧ (bindingCoordinates z).2.1 = 0 := by
  rw [← blue_inter, mem_inter_iff, bluePositive_iff_bindingCoordinates hz ht,
    blueNegative_iff_bindingCoordinates hz ht]
  grind

/-- The red half plane is perpendicular to both blue half planes in
the same chart, with the third coordinate nonpositive
(BHPW Figure 1, l.458–487). -/
theorem red_iff_bindingCoordinates {z : DiskPlane × ℝ}
    (hz : z.1 ∈ innerDisk) (ht : z.2 ∈ Icc (0 : ℝ) 1) :
    z ∈ red ↔ (bindingCoordinates z).2.1 = 0 ∧ (bindingCoordinates z).2.2 ≤ 0 := by
  constructor
  · intro h
    rw [bindingCoordinates_side hz, bindingCoordinates_equation hz, h.1.1, sub_self, zero_div]
    exact ⟨rfl, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.1.2)
      (equationDenominator_pos hz).le⟩
  · rintro ⟨hv, hw⟩
    have he : z.1 0 = z.1 1 := by
      rw [bindingCoordinates_side hz, div_eq_zero_iff, or_iff_left (sideDenominator_pos hz).ne',
        sub_eq_zero] at hv
      exact hv
    have heq : equation z ≤ 0 := by
      rw [bindingCoordinates_equation hz, div_le_iff₀ (equationDenominator_pos hz), zero_mul] at hw
      exact hw
    have hs : 1 / 2 ≤ z.2 := by
      have hv' : (bindingCoordinates z).2.1 = 0 := hv
      change (bindingCoordinates z).1 ^ 2 - (bindingCoordinates z).2.1 ^ 2 - (2 * z.2 - 1) ≤ 0 at hw
      rw [hv', zero_pow (by decide : 2 ≠ 0), sub_zero] at hw
      linarith only [hw, sq_nonneg (bindingCoordinates z).1]
    exact ⟨⟨he, sub_nonpos.mp heq⟩, innerDisk_subset_webDisk hz, hs, ht.2⟩

/-- The inverse diagonal coordinate preserves the increasing
orientation of the binding (BHPW Figure 1, l.478–487). -/
theorem deriv_diagonalInverse_pos (y : ℝ) :
    0 < deriv diagonalHomeomorph.symm y := by
  have hx : diagonalHomeomorph.symm y ∈ diagonalInterval := diagonalHomeomorph.map_target trivial
  have hg := (contDiffAt_diagonalCoordinate hx).differentiableAt (by simp)
  have hi := contDiff_diagonalInverse.differentiable (by simp) y
  have h := (hg.hasDerivAt.comp y hi.hasDerivAt).deriv
  have hf : diagonalCoordinate ∘ diagonalHomeomorph.symm = id :=
    funext (fun _ => diagonalHomeomorph.right_inv trivial)
  rw [hf, deriv_id] at h
  exact pos_of_mul_pos_right (h ▸ zero_lt_one) (deriv_diagonalCoordinate_pos hx).le

private theorem hasDerivAt_diagonalPoint (x : ℝ) :
    HasDerivAt diagonalPoint (diagonalPoint 1) x := by
  have h : diagonalPoint = fun y => y • diagonalPoint 1 := by
    funext y
    ext i
    simp only [diagonalPoint_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
  rw [h]
  simpa only [id, one_smul] using (hasDerivAt_id x).smul_const (diagonalPoint 1)

private theorem hasDerivAt_bindingPoint (u : ℝ) :
    let t := (1 + u ^ 2) / 2
    let d := deriv diagonalHomeomorph.symm (u * redScale t)
    HasDerivAt bindingPoint
      ((d * (redScale t + u * (deriv redScale t * u))) • diagonalPoint 1, u) u := by
  let t (r : ℝ) := (1 + r ^ 2) / 2
  have ht : HasDerivAt t u u := by
    convert ((hasDerivAt_pow 2 u).const_add 1).div_const 2 using 1
    push_cast
    ring
  have hs := (contDiff_redScale.differentiable (by simp) (t u)).hasDerivAt.comp u ht
  have hx := (hasDerivAt_id u).mul hs
  have hd := (contDiff_diagonalInverse.differentiable (by simp)
    (u * redScale (t u))).hasDerivAt.comp u hx
  have hp := (hasDerivAt_diagonalPoint (diagonalHomeomorph.symm
    (u * redScale (t u)))).scomp u hd
  change HasDerivAt (fun v => (diagonalPoint (diagonalHomeomorph.symm (v * redScale (t v))),
    t v)) _ _
  simpa only [id, one_mul, Function.comp_apply, Pi.mul_apply] using hp.prodMk ht

private theorem hasDerivAt_redPoint_time (u t : ℝ) :
    HasDerivAt (redPoint u)
      ((deriv diagonalHomeomorph.symm (u * redScale t) * (u * deriv redScale t)) •
        diagonalPoint 1, 1) t := by
  have hx := (contDiff_redScale.differentiable (by simp) t).hasDerivAt.const_mul u
  have hd := (contDiff_diagonalInverse.differentiable (by simp)
    (u * redScale t)).hasDerivAt.comp t hx
  have hp := (hasDerivAt_diagonalPoint (diagonalHomeomorph.symm (u * redScale t))).scomp t hd
  exact hp.prodMk (hasDerivAt_id t)

/-- The direction transversal to the binding pointing toward the blue
side (x>y) is tangent to the original blue saddle
(BHPW Figure 1, l.478–487). -/
theorem blueTransverse_tangent {z : DiskPlane × ℝ} (hz : z ∈ binding) :
    fderiv ℝ equation z (!₂[1, -1], 0) = 0 := by
  rw [show z = (z.1, z.2) from rfl, fderiv_equation_spatial, fderiv_spatial_apply]
  have hi : inner ℝ z.1 (!₂[1, -1] : DiskPlane) = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
    rw [hz.2]
    ring
  rw [hi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz.2]
  ring

/-- The binding direction, the direction into the red disk, and the
transverse direction into the blue (x>y) facet form a positive frame
in the original ((x,y,t)) orientation. Thus the red facet precedes
that blue facet in the right-hand cyclic order
(BHPW Figure 1, l.478–487). -/
theorem bindingFrame_det_pos (u : ℝ) :
    let t := (1 + u ^ 2) / 2
    let b := deriv bindingPoint u
    let r := deriv (redPoint u) t
    0 < Matrix.det !![b.1 0, r.1 0, 1; b.1 1, r.1 1, -1; b.2, r.2, 0] := by
  let t := (1 + u ^ 2) / 2
  let d := deriv diagonalHomeomorph.symm (u * redScale t)
  have h : 0 < 2 * d * redScale t := by
    exact mul_pos (mul_pos (by norm_num) (deriv_diagonalInverse_pos _)) (redScale_pos _)
  dsimp only
  rw [(hasDerivAt_bindingPoint u).deriv, (hasDerivAt_redPoint_time u t).deriv,
    Matrix.det_fin_three]
  let a := d * (redScale t + u * (deriv redScale t * u))
  let c := d * (u * deriv redScale t)
  have he : a * c * 0 - a * (-1) * 1 - c * a * 0 + c * (-1) * u +
      1 * a * 1 - 1 * c * u = 2 * d * redScale t := by
    dsimp only [a, c]
    ring
  simp only [PiLp.smul_apply, diagonalPoint_apply, smul_eq_mul, mul_one]
  change 0 < a * c * 0 - a * (-1) * 1 - c * a * 0 + c * (-1) * u + 1 * a * 1 - 1 * c * u
  exact he.symm ▸ h

private theorem deriv_reflect_comp {f : ℝ → DiskPlane × ℝ} {u : ℝ} {v : DiskPlane × ℝ}
    (h : HasDerivAt f v u) :
    deriv (DiskPlacement.reflect ∘ f) u = (v.1, -v.2) :=
  (show HasDerivAt (DiskPlacement.reflect ∘ f) (v.1, -v.2) u from
    HasDerivAt.prodMk h.fst (HasDerivAt.const_sub 1 h.snd)).deriv

private theorem reflect_frame_det (b r : DiskPlane × ℝ) :
    Matrix.det !![-b.1 0, r.1 0, 1; -b.1 1, r.1 1, -1; -(-b.2), -r.2, 0] =
      Matrix.det !![b.1 0, r.1 0, 1; b.1 1, r.1 1, -1; b.2, r.2, 0] := by
  simp [Matrix.det_fin_three]

/-- Chronological reflection reverses the induced binding direction and
reverses the ambient orientation. The reflected red direction followed
by the transverse direction into the same blue facet therefore still
has the positive cyclic order (BHPW Figure 1, l.478–487 and l.621–627). -/
theorem reflectedBindingFrame_det_pos (u : ℝ) :
    let t := (1 + u ^ 2) / 2
    let b := deriv (DiskPlacement.reflect ∘ bindingPoint) u
    let r := deriv (DiskPlacement.reflect ∘ redPoint u) t
    0 < Matrix.det !![-b.1 0, r.1 0, 1; -b.1 1, r.1 1, -1; -b.2, r.2, 0] := by
  let t := (1 + u ^ 2) / 2
  have hb := (hasDerivAt_bindingPoint u).differentiableAt.hasDerivAt
  have hr := (hasDerivAt_redPoint_time u t).differentiableAt.hasDerivAt
  dsimp only
  rw [deriv_reflect_comp hb, deriv_reflect_comp hr]
  exact (reflect_frame_det (deriv bindingPoint u) (deriv (redPoint u) t)).symm ▸
    bindingFrame_det_pos u

end ExoticS4.Movie.FoamZipModel
