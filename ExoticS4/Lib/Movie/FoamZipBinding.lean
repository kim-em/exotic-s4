module

public import ExoticS4.Lib.Movie.FoamZipModel

/-!
# Smooth coordinates in the plane of the zip binding

On the diagonal plane the radial cutoff can be absorbed by a smooth
increasing change of coordinate. This retains the entire compact binding,
including the point at the saddle height (BHPW Figure 1, l.458–487).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology
open scoped ContDiff

/-- The diagonal coordinate (x) in the spatial disk
(BHPW l.458–487, 597–620). -/
def diagonalPoint (x : ℝ) : DiskPlane := !₂[x, x]

@[simp]
theorem diagonalPoint_apply (x : ℝ) (i : Fin 2) : diagonalPoint x i = x := by
  fin_cases i <;> rfl

theorem norm_sq_diagonalPoint (x : ℝ) : ‖diagonalPoint x‖ ^ 2 = 2 * x ^ 2 := by
  rw [norm_sq_coordinates, diagonalPoint_apply, diagonalPoint_apply]
  ring

theorem diagonalPoint_eq {p : DiskPlane} (h : p 0 = p 1) : diagonalPoint (p 0) = p := by
  ext i
  fin_cases i <;> simp [h]

theorem contDiff_diagonalPoint : ContDiff ℝ ∞ diagonalPoint := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> exact contDiff_id

/-- The interval on which the cutoff is positive along the diagonal
(BHPW l.458–487). -/
def diagonalInterval : Set ℝ := Ioo (-(1 / 2)) (1 / 2)

/-- Rescale the diagonal coordinate by the square root of the cutoff
(BHPW l.458–487, 597–620). -/
def diagonalCoordinate (x : ℝ) : ℝ := x / Real.sqrt (cutoff (2 * x ^ 2))

theorem cutoff_diagonal_pos {x : ℝ} (hx : x ∈ diagonalInterval) :
    0 < cutoff (2 * x ^ 2) := by
  apply sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one _)
  change -(1 / 2 : ℝ) < x ∧ x < 1 / 2 at hx
  nlinarith [mul_pos (show 0 < 1 / 2 - x by linarith [hx.2])
    (show 0 < 1 / 2 + x by linarith [hx.1])]

theorem contDiffAt_diagonalCoordinate {x : ℝ} (hx : x ∈ diagonalInterval) :
    ContDiffAt ℝ ∞ diagonalCoordinate x := by
  exact contDiffAt_id.div
    ((contDiff_cutoff.contDiffAt.comp x (by fun_prop)).sqrt (cutoff_diagonal_pos hx).ne')
    (Real.sqrt_pos.mpr (cutoff_diagonal_pos hx)).ne'

theorem diagonalCoordinate_sq (x : ℝ) :
    diagonalCoordinate x ^ 2 = x ^ 2 / cutoff (2 * x ^ 2) := by
  rw [diagonalCoordinate, div_pow, Real.sq_sqrt (cutoff_nonneg _)]

private theorem hasDerivAt_diagonalCutoff (x : ℝ) :
    HasDerivAt (fun y : ℝ => cutoff (2 * y ^ 2))
      (deriv cutoff (2 * x ^ 2) * (4 * x)) x := by
  have h : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul 2 using 1
    push_cast
    ring
  have hc : HasDerivAt cutoff (deriv cutoff (2 * x ^ 2)) (2 * x ^ 2) :=
    (contDiff_cutoff.differentiable (by simp) (2 * x ^ 2)).hasDerivAt
  exact HasDerivAt.comp x (h₂ := cutoff) (h := fun y : ℝ => 2 * y ^ 2) hc h

/-- The diagonal coordinate has positive derivative at every point
needed for the binding and the red disk (BHPW l.458–487, 597–620). -/
theorem deriv_diagonalCoordinate_pos {x : ℝ} (hx : x ∈ diagonalInterval) :
    0 < deriv diagonalCoordinate x := by
  have hp := cutoff_diagonal_pos hx
  have hr := Real.sqrt_pos.mpr hp
  have hd := (hasDerivAt_id x).div ((hasDerivAt_diagonalCutoff x).sqrt hp.ne') hr.ne'
  rw [show deriv diagonalCoordinate x = _ from hd.deriv]
  apply div_pos _ (pow_pos hr _)
  simp only [id, one_mul]
  have hm : x * (deriv cutoff (2 * x ^ 2) * (4 * x) /
      (2 * Real.sqrt (cutoff (2 * x ^ 2)))) ≤ 0 := by
    rw [← mul_div_assoc, show x * (deriv cutoff (2 * x ^ 2) * (4 * x)) =
      (4 * x ^ 2) * deriv cutoff (2 * x ^ 2) by ring]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (deriv_cutoff_nonpos _)) (by positivity)
  linarith

theorem strictMonoOn_diagonalCoordinate :
    StrictMonoOn diagonalCoordinate diagonalInterval :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hx => (contDiffAt_diagonalCoordinate hx).continuousAt.continuousWithinAt)
    (fun _ hx => deriv_diagonalCoordinate_pos (interior_subset hx))

/-- Every real diagonal coordinate has a unique preimage in the open
interval on which the cutoff is positive (BHPW l.458–487). -/
theorem surjOn_diagonalCoordinate : SurjOn diagonalCoordinate diagonalInterval univ := by
  intro y _
  obtain ⟨s, hs, he⟩ := exists_patchRadius (a := y ^ 2) (u := 0) (sq_nonneg y) (by norm_num)
  have hs0 : 0 ≤ s := by simpa using hs.1
  have hes : s = 2 * y ^ 2 * cutoff s := by
    have hh : s - 2 * y ^ 2 * cutoff s = 0 := by simpa [patchRadiusChange] using he
    linarith
  have hs1 : s < 1 / 2 := by
    by_contra! h
    rw [cutoff_outer h, mul_zero] at hes
    linarith
  let x := y * Real.sqrt (cutoff s)
  have hx2 : x ^ 2 = s / 2 := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt (cutoff_nonneg _)]
    linarith only [hes]
  have hx : x ∈ diagonalInterval := by
    change -(1 / 2 : ℝ) < x ∧ x < 1 / 2
    constructor <;> nlinarith only [hx2, hs1, sq_nonneg (x + 1 / 2), sq_nonneg (x - 1 / 2)]
  refine ⟨x, hx, ?_⟩
  have hc : 2 * x ^ 2 = s := by linarith only [hx2]
  have hd := Real.sqrt_pos.mpr (cutoff_diagonal_pos hx)
  rw [hc] at hd
  rw [diagonalCoordinate, hc]
  exact mul_div_cancel_right₀ y hd.ne'

/-- The diagonal rescaling preserves the order of both binding ends. -/
def diagonalOrderIso : ↥diagonalInterval ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (diagonalCoordinate ∘ Subtype.val)
    (fun x y h => strictMonoOn_diagonalCoordinate x.property y.property h)
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := surjOn_diagonalCoordinate (mem_univ y)
      exact ⟨⟨x, hx⟩, hxy⟩)

/-- The rescaling is a smooth coordinate on the whole open diagonal
interval containing the red region (BHPW l.458–487). -/
def diagonalHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun := diagonalCoordinate
  invFun y := (diagonalOrderIso.symm y).val
  source := diagonalInterval
  target := univ
  map_source' _ _ := trivial
  map_target' y _ := (diagonalOrderIso.symm y).property
  left_inv' x hx := congrArg Subtype.val (diagonalOrderIso.symm_apply_apply ⟨x, hx⟩)
  right_inv' y _ := diagonalOrderIso.apply_symm_apply y
  open_source := isOpen_Ioo
  open_target := isOpen_univ
  continuousOn_toFun := fun _ hx =>
    (contDiffAt_diagonalCoordinate hx).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    let : OrdConnected diagonalInterval := by unfold diagonalInterval; infer_instance
    exact (continuous_subtypeVal.comp diagonalOrderIso.toHomeomorph.symm.continuous).continuousOn

theorem contDiff_diagonalInverse : ContDiff ℝ ∞ diagonalHomeomorph.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hy : y ∈ diagonalHomeomorph.target := trivial
  have hx : diagonalHomeomorph.symm y ∈ diagonalInterval :=
    diagonalHomeomorph.map_target hy
  exact diagonalHomeomorph.contDiffAt_symm_deriv (deriv_diagonalCoordinate_pos hx).ne'
    hy ((contDiffAt_diagonalCoordinate hx).differentiableAt (by simp)).hasDerivAt
    (contDiffAt_diagonalCoordinate hx)

/-- Every point of the red region is in the domain of the smooth
diagonal coordinate (BHPW l.458–487). -/
theorem red_mem_diagonalInterval {z : DiskPlane × ℝ} (hz : z ∈ red) :
    z.1 0 ∈ diagonalInterval := by
  have h := red_radius hz
  rw [norm_sq_coordinates, ← hz.1.1] at h
  change -(1 / 2 : ℝ) < z.1 0 ∧ z.1 0 < 1 / 2
  constructor <;> nlinarith only [h, sq_nonneg (z.1 0 + 1 / 2), sq_nonneg (z.1 0 - 1 / 2)]

end ExoticS4.Movie.FoamZipModel
