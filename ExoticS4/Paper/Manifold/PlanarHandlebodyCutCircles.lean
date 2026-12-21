import ExoticS4.Paper.Manifold.PlanarHandlebodyCuts

/-!
# Circles meeting the product cutting disks

For X 1493–1496, the circle of radius `3/2` about each hole centre lies in
the interior of the planar region. At height zero it meets its own product
disk once and avoids every other product disk. These are actual geometric
circles; a free-basis or face-zero comparison is not inferred from incidence.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact'

/-- The circle of radius `3/2` around a specified hole (X 1493–1496). -/
def cutCirclePoint {g : ℕ} (i : Fin g) (u : Circle) : ℂ :=
  holeCenter i + (3 / 2 : ℝ) • (u : ℂ)

/-- The circular parameter has exactly the specified radius (X 1493–1496). -/
theorem cutCirclePoint_own_norm {g : ℕ} (i : Fin g) (u : Circle) :
    ‖cutCirclePoint i u - holeCenter i‖ = 3 / 2 := by
  simp only [cutCirclePoint, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]

private theorem holeCenter_dist {g : ℕ} (i j : Fin g) :
    ‖holeCenter i - holeCenter j‖ = |cutAbscissa i - cutAbscissa j| := by
  simp only [holeCenter, cutAbscissa, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- Each circle avoids every other hole (X 1493–1496). -/
theorem cutCirclePoint_other_norm {g : ℕ} {i j : Fin g} (hij : i ≠ j) (u : Circle) :
    3 / 2 ≤ ‖cutCirclePoint i u - holeCenter j‖ := by
  have ht : ‖holeCenter i - holeCenter j‖ ≤
      ‖cutCirclePoint i u - holeCenter i‖ + ‖cutCirclePoint i u - holeCenter j‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using
      dist_triangle (holeCenter i) (cutCirclePoint i u) (holeCenter j)
  nlinarith [cutAbscissa_separated hij, holeCenter_dist i j, cutCirclePoint_own_norm i u]

private theorem holeCenter_norm {g : ℕ} (i : Fin g) : ‖holeCenter i‖ = cutAbscissa i := by
  exact (Complex.norm_real (cutAbscissa i)).trans
    ((Real.norm_eq_abs _).trans (abs_of_pos (cutAbscissa_pos i)))

private theorem cutCirclePoint_inside {g : ℕ} (i : Fin g) (u : Circle) :
    ‖cutCirclePoint i u‖ < outerRadius g := by
  have ht : ‖cutCirclePoint i u‖ ≤
      ‖cutCirclePoint i u - holeCenter i‖ + ‖holeCenter i‖ := by
    simpa only [sub_add_cancel] using norm_add_le (cutCirclePoint i u - holeCenter i) (holeCenter i)
  linarith [cutCirclePoint_own_norm i u, holeCenter_norm i, cutAbscissa_bound i]

private theorem cutCirclePoint_distance {g : ℕ} (i j : Fin g) (u : Circle) :
    3 / 2 ≤ ‖cutCirclePoint i u - holeCenter j‖ := by
  by_cases hij : i = j
  · exact le_of_eq (by simpa only [← hij] using (cutCirclePoint_own_norm i u).symm)
  · exact cutCirclePoint_other_norm hij u

private theorem cutCirclePoint_mem_region {g : ℕ} (i : Fin g) (u : Circle) :
    cutCirclePoint i u ∈ Region g :=
  ⟨(cutCirclePoint_inside i u).le, fun j => by linarith [cutCirclePoint_distance i j u]⟩

private theorem cutCirclePoint_nonzero {g : ℕ} (i : Fin g) (u : Circle) :
    planar g (cutCirclePoint i u) ≠ 0 := by
  exact fun h => ((planar_zero_iff g _).mp h).elim (cutCirclePoint_inside i u).ne
    (fun ⟨j, hj⟩ => by linarith [cutCirclePoint_distance i j u])

/-- The circular representatives stay strictly inside the planar region
(X 1493–1496). -/
theorem cutCirclePoint_planar_pos {g : ℕ} (i : Fin g) (u : Circle) :
    0 < planar g (cutCirclePoint i u) :=
  lt_of_le_of_ne ((planar_nonneg g _).mpr (cutCirclePoint_mem_region i u))
    (cutCirclePoint_nonzero i u).symm

/-- The actual circle in the solid at vertical height zero (X 1493–1496). -/
def cutCircle {g : ℕ} (i : Fin g) (u : Circle) : Solid g :=
  ⟨(cutCirclePoint i u, 0), by
    simpa only [Solid, mem_ofPred_eq, equation, zero_pow (by decide : 2 ≠ 0), zero_sub,
      expNegInvGlue.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] using
        (neg_neg_of_pos (cutCirclePoint_planar_pos i u)).le⟩

/-- The circular representatives avoid the intrinsic boundary
(X 1493–1496). -/
theorem cutCircle_not_mem_boundary {g : ℕ} (i : Fin g) (u : Circle) :
    cutCircle i u ∉ (𝓡∂ (2 + 1)).boundary (Solid g) := by
  simpa only [mem_boundary_iff, cutCircle, equation, zero_pow (by decide : 2 ≠ 0),
    zero_sub, expNegInvGlue.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), neg_eq_zero] using
      cutCirclePoint_nonzero i u

private theorem cutCircle_ambient_smooth {g : ℕ} (i : Fin g) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℝ) ∞ (fun u : Circle => (cutCirclePoint i u, (0 : ℝ))) :=
  ((show ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun _ : Circle => holeCenter i) from
      contMDiff_const).add
    ((show ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun _ : Circle => (3 / 2 : ℝ)) from
        contMDiff_const).smul (contMDiff_coe_sphere (E := ℂ) (n := 1)))).prodMk_space
    contMDiff_const

/-- Each circular representative is smooth in the actual solid atlas
(X 1493–1496). -/
theorem cutCircle_smooth {g : ℕ} (i : Fin g) :
    ContMDiff (𝓡 1) (𝓡∂ (2 + 1)) ∞ (cutCircle i) :=
  contMDiffOn_univ.mp ((contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff
    (equation_regular g) (by simp [Module.finrank_prod]) (by simp)
    (equation_smooth g).contMDiff le_rfl).mp (cutCircle_ambient_smooth i).contMDiffOn)

private theorem cutCircle_injective {g : ℕ} (i : Fin g) : Injective (cutCircle i) := by
  exact fun _ _ h => Subtype.ext
    (smul_right_injective ℂ (by norm_num : (3 / 2 : ℝ) ≠ 0)
      (add_left_cancel (congrArg (fun x : Solid g => x.val.1) h)))

/-- Each circular representative is an actual closed embedded circle
(X 1493–1496). -/
theorem cutCircle_isClosedEmbedding {g : ℕ} (i : Fin g) :
    IsClosedEmbedding (cutCircle i) :=
  (cutCircle_smooth i).continuous.isClosedEmbedding (cutCircle_injective i)

private theorem cutCirclePoint_eq_cutPoint_index {g : ℕ} {i j : Fin g}
    {u : Circle} {s : unitInterval} (h : cutCirclePoint i u = cutPoint j s) : i = j := by
  by_contra hij
  have hre : cutAbscissa i + (3 / 2 : ℝ) * (u : ℂ).re = cutAbscissa j := by
    simpa only [cutCirclePoint, holeCenter, Complex.add_re, Complex.smul_re, smul_eq_mul,
      Complex.ofReal_re, cutAbscissa, cutPoint] using congrArg Complex.re h
  have hb : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)
  rcases le_abs.mp (cutAbscissa_separated hij) with ht | ht
  all_goals linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]

/-- The positive imaginary point in the circular parameter (X 1493–1496). -/
def cutCircleNorth : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private theorem cutCirclePoint_eq_own_cutPoint {g : ℕ} {i : Fin g}
    {u : Circle} {s : unitInterval} (h : cutCirclePoint i u = cutPoint i s) :
    u = cutCircleNorth := by
  have hre : (u : ℂ).re = 0 := by
    linarith [show cutAbscissa i + (3 / 2 : ℝ) * (u : ℂ).re = cutAbscissa i from by
      simpa only [cutCirclePoint, holeCenter, Complex.add_re, Complex.smul_re, smul_eq_mul,
        Complex.ofReal_re, cutAbscissa, cutPoint] using congrArg Complex.re h]
  have him : (3 / 2 : ℝ) * (u : ℂ).im = cutHeight i s := by
    simpa only [cutCirclePoint, holeCenter, Complex.add_im, Complex.smul_im, smul_eq_mul,
      Complex.ofReal_im, zero_add, cutPoint] using congrArg Complex.im h
  have hnorm : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← pow_two, Circle.norm_coe, one_pow] using
      (Complex.sq_norm (u : ℂ)).symm
  exact Subtype.ext (Complex.ext hre (by
    change (u : ℂ).im = 1
    nlinarith [(cutHeight_bounds i s).1]))

private theorem cutTop_gt_three_halves {g : ℕ} (i : Fin g) : 3 / 2 < cutTop i := by
  nlinarith [cutTop_sq i, cutAbscissa_pos i, cutAbscissa_bound i, one_lt_cutTop i]

/-- The unique arc parameter at which the circle meets its own product disk
(X 1493–1496). -/
def cutCircleCrossing {g : ℕ} (i : Fin g) : unitInterval :=
  ⟨(1 / 2 : ℝ) / (cutTop i - 1), by
    constructor
    · exact div_nonneg (by norm_num) (sub_pos.mpr (one_lt_cutTop i)).le
    · exact (div_le_one (sub_pos.mpr (one_lt_cutTop i))).mpr
        (by linarith [cutTop_gt_three_halves i])⟩

/-- The crossing parameter lies strictly inside the cut (X 1493–1496). -/
theorem cutCircleCrossing_interior {g : ℕ} (i : Fin g) :
    (cutCircleCrossing i : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by norm_num) (sub_pos.mpr (one_lt_cutTop i)),
    (div_lt_one (sub_pos.mpr (one_lt_cutTop i))).mpr (by linarith [cutTop_gt_three_halves i])⟩

private theorem cutHeight_crossing {g : ℕ} (i : Fin g) :
    cutHeight i (cutCircleCrossing i) = 3 / 2 := by
  simp only [cutHeight, cutCircleCrossing, mul_div_cancel₀ _ (sub_pos.mpr (one_lt_cutTop i)).ne']
  norm_num

/-- At its positive imaginary point the circle meets the interior of its
own disk, at the displayed parameters (X 1493–1496). -/
theorem cutCircle_crossing {g : ℕ} (i : Fin g) :
    cutCircle i cutCircleNorth =
      cutDisk i (cutCircleCrossing i, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) := by
  apply Subtype.ext
  simp [cutCircle, cutDisk_val, cutCirclePoint, cutCircleNorth, cutPoint, holeCenter,
    cutAbscissa, cutHeight_crossing, Complex.ext_iff]

/-- The circle meets exactly its own disk, exactly once in the circular
parameter (X 1493–1496). This does not assert a free-basis theorem. -/
theorem cutCircle_mem_cutDisk_iff {g : ℕ} (i j : Fin g) (u : Circle) :
    cutCircle i u ∈ range (cutDisk j) ↔ i = j ∧ u = cutCircleNorth := by
  constructor
  · rintro ⟨q, hq⟩
    have hpoint : cutCirclePoint i u = cutPoint j q.1 :=
      (congrArg (fun x : Solid g => x.val.1) hq).symm
    have hij := cutCirclePoint_eq_cutPoint_index hpoint
    exact ⟨hij, cutCirclePoint_eq_own_cutPoint (hij ▸ hpoint)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(cutCircleCrossing i, ⟨1 / 2, by norm_num, by norm_num⟩),
      (cutCircle_crossing i).symm⟩

end ExoticS4.KnotBar.PlanarHandlebody
