module

public import ExoticS4.Lib.Gl2.Blanchet.DiskPlacement
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# A smooth cup disk with a cylindrical boundary collar

The disk is parametrized by the closed unit disk in the plane. Its height
is `(1 + 3 * ‖x‖²) / 4`. A smooth radial rescaling makes the outer annulus
an exact vertical cylinder of radius `1/2`. This constructs a non-product
blue elementary surface rather than assigning a genus to an unspecified
embedded surface (BHPW Figure 1, l.458–487, l.597–620).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FoamCupModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped Manifold ContDiff

/-- The positive radial denominator for the cup parametrization
(BHPW l.597–620). -/
def radialDenominator (s : ℝ) : ℝ :=
  1 + Real.smoothTransition (4 * s - 1) * (4 * s - 1)

/-- The denominator stays positive even on the entire real axis,
so its square root defines a globally smooth scaling (BHPW l.597–620). -/
theorem one_le_radialDenominator (s : ℝ) : 1 ≤ radialDenominator s := by
  by_cases h : 4 * s - 1 ≤ 0
  · simp [radialDenominator, Real.smoothTransition.zero_of_nonpos h]
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (le_of_not_ge h))

/-- The radial denominator is smooth on the whole axis
(BHPW l.597–620). -/
theorem contDiff_radialDenominator : ContDiff ℝ ∞ radialDenominator := by
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Positive radial scaling of the smooth cup disk (BHPW l.597–620). -/
def radialScale (s : ℝ) : ℝ := (Real.sqrt (radialDenominator s))⁻¹

/-- The scaling is smooth, including at the center of the disk
(BHPW l.597–620). -/
theorem contDiff_radialScale : ContDiff ℝ ∞ radialScale := by
  exact (contDiff_radialDenominator.sqrt (fun s =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (one_le_radialDenominator s)).ne')).inv
      (fun s => (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        (one_le_radialDenominator s))).ne')

/-- The actual smooth extension of the cup disk to the whole plane
(BHPW l.597–620). -/
def parametrization (x : DiskPlane) : DiskPlane × ℝ :=
  (radialScale (‖x‖ ^ 2) • x, (1 + 3 * ‖x‖ ^ 2) / 4)

/-- Smoothness holds at the birth point as well as along the cylindrical
collar (BHPW l.597–620). -/
theorem contDiff_parametrization : ContDiff ℝ ∞ parametrization := by
  exact ((contDiff_radialScale.comp (contDiff_norm_sq ℝ)).smul contDiff_id).prodMk
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 4)

/-- A smooth left inverse uses the height to recover the original radius
before undoing the planar scaling (BHPW l.597–620). -/
def retract (z : DiskPlane × ℝ) : DiskPlane :=
  Real.sqrt (radialDenominator ((4 * z.2 - 1) / 3)) • z.1

/-- The left inverse is smooth on the entire ambient space
(BHPW l.597–620). -/
theorem contDiff_retract : ContDiff ℝ ∞ retract := by
  exact ((contDiff_radialDenominator.comp
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).div_const 3)).sqrt
      (fun z => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        (one_le_radialDenominator _)).ne')).smul contDiff_fst

/-- The parametrization has a global smooth left inverse
(BHPW l.597–620). -/
theorem leftInverse_retract : LeftInverse retract parametrization := by
  intro x
  simp only [retract, parametrization, radialScale, smul_smul,
    show (4 * ((1 + 3 * ‖x‖ ^ 2) / 4) - 1) / 3 = ‖x‖ ^ 2 by ring]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 1) (one_le_radialDenominator _))).ne', one_smul]

/-- The entire planar extension is a smooth embedding. In particular its
restriction to the closed unit disk is an embedded disk (BHPW l.597–620). -/
theorem isSmoothEmbedding_parametrization :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, DiskPlane)
      𝓘(ℝ, DiskPlane × ℝ) ∞ parametrization := by
  exact contDiff_parametrization.contMDiff.isSmoothEmbedding_of_leftInverse (by simp)
    (contDiff_retract.of_le (by simp)).contMDiff leftInverse_retract

/-- The radial denominator becomes exactly `4*s` on the outer annulus
(BHPW l.597–620). -/
theorem radialDenominator_outer {s : ℝ} (hs : 1 / 2 ≤ s) :
    radialDenominator s = 4 * s := by
  simp [radialDenominator, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * s - 1)]

/-- The outer annulus is rescaled to a circle of radius one half
(BHPW l.597–620). -/
theorem radialScale_outer {s : ℝ} (hs : 1 / 2 ≤ s) :
    radialScale s = (2 * Real.sqrt s)⁻¹ := by
  simp only [radialScale, radialDenominator_outer hs,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num : (0 : ℝ) ≤ 4)
      (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)]

/-- The disk source includes its entire circular boundary
(BHPW l.597–620). -/
abbrev Source := ↥webDisk

/-- Compactness includes the boundary of the source disk (BHPW l.597–620). -/
instance : CompactSpace Source :=
  isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall (0 : DiskPlane) 1)

/-- The embedded cup parametrization on its closed disk source
(BHPW l.597–620). -/
def diskParametrization (x : Source) : DiskPlane × ℝ := parametrization x

/-- The whole disk, including the boundary circle, is closed embedded
(BHPW l.597–620). -/
theorem isClosedEmbedding_diskParametrization : IsClosedEmbedding diskParametrization := by
  exact (contDiff_parametrization.continuous.comp continuous_subtypeVal).isClosedEmbedding
    (isSmoothEmbedding_parametrization.isEmbedding.injective.comp Subtype.val_injective)

/-- The actual cup surface in the thickened disk (BHPW l.597–620). -/
def cup : Set (DiskPlane × ℝ) := range diskParametrization

/-- The cup is compact, including its outgoing boundary
(BHPW l.597–620). -/
theorem isCompact_cup : IsCompact cup := by
  exact isCompact_range isClosedEmbedding_diskParametrization.continuous

/-- The rescaling never reverses radial orientation (BHPW l.597–620). -/
theorem radialScale_pos (s : ℝ) : 0 < radialScale s := by
  exact inv_pos.mpr (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (one_le_radialDenominator s)))

/-- The rescaling does not enlarge the source disk (BHPW l.597–620). -/
theorem radialScale_le_one (s : ℝ) : radialScale s ≤ 1 := by
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (one_le_radialDenominator s))

/-- Each point of the closed source disk has squared radius at most one
(BHPW l.597–620). -/
theorem source_norm_sq_le (x : Source) : ‖(x : DiskPlane)‖ ^ 2 ≤ 1 := by
  nlinarith [norm_nonneg (x : DiskPlane),
    show ‖(x : DiskPlane)‖ ≤ 1 from by simpa [webDisk] using x.property]

/-- The cup stays in the prescribed thickened disk, with its birth at
height one quarter (BHPW l.597–620). -/
theorem cup_subset : cup ⊆ DiskPlacement.cylinder webDisk (1 / 4) 1 := by
  rintro z ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [diskParametrization, parametrization, webDisk, Metric.mem_closedBall,
      dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (radialScale_pos _)] using
      (mul_le_mul_of_nonneg_right (radialScale_le_one (‖(x : DiskPlane)‖ ^ 2))
        (norm_nonneg (x : DiskPlane))).trans (by simpa [webDisk] using x.property)
  · change (1 + 3 * ‖(x : DiskPlane)‖ ^ 2) / 4 ∈ Icc (1 / 4 : ℝ) 1
    constructor <;> nlinarith [sq_nonneg ‖(x : DiskPlane)‖, source_norm_sq_le x]

/-- The fixed outgoing circle, with its actual planar position
(BHPW l.597–620). -/
def boundaryCircle : Set DiskPlane := Metric.sphere 0 (1 / 2)

/-- The spatial coordinate of every point in the outer annulus has
radius exactly one half (BHPW l.597–620). -/
theorem norm_parametrization_outer {x : DiskPlane} (hx : 1 / 2 ≤ ‖x‖ ^ 2) :
    ‖(parametrization x).1‖ = 1 / 2 := by
  rw [parametrization, norm_smul, Real.norm_eq_abs,
    abs_of_pos (radialScale_pos _), radialScale_outer hx, Real.sqrt_sq (norm_nonneg x)]
  field_simp [show ‖x‖ ≠ 0 by intro h; rw [h] at hx; norm_num at hx]

/-- On an outgoing height section, the squared source radius is fixed
by the height coordinate (BHPW l.597–620). -/
theorem norm_sq_of_height {x : Source} {t : ℝ}
    (ht : (diskParametrization x).2 = t) :
    ‖(x : DiskPlane)‖ ^ 2 = (4 * t - 1) / 3 := by
  change (1 + 3 * ‖(x : DiskPlane)‖ ^ 2) / 4 = t at ht
  linarith

/-- Every outgoing section in the upper product collar lies on the
specified boundary circle (BHPW l.597–620). -/
theorem sectionAt_cup_subset {t : ℝ} (ht : 5 / 8 ≤ t) :
    DiskPlacement.sectionAt cup t ⊆ boundaryCircle := by
  rintro y ⟨x, hxy⟩
  simp only [boundaryCircle, Metric.mem_sphere, dist_zero_right]
  exact (congrArg (fun z => ‖z.1‖) hxy).symm.trans
    (norm_parametrization_outer (x := (x : DiskPlane))
      (by linarith [norm_sq_of_height (congrArg Prod.snd hxy)]))

/-- The point of the source annulus over a chosen outgoing circle point
and height (BHPW l.597–620). -/
def collarSource (y : DiskPlane) (t : ℝ) : DiskPlane :=
  (2 * Real.sqrt ((4 * t - 1) / 3)) • y

/-- The source radius of this explicit collar parametrization
(BHPW l.597–620). -/
theorem norm_collarSource {y : DiskPlane} (hy : y ∈ boundaryCircle)
    (t : ℝ) :
    ‖collarSource y t‖ = Real.sqrt ((4 * t - 1) / 3) := by
  simp only [collarSource, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _)),
    show ‖y‖ = 1 / 2 from by simpa only [boundaryCircle, Metric.mem_sphere,
      dist_zero_right] using hy]
  ring

/-- The squared source radius is the affine function of height
specified by the cup parametrization (BHPW l.597–620). -/
theorem norm_sq_collarSource {y : DiskPlane} (hy : y ∈ boundaryCircle)
    {t : ℝ} (ht : 5 / 8 ≤ t) :
    ‖collarSource y t‖ ^ 2 = (4 * t - 1) / 3 := by
  rw [norm_collarSource hy, Real.sq_sqrt (by linarith)]

/-- Every outgoing collar point comes from the actual closed disk source
(BHPW l.597–620). -/
theorem collarSource_mem_webDisk {y : DiskPlane} (hy : y ∈ boundaryCircle)
    {t : ℝ} (ht : t ≤ 1) : collarSource y t ∈ webDisk := by
  simpa only [webDisk, Metric.mem_closedBall, dist_zero_right, norm_collarSource hy] using
    Real.sqrt_le_iff.mpr (And.intro (by norm_num : (0 : ℝ) ≤ 1) (by linarith))

/-- The outer annulus parametrizes every point of the product collar,
with exactly its prescribed height (BHPW l.597–620). -/
theorem parametrization_collarSource {y : DiskPlane} (hy : y ∈ boundaryCircle)
    {t : ℝ} (ht : 5 / 8 ≤ t) : parametrization (collarSource y t) = (y, t) := by
  apply Prod.ext
  · change radialScale (‖collarSource y t‖ ^ 2) • collarSource y t = y
    rw [norm_sq_collarSource hy ht,
      radialScale_outer (by linarith : (1 / 2 : ℝ) ≤ (4 * t - 1) / 3),
      collarSource, smul_smul]
    rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (4 * t - 1) / 3)).ne'), one_smul]
  · change (1 + 3 * ‖collarSource y t‖ ^ 2) / 4 = t
    linarith [norm_sq_collarSource hy ht]

/-- The outgoing collar sections are the whole prescribed circle,
including both endpoints of the collar interval (BHPW l.597–620). -/
theorem sectionAt_cup {t : ℝ} (ht : t ∈ Icc (5 / 8 : ℝ) 1) :
    DiskPlacement.sectionAt cup t = boundaryCircle := by
  exact Set.Subset.antisymm (sectionAt_cup_subset ht.1) (fun y hy =>
    ⟨⟨collarSource y t, collarSource_mem_webDisk hy ht.2⟩,
      parametrization_collarSource hy ht.1⟩)

/-- All incoming sections near the bottom are empty
(BHPW l.597–620). -/
theorem sectionAt_cup_empty {t : ℝ} (ht : t < 1 / 4) :
    DiskPlacement.sectionAt cup t = ∅ := by
  exact Set.eq_empty_iff_forall_notMem.mpr (fun y hy =>
    (not_le_of_gt ht) (cup_subset hy).2.1)

/-- The constructed cup has the specified empty source and circle target
with a common positive product-collar width (BHPW l.597–620). -/
theorem hasProductEnds_cup :
    DiskPlacement.HasProductEnds cup ∅ boundaryCircle (1 / 8) := by
  exact ⟨by norm_num, fun t ht => sectionAt_cup_empty (by linarith [ht.2]),
    fun t ht => sectionAt_cup ⟨by linarith [ht.1], ht.2⟩⟩

/-- The full cup extension stays a fixed distance from the side of the
disk. This excludes all unintended side boundary (BHPW l.597–620). -/
theorem norm_parametrization_le (x : DiskPlane) : ‖(parametrization x).1‖ ≤ 3 / 4 := by
  by_cases hx : 1 / 2 ≤ ‖x‖ ^ 2
  · rw [norm_parametrization_outer hx]
    norm_num
  · simpa only [parametrization, norm_smul, Real.norm_eq_abs,
      abs_of_pos (radialScale_pos _)] using
      (mul_le_mul_of_nonneg_right (radialScale_le_one (‖x‖ ^ 2))
        (norm_nonneg x)).trans (by nlinarith [norm_nonneg x])

/-- The differential of the cup height is the positive definite radial
linear form. The collar changes only spatial coordinates
(BHPW l.597–620). -/
theorem hasFDerivAt_height (x : DiskPlane) :
    HasFDerivAt (fun y => (parametrization y).2) ((3 / 2 : ℝ) • innerSL ℝ x) x := by
  have h : HasFDerivAt (fun y : DiskPlane => 1 / 4 + (3 / 4 : ℝ) * ‖y‖ ^ 2)
      ((3 / 4 : ℝ) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (3 / 4 : ℝ)).const_add (1 / 4)
  have heq : (fun y : DiskPlane => (parametrization y).2) =
      (fun y => 1 / 4 + (3 / 4 : ℝ) * ‖y‖ ^ 2) := by
    funext y
    dsimp only [parametrization]
    ring
  simpa only [← heq, two_smul, smul_add, ← add_smul,
    show (3 / 4 : ℝ) + 3 / 4 = 3 / 2 by norm_num] using h

/-- The only critical point of the height on the smooth cup extension
is its central birth point (BHPW l.597–620). -/
theorem height_critical_iff (x : DiskPlane) :
    fderiv ℝ (fun y => (parametrization y).2) x = 0 ↔ x = 0 := by
  rw [(hasFDerivAt_height x).fderiv]
  constructor
  · intro h
    have heval := congrArg (fun f : DiskPlane →L[ℝ] ℝ => f x) h
    simp only [smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, zero_apply, smul_eq_mul] at heval
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  · rintro rfl
    simp

end ExoticS4.Movie.FoamCupModel
