module

public import ExoticS4.Lib.Movie.FoamZipBinding
public import ExoticS4.Lib.Movie.FoamZipCutCoordinates

/-!
# The red zip disk and its binding

In the diagonal plane the red region has parabolic boundary and a
straight outgoing edge after rescaling the spatial coordinate. A closed
triangle parametrizes this entire region, with two edges on the binding
and its remaining edge on the outgoing red interval (BHPW l.458–487,
597–627, 1555–1563).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology
open scoped ContDiff Manifold

/-- Positive height-dependent factor in the diagonal coordinate
(BHPW l.458–487, 597–620). -/
def redScale (t : ℝ) : ℝ := Real.sqrt (2 * FoamCupModel.radialScale ((4 * t - 2) ^ 2))

theorem redScale_pos (t : ℝ) : 0 < redScale t :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (FoamCupModel.radialScale_pos _))

theorem redScale_sq (t : ℝ) : redScale t ^ 2 = 2 * FoamCupModel.radialScale ((4 * t - 2) ^ 2) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (FoamCupModel.radialScale_pos _).le)

theorem contDiff_redScale : ContDiff ℝ ∞ redScale := by
  apply (contDiff_const.mul (FoamCupModel.contDiff_radialScale.comp
    (show ContDiff ℝ ∞ (fun t : ℝ => (4 * t - 2) ^ 2) by fun_prop))).sqrt
  exact fun t => (mul_pos (by norm_num : (0 : ℝ) < 2) (FoamCupModel.radialScale_pos _)).ne'

/-- The corresponding point of the diagonal plane in the original
spatial and chronological coordinates (BHPW l.458–487). -/
def redPoint (u t : ℝ) : DiskPlane × ℝ :=
  (diagonalPoint (diagonalHomeomorph.symm (u * redScale t)), t)

/-- The signed coordinate complementary to height in the diagonal
plane (BHPW l.458–487). -/
def redCoordinate (z : DiskPlane × ℝ) : ℝ :=
  diagonalCoordinate (z.1 0) / redScale z.2

theorem contDiff_redPoint : ContDiff ℝ ∞ (fun q : ℝ × ℝ => redPoint q.1 q.2) := by
  exact (contDiff_diagonalPoint.comp (contDiff_diagonalInverse.comp
    (contDiff_fst.mul (contDiff_redScale.comp contDiff_snd)))).prodMk contDiff_snd

theorem contDiffAt_redCoordinate {z : DiskPlane × ℝ} (hz : z.1 0 ∈ diagonalInterval) :
    ContDiffAt ℝ ∞ redCoordinate z := by
  exact ((contDiffAt_diagonalCoordinate hz).comp z
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).contDiffAt)).div
    (contDiff_redScale.contDiffAt.comp z contDiff_snd.contDiffAt) (redScale_pos z.2).ne'

theorem redPoint_mem_diagonalInterval (u t : ℝ) : (redPoint u t).1 0 ∈ diagonalInterval := by
  have h : diagonalHomeomorph.symm (u * redScale t) ∈ diagonalInterval :=
    diagonalHomeomorph.map_target (x := u * redScale t) trivial
  simpa only [redPoint, diagonalPoint_apply] using h

@[simp]
theorem redCoordinate_redPoint (u t : ℝ) : redCoordinate (redPoint u t) = u := by
  simp only [redCoordinate, redPoint, diagonalPoint_apply]
  have h : diagonalCoordinate (diagonalHomeomorph.symm (u * redScale t)) = u * redScale t :=
    diagonalHomeomorph.right_inv trivial
  rw [h, mul_div_cancel_right₀ _ (redScale_pos t).ne']

theorem redPoint_redCoordinate {z : DiskPlane × ℝ} (hd : z.1 0 = z.1 1)
    (hz : z.1 0 ∈ diagonalInterval) : redPoint (redCoordinate z) z.2 = z := by
  simp only [redPoint, redCoordinate, div_mul_cancel₀ _ (redScale_pos z.2).ne']
  have hh : diagonalHomeomorph.symm (diagonalCoordinate (z.1 0)) = z.1 0 :=
    diagonalHomeomorph.left_inv hz
  rw [hh, diagonalPoint_eq hd]

private theorem redPoint_disk (u t : ℝ) : (redPoint u t).1 ∈ webDisk := by
  have hx := redPoint_mem_diagonalInterval u t
  change -(1 / 2 : ℝ) < (redPoint u t).1 0 ∧ (redPoint u t).1 0 < 1 / 2 at hx
  have hs : ‖(redPoint u t).1‖ ^ 2 < 1 / 2 := by
    rw [redPoint, norm_sq_diagonalPoint]
    have hn := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
    simp only [redPoint, diagonalPoint_apply] at hn
    nlinarith only [hn]
  have hn := norm_nonneg (redPoint u t).1
  simpa only [webDisk, Metric.mem_closedBall, dist_zero_right] using
    (show ‖(redPoint u t).1‖ ≤ 1 by nlinarith)

/-- The rescaled defining equation, with a positive factor, gives the
same boundary and inequality (BHPW l.458–487). -/
theorem equation_redPoint (u t : ℝ) :
    equation (redPoint u t) =
      (u ^ 2 - (2 * t - 1)) *
        (2 * FoamCupModel.radialScale ((4 * t - 2) ^ 2) * cutoff (‖(redPoint u t).1‖ ^ 2)) := by
  let x := diagonalHomeomorph.symm (u * redScale t)
  have hx : x ∈ diagonalInterval := diagonalHomeomorph.map_target trivial
  have h : diagonalCoordinate x = u * redScale t := diagonalHomeomorph.right_inv trivial
  have he : x ^ 2 =
      u ^ 2 * (2 * FoamCupModel.radialScale ((4 * t - 2) ^ 2) * cutoff (2 * x ^ 2)) := by
    have he' := congrArg (fun y : ℝ => y ^ 2) h
    simp only [diagonalCoordinate_sq, mul_pow, redScale_sq] at he'
    rw [div_eq_iff (cutoff_diagonal_pos hx).ne'] at he'
    linear_combination he'
  change _ = (u ^ 2 - (2 * t - 1)) *
    (2 * FoamCupModel.radialScale ((4 * t - 2) ^ 2) * cutoff (‖diagonalPoint x‖ ^ 2))
  simp only [equation, redPoint, ← show x = diagonalHomeomorph.symm (u * redScale t) from rfl,
    diagonalPoint_apply, norm_sq_diagonalPoint, timeCoefficient]
  linear_combination he

private theorem redPoint_factor_pos (u t : ℝ) :
    0 < 2 * FoamCupModel.radialScale ((4 * t - 2) ^ 2) * cutoff (‖(redPoint u t).1‖ ^ 2) := by
  rw [redPoint, norm_sq_diagonalPoint]
  have hx := redPoint_mem_diagonalInterval u t
  simp only [redPoint, diagonalPoint_apply] at hx
  exact mul_pos (mul_pos (by norm_num) (FoamCupModel.radialScale_pos _)) (cutoff_diagonal_pos hx)

/-- The red region is precisely the closed parabolic segment in these
coordinates (BHPW l.458–487, 597–620). -/
theorem redPoint_mem_red_iff (u t : ℝ) :
    redPoint u t ∈ red ↔ u ^ 2 ≤ 2 * t - 1 ∧ t ≤ 1 := by
  have hq : equation (redPoint u t) ≤ 0 ↔ u ^ 2 ≤ 2 * t - 1 := by
    rw [equation_redPoint]
    exact ⟨fun h => sub_nonpos.mp (nonpos_of_mul_nonpos_left h (redPoint_factor_pos u t)),
      fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (redPoint_factor_pos u t).le⟩
  constructor
  · exact fun h => ⟨hq.mp (sub_nonpos.mpr h.1.2), h.2.2.2⟩
  · rintro ⟨hu, ht⟩
    exact ⟨⟨rfl, sub_nonpos.mp (hq.mpr hu)⟩, redPoint_disk u t,
      show 1 / 2 ≤ t by linarith only [hu, sq_nonneg u], ht⟩

/-- The full binding is the parabolic boundary of the red region
(BHPW Figure 1, l.458–487). -/
theorem redPoint_mem_binding_iff (u t : ℝ) :
    redPoint u t ∈ binding ↔ u ^ 2 = 2 * t - 1 ∧ t ≤ 1 := by
  have hq : equation (redPoint u t) = 0 ↔ u ^ 2 = 2 * t - 1 := by
    rw [equation_redPoint, mul_eq_zero, or_iff_left (redPoint_factor_pos u t).ne', sub_eq_zero]
  constructor
  · exact fun h => ⟨hq.mp h.1.1, h.1.2.2.2⟩
  · rintro ⟨hu, ht⟩
    exact ⟨⟨hq.mpr hu, redPoint_disk u t,
      show 0 ≤ t by linarith only [hu, sq_nonneg u], ht⟩, rfl⟩

/-- The parabola gives a smooth extension of the binding parameter
through its unique minimum in height (BHPW Figure 1, l.458–487). -/
def bindingPoint (u : ℝ) : DiskPlane × ℝ := redPoint u ((1 + u ^ 2) / 2)

theorem contDiff_bindingPoint : ContDiff ℝ ∞ bindingPoint :=
  contDiff_redPoint.comp (contDiff_id.prodMk (by fun_prop))

theorem leftInverse_bindingPoint : LeftInverse redCoordinate bindingPoint :=
  fun u => redCoordinate_redPoint u _

/-- The binding parametrization embeds a smooth interval, including
both endpoints and the point at the saddle height (BHPW l.458–487). -/
theorem isSmoothEmbedding_bindingPoint :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, DiskPlane × ℝ) ∞ bindingPoint := by
  have hg (u : ℝ) := contDiffAt_redCoordinate (redPoint_mem_diagonalInterval u ((1 + u ^ 2) / 2))
  refine ⟨contDiff_bindingPoint.contMDiff.isImmersion_of_leftInverse (by simp)
    (fun u => (hg u).contMDiffAt.mdifferentiableAt (by simp)) leftInverse_bindingPoint, ?_⟩
  let f (u : ℝ) : ↥(range bindingPoint) := ⟨bindingPoint u, mem_range_self u⟩
  have h : Continuous (fun z : ↥(range bindingPoint) => redCoordinate z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨u, hu⟩ := z.property
    have hz : ContinuousAt redCoordinate z.val := hu ▸ (hg u).continuousAt
    exact hz.comp continuous_subtypeVal.continuousAt
  have hf : IsEmbedding f := IsEmbedding.of_leftInverse
    (show LeftInverse (fun z : ↥(range bindingPoint) => redCoordinate z.val) f
      from leftInverse_bindingPoint)
    h (contDiff_bindingPoint.continuous.subtype_mk _)
  exact IsEmbedding.subtypeVal.comp hf

/-- The full closed binding is covered by the original signed interval
parameter (BHPW l.458–487, 1555–1563). -/
theorem image_bindingPoint : bindingPoint '' Icc (-1) 1 = binding := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨u, hu, rfl⟩
    rw [bindingPoint, redPoint_mem_binding_iff]
    have h := mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1 + u by linarith only [hu.1])
    exact ⟨by ring, by nlinarith only [h]⟩
  · intro z hz
    have hr : z ∈ red := (show z ∈ red ∩ saddle from red_inter_saddle.symm ▸ hz).1
    have he := redPoint_redCoordinate hz.2 (red_mem_diagonalInterval hr)
    obtain ⟨hu, ht⟩ := (redPoint_mem_binding_iff _ _).mp (he.symm ▸ hz)
    have hsq : redCoordinate z ^ 2 ≤ 1 := by linarith only [hu, ht]
    refine ⟨redCoordinate z, abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsq), ?_⟩
    rw [bindingPoint, show (1 + redCoordinate z ^ 2) / 2 = z.2 by linarith only [hu], he]

/-- The closed triangle covers the parabolic segment by taking its sum
coordinate to the square root of the height (BHPW l.458–487). -/
def redTrianglePoint (q : ℝ × ℝ) : DiskPlane × ℝ :=
  redPoint (q.1 - q.2) ((1 + (q.1 + q.2) ^ 2) / 2)

theorem continuous_redTrianglePoint : Continuous redTrianglePoint :=
  contDiff_redPoint.continuous.comp (by fun_prop :
    Continuous (fun q : ℝ × ℝ => (q.1 - q.2, (1 + (q.1 + q.2) ^ 2) / 2)))

theorem redTrianglePoint_mem {q : ℝ × ℝ} (hq : q ∈ patchTriangle) :
    redTrianglePoint q ∈ red := by
  rw [redTrianglePoint, redPoint_mem_red_iff]
  constructor
  · nlinarith only [mul_nonneg hq.1 hq.2.1]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hq.2.2)
      (show 0 ≤ 1 + (q.1 + q.2) by linarith only [hq.1, hq.2.1])]

/-- The two radial edges cover the parabolic binding, including their
common vertex (BHPW l.458–487). -/
theorem redTrianglePoint_binding_iff {q : ℝ × ℝ} (hq : q ∈ patchTriangle) :
    redTrianglePoint q ∈ binding ↔ q.1 = 0 ∨ q.2 = 0 := by
  have ht := ((redPoint_mem_red_iff _ _).mp (redTrianglePoint_mem hq)).2
  rw [redTrianglePoint, redPoint_mem_binding_iff, and_iff_left ht]
  have h : (q.1 - q.2) ^ 2 = 2 * ((1 + (q.1 + q.2) ^ 2) / 2) - 1 ↔ q.1 * q.2 = 0 := by
    constructor <;> intro he <;> nlinarith only [he]
  rw [h, mul_eq_zero]

/-- The edge opposite the origin is exactly at the outgoing level
(BHPW l.597–620, 1555–1563). -/
theorem redTrianglePoint_top_iff {q : ℝ × ℝ} (hq : q ∈ patchTriangle) :
    (redTrianglePoint q).2 = 1 ↔ q.1 + q.2 = 1 := by
  change (1 + (q.1 + q.2) ^ 2) / 2 = 1 ↔ _
  constructor
  · intro ht
    have hsq : (q.1 + q.2) ^ 2 = 1 := by linarith only [ht]
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · linarith only [h, hq.1, hq.2.1]
  · intro h
    rw [h]
    norm_num

theorem injOn_redTrianglePoint : InjOn redTrianglePoint patchTriangle := by
  intro q hq r hr he
  have hu := congrArg redCoordinate he
  simp only [redTrianglePoint, redCoordinate_redPoint] at hu
  have ht := congrArg Prod.snd he
  change (1 + (q.1 + q.2) ^ 2) / 2 = (1 + (r.1 + r.2) ^ 2) / 2 at ht
  have hs : q.1 + q.2 = r.1 + r.2 := by
    apply (sq_eq_sq₀ (add_nonneg hq.1 hq.2.1) (add_nonneg hr.1 hr.2.1)).mp
    linarith only [ht]
  exact Prod.ext (by linarith only [hs, hu]) (by linarith only [hs, hu])

theorem surjOn_redTrianglePoint : SurjOn redTrianglePoint patchTriangle red := by
  intro z hz
  have he := redPoint_redCoordinate hz.1.1 (red_mem_diagonalInterval hz)
  obtain ⟨hu, ht⟩ := (redPoint_mem_red_iff _ _).mp (he.symm ▸ hz)
  let v := Real.sqrt (2 * z.2 - 1)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = 2 * z.2 - 1 := Real.sq_sqrt ((sq_nonneg _).trans hu)
  have hu' : |redCoordinate z| ≤ v := by
    apply (sq_le_sq₀ (abs_nonneg _) hv0).mp
    simpa only [sq_abs, hv2] using hu
  have hv1 : v ≤ 1 := by nlinarith only [hv0, hv2, ht, sq_nonneg (v - 1)]
  let q := ((v + redCoordinate z) / 2, (v - redCoordinate z) / 2)
  have hs : q.1 + q.2 = v := by dsimp [q]; ring
  have hd : q.1 - q.2 = redCoordinate z := by dsimp [q]; ring
  refine ⟨q, ⟨?_, ?_, hs ▸ hv1⟩, ?_⟩
  · dsimp only [q]
    linarith only [(abs_le.mp hu').1]
  · dsimp only [q]
    linarith only [(abs_le.mp hu').2]
  · rw [redTrianglePoint, hs, hd, show (1 + v ^ 2) / 2 = z.2 by linarith only [hv2], he]

/-- The complete red cut facet is a closed triangle, with its prescribed
binding and outgoing edge (BHPW l.458–487, 597–620). -/
def redTriangleHomeomorph : ↥patchTriangle ≃ₜ ↥red :=
  letI : CompactSpace ↥patchRectangle :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  letI : CompactSpace ↥patchTriangle :=
    rectangleTriangleHomeomorph.compactSpace
  let f (q : ↥patchTriangle) : ↥red := ⟨redTrianglePoint q, redTrianglePoint_mem q.property⟩
  let hc : Continuous f := (continuous_redTrianglePoint.comp continuous_subtypeVal).subtype_mk _
  hc.isClosedEmbedding (fun _ _ h => Subtype.ext (injOn_redTrianglePoint
    (Subtype.property _) (Subtype.property _) (congrArg Subtype.val h)))
    |>.isEmbedding.toHomeomorphOfSurjective (fun z => by
      obtain ⟨q, hq, h⟩ := surjOn_redTrianglePoint z.property
      exact ⟨⟨q, hq⟩, Subtype.ext h⟩)

/-- The whole red facet is parametrized by the standard closed disk
(BHPW Figure 1, l.458–487). -/
def redDiskHomeomorph : FoamCupModel.Source ≃ₜ ↥red :=
  diskRectangleHomeomorph.trans (rectangleTriangleHomeomorph.trans redTriangleHomeomorph)

/-- The standard disk parametrization in the actual ambient space
(BHPW l.458–487). -/
def redDisk (p : FoamCupModel.Source) : DiskPlane × ℝ :=
  (redDiskHomeomorph p).val

theorem range_redDisk : range redDisk = red :=
  (redDiskHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe

theorem isClosedEmbedding_redDisk : IsClosedEmbedding redDisk :=
  isCompact_red.isClosed.isClosedEmbedding_subtypeVal.comp redDiskHomeomorph.isClosedEmbedding

end ExoticS4.Movie.FoamZipModel
