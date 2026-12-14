module

public import ExoticS4.Lib.Gl2.Blanchet.MatchingChord
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial modifications of the matching chords

For the fixed disk webs in BHPW l.597–620 and F l.1213–1219, the
coefficients of a chord can be modified smoothly near its endpoints.
The modification agrees with inward radii near the boundary.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

namespace RadialChord

/-- A smooth nonnegative modification of the positive coordinate, equal
to the original coordinate past depth `2 * δ` (BHPW l.597–620). -/
def coefficient (δ t : ℝ) : ℝ := t * Real.smoothTransition (t / δ - 1)

/-- The coefficient vanishes on the initial interval (BHPW l.597–620). -/
theorem coefficient_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    coefficient δ t = 0 := by
  exact mul_eq_zero_of_right t (Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hδ).mpr ht)))

/-- Past the transition interval the coefficient is exactly linear
(BHPW l.597–620). -/
theorem coefficient_eq {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) :
    coefficient δ t = t := by
  simpa only [coefficient, mul_one] using congrArg (t * ·)
    (Real.smoothTransition.one_of_one_le (by
      exact (le_sub_iff_add_le).mpr ((le_div_iff₀ hδ).mpr (by linarith))))

/-- Nonnegative coordinates stay nonnegative (BHPW l.597–620). -/
theorem coefficient_nonneg {δ t : ℝ} (ht : 0 ≤ t) : 0 ≤ coefficient δ t := by
  exact mul_nonneg ht (Real.smoothTransition.nonneg _)

/-- The modification decreases nonnegative coordinates (BHPW l.597–620). -/
theorem coefficient_le {δ t : ℝ} (ht : 0 ≤ t) : coefficient δ t ≤ t := by
  exact mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)

/-- The coefficient is smooth on the whole parameter line for every
fixed width (BHPW l.597–620). -/
theorem contDiff_coefficient (δ : ℝ) : ContDiff ℝ ∞ (coefficient δ) := by
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const δ).sub contDiff_const))

/-- The actual radial modification of the chord between `x` and `y`
(BHPW l.597–620; F l.1213–1219). -/
def curve (δ : ℝ) (x y : DiskPlane) (t : ℝ) : DiskPlane :=
  coefficient δ (1 - t) • x + coefficient δ t • y

/-- The modified curve is smooth before restriction to the compact
interval, including at both ends (BHPW l.597–620). -/
theorem contDiff_curve (δ : ℝ) (x y : DiskPlane) : ContDiff ℝ ∞ (curve δ x y) := by
  exact (((contDiff_coefficient δ).comp (contDiff_const.sub contDiff_id)).smul
    contDiff_const).add ((contDiff_coefficient δ).smul contDiff_const)

/-- Near the first endpoint the whole curve is the prescribed inward
radius, with no tangential component (BHPW l.597–620). -/
theorem curve_initial {δ t : ℝ} (hδ : 0 < δ) (hδ1 : 3 * δ ≤ 1)
    (ht : t ≤ δ) (x y : DiskPlane) : curve δ x y t = radialPoint x t := by
  simp only [curve, coefficient_zero hδ ht,
    coefficient_eq hδ (show 2 * δ ≤ 1 - t by linarith), zero_smul, add_zero, radialPoint]

/-- The terminal curve is the inward radius at the other endpoint
(BHPW l.597–620). -/
theorem curve_final {δ t : ℝ} (hδ : 0 < δ) (hδ1 : 3 * δ ≤ 1)
    (ht : 1 - δ ≤ t) (x y : DiskPlane) : curve δ x y t = radialPoint y (1 - t) := by
  simp only [curve, coefficient_zero hδ (show 1 - t ≤ δ by linarith),
    coefficient_eq hδ (show 2 * δ ≤ t by linarith), zero_smul, zero_add,
    radialPoint, sub_sub_cancel]

/-- Away from the two endpoint intervals the modified chord agrees
exactly with the original chord (BHPW l.597–620). -/
theorem curve_middle {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t)
    (ht1 : t ≤ 1 - 2 * δ) (x y : DiskPlane) :
    curve δ x y t = MatchingChord.segmentPoint x y t := by
  simp only [curve, coefficient_eq hδ ht,
    coefficient_eq hδ (show 2 * δ ≤ 1 - t by linarith), MatchingChord.segmentPoint]

/-- The transition strictly decreases a positive coordinate before
its linear region (BHPW l.597–620). -/
theorem coefficient_lt {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (htδ : t < 2 * δ) :
    coefficient δ t < t := by
  exact mul_lt_of_lt_one_right ht (Real.smoothTransition.lt_one_of_lt_one
    ((sub_lt_iff_lt_add).mpr ((div_lt_iff₀ hδ).mpr (by linarith))))

/-- A uniform estimate for the change of a nonnegative coordinate
(BHPW l.597–620). -/
theorem coefficient_error {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    |coefficient δ t - t| ≤ 2 * δ := by
  by_cases h : 2 * δ ≤ t
  · simp only [coefficient_eq hδ h, sub_self, abs_zero,
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr (coefficient_le ht))]
    linarith [coefficient_nonneg (δ := δ) ht]

/-- The modified curve never exceeds the sum of its nonnegative
coordinates when its endpoints are unit vectors (BHPW l.597–620). -/
theorem norm_curve_le {δ t : ℝ} {x y : DiskPlane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖curve δ x y t‖ ≤ coefficient δ (1 - t) + coefficient δ t := by
  simpa only [curve, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (coefficient_nonneg (sub_nonneg.mpr ht1)),
    abs_of_nonneg (coefficient_nonneg ht), hx, hy, mul_one] using
    norm_add_le (coefficient δ (1 - t) • x) (coefficient δ t • y)

/-- The actual modified chord stays uniformly close to the original
chord, simultaneously at all compact parameter values (BHPW l.597–620). -/
theorem norm_curve_sub_segment_le {δ : ℝ} (hδ : 0 < δ) {x y : DiskPlane}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : unitInterval) :
    ‖curve δ x y t - MatchingChord.segmentPoint x y t‖ ≤ 4 * δ := by
  have he : curve δ x y t - MatchingChord.segmentPoint x y t =
      (coefficient δ (1 - (t : ℝ)) - (1 - (t : ℝ))) • x +
        (coefficient δ t - (t : ℝ)) • y := by
    simp only [curve, MatchingChord.segmentPoint, sub_smul]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by
    simp only [norm_smul, Real.norm_eq_abs, hx, hy, mul_one]
    linarith [coefficient_error hδ (sub_nonneg.mpr t.property.2),
      coefficient_error hδ t.property.1])

/-- Coordinates for the modified chord in its two endpoint vectors
(BHPW l.597–620). -/
def coordinates (δ t : ℝ) : ℝ × ℝ := (coefficient δ (1 - t), coefficient δ t)

/-- A global smooth change of coordinates extending the initial graph
of the modified chord (BHPW l.597–620). -/
def initialGraph (δ : ℝ) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := fun z => (1 - z.1, z.2 + coefficient δ z.1)
  invFun := fun z => (1 - z.1, z.2 - coefficient δ (1 - z.1))
  left_inv := fun z => by simp
  right_inv := fun z => by simp
  contMDiff_toFun := ((contDiff_const.sub contDiff_fst).prodMk
    (contDiff_snd.add ((contDiff_coefficient δ).comp contDiff_fst))).contMDiff
  contMDiff_invFun := ((contDiff_const.sub contDiff_fst).prodMk
    (contDiff_snd.sub ((contDiff_coefficient δ).comp
      (contDiff_const.sub contDiff_fst)))).contMDiff

/-- A global smooth change of coordinates extending the terminal graph
of the modified chord (BHPW l.597–620). -/
def finalGraph (δ : ℝ) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := fun z => (z.2 + coefficient δ (1 - z.1), z.1)
  invFun := fun z => (z.2, z.1 - coefficient δ (1 - z.2))
  left_inv := fun z => by simp
  right_inv := fun z => by simp
  contMDiff_toFun := ((contDiff_snd.add ((contDiff_coefficient δ).comp
    (contDiff_const.sub contDiff_fst))).prodMk contDiff_fst).contMDiff
  contMDiff_invFun := (contDiff_snd.prodMk (contDiff_fst.sub
    ((contDiff_coefficient δ).comp (contDiff_const.sub contDiff_snd)))).contMDiff

/-- Distinct compact parameter values have distinct modified coordinates
for every sufficiently short endpoint modification (BHPW l.597–620). -/
theorem injective_coordinates {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1) :
    Injective (fun t : unitInterval => coordinates δ t) := by
  suffices h : ∀ s t : unitInterval, s < t → coordinates δ s ≠ coordinates δ t from
    fun s t hst => le_antisymm
      (le_of_not_gt (fun hts => h t s hts hst.symm))
      (le_of_not_gt (fun hst' => h s t hst' hst))
  intro s t hst he
  by_cases hs : 2 * δ ≤ 1 - (s : ℝ)
  · have hc : 1 - (s : ℝ) = coefficient δ (1 - (t : ℝ)) := by
      simpa only [coordinates, coefficient_eq hδ hs] using congrArg Prod.fst he
    linarith [coefficient_le (δ := δ) (sub_nonneg.mpr t.property.2),
      (show (s : ℝ) < t from hst)]
  · have hc : (s : ℝ) = (t : ℝ) := by
      simpa only [coordinates,
        coefficient_eq hδ (show 2 * δ ≤ (s : ℝ) by linarith),
        coefficient_eq hδ (show 2 * δ ≤ (t : ℝ) by exact le_trans (by linarith) hst.le)] using
          congrArg Prod.snd he
    linarith [coefficient_le (δ := δ) (sub_nonneg.mpr t.property.2),
      (show (s : ℝ) < t from hst)]

/-- The compact modified coordinate curve is a smooth immersion also
through its boundary endpoints (BHPW l.597–620). -/
theorem isImmersion_coordinates {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1) :
    Manifold.IsImmersion (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun t : unitInterval => coordinates δ t) := by
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr (fun t => ?_)
  by_cases ht : (t : ℝ) < 1 - 2 * δ
  · refine ((TauCeti.isSmoothEmbedding_diffeomorph_comp
      (MatchingChord.isSmoothEmbedding_intervalAxis ℝ)
      (initialGraph δ)).isImmersion.isImmersionAt t).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht] with s hs
    change (1 - (s : ℝ), 0 + coefficient δ s) =
      (coefficient δ (1 - (s : ℝ)), coefficient δ s)
    simp only [zero_add, coefficient_eq hδ (show 2 * δ ≤ 1 - (s : ℝ) by linarith)]
  · refine ((TauCeti.isSmoothEmbedding_diffeomorph_comp
      (MatchingChord.isSmoothEmbedding_intervalAxis ℝ)
      (finalGraph δ)).isImmersion.isImmersionAt t).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_subtypeVal).mem_nhds
      (show 2 * δ < (t : ℝ) by linarith)] with s hs
    change (0 + coefficient δ (1 - (s : ℝ)), (s : ℝ)) =
      (coefficient δ (1 - (s : ℝ)), coefficient δ s)
    simp only [zero_add, coefficient_eq hδ hs.le]

/-- The modified compact coordinate curve is a genuine smooth embedding
with boundary (BHPW l.597–620). -/
def coordinateEmbedding {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞ unitInterval (ℝ × ℝ) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun t => coordinates δ t)
    ⟨isImmersion_coordinates hδ hδ1,
      ((isImmersion_coordinates hδ hδ1).contMDiff.continuous).isClosedEmbedding
        (injective_coordinates hδ hδ1) |>.isEmbedding⟩

/-- The linear map using the two chord endpoint vectors as coordinates
(BHPW l.597–620). -/
def endpointLinear (x y : DiskPlane) : (ℝ × ℝ) →ₗ[ℝ] DiskPlane :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y

/-- The coordinate map has the required vector formula (BHPW l.597–620). -/
@[simp] theorem endpointLinear_apply (x y : DiskPlane) (z : ℝ × ℝ) :
    endpointLinear x y z = z.1 • x + z.2 • y := rfl

/-- A nonzero determinant makes the endpoint coordinates injective
(BHPW l.597–620). -/
theorem injective_endpointLinear {x y : DiskPlane}
    (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) : Injective (endpointLinear x y) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr (fun z hz => ?_)
  have h0 : z.1 * x 0 + z.2 * y 0 = 0 := congrArg (fun v : DiskPlane => v 0) hz
  have h1 : z.1 * x 1 + z.2 * y 1 = 0 := congrArg (fun v : DiskPlane => v 1) hz
  exact Prod.ext
    ((mul_eq_zero.mp (show z.1 * (x 0 * y 1 - x 1 * y 0) = 0 by
      linear_combination y 1 * h0 - y 0 * h1)).resolve_right hdet)
    ((mul_eq_zero.mp (show z.2 * (x 0 * y 1 - x 1 * y 0) = 0 by
      linear_combination x 0 * h1 - x 1 * h0)).resolve_right hdet)

/-- The two independent chord endpoint vectors give smooth linear
coordinates on the ambient plane (BHPW l.597–620). -/
def endpointEquiv (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] DiskPlane :=
  (LinearEquiv.ofBijective (endpointLinear x y)
    ⟨injective_endpointLinear hdet,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_prod, DiskPlane])).mp (injective_endpointLinear hdet)⟩)
    |>.toContinuousLinearEquiv

/-- The smooth coordinates have exactly the prescribed linear formula
(BHPW l.597–620). -/
@[simp] theorem endpointEquiv_apply (x y : DiskPlane)
    (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (z : ℝ × ℝ) :
    endpointEquiv x y hdet z = z.1 • x + z.2 • y := rfl

/-- The radial modification of a chord with independent endpoint
vectors is an actual smooth compact embedding (BHPW l.597–620). -/
def embedding {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (endpointEquiv x y hdet ∘ coordinateEmbedding hδ hδ1)
    ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.mpr (fun t =>
      TauCeti.isImmersionAt_diffeomorph_comp_of_image_range_eq (endpointEquiv x y hdet)
        (by simp) (endpointEquiv x y hdet).toDiffeomorph (by simp)
        ((coordinateEmbedding hδ hδ1).isImmersion.isImmersionAt t)),
      (endpointEquiv x y hdet).toHomeomorph.isEmbedding.comp
        (coordinateEmbedding hδ hδ1).isEmbedding⟩

/-- The embedded map is the explicit radial modification, including
its entire closed parameter interval (BHPW l.597–620). -/
@[simp] theorem embedding_apply {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (t : unitInterval) :
    embedding hδ hδ1 x y hdet t = curve δ x y t := by
  simp only [embedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply,
    comp_apply, coordinateEmbedding, endpointEquiv_apply, coordinates, curve]

/-- Every interior point of the radially modified chord is strictly
inside the unit disk (BHPW l.597–620). -/
theorem norm_curve_lt {δ t : ℝ} (hδ : 0 < δ) {x y : DiskPlane}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    ‖curve δ x y t‖ < 1 := by
  by_cases ht : 2 * δ ≤ t
  · by_cases ht' : 2 * δ ≤ 1 - t
    · simpa only [curve_middle hδ ht (by linarith), MatchingChord.segmentPoint] using
        norm_combo_lt_of_ne hx.le hy.le hxy (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)
    · exact (norm_curve_le hx hy ht0.le ht1.le).trans_lt (by
        linarith [coefficient_lt hδ (sub_pos.mpr ht1) (lt_of_not_ge ht'),
          coefficient_le (δ := δ) ht0.le])
  · exact (norm_curve_le hx hy ht0.le ht1.le).trans_lt (by
      linarith [coefficient_lt hδ ht0 (lt_of_not_ge ht),
        coefficient_le (δ := δ) (sub_nonneg.mpr ht1.le)])

/-- The determinant of the rational unit-circle coordinates is explicit
(BHPW l.597–600; F l.1203–1206). -/
theorem determinant_point (a b : ℝ) :
    MatchingChord.point a 0 * MatchingChord.point b 1 -
      MatchingChord.point a 1 * MatchingChord.point b 0 =
        2 * (b - a) * (1 + a * b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  dsimp [MatchingChord.point]
  field_simp [(MatchingChord.denominator_pos a).ne', (MatchingChord.denominator_pos b).ne']
  ring

/-- Distinct nonnegative boundary parameters give linearly independent
endpoint vectors (BHPW l.597–600; F l.1203–1206). -/
theorem determinant_point_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < b) :
    0 < MatchingChord.point a 0 * MatchingChord.point b 1 -
      MatchingChord.point a 1 * MatchingChord.point b 0 := by
  rw [determinant_point]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab))
    (by nlinarith [mul_nonneg ha hb]))
    (mul_pos (MatchingChord.denominator_pos a) (MatchingChord.denominator_pos b))

end RadialChord
end ExoticS4.Gl2.Blanchet
