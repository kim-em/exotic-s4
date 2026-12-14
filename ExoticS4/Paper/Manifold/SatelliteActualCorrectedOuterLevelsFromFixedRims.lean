import ExoticS4.Paper.Manifold.SatelliteActualCorrectedOuterLevelContainment
import ExoticS4.Paper.Manifold.SatelliteActualOuterRimCoreCover
import ExoticS4.Paper.Manifold.SatelliteActualRescaledStandardData

/-! # Actual corrected outer levels from pointwise fixation of the zero-depth rims -/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance fixedRimsBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal
open private exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset_with_cutoff
  from ExoticS4.Paper.Manifold.SatelliteActualOuterRimCoreCover

set_option maxRecDepth 4096 in
/-- Given source self-band half-widths `δ i` in `(0, 1)`, a prescribed exterior collar
half-width `R > 0`, a depth bound `r > 0`, and an open neighborhood of the diagonal,
choose the actual rescaled reference and one simultaneous four-rim correction at the
final rounding time. The common core depth and each rectangle depth are less than `r`.
Twice the common support width is less than `1 / 8`, and the four closed rim
rectangles map into their respective regular rim supports. The reference `T`
and the corrected comparison `T'` use the same self-height correction and
literal cuff maps.
The rescaled exterior formula holds for `T`. The rounded exterior cuff and
uncovered zero-depth rim arcs lie in the images of the open source band under
both comparisons. Every failure of smooth local invertibility of `T'` lies
in its open band image, and its two signed levels `±R` lie outside that image
and have smooth local inverses. The induced target homeomorphism fixes both native
zero-depth rims and the rounded exterior cuff. Its graph and inverse graph lie
in the prescribed open neighborhood of the diagonal
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_comparison_at_fixed_outer_levels_small_displacement
    (p : ℕ) (hp : Odd p) (n : ℤ)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {V : Set (Boundary p hp × Boundary p hp)} (hV : IsOpen V) (hdiag : ∀ y, (y, y) ∈ V) :
    ∃ (ρ : Bool → ℝ) (hρ : ∀ b, ρ b ∈ Ioo (0 : ℝ) (1 / 15))
      (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (M : MarkedSurface ≃ₜ Boundary p hp)
      (ε : ℝ) (P : ∀ b, RegularRimAngularIntervals b ε)
      (W : ActualFourRoundedRimComparison p hp n 1 M P),
      (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧ StandardPantsFormula p hp n 1 E M ∧
      RadialRescaledSelfBandFormula p hp n ρ hρ M ∧
      0 < ε ∧ ε < 1 / 8 ∧ W.AgreesOffOpenRectangles ∧
      W.coreDepth < r ∧ 2 * W.width < 1 / 8 ∧
      (∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width) ∧
      (∀ e b, (W.rectangle e b).depth < r) ∧
      let S := intrinsicSmoothSelfBandCorrection hδ hρ
      let T := S.trans M
      let T' := S.trans W.homeomorph
      let U := smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P
      let B := T' '' preferredBicollarSupport R
      (∀ (i : Fin 2) (z : planarPants), pantsInclusion i z ∉ selfBandHeightSupport δ →
        physicalBar p hp (T (pantsInclusion i z)).val =
          (radialRescaledPhysicalBoundary p hp n 1
            ((normalizedChart p hp n 1 (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T (markedCuff j w)).val =
        (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val) ∧
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T' (markedCuff j w)).val =
        (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val) ∧
      (∀ q : Circle × ℝ, physicalBar p hp (T (cuffInclusion 2 q)).val =
        (radialRescaledPhysicalBoundary p hp n 1 (polarCollar p hp n 1 q)).val) ∧
      (∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
        let b := decide (i = 1)
        T' (cuffInclusion i.castSucc (w, v.val)) = T (cuffInclusion i.castSucc (w, v.val)) ∧
        T (cuffInclusion i.castSucc (w, v.val)) =
          (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hρ b) v)).val) ∧
      (∀ e w, (T.symm.trans T') (fullOuterSeamRim p hp e w) = fullOuterSeamRim p hp e w) ∧
      EqOn (T.symm.trans T') id U ∧
      (∀ y, (y, (T.symm.trans T') y) ∈ V ∧ (y, (T.symm.trans T').symm y) ∈ V) ∧
      U ⊆ T '' preferredBicollarSupport R ∧ U ⊆ B ∧
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (T'.symm y)} ⊆ U ∧
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (T'.symm y)} ⊆ B ∧
      (∀ w : Circle,
        (T' (cuffInclusion 2 (w, -R)) ∉ B ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, -R))) ∧
        (T' (cuffInclusion 2 (w, R)) ∉ B ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, R)))) := by
  obtain ⟨ρ, hρ, E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary_selfBands p hp n
  obtain ⟨M, hM, hC, houter, hband⟩ := h 1
  let T := (intrinsicSmoothSelfBandCorrection hδ hρ).trans M
  have hT (w : Circle) : physicalBar p hp (T (markedCuff 2 w)).val =
      (threeCuffs p hp n 1 2 (modelCuffPhase p hp n 2 w)).val := by
    change physicalBar p hp (M (intrinsicSmoothSelfBandCorrection hδ hρ (markedCuff 2 w))).val = _
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, hC]
  obtain ⟨ε, P, hε, hε', hcover, hcutoff⟩ :=
    exists_regularRimAngularIntervals_zeroDepthOutsideCores_subset_with_cutoff T hT hR
  obtain ⟨W, hW, hdepth, hwidth, htarget, hd, hsmall⟩ :=
    exists_actual_four_rounded_rim_corrections_small_displacement_in_target
      p hp n 1 E hE M hM hC P hcutoff hr hV hdiag
  obtain ⟨hrim, hfix⟩ := W.selfBandCorrection_fixes_zeroDepth hW (hR := hρ) hδ
  obtain ⟨hpants, hcuff, hcuff', hexterior, hself⟩ :=
    W.selfBandCorrection_standard_formulas hδ hM hC houter hband
  obtain ⟨hresidual, hfailure, hlevel⟩ :=
    W.selfBandCorrection_open_band_and_signed_levels hW htarget E hE hM hδ hband hcover
  have hfailureInResidual :=
    W.selfBandCorrection_failure_locus_subset hW htarget E hE hM hδ hband
  refine ⟨ρ, hρ, E, M, ε, P, W, hE, hM, hband, hε, hε', hW, hdepth, hwidth, htarget, hd,
    hpants, hcuff, hcuff', hexterior, hself, hrim, hfix, ?_, hcover, hresidual,
    hfailureInResidual, hfailure, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [W.selfBandCorrection_target_eq (hR := hρ) hδ]
    exact hsmall
  · exact hlevel (w, -R) (by simp [abs_of_pos hR])
  · exact hlevel (w, R) (by simp [abs_of_pos hR])

set_option maxRecDepth 4096 in
/-- Given source self-band half-widths `δ i` in `(0, 1)`, a prescribed exterior collar
half-width `R > 0`, and a core-depth bound `r > 0`, choose the actual rescaled reference
and one simultaneous four-rim correction at the final rounding time. The common core
depth is less than `r`,
twice the common support width is less than `1 / 8`, and the four closed rim
rectangles map into their respective regular rim supports. The reference `T`
and the corrected comparison `T'` use the same self-height correction and
literal cuff maps.
The rescaled exterior formula holds for `T`. The rounded exterior cuff and
uncovered zero-depth rim arcs lie in the images of the open source band under
both comparisons. Every failure of smooth local invertibility of `T'` lies
in its open band image, and its two signed levels `±R` lie outside that image
and have smooth local inverses (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_comparison_at_fixed_outer_levels
    (p : ℕ) (hp : Odd p) (n : ℤ)
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ (ρ : Bool → ℝ) (hρ : ∀ b, ρ b ∈ Ioo (0 : ℝ) (1 / 15))
      (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (M : MarkedSurface ≃ₜ Boundary p hp)
      (ε : ℝ) (P : ∀ b, RegularRimAngularIntervals b ε)
      (W : ActualFourRoundedRimComparison p hp n 1 M P),
      (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧ StandardPantsFormula p hp n 1 E M ∧
      RadialRescaledSelfBandFormula p hp n ρ hρ M ∧
      0 < ε ∧ ε < 1 / 8 ∧ W.AgreesOffOpenRectangles ∧
      W.coreDepth < r ∧ 2 * W.width < 1 / 8 ∧
      (∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width) ∧
      let S := intrinsicSmoothSelfBandCorrection hδ hρ
      let T := S.trans M
      let T' := S.trans W.homeomorph
      let U := smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P
      let B := T' '' preferredBicollarSupport R
      (∀ (i : Fin 2) (z : planarPants), pantsInclusion i z ∉ selfBandHeightSupport δ →
        physicalBar p hp (T (pantsInclusion i z)).val =
          (radialRescaledPhysicalBoundary p hp n 1
            ((normalizedChart p hp n 1 (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T (markedCuff j w)).val =
        (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val) ∧
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T' (markedCuff j w)).val =
        (threeCuffs p hp n 1 j (modelCuffPhase p hp n j w)).val) ∧
      (∀ q : Circle × ℝ, physicalBar p hp (T (cuffInclusion 2 q)).val =
        (radialRescaledPhysicalBoundary p hp n 1 (polarCollar p hp n 1 q)).val) ∧
      (∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
        let b := decide (i = 1)
        T' (cuffInclusion i.castSucc (w, v.val)) = T (cuffInclusion i.castSucc (w, v.val)) ∧
        T (cuffInclusion i.castSucc (w, v.val)) =
          (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hρ b) v)).val) ∧
      U ⊆ T '' preferredBicollarSupport R ∧ U ⊆ B ∧
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (T'.symm y)} ⊆ B ∧
      (∀ w : Circle,
        (T' (cuffInclusion 2 (w, -R)) ∉ B ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, -R))) ∧
        (T' (cuffInclusion 2 (w, R)) ∉ B ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ T' (cuffInclusion 2 (w, R)))) := by
  obtain ⟨ρ, hρ, E, M, ε, P, W, hE, hM, hband, hε, hε', hW, hdepth, hwidth, htarget, _,
    hpants, hcuff, hcuff', hexterior, hself, _, _, _, hcover, hresidual, _, hfailure, hlevels⟩ :=
    exists_actual_four_rounded_rim_comparison_at_fixed_outer_levels_small_displacement
      p hp n hδ hR hr isOpen_univ (fun _ ↦ mem_univ _)
  exact ⟨ρ, hρ, E, M, ε, P, W, hE, hM, hband, hε, hε', hW, hdepth, hwidth, htarget,
    hpants, hcuff, hcuff', hexterior, hself, hcover, hresidual, hfailure, hlevels⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
