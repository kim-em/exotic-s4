import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandGlobalResidual

/-! # The self-smoothed comparison with four rounded rim corrections -/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (X, §2.4, lines 857–860). -/
local instance selfSmoothedRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 857–860). -/
local instance selfSmoothedRimBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 857–860). -/
local instance selfSmoothedRimBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

set_option maxRecDepth 4096 in
/-- Given the two self-height cutoff widths and the angular intervals with cutoffs used
at both ends, the rescaled reference comparison at the final rounding time has the exact
self-band formula. After the simultaneous rim correction and self-height smoothing, failure
of smooth local invertibility is confined to the rounded exterior cuff and the
zero-depth points of the native outer rims outside the closed angular cores.
The induced target homeomorphism fixes both entire native zero-depth rims and every
point of this potential failure locus. The same comparison satisfies the core-depth
and support-width bounds and the rectangle support inclusions
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_comparison_with_smooth_selfBands_fixing_zeroDepth
    (p : ℕ) (hp : Odd p) (n : ℤ) {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {ε r : ℝ}
    (P : ∀ b, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hr : 0 < r) :
    ∃ (R : Bool → ℝ) (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
      (M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp)))
      (W : ActualFourRoundedRimComparison p hp n 1 M P),
      RadialRescaledSelfBandFormula p hp n R hR M ∧ W.AgreesOffOpenRectangles ∧
      W.coreDepth < r ∧ 2 * W.width < 1 / 8 ∧
      (∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width) ∧
      let S := intrinsicSmoothSelfBandCorrection hδ hR
      let T := S.trans M
      let J := S.trans W.homeomorph
      let U := smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} ⊆ U ∧
      (∀ e w, (T.symm.trans J) (fullOuterSeamRim p hp e w) = fullOuterSeamRim p hp e w) ∧
      EqOn (T.symm.trans J) id U := by
  obtain ⟨R, hR, E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary_selfBands p hp n
  obtain ⟨M, hM, hC, _, hband⟩ := h 1
  obtain ⟨W, hW, hdepth, hwidth, htarget⟩ :=
    exists_actual_four_rounded_rim_corrections_closed_nonzero_with_agreement
      p hp n 1 E hE M hM hC P hcutoff hr
  exact ⟨R, hR, M, W, hband, hW, hdepth, hwidth, htarget,
    W.selfBandCorrection_failure_locus_subset hW htarget E hE hM hδ hband,
    W.selfBandCorrection_fixes_zeroDepth hW hδ⟩

set_option maxRecDepth 4096 in
/-- Given the two self-height cutoff widths and the angular intervals with cutoffs used
at both ends, the rescaled reference comparison at the final rounding time has the exact
self-band formula. After the simultaneous rim correction and self-height smoothing, failure
of smooth local invertibility is confined to the rounded exterior cuff and the
zero-depth points of the native outer rims outside the closed angular cores. The same
comparison satisfies the core-depth and support-width bounds, and its rectangles
map into their respective supports
(Paper X, §2.2, lines 649–656 and §2.4, lines 857–875). -/
theorem exists_actual_four_rounded_rim_comparison_with_smooth_selfBands
    (p : ℕ) (hp : Odd p) (n : ℤ) {δ : Fin 2 → ℝ}
    (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {ε r : ℝ}
    (P : ∀ b, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hr : 0 < r) :
    ∃ (R : Bool → ℝ) (hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15))
      (M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp)))
      (W : ActualFourRoundedRimComparison p hp n 1 M P),
      RadialRescaledSelfBandFormula p hp n R hR M ∧ W.AgreesOffOpenRectangles ∧
      W.coreDepth < r ∧ 2 * W.width < 1 / 8 ∧
      (∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width) ∧
      let J := (intrinsicSmoothSelfBandCorrection hδ hR).trans W.homeomorph
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} ⊆
        smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P := by
  obtain ⟨R, hR, M, W, hband, hW, hdepth, hwidth, htarget, hfailure, _, _⟩ :=
    exists_actual_four_rounded_rim_comparison_with_smooth_selfBands_fixing_zeroDepth
      p hp n hδ P hcutoff hr
  exact ⟨R, hR, M, W, hband, hW, hdepth, hwidth, htarget, hfailure⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
