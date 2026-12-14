import ExoticS4.Paper.Manifold.SatelliteActualFourRimSelfBandGerms

/-! # Standard formulas for the self-smoothed reference and the four-rim comparison -/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance rescaledStandardBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance rescaledStandardBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 861–867). -/
local instance rescaledStandardBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

set_option maxRecDepth 4096 in
/-- Given a four-rim comparison and a reference satisfying the normalized pants, literal
cuff, rescaled exterior collar, and rescaled self-band formulas, precompose both with the
same self-height correction. Its rescaled half-widths lie in `(0, 1 / 15)` and its source
half-widths lie in `(0, 1)`. The resulting reference retains the normalized pants formula
off the self-height supports and the exact rescaled exterior collar formula. Both resulting
comparisons have the three literal cuff maps and the same smooth self-band formula
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_standard_formulas
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : MarkedSurface ≃ₜ Boundary p hp}
    {ε : ℝ} {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n s M P)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    {E : Bool → ℂ ≃ₘ[ℝ] ℂ}
    (hM : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val)
    (houter : ∀ q : Circle × ℝ, physicalBar p hp (M (cuffInclusion 2 q)).val =
      (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s q)).val)
    (hband : RadialRescaledSelfBandFormula p hp n R hR M) :
    let S := intrinsicSmoothSelfBandCorrection hδ hR
    let T := S.trans M
    let T' := S.trans W.homeomorph
    (∀ (i : Fin 2) (z : planarPants), pantsInclusion i z ∉ selfBandHeightSupport δ →
      physicalBar p hp (T (pantsInclusion i z)).val =
        (radialRescaledPhysicalBoundary p hp n s
          ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
    (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
    (∀ (j : Fin 3) (w : Circle), physicalBar p hp (T' (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
    (∀ q : Circle × ℝ, physicalBar p hp (T (cuffInclusion 2 q)).val =
      (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s q)).val) ∧
    ∀ (i : Fin 2) (w : Circle) (v : UnitBandHeight),
      let b := decide (i = 1)
      T' (cuffInclusion i.castSucc (w, v.val)) = T (cuffInclusion i.castSucc (w, v.val)) ∧
      T (cuffInclusion i.castSucc (w, v.val)) =
        (selfBandDiffeomorph p hp n b (w⁻¹, smoothSelfBandHeight (hδ i) (hR b) v)).val := by
  intro S T T'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i z hz
    change physicalBar p hp (M (S (pantsInclusion i z))).val = _
    rw [intrinsicSmoothSelfBandCorrection_of_not_mem hδ hR hz, hM]
  · intro j w
    change physicalBar p hp (M (S (markedCuff j w))).val = _
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, hC]
  · intro j w
    change physicalBar p hp (W.homeomorph (S (markedCuff j w))).val = _
    rw [intrinsicSmoothSelfBandCorrection_markedCuff, W.physical_cuff]
  · intro q
    change physicalBar p hp (M (S (cuffInclusion 2 q))).val = _
    rw [intrinsicSmoothSelfBandCorrection_external, houter]
  · intro i w v
    have hT := intrinsicRadialRescaledSmoothSelfBand_eq p hp n hδ hR M hband i w v
    have hT' := intrinsicRadialRescaledSmoothSelfBand_eq p hp n hδ hR W.homeomorph
      (W.radialRescaledSelfBandFormula hband) i w v
    exact ⟨hT'.trans hT.symm, hT⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
