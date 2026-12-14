import ExoticS4.Paper.Manifold.SatelliteActualOuterRimCoreCover

/-! # The failure locus in the open exterior band of the corrected comparison -/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance correctedBandBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance correctedBandBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary (Paper X, §2.4, lines 861–867). -/
local instance correctedBandBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

set_option maxRecDepth 4096 in
/-- If the rounded exterior cuff and uncovered zero-depth rim arcs lie in the image
of the open exterior band under the self-smoothed reference comparison, pointwise
fixation places that same set in the image of the band under the corrected comparison.
Consequently the corrected comparison has smooth local inverses on both signed outer
levels and at all greater absolute depths in the exterior cuff cylinder
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.selfBandCorrection_open_band_and_signed_levels
    {p : ℕ} {hp : Odd p} {n : ℤ} {M : MarkedSurface ≃ₜ Boundary p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε}
    (W : ActualFourRoundedRimComparison p hp n 1 M P) (hW : W.AgreesOffOpenRectangles)
    (htarget : ∀ e b q, (W.rectangle e b).target q ∈
      regularOuterRimSupport p hp (e, b) W.margin W.width)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (hM : StandardPantsFormula p hp n 1 E M)
    {R : Bool → ℝ} {hR : ∀ b, R b ∈ Ioo (0 : ℝ) (1 / 15)}
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1)
    (hband : RadialRescaledSelfBandFormula p hp n R hR M) {L : ℝ}
    (hcover : smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P ⊆
      ((intrinsicSmoothSelfBandCorrection hδ hR).trans M) '' preferredBicollarSupport L) :
    let J := (intrinsicSmoothSelfBandCorrection hδ hR).trans W.homeomorph
    let B := J '' preferredBicollarSupport L
    (smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P ⊆ B) ∧
    ({y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} ⊆ B) ∧
    (∀ q : Circle × ℝ, L ≤ |q.2| → J (cuffInclusion 2 q) ∉ B ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (cuffInclusion 2 q)) := by
  intro J B
  let T := (intrinsicSmoothSelfBandCorrection hδ hR).trans M
  have hresidual : smoothCuffSet p hp n ∪ zeroDepthOuterRimsOutsideCores p hp P ⊆ B := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hcover hy
    have hfixed := (W.selfBandCorrection_fixes_zeroDepth hW (hR := hR) hδ).2 hy
    change J (T.symm y) = y at hfixed
    change T x = y at hxy
    rw [← hxy, T.symm_apply_apply] at hfixed
    exact ⟨x, hx, hfixed.trans hxy⟩
  have hfailure : {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} ⊆ B :=
    (W.selfBandCorrection_failure_locus_subset hW htarget E hE hM hδ hband).trans hresidual
  refine ⟨hresidual, hfailure, fun q hq ↦ ?_⟩
  have hout : J (cuffInclusion 2 q) ∉ B := by
    rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    have hvq := (isOpenEmbedding_cuffInclusion 2).injective (J.injective he)
    exact (not_lt_of_ge hq) (hvq ▸ hv)
  refine ⟨hout, ?_⟩
  by_contra hn
  exact hout (hfailure (by simpa only [mem_ofPred_eq, J.symm_apply_apply] using hn))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
