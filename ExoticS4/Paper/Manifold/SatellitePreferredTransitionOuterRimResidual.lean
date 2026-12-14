import ExoticS4.Paper.Manifold.SatellitePreferredTransitionGerms
import ExoticS4.Paper.Manifold.SatelliteReferenceBoundaryLocalOffCuff

/-!
# Nonsmooth locus of the preferred exterior transition

For the self-corrected reference, the preferred comparison is a smooth local
diffeomorphism away from the outer rim circles and the physical transition
support. The strict smooth collar contains no points of the nonsmooth locus
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

/-- The compact bar atlas used in the preferred collar transition (X, lines 861–867). -/
local instance outerRimResidualBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

local instance outerRimResidualBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

local instance outerRimResidualBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev TransitionBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

variable {p : ℕ} {hp : Odd p} {R : ℝ}

/-- Given planar diffeomorphisms `E` fixing `0` and `1`, a boundary homeomorphism `H`
satisfying `StandardPantsFormula` and `RadialRescaledSelfBandFormula`, and a preferred
bicollar comparison `K` for the self-band correction of `H`, every point of the nonsmooth
locus of `K.comparison.homeomorph` lies on one of the two native outer rims or in
`K.transitionSupport`, and outside `K.smoothCollarImage` (Paper X, §2.2, lines 652–656,
and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.nonsmooth_subset_outerRims_union_transition
    {δ : Fin 2 → ℝ} (hδ : ∀ i, δ i ∈ Ioo (0 : ℝ) 1) {r : Bool → ℝ}
    (hr : ∀ b, r b ∈ Ioo (0 : ℝ) (1 / 15))
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ TransitionBoundary p hp)
    (hH : StandardPantsFormula p hp longitudeWinding 1 E H)
    (hband : RadialRescaledSelfBandFormula p hp longitudeWinding r hr H)
    (K : ActualPreferredBicollarComparison p hp ((intrinsicSmoothSelfBandCorrection hδ hr).trans H)
      R) :
    positiveBoundaryNonsmoothLocus p hp K.comparison.homeomorph ⊆
      ({y | ∃ (e : Bool) (w : Circle), fullOuterSeamRim p hp e w = y} ∪ K.transitionSupport) ∩
        K.smoothCollarImageᶜ := by
  classical
  intro y hy
  obtain ⟨hs, hc⟩ := K.nonsmooth_subset_reference_union_transition hy
  refine ⟨?_, hc⟩
  rcases hs with hn | hs
  · refine Or.inl ?_
    by_contra hrim
    have hf : y ∉ smoothCuffSet p hp longitudeWinding :=
      fun h ↦ hc (K.smoothCuffSet_subset_smoothCollarImage h)
    exact hn (intrinsicRadialRescaledReference_local_of_off_cuff_and_outerRims
      p hp longitudeWinding hδ hr E hE H hH hband y hf (fun e w h ↦ hrim ⟨e, w, h⟩))
  · exact Or.inr hs

end ExoticS4.KnotBar.Satellite
