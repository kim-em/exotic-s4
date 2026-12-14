import ExoticS4.Paper.Manifold.SatelliteActualPreferredAnnuliAssembly
import ExoticS4.Paper.Manifold.SatelliteNestedPreferredTransitionResidual

/-!
# Smooth assembly on transported signed annuli

Given a rim-corrected comparison that is locally smoothly invertible over
the complement of its transported closed band, a central collar disjoint from
the rim support, and two signed annulus corrections, the assembled comparison
is a marked boundary diffeomorphism
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants DrilledTube

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the marked boundary comparison (X, §2.4, lines 857–860). -/
local instance : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- The smooth structure of the compact bar (X, §2.4, lines 857–860). -/
local instance : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary smooth structure (X, §2.4, lines 857–860). -/
local instance : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison := MarkedSurface ≃ₜ Boundary (p := p) (hp := hp)

set_option maxRecDepth 4096 in
/-- Given a preferred bicollar comparison relative to `T`, let `Q` be that
comparison followed by `T.symm.trans T'`, where `T'` agrees with `T` off the
preimage of a closed rim support. If the strict central collar avoids this
support and the nonsmooth locus of `T'` lies in its transported closed band,
the two supplied signed annulus corrections of `Q` give a diffeomorphism
preserving all three cuff parametrizations.
It has the correction germs on the original and enlarged signed annuli,
with pointwise and germ agreement with `Q` off the enlarged annuli
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_actualPreferredAnnuli_diffeomorph_of_transportedSourceBands
    {T T' : Comparison (p := p) (hp := hp)} {r R L : ℝ} (hr : 0 < r) (hrR : r < R)
    (K : ActualPreferredBicollarComparison p hp T R)
    (hrK : r < K.radius)
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    {F : Set Boundary} (hF : IsClosed F) (hfix : EqOn T' T (T ⁻¹' F)ᶜ)
    (hQ : Q.homeomorph = K.comparison.homeomorph.trans (T.symm.trans T'))
    (hcentral : ∀ (w : Circle) (t : ℝ), |t| < r → (K.collar (w, t)).val ∉ F)
    (hresidual : positiveBoundaryNonsmoothLocus p hp T' ⊆ preferredTransitionAnnularBand T' (-R) R)
    (J₀ : PreferredPhysicalAnnulusCorrection Q L (-R) (-r) false)
    (J₁ : PreferredPhysicalAnnulusCorrection Q L r R true) :
    let B₀ := preferredTransitionAnnularBand Q.homeomorph J₀.lower J₀.upper
    let B₁ := preferredTransitionAnnularBand Q.homeomorph J₁.lower J₁.upper
    let U := B₀ ∪ B₁
    ∃ D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Boundary,
      (∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
        (strandMeridian p hp longitudeWinding true w).val) ∧
      (∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
        (strandMeridian p hp longitudeWinding false w).val) ∧
      (∀ w, D (positiveSatelliteBoundaryMarking.cuff 2 w) =
        (preferredSmoothCuff p hp).toContinuousMap w⁻¹) ∧
      (∀ j w, D (positiveSatelliteBoundaryMarking.cuff j w) =
        Q.homeomorph (positiveSatelliteBoundaryMarking.cuff j w)) ∧
      (∀ y ∈ preferredTransitionAnnularBand Q.homeomorph (-R) (-r),
        BoundaryComparisonGermEq D.toHomeomorph J₀.comparison.homeomorph y) ∧
      (∀ y ∈ preferredTransitionAnnularBand Q.homeomorph r R,
        BoundaryComparisonGermEq D.toHomeomorph J₁.comparison.homeomorph y) ∧
      (∀ y ∈ B₀, BoundaryComparisonGermEq D.toHomeomorph J₀.comparison.homeomorph y) ∧
      (∀ y ∈ B₁, BoundaryComparisonGermEq D.toHomeomorph J₁.comparison.homeomorph y) ∧
      EqOn D Q.homeomorph (Q.homeomorph ⁻¹' U)ᶜ ∧
      (∀ y ∉ U, BoundaryComparisonGermEq D.toHomeomorph Q.homeomorph y) := by
  let B := preferredTransitionAnnularBand Q.homeomorph (-R) (-r) ∪
    preferredTransitionAnnularBand Q.homeomorph r R
  have hres : positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ B =
      positiveBoundaryNonsmoothLocus p hp T' \ preferredTransitionAnnularBand T' (-R) R :=
    combinedPreferredTransition_nonsmooth_diff_of_transportedBand hr hrR K hrK Q hQ hF hfix hcentral
  have hcovered : positiveBoundaryNonsmoothLocus p hp Q.homeomorph ⊆ B := by
    intro y hy
    by_contra hyB
    have h : y ∈ positiveBoundaryNonsmoothLocus p hp Q.homeomorph \ B := ⟨hy, hyB⟩
    rw [hres] at h
    exact h.2 (hresidual h.1)
  obtain ⟨G, _, hcuff, hg₀, hg₁, hoff, hgoff, _, hsmooth⟩ :=
    exists_actualPreferredAnnuli_exactAssembly Q J₀ J₁
  have hG := hsmooth hcovered
  let D := hG.diffeomorphOfBijective G.homeomorph.bijective
  have hcoe : (D : MarkedSurface → Boundary) = G.homeomorph :=
    hG.coe_diffeomorphOfBijective G.homeomorph.bijective
  have hD : D.toHomeomorph = G.homeomorph :=
    Homeomorph.ext (congrFun hcoe)
  refine ⟨D, ?_⟩
  rw [hcoe, hD]
  refine ⟨G.selfZero, G.selfOne, G.external, hcuff, ?_, ?_, hg₀, hg₁, hoff, hgoff⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hg₀ _ ⟨q, ⟨hq.1, J₀.lower_expanded.le.trans hq.2.1, hq.2.2.trans J₀.upper_expanded.le⟩,
      rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hg₁ _ ⟨q, ⟨hq.1, J₁.lower_expanded.le.trans hq.2.1, hq.2.2.trans J₁.upper_expanded.le⟩,
      rfl⟩

end ExoticS4.KnotBar.Satellite
