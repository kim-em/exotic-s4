import ExoticS4.Paper.Manifold.PreferredTransitionActualSideAnnulusPlanarBoundary
import ExoticS4.Paper.Manifold.SatellitePlanarSideAnnulusRegion

/-!
# Hölder boundary of a prescribed planar side annulus

The signed polar image of a prescribed side annulus has Hölder boundary
when its outer level is smoothly embedded
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Manifold Metric Set TauCeti
open scoped ContDiff Manifold NNReal unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open private hasC2HolderBoundary_of_planar_regularDefiningFunction
  from ExoticS4.Paper.Manifold.PreferredTransitionActualSideAnnulusPlanarBoundary
open private latitudeEmbedding
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

/-- Given a homeomorphism `F` from `Circle × I` onto a cylindrical annulus `K`, a nonzero
polar scale `a`, a signed latitude `d` with `d ≤ a * q.2` on `K` and
`F(w, 1) = (w, a⁻¹ * d)`, and a smooth embedding `f` agreeing with `F(·, 0)`, the open
Jordan annulus given by the interior of the signed polar image of `K` has `C^{2,α}`
boundary in orthonormal real coordinates for every `α ≤ 1`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem preferredTransition_sideAnnulus_planarHolderBoundary {K : Set Cylinder}
    (F : (Circle × I) ≃ₜ K) {a d : ℝ} (ha : a ≠ 0)
    (hdepth : ∀ q ∈ K, d ≤ a * q.2) (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d))
    (f : SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder)
    (hF₀ : ∀ w, (F (w, 0)).val = f w) {α : ℝ≥0} (hα : α ≤ 1) :
    let C := range (fun w : Circle ↦
      let q := (F (w, 0)).val
      Real.exp (a * q.2) • (q.1 : ℂ))
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) (Real.exp d)
    (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω).HasC2HolderBoundary α := by
  intro C Ω
  have hK : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  let polar := signedSideAnnulusPolar a ha
  obtain ⟨_, _, _, hΩ, _, _⟩ := planarSideAnnulus_region_of_parametrization F ha hdepth hF₁
  obtain ⟨_, ρ, _, hρK, hρfront, hρreg, -⟩ :=
    exists_sideAnnulus_smoothBoundaryDepth F f (latitudeEmbedding (a⁻¹ * d)) hF₀ hF₁
  refine hasC2HolderBoundary_of_planar_regularDefiningFunction (Ω := Ω) ?_ hα
  change interior ((fun q : Cylinder ↦ (polar q : ℂ)) '' K) = Ω at hΩ
  rw [← hΩ, interior_sideAnnulusPolar_image polar K]
  refine exists_planar_regularDefiningFunction polar hK hρK hρfront fun q hq ↦ ?_
  have hq₀ : q ∈ ρ ⁻¹' ({0} : Set ℝ) := hρfront.symm ▸ hq
  exact ContinuousLinearMap.surjective_iff_ne_zero.mp (isRegularPoint_iff.mp (hρreg q hq₀))

end ExoticS4.KnotBar.Satellite
