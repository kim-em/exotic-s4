import ExoticS4.Paper.Manifold.RegularSublevelHolderBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusPlanar
import ExoticS4.Paper.Manifold.SatellitePlanarSideAnnulusRegion

/-!
# Hölder boundary of a prescribed planar side annulus

The signed polar image of a prescribed side annulus has Hölder boundary
when its outer level is smoothly embedded
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open private latitudeEmbedding
  from ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

private theorem hasC2HolderBoundary_of_planar_regularDefiningFunction {Ω : Set ℂ}
    (hlocal : ∀ z ∈ frontier Ω, ∃ g : ℂ → ℝ, ContDiffAt ℝ ∞ g z ∧ g z = 0 ∧
      fderiv ℝ g z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, w ∈ Ω ↔ g w < 0)
    {α : ℝ≥0} (hα : α ≤ 1) :
    (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω).HasC2HolderBoundary α := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  apply hasC2HolderBoundary_of_locally_regular_sublevel hα
  intro z hz
  have hprefront : e ⁻¹' frontier Ω = frontier (e ⁻¹' Ω) :=
    e.toHomeomorph.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous Ω
  have hz' : e z ∈ frontier Ω := by
    change z ∈ e ⁻¹' frontier Ω
    rwa [hprefront]
  obtain ⟨g, hg, hg₀, hg', hlt⟩ := hlocal (e z) hz'
  have he : ContDiffAt ℝ ∞ e z := e.toContinuousLinearEquiv.contDiff.contDiffAt
  refine ⟨g ∘ e, hg.comp z he, hg₀, ?_, e.continuous.continuousAt.eventually hlt⟩
  intro hzero
  have hcomp : HasFDerivAt (g ∘ e)
      ((fderiv ℝ g (e z)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp z e.toContinuousLinearEquiv.hasFDerivAt
  rw [hcomp.fderiv] at hzero
  apply hg'
  ext t
  have h := DFunLike.congr_fun hzero (e.symm t)
  simpa using h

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
