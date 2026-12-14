import ExoticS4.Paper.Manifold.PreferredTransitionHarmonicSeparator
import ExoticS4.Paper.Manifold.SatellitePlanarSideAnnulusRegion

/-!
# Harmonic separator on a prescribed side annulus

The signed polar image of the given topological side annulus admits the
Dirichlet solution with its prescribed constant boundary values
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open InnerProductSpace Metric Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite

/-- Given a homeomorphism `F` from `Circle × I` onto a cylindrical annulus `K`, a nonzero
polar scale `a`, and a signed latitude `d` with `d ≤ a * q.2` for every `q ∈ K` and
`F(w, 1) = (w, a⁻¹ * d)` for every `w`, there is a function harmonic on the interior of
the signed polar image of `K` and continuous on that image. It equals zero on the image
of the outer boundary and one on the circle of radius `exp d`, and its interior values lie
in `(0, 1)` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_sideAnnulus_harmonicSeparator {K : Set (Circle × ℝ)}
    (F : (Circle × I) ≃ₜ K) {a d : ℝ} (ha : a ≠ 0)
    (hdepth : ∀ q ∈ K, d ≤ a * q.2) (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d)) :
    let A := sideAnnulusPolar a '' K
    let C := range (fun w : Circle ↦ sideAnnulusPolar a (F (w, 0)).val)
    let r := Real.exp d
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (interior A) ∧ ContinuousOn u A ∧
      EqOn u (fun _ ↦ 0) C ∧ EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) ∧
      MapsTo u (interior A) (Ioo 0 1) := by
  intro A C r
  obtain ⟨hC, hsub, hA, hΩ, _, _⟩ := planarSideAnnulus_region_of_parametrization F ha hdepth hF₁
  simpa only [A, C, r, ← hA, ← hΩ] using
    exists_harmonic_separator_jordanAnnulus hC (Real.exp_pos d) hsub

end ExoticS4.KnotBar.Satellite
