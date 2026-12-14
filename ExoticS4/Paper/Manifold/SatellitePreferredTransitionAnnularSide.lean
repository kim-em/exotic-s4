import ExoticS4.Paper.Manifold.SatelliteBoundaryComparisonGerm
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionBand

/-!
# Signed annular sides of the preferred collar transition

The reference transition annuli are indexed by the sign of their collar depth.
Agreement on an open set gives equality of the boundary comparison germs at
the corresponding target points (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology Manifold
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CutPants

variable {p : ℕ} {hp : Odd p}

private abbrev AnnularBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev AnnularComparison := MarkedSurface ≃ₜ AnnularBoundary (p := p) (hp := hp)

/-- The two reference transition annuli, indexed by negative (`false`) and
positive (`true`) signed depth (X, lines 652–656 and 864–883). -/
def preferredTransitionAnnularSide (T : AnnularComparison (p := p) (hp := hp))
    (r R : ℝ) (b : Bool) : Set (AnnularBoundary (p := p) (hp := hp)) :=
  if b then preferredTransitionAnnularBand T r R else preferredTransitionAnnularBand T (-R) (-r)

/-- Given two boundary comparisons `J` and `L` that agree on an open set `U` containing
`L.symm y`, they have the same boundary comparison germ over `y`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem comparisonGermEq_of_agreement_on_open
    (J L : AnnularComparison (p := p) (hp := hp)) {U : Set MarkedSurface} (hU : IsOpen U)
    (hJL : EqOn J L U) {y : AnnularBoundary} (hy : L.symm y ∈ U) :
    BoundaryComparisonGermEq J L y := by
  have he : J.symm y = L.symm y :=
    J.symm_apply_eq.mpr ((hJL hy).trans (L.apply_symm_apply y)).symm
  refine ⟨he, ?_⟩
  rw [he]
  filter_upwards [hU.mem_nhds hy] with x hx
  exact hJL hx

end ExoticS4.KnotBar.Satellite
