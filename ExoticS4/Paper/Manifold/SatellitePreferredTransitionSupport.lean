import ExoticS4.Paper.Manifold.SatelliteActualPreferredBicollarComparison

/-!
# Compact support of the preferred exterior transition

The closure of the set where the preferred comparison differs from its reference
homeomorphism has compact image in the reference boundary, inside the prescribed
open exterior band (X, lines 652–656 and 864–883).
-/

open Set Manifold
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas

private abbrev TransitionBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

variable {p : ℕ} {hp : Odd p} {T : MarkedSurface ≃ₜ TransitionBoundary p hp} {R : ℝ}

/-- The exact closed source support of the preferred exterior change,
viewed in the reference physical boundary (X, lines 652–656 and 864–883). -/
def ActualPreferredBicollarComparison.transitionSupport
    (K : ActualPreferredBicollarComparison p hp T R) : Set (TransitionBoundary p hp) :=
  T '' closure {x : MarkedSurface | K.comparison.homeomorph x ≠ T x}

/-- Given a preferred exterior bicollar comparison `K` relative to `T`, its physical
transition support is compact and lies in the `T`-image of the prescribed original
open exterior band (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem ActualPreferredBicollarComparison.transitionSupport_properties
    (K : ActualPreferredBicollarComparison p hp T R) :
    IsCompact K.transitionSupport ∧ K.transitionSupport ⊆ T '' preferredBicollarSupport R := by
  refine ⟨?_, image_mono K.support⟩
  exact isClosed_closure.isCompact.image T.continuous

end ExoticS4.KnotBar.Satellite
