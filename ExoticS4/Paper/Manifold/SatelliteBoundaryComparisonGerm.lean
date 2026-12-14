import ExoticS4.Paper.Manifold.GenusTwoSmooth
import ExoticS4.Paper.Manifold.SatelliteBarAtlas

/-!
# Germs of boundary comparisons for the compact satellite bar
-/

open TauCeti Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open StandardMarking

variable {p : ℕ} {hp : Odd p}

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev BoundaryComparison (p : ℕ) (hp : Odd p) :=
  MarkedSurface ≃ₜ IntrinsicBoundary (p := p) (hp := hp)

/-- Two boundary comparisons have the same germ over a target point when their
preimages coincide and the maps agree on a neighborhood of that preimage
(X, lines 652–656 and 864–883). -/
def BoundaryComparisonGermEq (B C : BoundaryComparison p hp)
    (y : IntrinsicBoundary (p := p) (hp := hp)) : Prop :=
  B.symm y = C.symm y ∧
    (B : MarkedSurface → IntrinsicBoundary) =ᶠ[𝓝 (B.symm y)] C

/-- Given two boundary comparisons `B` and `C` with the same germ over a target point `y`, local
smooth invertibility at the inverse image transfers in both directions
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem BoundaryComparisonGermEq.isLocalDiffeomorphAt_iff
    {B C : BoundaryComparison p hp} {y : IntrinsicBoundary (p := p) (hp := hp)}
    (h : BoundaryComparisonGermEq B C y) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ B (B.symm y) ↔
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C (C.symm y) := by
  rcases h with ⟨he, heq⟩
  rw [← he]
  exact ⟨fun hB ↦ hB.congr_of_eventuallyEq heq.symm, fun hC ↦ hC.congr_of_eventuallyEq heq⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
