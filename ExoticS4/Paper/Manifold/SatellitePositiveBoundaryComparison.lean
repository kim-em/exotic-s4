import ExoticS4.Paper.Manifold.GenusTwoReverseSelfPhases
import ExoticS4.Paper.Manifold.GenusTwoSmooth
import ExoticS4.Paper.Manifold.GenusTwoSwapSelfCuffs
import ExoticS4.Paper.Manifold.SatelliteSmoothCuffParam

/-!
# The positive satellite boundary comparison

A homeomorphism of the oriented genus-two carrier with the intrinsic
boundary of the satellite bar, with prescribed parameters on all three
cuffs (X, lines 652–656 and 864–883).
-/

open TauCeti Manifold
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking CornerRounding CutPants DrilledTube

/-- The same oriented genus-two carrier with the exchanged and positively
parametrized self cuffs (X, lines 652–656 and 864–883). -/
abbrev positiveSatelliteBoundaryMarking : GenusTwoMarking :=
  orientedGenusTwoMarking.swapSelfCuffs.reverseSelfCuffPhases

variable (p : ℕ) (hp : Odd p)

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- One actual comparison with literal positive self phases and the inverse
of the specified preferred exterior phase (X, lines 652–656 and 864–883). -/
structure PositiveSatelliteBoundaryComparison (D : PreferredSmoothCuff p hp) where
  /-- The single boundary comparison used for all three cuff equations. -/
  homeomorph : positiveSatelliteBoundaryMarking.carrier ≃ₜ IntrinsicBoundary p hp
  selfZero : ∀ w, physicalBar p hp (homeomorph (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
    (strandMeridian p hp longitudeWinding true w).val
  selfOne : ∀ w, physicalBar p hp (homeomorph (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
    (strandMeridian p hp longitudeWinding false w).val
  external : ∀ w, homeomorph (positiveSatelliteBoundaryMarking.cuff 2 w) = D.toContinuousMap w⁻¹

end ExoticS4.KnotBar.Satellite
