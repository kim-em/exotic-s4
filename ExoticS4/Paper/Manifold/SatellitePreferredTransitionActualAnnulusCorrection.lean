import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryComparison
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionBand

/-!
# Relative corrections on the preferred transition annuli

The correction data describe a replacement on a signed closed annulus of
the preferred exterior cuff cylinder (X, §2.2, lines 652–656, and §2.4,
lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking BarAtlas CornerRounding CutPants

variable {p : ℕ} {hp : Odd p}

/-- The compact bar atlas used in the preferred boundary comparison
(X, §2.4, lines 857–860). -/
local instance preferredSideBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure of the compact bar (X, §2.4, lines 857–860). -/
local instance preferredSideBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced boundary smooth structure (X, §2.4, lines 857–860). -/
local instance preferredSideBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given a preferred boundary comparison `Q`, a relative correction enlarges the
closed interval `[a, b]` on its prescribed side of the preferred cuff. The
replacement has the same marked cuffs, agrees with `Q` off the enlarged closed
annulus, and is locally diffeomorphic over its entire image under `Q`.
The ambient cylinder radius `L` indexes the correction
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
structure PreferredPhysicalAnnulusCorrection
    (Q : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp))
    (L a b : ℝ) (positiveSide : Bool) where
  /-- The replacement with the same prescribed cuff maps. -/
  comparison : PositiveSatelliteBoundaryComparison p hp (preferredSmoothCuff p hp)
  /-- The lower endpoint of the enlarged interval. -/
  lower : ℝ
  /-- The upper endpoint of the enlarged interval. -/
  upper : ℝ
  /-- The lower endpoint lies strictly below the original endpoint. -/
  lower_expanded : lower < a
  /-- The upper endpoint lies strictly above the original endpoint. -/
  upper_expanded : b < upper
  /-- The enlarged interval avoids zero on the prescribed side. -/
  same_side : if positiveSide then 0 < lower else upper < 0
  /-- The replacement agrees with `Q` off the enlarged closed annulus. -/
  eqOn_off_closed_target : EqOn comparison.homeomorph Q.homeomorph
    (Q.homeomorph ⁻¹' preferredTransitionAnnularBand Q.homeomorph lower upper)ᶜ
  /-- The replacement is a local diffeomorphism over the entire closed target annulus. -/
  target_local : ∀ y ∈ preferredTransitionAnnularBand Q.homeomorph lower upper,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ comparison.homeomorph (comparison.homeomorph.symm y)

end ExoticS4.KnotBar.Satellite
