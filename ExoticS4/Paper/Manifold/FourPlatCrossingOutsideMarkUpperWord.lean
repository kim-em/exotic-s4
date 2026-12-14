import ExoticS4.Paper.Manifold.FourPlatCrossingCircleUpperWord
import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideMarkLowerWord

/-!
# The marked outside crossing circuit in the upper side

The actual positive circuit at the original outside marking maps to the product
of the inward inverse square and the outward square in the upper stable letters.
See X, lines 947–955 and 1034–1039.
-/

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

set_option backward.isDefEq.respectTransparency false in
/-- The native upper inclusion sends the positive circuit based at `outsideMark`
to the product of the inward inverse square and the outward square, after
transport to the preferred point (X l.947–955 and 1034–1039). -/
theorem outsideMarkCircuit_upper_word
    (l : Arrow (roundStar true).center (cutoffCrossingCircleBase true)) :
    mapBasedLoops ((overlapIntoSide true).comp outsideIntoOverlap) (outsideMarkWhisker true l)
        (toLoop (Path.Homotopic.Quotient.mk outsideMarkCircuit)) =
      ((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) *
        (nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹) ^ 2 := by
  have hh : cutoff ≤ directed true (cutoffHeight true).val := by
    norm_num [cutoffHeight, directed]
  rw [outsideMarkCircuit_intoSide]
  change nativeSideLoopTransport true (physicalUpperCrossingCircleLoop hh l) = _
  rw [physicalUpperCrossingCircleLoop_word, map_mul, map_zpow, map_pow, map_mul, map_mul, map_inv]
  rfl

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
