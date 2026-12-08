import ExoticS4.Paper.Manifold.FourBarStationaryClosure
import ExoticS4.Paper.Manifold.StripTwoPrintedAttachment

/-!
# Hausdorffness for the printed-order four-bar attachment

The cable incidence bound and both stationary overlap estimates depend on
the target of the last seam pair in the core. The printed-order chart has
the same target and preserves its closed height truncations, so the complete
four-bar space is Hausdorff under the same closed-ray hypotheses
(X l.618–623 and 692–715).
-/

set_option autoImplicit false

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar.PrintedFourBar

open BarAttachment ProductBar

/-- The printed-order four-bar model is Hausdorff whenever the positive
rays of the two supplied knot bars are closed. -/
theorem t2Space_of_closedRays (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
    (hH : H.space.IsClosedRays) (hJ : J.space.IsClosedRays) :
    T2Space (Space H J a b c d i j) := by
  apply FourBarAttachment.t2Space_of_final_region H J a b c d i j barZeroThreePrintedSeamPair _
    barZeroThreePrintedSeamPair_hasClosedTruncations _ _ hH hJ
  · exact barZeroThreeMarkedSeamPair.withPrintedSeamZero_target
  · rw [BarAttachment.graph_eq_range,BarAttachment.graph_eq_range,← range_comp]
    rfl

end ExoticS4.KnotBar.PrintedFourBar
