# Inner edges and open faces of the satellite radial boundary

Paper X, §2.2, lines 652–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 864–883, describes the pants product of the knot bar
and the separating curve on its boundary.

- `SatelliteIntrinsicRadialInnerEdgeStandard` computes the signed-depth
  formula for the unrescaled comparison on the four inner edges. Its two
  one-sided depth derivatives are −1 and −1/8.
  `SatelliteSmoothRadialInnerEdge` gives the smooth annuli across these edges
  and identifies their end and puncture-wall portions.
  `SatelliteIntrinsicRadialRescaledInnerLocal` proves that the rescaled pants
  comparison agrees with the native inner-edge parametrizations and is a
  local diffeomorphism there.
- `SatelliteIntrinsicRadialRescaledEndPantsLocal` proves local
  diffeomorphism on the strict horizontal end regions of both pants.
  `SatelliteIntrinsicRadialExteriorCollar` proves local diffeomorphism on the
  strict overlaps with the unrescaled exterior collar and identifies a
  middle-height point where its reciprocal parametrization fails to be
  differentiable.
- `SatelliteRadialOuterCut` characterizes the tie between the rim and chord
  slopes. `SatelliteIntrinsicRadialOpenOuterWall` proves local
  diffeomorphism on the open exterior wall away from the separating chord
  for the rescaled pants comparison.

The local conclusions for a supplied marked homeomorphism use its stated
physical pants or exterior-collar formula. The rescaled pants results also
use planar diffeomorphisms fixing the two normalization points. The exterior
wall comparison at the separating chord and a global smooth marked
comparison require further arguments.
