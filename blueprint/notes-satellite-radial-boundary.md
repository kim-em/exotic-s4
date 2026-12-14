# Intrinsic radial comparison for the satellite bar boundary

Paper X, lines 648–655, specifies the two self cuffs and the external cuff of
the genus-two end. Lines 856–878 describe the knot bar, its pants product,
and the separating curve on its boundary.

`SatelliteBoundaryRadialReparametrization.lean` constructs a marked homeomorphism
to the intrinsic boundary of the compact satellite bar. The radial changes on
the two closed half-pants agree on the separating chord and fix all three
parametrized cuffs. `SatelliteBoundaryRadialRescaledComparison.lean` gives a
version whose polar formula uses the original signed depth near the inner edge.

`SatelliteIntrinsicRadialEndPantsLocal.lean` proves that the unrescaled marked
homeomorphism is a local diffeomorphism on the strict horizontal end regions of
both pants for every rounding parameter. `SatelliteIntrinsicPunctureWalls.lean`
gives separate diffeomorphisms from the open cylinders onto the full open
puncture walls, preserving the original meridian and height. These results
supply local comparisons for the smooth marking. Smooth compatibility across
the edges and a global marked diffeomorphism require further comparisons.
