# C7 connecting handle with a smooth co-core neighborhood

Worker p152-c7-splitting-tube. Draft [#2276](https://github.com/kim-em/exotic-s4/pull/2276) continues [#2271](https://github.com/kim-em/exotic-s4/pull/2271) at `01fa26b52e`. It targets main with auto-merge disabled.

## Construction in Lean

X 1445–1451 and 3421–3425 attach a tube to two disks of the exterior Heegaard surface. The disk-and-annulus comparison from #2231 applies to any pair of closed disks in the interior of the band square. Apply it both to the original two feet and to the lower foot and the round disk. Run the first comparison to the round disk on the first quarter of the interval, hold it across the middle half, then compose its inverse with the original foot comparison on the last quarter. The resulting isotopy still fixes the outer boundary of the square and gives the original comparison at the upper end. The two negative products and the full annular complement still have their exact gluing equations. [SatelliteBoundaryDiskComparison.lean](../../ExoticS4/Paper/Manifold/SatelliteBoundaryDiskComparison.lean) and [SatelliteHeegaardSubhandle.lean](../../ExoticS4/Paper/Manifold/SatelliteHeegaardSubhandle.lean)

The actual co-core is the round disk in the original bar atlas, with a fixed change of disk parameters. The partial diffeomorphism extends past the whole closed thickening in every direction. In its domain the attached positive side has the equation `‖z‖ ≤ 1` and its frontier the equation `‖z‖ = 1`. The thickening is disjoint from the exterior, hence from both old disk systems. Its open longitudinal slices occupy the interval `(11/32, 13/32)` of the complete connecting handle. The cut retains both end disks. Collapsing each closed end piece toward its attaching disk gives a homotopy equivalence with the original positive handlebody and fixes the original handlebody pointwise throughout. [SatelliteConnectingCoCore.lean](../../ExoticS4/Paper/Manifold/SatelliteConnectingCoCore.lean)

## Remaining construction

The lateral surface along the two end portions and the two junctions with the retained exterior surface still require smoothing in the fixed bar atlas. The exterior's negative complete compression and the intervening disk isotopies are topological along those portions. The smooth upper disks and the round middle product supply no relative smoothing of the entire tube with a comparison of its complementary compression pieces.

The complete positive disk system requires avoidance of the old positive neighborhoods by the attaching disks, or a compatible adjustment of those neighborhoods. The positive compression to a ball and the negative compression to the new genus-two boundary times an interval remain open. The exterior-supported stabilization and the adapter to #2149 still require the complete genus-`h+1` splitting. Cuffs and pants remain p148's work.

## Paper check

No new paper discrepancy was found at X 1445–1461, 3421–3425 or 3534–3541. The choice of splitting relative to the surgery curves is explicit at 1449–1455. Existing PI-040 still records the separate placement of those curves and their framings.
