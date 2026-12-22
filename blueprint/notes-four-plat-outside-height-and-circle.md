# Exterior meridian transport and the positive crossing circle

Paper X §3.1, Figure 4 and lines 947–955 place the crossing circle around strands
1 and 2 of the four-plat. Section 3.2, lines 1034–1039 give the upper basing
conventions for the strand meridians. The constructions here use the physical
punctured slices of the crossing model.

In `FourPlatCrossingOutsideHeightTransport`, `outsideTransportedMark` is the
inverse image of the original exterior mark under band straightening. The
theorem `exists_outsideMeridianHeightFamily` constructs a continuous family of
positive physical circles of any fixed radius in `(0, 1/40]` about either of
the two exterior strands. The accesses start at that inverse image and lie in
the upper exterior, with real-axis contact at the terminal point.
`outsidePhysicalMeridianZeroLoop_homotopic` compares the images of two such
based physical meridians in the punctured zero-plane exterior, for arbitrary
allowed meridian balls and exterior accesses with nonnegative imaginary
coordinate. The homotopy fixes the original exterior mark.

In `FourPlatCrossingOutsideCircleGenerator`, the logarithmic radial
normalization takes the original positive disk circuit to a circle about zero
with radius less than one. The crossing circle and the two positive
peripheral loops give one free basis under `outsideMarkGeometricGroup`.
The crossing circle maps to `FreeGroup.of 0` and the peripheral loop indexed
by `i : Fin 2` maps to `FreeGroup.of i.succ`. The latter class is also obtained
from a loop satisfying the right-factor winding-one test and an upper access
from the original mark. This comparison uses the positive peripheral winding
theorem. The disk circuit is the existing `outsideMarkCircuit` from
`FourPlatCrossingOutsideMarkLowerWord`.
