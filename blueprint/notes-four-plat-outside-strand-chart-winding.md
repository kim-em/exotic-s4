# Winding of physical meridians in the exterior chart

Paper X, §3.1, Figure 4 and lines 947–955 specify the placement of the
crossing circle in the four-plat. Section 3.2, lines 1034–1039 give the upper
basing convention for the strand meridians.

In `FourPlatOutsideStrandChartWinding`,
`exists_outsideStrandMeridian_winding_radius` gives a positive radius
threshold at each height and each of the two exterior punctures. For every
given meridian ball `B` below that threshold, the physical circle has radius
`B.radius / 2` and starts at circle parameter `1`. Its images retain this
parametrization and start at the corresponding chart images of the same
physical point.

The normalized exterior loop lies in the open right half-plane, where the
right-factor coordinate is `(log Re z, Im z)`. The normalized punctures
`1` and `exp 1` map to `0` and `1`, respectively. In each coordinate the
loop stays within distance `1/2` of its puncture and has winding number
`1`. The proof uses injective interpolations of the radial distance from
the crossing-disk center and of the real coordinate in the right half-plane.
