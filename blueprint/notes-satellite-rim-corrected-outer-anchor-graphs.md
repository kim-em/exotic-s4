# Signed-depth graphs at the rim-corrected outer levels

Paper X, §2.2, lines 652–656, specifies the marking annuli. Section 2.4,
lines 864–883, identifies the separating exterior cuff using the preferred
longitude.

The [outer graph theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualOuterAnchorGraphs.lean)
uses the open coordinate embedding `E` of the
[transported cylinder](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionTransportedCylinder.lean)
and the [outer germs](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionNarrowCenterGerms.lean)
of the same postcomposed comparison `Q` and rim-corrected reference `T'`.
It assumes `0 < R < L`, local smooth inverses for `T'` at depth `±R`, and
smooth local invertibility of the two angular maps induced by `E` there.

For each depth `t = ±R`, write `O` for the extended coordinates of `E`.
The collar has coordinates `C (w, s) = O (w, t + (2 * R) * s)`.
Its angular diffeomorphism `e` has degree one, and its smooth signed depth
is `A (z) = (C (e.symm z, 0)).2`. The shifts identify these collars with
the same cylinder coordinates at normalized depths zero and one. The
physical image of the graph is the corresponding outer level of both
comparisons. On a smaller closed strip, `C` has smooth local inverses and
the comparisons have equal inverse images and equal germs over the image.
