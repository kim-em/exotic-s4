# Smooth angular transitions for satellite rim rectangles

Paper X, §2.2, lines 652–656, specifies the three cuffs of the bar.
Section 2.4, lines 864–883, describes the product with the pair of pants
and the separating curve on its boundary.

[`SatelliteRimRectangleSmoothTransition.lean`](../ExoticS4/Paper/Manifold/SatelliteRimRectangleSmoothTransition.lean)
computes the signed-depth derivative of the angular interpolation as the
weighted sum of the two depth derivatives. On an open neighborhood where
both heights are smooth, the map fixing the angle and taking the interpolated
height is a smooth local diffeomorphism at a point if both depth derivatives
are positive there and the smooth cutoff takes a value in $[0,1]$ at that
angle. Where the cutoff is identically zero or one near the angle, smoothness
on the neighborhood and a positive depth derivative at the point suffice for
the original or replacement height, respectively.

Application to the satellite rim requires constructing the geometric height
functions and verifying these hypotheses at the required points. The ambient
replacement also requires the boundary agreement, embedding, and relative
openness hypotheses described in the
[relative topology note](notes-satellite-rim-rectangle-topology.md).
