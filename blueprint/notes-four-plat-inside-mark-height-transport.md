# Height transport of the inside four-plat meridians

Paper X, §3.1, Figure 4 and lines 947–955, gives the crossing circle and
the local four-plat. Section 3.2, lines 1034–1039, gives the strand meridian
conventions. The coordinates and radius bounds below belong to the Lean
crossing model.

In `FourPlatCrossingInsideAccess`, the fixed horizontal coordinate of the
original inside mark is `-1 + (11/12) I`. The two whiskers are straight
segments in the physical crossing disk to the positive real directions of
the local meridian circles. `exists_insideCommonMeridianWhiskers` gives the
radius bounds, disk containment, and nonnegative imaginary coordinates for
these same whiskers. The outer strand's whisker stays outside the
untwisting annulus. For the inner strand, the squared norm about zero
strictly decreases, and the whisker meets each circle of the annulus once.

In `FourPlatCrossingInsideMarkCutoff`, the mark at each cutoff is the inverse
image of the projection of the original inside mark to the common zero
plane. Its native slice inclusion is the actual cutoff image of that mark.
The straight comparison to the fixed horizontal mark lies on the open
upward radius of the crossing disk centered at `-1`. Angular untwisting
fixes the comparison pointwise, and its image lies in the positive
transverse piece at both cutoffs.

In `FourPlatCrossingInsideHeightTransport`, positive meridians of each
negative puncture with a common physical radius in `(0, 1/40]` and their
straight whiskers vary continuously with height. The homotopy in the common
punctured zero plane fixes the projection of the exact original mark and
compares physical meridians with upper half-plane access at arbitrary
heights and allowed radii. At each cutoff, the access is the radial
comparison followed by the chosen physical whisker.
`insideMeridianZeroLoop_homotopic` compares the resulting based loops for
either choice of cutoff and the same negative puncture.

`FourPlatCrossingMeridianFamily` supplies the common radius and
parameterized homotopy arguments for both the inside and outside meridians.
The full based vertex-word comparison with the bottom cap relation at
X, lines 1034–1039, is recorded in PI-036.
