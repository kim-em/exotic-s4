# Pointwise native coordinates at the rounded satellite outer rim

Paper X, §2.2, lines 652–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 864–883, describes the pair-of-pants product and the
separating curve on its boundary. The signed depth and the angular threshold
below are coordinates of the formalization.

- [Native cylinder coordinates](../ExoticS4/Paper/Manifold/SatelliteOuterProfileNativeCylinder.lean).
  At a strand phase with `facing b w < 1 / 4`, the strand-centered profile
  determines a smooth local diffeomorphism to the native meridian phase and
  signed depth. At parameter `1` the phase is given by the landed rim-angle
  diffeomorphism and the depth is zero. The derivative of the signed depth
  in the profile parameter there is positive and equals
  `(profile radius + projection of the strand center onto the ray direction) / 16`.
- [End-side continuation](../ExoticS4/Paper/Manifold/SatelliteOuterSeamEndSide.lean).
  Given an odd satellite parameter, either end and strand, the winding and
  rounding time, a planar diffeomorphism fixing `0` and `1`, and a strand phase
  with `facing b w < 1 / 4`, the continuation to the normalized pair of pants
  is a smooth local diffeomorphism at the corresponding zero-depth rim point.
  It agrees with the pants replacement at nearby nonpositive depths, including zero.
- [Common coordinates](../ExoticS4/Paper/Manifold/SatelliteRoundedRimLocalCoordinates.lean).
  Given the same satellite data and a lifted meridian angle whose phase has
  real part below `1 / 4` in the false half or above `1 / 4` in the true half,
  the end and wall continuations agree with the pants replacement at nearby
  nonpositive and nonnegative depths, respectively. In the coordinates defined by the
  wall continuation, the end continuation fixes the nearby zero-depth line
  pointwise. Its signed normal derivative, taken at fixed lifted angle, is
  positive at all sufficiently nearby points. The wall continuation in
  those coordinates is the identity and has signed normal derivative `1`.

The arguments use the landed radial wall and angle formulas from #2181,
the native outer-seam parametrizations from #2191, and the one-sided smooth
germs from #2213. The conclusions are pointwise at strict phases and concern
coordinates in the normalized pair of pants.
