# Standard radial comparison and one-sided germs at the satellite outer rim

Paper X, §2.2, lines 652–656, specifies the two self cuffs and the external
cuff. Section 2.4, lines 864–883, describes the pair-of-pants product of the
knot bar and the separating curve on its boundary.

`SatelliteIntrinsicRadialOuterSeamStandard` computes the lower outer-rim
formula at chord coordinate `1/3` for a supplied marked homeomorphism with
the untwisted rescaled pants placement. Along the smooth opened-square
curve, the native signed depth has end-side derivative `1/8` and wall-side
derivative `2π − 1` at zero. The signed depth along that curve is therefore
not differentiable at the rim.

`SatelliteOuterSeamEndGerm` gives a smooth local diffeomorphism extending
the lower end-side expression in native phase and signed depth. It agrees
with the pants replacement on the nonpositive side, including zero.
This holds at each phase with real part less than `1/4`, for the supplied
planar normalization fixing `0` and `1`, winding, and rounding time.

`SatelliteOuterSeamWallBranch` gives a smooth local diffeomorphism extending
the wall expression at either endpoint, for either normalized pair of pants
with the supplied planar normalization fixing `0` and `1`. Its domain contains
the zero-depth phases with real part less than `1/4` in the false half and
greater than `1/4` in the true half. It agrees with the pants replacement on
the nonnegative side, including zero. At a lower rim point in the false
half, both extensions thus agree with the same pants replacement at zero.
