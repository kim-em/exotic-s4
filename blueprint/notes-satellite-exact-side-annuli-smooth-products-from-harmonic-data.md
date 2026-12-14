# Smooth products of the exact satellite side annuli

The [fixed side annulus theorem](../ExoticS4/Paper/Manifold/SatelliteSideAnnulusSmoothProductOfHarmonicSeparator.lean)
derives a smooth product parametrization of a fixed side annulus from a
harmonic separator, supporting the smooth marking constructions of Paper X,
§2.2, lines 652–656, and §2.4, lines 864–883. It takes the selected closed annulus `K`, a smooth
parametrization of its outer boundary, and its horizontal inner latitude.
The separator is harmonic on the corresponding signed polar domain and
ambiently `C¹` at every point of its closure. It equals zero and one on the
respective boundary curves and takes values in `(0, 1)` in the interior.

The signed exponential polar coordinates identify the planar image of `K`
with the filled hull of the outer curve minus the open round disk. The
no-critical-point argument of #2311 gives a nonzero differential throughout
the closure. The Hopf boundary derivative lemmas of #2311 give a positive
inward derivative at the zero boundary and a negative inward derivative at
the one boundary. The regular planar product theorem of #2309 then gives a
smooth embedding of the closed cylinder with image exactly `K` and both
prescribed boundary parametrizations pointwise.
