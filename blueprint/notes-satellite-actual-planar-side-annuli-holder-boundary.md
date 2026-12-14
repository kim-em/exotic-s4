# Hölder boundaries of the actual planar side annuli

Claim `I.10.satellite-actual-planar-side-annuli-holder-boundary-publication-prep`,
based on `eadfcf21`. The side annuli belong to the cuff marking and knot-bar
boundary in Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.

Given an open embedding of the cuff buffer that fixes the zero-depth circle
and smooth embedded parametrizations of its two actual outer levels,
`exists_preferredTransition_actualSideAnnuli_planarRegularBoundary` selects
the two horizontal latitudes. For each side `s`, the polar map is
`p(q) = exp ((s * orientation) * q.2) • q.1`. Its outer image `C` is a Jordan
curve, and the closed disk of radius `r = exp d` lies in `filledHull C \ C`.
The theorem gives `C^{2,α}` boundary for the open annulus in orthonormal real
coordinates, for every `0 ≤ α ≤ 1`.
[Planar boundary theorem](../ExoticS4/Paper/Manifold/PreferredTransitionActualSideAnnulusPlanarBoundary.lean)

The cylindrical boundary theorem from #2254 gives a smooth function `ρ`
with `K = ρ ⁻¹' Iic 0`, `ρ ⁻¹' {0} = frontier K`, and zero as a regular
value. The shared `exists_planar_regularDefiningFunction` transports this
function through the inverse polar map. At each planar frontier point the
resulting local defining function is smooth, vanishes, and has nonzero
Fréchet derivative. Its strict negative sublevel agrees locally with the
open annulus. Pullback by `Complex.orthonormalBasisOneI.repr.symm` preserves
these hypotheses for `hasC2HolderBoundary_of_locally_regular_sublevel` from
#2256.
[Cylindrical boundary](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnulusBoundary.lean) ·
[Polar transfer](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnulusPlanar.lean) ·
[Regular-sublevel criterion](../ExoticS4/Paper/Manifold/RegularSublevelHolderBoundary.lean)

For the same signed polar coordinates and latitude, the Perron
geometry at `2bacc003` writes the open region as `p '' interior K` and its
closure as `p '' K`. In the harmonic separator at `aa32b375` they are written as
`Ω = (filledHull C \ C) \ closedBall 0 r` and
`closure Ω = filledHull C \ ball 0 r`. The two frontier components are the
actual outer curve `C` and `sphere 0 r`, where the separator takes values
zero and one, respectively.
[Perron geometry](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionActualSideAnnuliPerron.lean) ·
[Harmonic separator](../ExoticS4/Paper/Manifold/PreferredTransitionActualSideHarmonicSeparators.lean)

Lean `4.37.0-rc1` elaborated the boundary module with the manifest pins and
a source-matched import closure. Scoped Batteries lint passed. The kernel
confirmed that the public theorem type equals the one elaborated from
`a7868a93`. Its only axiom dependencies are `propext`, `Classical.choice`,
and `Quot.sound`.
