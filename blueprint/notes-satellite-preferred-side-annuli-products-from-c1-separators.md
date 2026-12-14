# Smooth products of the preferred side annuli given harmonic separators

For Paper X, §2.2, lines 652–656, and §2.4, lines 864–883, fix an actual
preferred transition `A` and its two selected side annuli `S`. The
[two-product theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionSideAnnulusProductsOfHarmonicSeparators.lean)
uses the selector's orientation sign, signed depth bound and boundary
parametrizations. For each side, the separator is harmonic in the signed polar
domain and ambiently `C¹` on its closure, with boundary values zero and one
and values in `(0, 1)` in the interior.

The smooth outer level for `A` and the fixed-annulus product theorem give a
smooth embedding onto each `S.annulus side`. The products satisfy
`S.HasSmoothProducts` by agreeing pointwise with `S.parametrization side` at
times zero and one. The same outer-level and latitude equalities can be passed
to `HasSmoothProducts.hasSmoothIsotopies` to obtain isotopies from the outer
levels of `A.E` to the prescribed latitudes, with each track equal to
`S.annulus side`.
