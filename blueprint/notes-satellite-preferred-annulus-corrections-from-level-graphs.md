# Relative annulus corrections from the signed level graphs

Paper X, §2.2, lines 652–656, specifies the marking annuli. Section 2.4,
lines 864–883, identifies the separating exterior cuff using the preferred
longitude.

The [construction](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionAnnulusCorrectionFromLevelGraphs.lean)
uses the inner level graphs inside the half-width `η` of the preferred
collar and the outer level graphs at `±R` for the same comparison `Q`
and rim-corrected reference `T'`. The outer levels use the given local
smooth inverses of `T'` and of their angular projections. It chooses
`0 < r < R` with `r < η` and `r < rMax`.

The depth orientation sign `σ ∈ {1, -1}` makes the two pairs of graphs
ordered in the same cylinder. The expansion of `[-R, -r]` lies in
`(-L, -r/2)` and the expansion of `[r, R]` lies in `(r/2, L)`.
The gluing fixes the three marked cuffs and the two selected level
parametrizations. It agrees with `Q` outside the expanded open band
and has the same enlarged closed image. The local diffeomorphism
statement is at the inverse image under the corrected comparison of
each point in that closed image, including both boundary circles.
