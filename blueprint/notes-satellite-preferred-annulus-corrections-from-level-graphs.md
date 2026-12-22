# Relative annulus corrections from the signed level graphs

Paper X, §2.2, lines 649–656, specifies the marking annuli. Section 2.4,
lines 868–879, identifies the separating exterior cuff using the preferred
longitude.

The [construction](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionAnnulusCorrectionFromLevelGraphs.lean)
uses the inner level graphs inside the half-width `η` of the preferred
collar and the outer level graphs at `±R` for the same comparison `Q`
and rim-corrected reference `T'`. The outer levels use the given local
smooth inverses of `T'` and of their angular projections. It chooses
`0 < r < R` with `r < η` and `r < rMax`.

The depth orientation sign `σ ∈ {1, -1}` orders both pairs of graphs in
the same cylinder. In the proof, the expansion of `[-R, -r]` lies in
`(-L, -r/2)` and the expansion of `[r, R]` lies in `(r/2, L)`.
The first theorem shows that gluing fixes the three marked cuffs and
the two selected level parametrizations, agrees with `Q` outside the
expanded open band, and preserves the enlarged closed image. The
second theorem supplies both corrections in the interface used by the
boundary assembly. Its local diffeomorphism condition applies at the
corrected preimage of every point in the closed image under `Q`,
including both boundary circles.
