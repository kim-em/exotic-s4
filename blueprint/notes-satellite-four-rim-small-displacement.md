# Small displacement for four rounded satellite rims

Paper X, §2.2, lines 652–656, describes the marked attaching pairs of pants.
Section 2.4, lines 864–883, describes the strand-tube product, its outer cuff,
and the separating curve defined using the preferred longitude.

Fix an open neighborhood \(V\) of the diagonal of the intrinsic boundary.
As the signed-depth radius shrinks, the angular correction is uniformly small
on the closed rim rectangle. Compactness and continuity place both orders of
the original and corrected images in \(V\).
[One rounded rim](../ExoticS4/Paper/Manifold/SatelliteActualRoundedMarkedRimCorrection.lean)

The four corrections give one comparison with both graphs in \(V\).
Each rectangle depth and the common core depth are below the prescribed bound,
and each closed rectangle maps into its regular rim support.
[Four rounded rims](../ExoticS4/Paper/Manifold/SatelliteActualFourRoundedRimClosedNonzero.lean)

Precomposing both comparisons with the same self-height correction preserves
the induced boundary homeomorphism. The fixed-level witness gives both graph
conditions and both signed outer-level local inverses, retains the literal cuff
formulas, and fixes both native zero-depth rims pointwise.
[Fixed outer levels](../ExoticS4/Paper/Manifold/SatelliteActualCorrectedOuterLevelsFromFixedRims.lean)
