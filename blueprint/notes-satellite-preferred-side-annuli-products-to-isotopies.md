# Smooth isotopies on the preferred transition side annuli

For the cuff marking in X, §2.2, lines 652–656, and the knot-bar boundary in
§2.4, lines 864–883, one open buffer embedding `E` fixes the depth-zero
circle. The [joint selector](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionSideAnnuli.lean)
uses the landed exact latitude annulus theorem to choose both compact annuli
with one target orientation sign and one positive latitude depth. Its conclusion
gives containment in the respective truncated source images, a uniform oriented
depth lower bound, and the two pointwise boundary parametrizations on each annulus.

The [product-to-isotopy theorem](../ExoticS4/Paper/Manifold/SatellitePreferredTransitionSideAnnulusIsotopies.lean)
assumes a smooth embedded product onto each selected annulus, with the actual
outer level of `E` at time zero and the prescribed latitude at time one. Each
isotopy is `(t, w) ↦ P (w, t)`. The slice theorem identifies its full track
with the image of that product, hence with the same selected annulus. This is
the conditional construction from `085a4e33`.
