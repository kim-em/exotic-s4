# Nonsmooth locus outside the transported exterior cuff band

Paper X, §2.2, lines 652–656, describes the three marking annuli and their
attaching pairs of pants. Section 2.4, lines 864–883, describes the satellite
bar and the separating exterior cuff defined by the preferred longitude.
[Paper X](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

`combinedPreferredTransition_nonsmooth_diff_of_transportedBand` identifies
the nonsmooth locus of the combined comparison `Q` after removing its two
signed annuli with the nonsmooth locus of the rim-corrected comparison `T'`
outside the transported closed band. Here the nonsmooth locus consists of
target points at whose preimages the comparison fails to be a smooth local
diffeomorphism.

The closed-band identity from #2356 puts both signed annuli in the
transported band. Their complement there lies in the strict central strip.
Disjointness of the central collar image from the closed rim support `F`
implies both the exact collar formula for `Q` and the smooth preferred germ
on that strip. Outside the transported band, the preferred transition support
is absent, so postcomposition gives the germ of `T'`. The theorem takes the
preferred bicollar comparison, the combined comparison identity, the closed
rim support `F`, and disjointness of the central collar image from `F` as
hypotheses.
[Lean theorem](../ExoticS4/Paper/Manifold/SatelliteNestedPreferredTransitionResidual.lean)

Given that the nonsmooth locus of $T'$ lies in its transported closed band,
the identity puts the nonsmooth locus of the same $Q$ in the two original
signed annuli. Two supplied signed annulus corrections then give a marked
boundary diffeomorphism. It preserves all three cuff parametrizations,
has the replacement germs on both the original and the enlarged annuli,
and retains pointwise agreement with $Q$ off the preimage of the enlarged
union and germ agreement at each target point outside that union.
[Lean theorem](../ExoticS4/Paper/Manifold/SatelliteNestedSourceBandSmoothAssembly.lean)
