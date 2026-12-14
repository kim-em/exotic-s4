# Local smoothness of the preferred satellite boundary comparison

Paper X, §2.2, lines 649–656, specifies the cuff marking of the genus-two
boundary and its two attaching pairs of pants. Section 2.4, lines 857–867,
describes the satellite bar, and lines 868–883 specify its self circles and
the separating exterior circle using the preferred longitude. The local
smoothness statement uses the intrinsic boundary of the compact rounded bar.

Fix odd `p` with witness `hp`. Let the self-band widths satisfy `δ i ∈ (0, 1)`
and the self-band radii satisfy `r b ∈ (0, 1 / 15)`. Let `E b` be planar
diffeomorphisms fixing `0` and `1`. Assume that the boundary homeomorphism
`H` satisfies `StandardPantsFormula p hp longitudeWinding 1 E H`, the
normalized rescaled pants formula at rounding parameter `1`, and
`RadialRescaledSelfBandFormula p hp longitudeWinding r hr H`, the exact
rescaled formula on the two self-bands. Set
`T = (intrinsicSmoothSelfBandCorrection hδ hr).trans H` and take a preferred
bicollar comparison `K : ActualPreferredBicollarComparison p hp T R`.

For `C = K.comparison.homeomorph`, let `N(C)` be the set of intrinsic boundary
points `y` where `C` fails to be a smooth local diffeomorphism at `C.symm y`.
Let `A` be the union of the two native outer rim circles
`{y | ∃ e w, fullOuterSeamRim p hp e w = y}`, let `S = K.transitionSupport`
be the `T`-image of the closure of `{x | C x ≠ T x}`, and let
`U = K.smoothCollarImage` be the image of the preferred collar at signed
depths `|t| < K.radius`. The theorem
`ActualPreferredBicollarComparison.nonsmooth_subset_outerRims_union_transition`
proves `N(C) ⊆ (A ∪ S) \ U`.

The reference comparison is a smooth local diffeomorphism off `A` and the
rounded exterior cuff `smoothCuffSet p hp longitudeWinding`. The rounded
exterior cuff lies in `U`, where `C` is a smooth local diffeomorphism. Outside
`S`, the two homeomorphisms agree as germs at their common inverse image.
Together these facts give local smooth invertibility on the complement of
`(A ∪ S) \ U`. A global marked diffeomorphism from this comparison still
requires local smooth invertibility throughout `(A ∪ S) \ U`.
