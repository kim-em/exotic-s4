# Pointwise fixation of the native outer rims

Paper X, §2.2, lines 652–656, identifies the two attaching pairs of pants.
Section 2.4, lines 864–883, describes the strand-tube product with a pair of
pants and its attachment along the outer cuff.

At signed depth zero, the original and corrected pasted parametrizations give
the same point of the marked pair of pants. The simultaneous four-rectangle
comparison supplies this equality as `ActualRoundedRimRectangle.zero_trace`,
including at both angular edges. For a point on either entire native rim, its
marked preimage is either outside the four open rectangles, where the
comparisons agree, or in one rectangle. Disjointness of the endpoint chart
sources and injectivity of the full outer seam parametrization identify the
rectangle parameter as having depth zero.

Precomposing both comparisons with the same self-height correction preserves
the induced homeomorphism of the intrinsic boundary. This homeomorphism fixes
both native rims pointwise and fixes the rounded exterior cuff by the common
physical cuff formula. Consequently it fixes every point of the union that
contains the possible failure locus of smooth local invertibility.
`exists_actual_four_rounded_rim_comparison_with_smooth_selfBands_fixing_zeroDepth`
returns those conclusions on the same comparison that satisfies the core-depth
bound, width bound, and the four target support inclusions.
