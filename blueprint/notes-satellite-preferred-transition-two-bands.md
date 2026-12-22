# Two annular bands for the preferred exterior transition

Paper X, §2.2, lines 652–656, specifies the cuff marking for the bar
attachment. Section 2.4, lines 864–883, describes the satellite bar, the two
pairs of pants on its boundary, and their separating exterior cuff. The
annular bands below are obtained from the marked exterior cuff cylinder by
using compactness and the
[preferred exterior transition support](notes-satellite-preferred-transition-compact-support.md).

Given an odd `p` with witness `hp`, a reference boundary homeomorphism `T`,
a radius `R > 0`, and `K : ActualPreferredBicollarComparison p hp T R`,
assume that `T (cuffInclusion 2 (w, 0))` belongs to
`smoothCuffSet p hp longitudeWinding` for every `w : Circle`.
The strict preferred smooth collar image is open and contains
`smoothCuffSet p hp longitudeWinding`. The tube lemma therefore gives one
`0 < r < R` such that the entire reference image of `|t| ≤ r`, including
both inner circles, lies in the strict preferred smooth collar image.

`ActualPreferredBicollarComparison.exists_two_transition_annularBands`
places `K.transitionSupport ∩ K.smoothCollarImageᶜ` in the disjoint reference
images of `Circle × [-R, -r]` and `Circle × [r, R]` under
`T ∘ cuffInclusion 2`. Each band is compact by
`isCompact_preferredTransitionAnnularBand`. Every point of that part of
the support has reference depth `r < |t| < R`. On the two outer circles
`|t| = R`, the preferred and reference comparisons have the same inverse
image and agree on a neighborhood of it. Consequently, local smooth
invertibility on these circles is equivalent for the two comparisons.
A global marked diffeomorphism still requires local smooth invertibility
on the remaining boundary, including the reference nonsmooth locus outside
the strict collar.
