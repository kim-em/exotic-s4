# Simultaneous correction on four rounded satellite rim patches

Paper X, §2.2, lines 652–656, specifies the three marking annuli and the
attaching pairs of pants. Section 2.4, lines 864–883, describes the product
with a pair of pants, its attachment along the outer cuff, and the separating
curve obtained using the preferred longitude. The angular and signed-depth
bounds below use the formalization's native outer seam coordinates.
[Paper X](https://github.com/openai/math/blob/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

**Given an odd bar parameter `p`, winding `n : ℤ`, rounding time `s : I`,
and depth bound `R > 0`.** Let `M` be a homeomorphism from the marked
surface to the intrinsic boundary of the bar. On each pair of pants its
physical image is the radially rescaled boundary comparison composed with
the inverse normalization for that side, using a smooth diffeomorphism of
the complex plane over the reals fixing zero and one. At every marked cuff
point `markedCuff j w`, its physical image is the value of
`threeCuffs p hp n s j` at `modelCuffPhase p hp n j w`. The two strand
meridians use phase `w⁻¹`, and the rounded exterior cuff uses
`(perimeterPhase p hp n).symm w`. On each side supply nested intervals
`P b : RegularRimAngularIntervals b ε` at a common angular margin
$\varepsilon$, together with a function $\eta$ satisfying
`IsRegularRimAngularCutoff (P b) η`. The closed outer interval lies strictly
on the specified side of $\operatorname{Re}(w)=1/4$. The cutoff predicate
supplies injectivity of the circle exponential there and smoothness of
$\eta$, which takes values in $[0,1]$. It vanishes near each outer endpoint
and equals one near each point of the closed inner interval.
[Cuff maps](../ExoticS4/Paper/Manifold/SatelliteThreeCollarTargets.lean#L118) and
[cuff phases](../ExoticS4/Paper/Manifold/SatelliteBoundaryModelEquivalence.lean#L58)

`exists_actual_four_rounded_rim_corrections` gives one homeomorphism `M'`
and common bounds $m>0$ and $0<\delta<\min(r,R)$ with $2r<1/8$.
The construction uses the support and patch properties proved in
`exists_protectedRegularRimPatches_for_angular_intervals`. For each end and
side, the native seam image of the entire closed outer
angular interval at depths $|t|\le r$ lies in its compact regular support.
The support lies in its open patch, whose closure lies in the native outer
seam image. The four closures are pairwise disjoint, miss both full closed
puncture walls including their endpoint circles, and have physical images
disjoint from all three cuff images. The protected geometry and the
single-rim corrections use the same intervals `P b`. The image under `M`
of each individual replacement patch lies in the corresponding compact
support because the replacement uses angles in the open outer interval
and depths $|t|\le d$ for some $0<d<\min(r,R)$. The disjoint-support comparison then gives
`M'` the germ of each individual replacement over its open regular patch.
The common depth bound is one quarter of the minimum of the four individual
bounds. At both ends and on both sides, `M'` is a smooth local
diffeomorphism at the preimage of every native seam point with
$|t|<\delta$ and phase in the exponential image of the closed inner
interval, including the angular endpoints and depth zero.
[Protected angular intervals](notes-satellite-rim-angular-cutoffs-and-protected-intervals.md),
[single rim correction](notes-satellite-single-rounded-rim-patch.md), and
[disjoint-support comparison](notes-satellite-four-regular-rim-corrections.md)

For every `j` and `w`, the intrinsic equality
`M' (markedCuff j w) = M (markedCuff j w)` preserves the full physical
cuff equation with its prescribed phase. At each intrinsic point outside
the four compact supports, including every point of the two closed
puncture walls, `M'` and `M` have equal preimages and agree on a
neighborhood of that preimage.

**Given the same bar parameter, winding, rounding time, and positive depth
bound, with $0<\varepsilon<1/8$.**
`exists_rescaled_four_rounded_rim_corrections` supplies the radially rescaled
comparison and obtains the two interval and cutoff witnesses from
`exists_regularRimAngularCutoff`. Their closed inner intervals cover
the phases at distance at least $\varepsilon$ from the separating value
in the real coordinate. At either end and at any native signed depth
$|t|<\delta$, a failure of local smooth invertibility can therefore occur
only where $|\operatorname{Re}(w)-1/4|<\varepsilon$.
[Four rounded rim corrections](../ExoticS4/Paper/Manifold/SatelliteActualFourRoundedRimPatches.lean)
