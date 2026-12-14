# A uniform rim margin for the preferred exterior bicollar

Claim `I.10.satellite-preferred-rim-margin-publication-preparation`.
Paper X, §2.2, lines 652–656, describes how removing the marking annuli
gives the two attaching pairs of pants. Section 2.4, lines 864–883, gives
the outer cuff gluing of the pants product to the knot exterior and defines
the separating exterior circle using a spanning arc with preferred-longitude
winding. The widths below use the formalization's native outer seam coordinates.

Given an odd `p` with witness `hp`, a reference boundary homeomorphism `T`,
and `K : ActualPreferredBicollarComparison p hp T R`, let the strict preferred
bicollar image be the image of the parameters with `|depth| < K.radius`.
This open set contains the exact rounded exterior cuff at the preferred
longitude winding. At final rounding time the cuff meets each native outer
rim exactly at the phases `w` with `Re(w) = 1 / 4`.

`ActualPreferredBicollarComparison.exists_uniform_rim_margin` takes any
positive upper bounds `ε₀` and `r₀` and gives one pair of widths
`0 < ε < ε₀` and `0 < r < min r₀ (1 / 8)` for both native seams. The image
of every seam parameter satisfying `|Re(w) - 1 / 4| ≤ ε` and `|depth| ≤ r`
lies in the strict preferred bicollar image. The proof intersects the two
open preimages of that image and applies the tube lemma to the compact cuff
phases at depth zero. Every zero-depth rim point outside the strict image
therefore has phase in one of the compact sets `Re(2w) ≤ 1 / 2 - ε` or
`1 / 2 + ε ≤ Re(2w)`, the two `separatedOuterRimPhases` used by the
[protected slab and disjoint rim supports](notes-satellite-protected-slab-and-disjoint-rim-supports.md).

The proof uses openness and cuff inclusion from `SatellitePreferredTransitionGerms`,
which also supplies these facts to the [two transition annular bands](notes-satellite-preferred-transition-two-bands.md)
of draft PR #2223. Those bands contain the part of the transition support
outside the strict image in reference cuff coordinates. The rim margin
controls the two native seams near their intersections with the rounded cuff.
Coverage of the full nonsmooth locus by compatible correction supports and the
global marked boundary diffeomorphism remain open.
