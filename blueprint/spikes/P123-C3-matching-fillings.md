# C3 matching realizations and embedded fillings

Worker `p123-c3-matching-fillings` continues merged
[#2171](https://github.com/kim-em/exotic-s4/pull/2171).
[PR #2185](https://github.com/kim-em/exotic-s4/pull/2185) targets main.
This proves the simultaneous embedded matching realization needed before
steps 1–3 of [#2122](https://github.com/kim-em/exotic-s4/pull/2122).
None of those three steps is complete.

## Proved

[`MatchingChord.lean`](../../ExoticS4/Lib/Gl2/Blanchet/MatchingChord.lean)
constructs `MatchingChord.realization a : EmbeddedBlueTangle m 0` for every
`a : Matching m`. Its compact arcs are actual smooth embeddings, including
both endpoints, with no circle components. Every endpoint is on the unit
circle and every arc interior is in the open disk. The rational circle
parametrization is injective. An affine functional vanishing on each chord
has a fixed strict sign on every other chord: the noncrossing condition
makes two matching intervals either separated or nested. This proves
pairwise disjointness of the whole compact images, including the ends.

The proof of smoothness at the compact interval endpoints explicitly uses
the local immersion charts of the interval inclusion and an ambient linear
complement. It does not assume a general composition theorem for smooth
embeddings with corners. Each chord also extends to an embedded affine line.

`endpointEquiv` identifies all actual arc ends with the original `2*m`
boundary labels. `endpointIndex_flip` proves that exchanging the two ends
of an embedded arc gives precisely the original matching involution.
`range_endpoint` and `range_endpoint_eq` prove that every matching has the
same entire fixed endpoint set. Hence the prescribed inward radial interval
subsets agree, and `productTrace_inter_side` proves that every matching
product has exactly the same fixed vertical side boundary.

`orientedRealization` reparametrizes each arc from its even endpoint to
its odd endpoint. Interval reversal is a smooth diffeomorphism through
both endpoints, so the entire compact images and their disjointness are
preserved. `orientedEndpointEquiv` still identifies all original labels;
`orientedEndpointIndex_flip` realizes the matching involution.
`even_orientedEndpointIndex` proves the incoming/outgoing parity, and
`range_oriented_endpoint_at_eq` proves that the two signed endpoint
subsets are fixed separately, independently of the matching.

The squared radius on a chord is an explicit quadratic. Its derivative is
strictly negative at the first endpoint and strictly positive at the second.
`radius_endpoint_derivatives` therefore proves transversality to the disk
boundary at both ends, with the appropriate inward direction. These are
statements about the actual maps and subsets, before any foam quotient.

## Remaining construction

The chords are transverse to the boundary but are not radial near their
ends. No radial straightening theorem is asserted. Their common endpoint
set supplies common prescribed radial intervals, not a proof that those
intervals are contained in these particular tangles.

The next missing construction is the embedded bicolored cup and cap
fillings. `FacetSurface` in `ClosedPrefoam.lean` records only finite
components, genera and boundary incidence. `WebPrefoam` adds dots and
ordered binding incidence, but neither supplies the facet manifolds,
their embeddings in the thickened disk, compatible corners or binding
intervals. Adding independent embedding data would not establish that
the recorded genus and incidence describe those embedded surfaces.
The existing product rectangles do not by themselves supply the bicolored
comparison foams used in BHPW Lemma 3.8.

Thus this PR does not construct a forgetful map from all embedded
bicolored fillings to abstract prefoams, the relative isotopy and
local-relation submodule or its geometric quotient. Proposition 2.9
(BHPW l.584–591), the cylinder expansion of Lemma 3.8 (1007–1038), cup-basis
spanning and closed-pairing independence (Theorem 2.10, 1040–1067), and
kernel = radical remain open in that presentation. So do `roundHomEquiv`
with the same `FoamCat₀` Homs and `MatchingModel.homEquiv_comp`,
`round_comp`, `round_place`, `round_reflect`, quotient associativity,
both units and interchange. No expansion or comparison statement is added
as a hypothesis, and no geometric quotient is defined to be the radical.

The independent spherical arc movie work of p121/#2177 is excluded;
this construction stays in `Lib/Gl2/Blanchet` and does not modify `Lib/Movie`.
Main.lean and PLAN.md are unchanged. No new sorry, axiom, native_decide,
cited statement, admission or dependency is added. Existing C3, C9 and
Detection sorries and inherited topology admissions remain unchanged.

## Paper check

No new discrepancy was established at BHPW l.584–627, 1007–1067 or
F l.1203–1219. The need for embedded cup/cap fillings is a formalization
gap, not a counterexample to Proposition 2.9 or the cylinder expansion.
The existing PI-013 qualification is unchanged; no new paper-issue row
is warranted.

## Validation

Baseline full local `nice -n 10 lake build` and `nice -n 10 lake lint`
passed, with CILint regenerated immediately before each command.
After merging current main and the final Lean edit, full local
`nice -n 10 lake build` passed (35,907 jobs), and full local
`nice -n 10 lake lint` passed for ExoticS4.CILint. CILint was regenerated
immediately before each command and includes this module. There were no
warnings. `git diff --check`, protected-file comparisons and uniqueness
of the active paper-issue IDs passed. All 64 public declarations
were checked with `#print axioms`: only `propext`, `Classical.choice` and
`Quot.sound` occur, with no `sorryAx`. The Lean module has 611 lines. Only this worktree's own build output is removed when the
work ends.
