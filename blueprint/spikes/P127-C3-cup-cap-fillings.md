# C3 radial matching isotopies and embedded fillings

Worker `p127-c3-cup-cap-fillings`; [PR #2194](https://github.com/kim-em/exotic-s4/pull/2194).
This continues merged [#2185](https://github.com/kim-em/exotic-s4/pull/2185),
starting with radial straightening before embedded bicolored fillings.
The targets remain steps 1–3 of the ordered route for #2033 in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122). None of those
three quotient comparison steps is complete in this PR.

## Proved radial construction

`RadialChord.lean` constructs an explicit smooth modification of each chord.
For positive width δ, its coefficient is
`t * Real.smoothTransition (t / δ - 1)`; the planar curve is
`coefficient δ (1 - t) • x + coefficient δ t • y`.
It equals `(1 - t) • x` near the first endpoint and `t • y` near the second,
and agrees with the original chord between the two modification intervals.
Its distance from the original compact chord is at most `4 * δ`.
Every interior point is strictly inside the disk. The rational unit-circle
endpoints have nonzero determinant, proved explicitly for their nonnegative
ordered parameters. Smooth graph coordinates, including at the compact
interval endpoints, give a genuine `TauCeti.SmoothEmbedding`.

`RadialMatching.lean` proves a positive uniform separation between every
pair of distinct compact arcs of an embedded tangle. The width of each
matching's modification is chosen from this proved separation, so all
modified arcs remain disjoint. `RadialMatching.realization` is an actual
`EmbeddedBlueTangle`, with exactly the original endpoints. Compactness of
the middle arc portions proves `exists_hasRadialEnds`: the whole tangle
in a positive annulus is precisely its endpoint radii. Thus no other arc
portion enters the collar. Its product filling satisfies exactly #2171's
`HasRadialSide`, not merely a condition at the height endpoints.

`RadialChordIsotopy.lean` constructs the explicit linear interpolation
of original and modified chord coordinates. Every time slice is a smooth
compact embedding, distinct arcs remain disjoint at every time, arc
interiors remain inside the disk, and the endpoint labels are fixed.
`contMDiff_isotopyArc` proves joint smoothness on the entire compact time
and arc parameter square. The initial arc is exactly #2185's chord;
the final arc is exactly the radial modification. This is a smooth
isotopy of embedded tangles; no extension to an ambient diffeotopy is
asserted or assumed.

`RadialMatchingOrientation.lean` reverses arc parameters when needed,
so each arc runs from its even endpoint to its odd endpoint throughout
the smooth isotopy. Its initial arcs are exactly #2185's oriented arcs.
The incoming and outgoing endpoint subsets are fixed separately, at their
original rational positions. The final oriented tangle has the same whole
carrier as the radial tangle and has an exact positive radial collar.
Every finite collection of these oriented matchings admits a common
positive collar width, both on the tangles and on their product fillings.
The existing #2171 reflection, stacking and planar-placement theorems
therefore apply to these actual side collars. No foam composition or
local-relation quotient comparison follows from those subset equalities.

## Next unresolved construction

Embedded bicolored cup/cap fillings, with compatible facet manifolds,
ordered binding intervals and corners, have not been constructed.
`FacetSurface` records finite connected components, a genus function
and boundary incidence; `WebPrefoam` adds abstract corners, bindings and
dots. Neither is an embedded facet model. Conversely the geometric
regular-level surface API and `TauCeti.PuncturedSurface` do not identify
those smooth facet embeddings, boundary cycles and genus data. Merely
adjoining independent embeddings and genus labels would not prove that
those labels describe the surfaces. The product rectangles proved here
also do not supply the bicolored comparison foams `I_ω` and `I_ω!` used
in BHPW Lemma 3.8.

The next construction must give genuine embedded bicolored facets and
bindings with their prescribed boundary, and prove the forgetful map to
abstract prefoams. Then define the relative isotopy and embedded local
relations and their quotient. Proposition 2.9 (BHPW l.584–591), the cylinder
expansion (Lemma 3.8, l.1007–1038), and cup-basis spanning and closed-pairing
independence (Theorem 2.10, l.1040–1067) remain to be proved there. Existing
`WebStateExpansion` is an expansion in the evaluation-radical quotient;
it does not prove that this radical is the embedded local-relation kernel.
No geometric quotient is defined to be that radical here.

Consequently `roundHomEquiv` with the same `FoamCat₀` coefficient Homs and
`MatchingModel.homEquiv_comp`, `round_comp`, `round_place`, `round_reflect`,
quotient associativity, both unit laws and planar interchange remain open.
No missing comparison theorem is introduced as a structure field or
hypothesis. No new sorry, axiom, native_decide, cited statement or admission
is added. The existing C3/C9/Detection sorries and inherited topology
admissions remain unchanged. Main.lean and PLAN.md are unchanged. The
independent p124 movie files are inherited from main and are not edited.

## Paper check

No new discrepancy was established at BHPW l.584–627, 1007–1067 or
F l.1203–1219. The unresolved embedded filling and quotient constructions
are formalization gaps, not counterexamples to the cup-basis statements.
The existing PI-013 qualification is unchanged; no new paper-issue row is
warranted.

## Validation

Final full local `nice -n 10 lake build` passed (35,949 jobs), and final
full local `nice -n 10 lake lint` passed for ExoticS4.CILint without
warnings. CILint was regenerated immediately before each final command,
after the last Lean edit, and includes all four modules. All 96 new public
declarations were checked with `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound` occur; none uses `sorryAx`. The four
Lean files have 315, 276, 334 and 200 lines. Baseline full build and lint
also passed before the draft claim. `git diff --check`, protected-file
comparisons and active paper-issue ID uniqueness pass after merging main.
The work uses shared packages and one Lake process at a time, within the
disk, memory and load limits. No GitHub comments were posted. Only this
worktree's build output is removed at the end.
