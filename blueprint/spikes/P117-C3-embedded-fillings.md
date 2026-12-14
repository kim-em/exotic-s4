# C3 radial endpoint collars and embedded fillings

Worker `p117-c3-embedded-fillings` continues merged
[#2164](https://github.com/kim-em/exotic-s4/pull/2164), following steps 1–3
of [#2122](https://github.com/kim-em/exotic-s4/pull/2122).
[PR #2171](https://github.com/kim-em/exotic-s4/pull/2171) targets main.
This is progress on their geometric prerequisites; **none of those three
steps is complete**.

## Proved radial collars

[`RadialEndpointCollar.lean`](../../ExoticS4/Lib/Gl2/Blanchet/RadialEndpointCollar.lean)
defines the inward radial intervals on the actual endpoints of an
`EmbeddedBlueTangle`. All endpoints are distinct, their combined radial
parametrization is a closed embedding at widths less than one, and radial
depth equals one minus the norm. Each interval extends to an actual smooth
embedded line with the inward derivative equal to the negative unit
endpoint vector. The radial subset depends only on the endpoint set,
independently of the arc pairing, component labels and circle components.

`RadialNearEnds a` requires the supplied arc parametrizations to agree
with their inward radii at both ends for parameter distance at most `a`.
The slope two is a normalization of the parameter, as on a diameter; it
is not a topological assertion. `exists_hasRadialEnds` proves that this
local boundary condition, for `0 < a ≤ 1/2`, gives a positive **uniform**
annular collar of the whole embedded tangle. The compact middle parts of
all arcs and every circle component stay strictly below one common radius.
They therefore cannot introduce additional portions into the collar.
The resulting exact annular intersection can be shrunk to any smaller
positive width. Width zero recovers precisely the endpoint set.

[`RadialProductCollar.lean`](../../ExoticS4/Lib/Gl2/Blanchet/RadialProductCollar.lean)
constructs the actual side rectangles and proves their joint closed
embedding, including their edges and corners. Each rectangle is the
restriction of an explicit smooth embedded plane. Their union is exactly
the radial intervals times the unit height interval. An actual product
trace on a tangle with radial ends has this entire side collar.

`HasRadialSide S ε` specifies the entire filling subset in the spatial
annulus at **all** heights: it is exactly those fixed rectangles in
heights `[0,1]`. Its side boundary is consequently exactly the endpoint
set times `[0,1]`, with no additional heights or components. Smaller
positive widths and common widths for two fillings are proved. Reflection
and geometric stacking preserve the collar. These laws also hold for
fillings with different boundary matchings whose endpoint sets agree.
A planar placement carries it to the corresponding rectangles in the
**placed input annulus**; an interior placement is not asserted to give
a radial collar about the output disk.

These are statements about the actual entire subsets and smooth collar
extensions. They do not forget interval endpoints or replace them with
closed seams. The spherical arc movie work of p112/#2161 is not
duplicated; none of its projection or movie constructions is needed for
these collars.

## Decisions and remaining construction

The radial parametrization condition is explicit and consumed by the
uniform-collar theorem. No theorem here makes an arbitrary smooth tangle
radial near its ends, and no simultaneous realization of every prescribed
noncrossing matching has been constructed. In particular the previously
supplied tangles are not all asserted to satisfy `RadialNearEnds`.

The next missing construction is an actual embedded **bicolored** filling
presentation. The existing abstract `WebPrefoam` records genera, dots,
ordered binding sides and boundary incidence but supplies no embedded
facet surfaces. The collar subsets supply neither those surfaces nor
their compatibility at binding intervals. Adding an arbitrary embedding
field to the abstract data would not establish its genus, incidence,
relative isotopy or local replacement equations. This PR does not
introduce such a substitute structure.

Accordingly there is still no forgetful map from all embedded fillings to
abstract prefoams, geometric relative-isotopy/local-relation submodule,
or local-relation quotient `HomQ`. BHPW Proposition 2.9 (584–591), the
cylinder expansion of Lemma 3.8 (1007–1038), and cup-basis spanning and
independence in Theorem 2.10 (1040–1067) remain unproved in that geometric
presentation. The local-relation kernel has not been identified with the
evaluation radical. `roundHomEquiv` with the **same** `FoamCat₀` Homs and
`MatchingModel.homEquiv_comp`, `round_comp`, `round_place`,
`round_reflect`, quotient associativity, both unit laws and interchange
remain open. No cylinder expansion, spanning statement or placement
comparison has been added as an assumed field, and no geometric quotient
has been defined to be the radical.

No new `sorry`, axiom, `native_decide`, admission, dependency or upstream
Lean/Lake patch is added. Main.lean and PLAN.md are unchanged. Existing
C3, C9 and Detection sorries and inherited topology admissions remain.

## Paper check

No new paper discrepancy was established at BHPW 584–591, 597–627,
1007–1038 or 1040–1067, or F 1213–1219. The remaining embedded filling and
basis comparison is a formalization gap. The existing PI-013
qualification remains unchanged; no new paper-issue row is warranted.

## Validation

After merging current main, regenerated `ExoticS4/CILint.lean` immediately
before full local `nice -n 10 lake build` (35,823 jobs), which passed,
and again immediately before full local `nice -n 10 lake lint`, which
passed. Both new modules occur in the generated imports. All 54 new
public declarations were checked with `#print axioms`; only `propext`,
`Classical.choice` and `Quot.sound` occur, without `sorryAx`. The files
have 323 and 226 lines. Candidate filenames were checked against main
before creation. Protected-file comparisons, paper-issue ID uniqueness
after merging main, and `git diff --check` passed. No GitHub comments
were posted. Only this worktree's own build output is removed at the end.
