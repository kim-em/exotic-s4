# C3 exterior arcs and alternating crossing sectors

Worker `p128-c3-global-diagram`; PR
[#2196](https://github.com/kim-em/exotic-s4/pull/2196), continuing merged
[#2186](https://github.com/kim-em/exotic-s4/pull/2186). Work follows literal C3 in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), within
[#2146](https://github.com/kim-em/exotic-s4/pull/2146)'s consumer scope.

## Proved

[`SmoothVertexTrimming.lean`](../../ExoticS4/Lib/Movie/SmoothVertexTrimming.lean)
proves compactness of the actual squares and excludes every original vertex
from every square frontier. All physical ports therefore have unique regular
source points. Their source set is finite. For each original component
separately, insert its physical port arguments into the existing angular cut
set. The resulting finite consecutive intervals retain the original positive
parametrization, avoid all vertices and ports in their interiors, and cover
every source parameter away from these cuts. The refined interval following
or preceding a given cut is unique.

[`SmoothExteriorArcs.lean`](../../ExoticS4/Lib/Movie/SmoothExteriorArcs.lean)
uses connectedness and the exact full-link frontier traces to classify each
refined open interval as entirely inside a square or entirely outside it.
Select intervals with a point outside every closed square. Their closed
limits avoid every square interior and every original vertex. Each endpoint
is a physical port on the same component. The resulting closed planar arcs
are closed embeddings, with two distinct ports. The open arcs have jointly
injective projection and cover exactly the full link outside the closed
squares, including crossingless components. Empty links are retained.

[`SmoothSquarePortSides.lean`](../../ExoticS4/Lib/Movie/SmoothSquarePortSides.lean)
constructs the inward and outward radial halves at each physical square port.
The inward half lies in the actual planar interior; the outward half stays
in the coordinate domain and lies outside the closed square. These are the
actual regular-arc or physical-crossing branch parametrizations. Both link
traces accumulate at every port.

[`SmoothExteriorIncidence.lean`](../../ExoticS4/Lib/Movie/SmoothExteriorIncidence.lean)
uses disjointness of the other closed squares to obtain simultaneous exterior
density at every port. The finite union of the closed exterior arcs is exactly
the actual link minus the open square interiors. Every port is an endpoint.
An incoming and an outgoing exterior arc cannot share a port: their combined
source intervals would give an exterior neighborhood of its unique regular
source, contradicting the inward physical link trace. Thus `exteriorPortEquiv`
is a bijection between the two ends of the exterior arcs and all physical
ports. The closed projected exterior arcs are pairwise disjoint, including
their endpoints. `exists_vertex_squares_with_exterior` constructs all of this
from the original link and pole, without further geometric input.

[`SmoothSquareSectors.lean`](../../ExoticS4/Lib/Movie/SmoothSquareSectors.lean)
constructs the four coordinate sectors of the actual crossing square. Their
images lie in the complement of the whole actual link, and the integral
winding index and its parity are constant on each sector. The selected
`crossingSectorParity` is this actual global parity at a specified interior
point, not an independently assigned color.

[`SmoothCrossingSectorColors.lean`](../../ExoticS4/Lib/Movie/SmoothCrossingSectorColors.lean)
proves that adjacent coordinate sectors have different actual checkerboard
colors. At each intermediate axis point, the disjoint vertex squares exclude
all other original vertices and imply regularity. If adjacent colors were
equal, the two normal test points of the existing winding-jump theorem would
have the same parity in their common open half-square, a contradiction. The
local crossing model is identified with the same actual physical crossing.
`exists_vertex_squares_with_alternating_sectors` constructs such squares for
every selected link and pole.

## Autonomous choices and exact stopping point

Insert port cuts separately on each component. A common port cut set would
introduce artificial exterior endpoints on unrelated components. Use actual
coordinate frontiers and connectedness to select the exterior intervals;
no monotonicity or first-exit hypothesis is imposed. Prove both radial sides
of each physical port before asserting complete boundary coverage. The port
bijection and pairwise disjointness concern actual planar images and retain
the original positive blue source parameters. The alternating colors are
computed from the existing winding parity on the entire link complement.

The first remaining construction is the checkerboard orientation on each
exterior arc and its compatibility with the physical oriented cyclic order
of the square ports. The present four sector indices are in clockwise
**coordinate** order. The crossing coordinates can reverse physical planar
orientation; the alternating-color theorem does not identify the actual
oriented boundary order or its marked starting point. No theorem equating
these orders has been assumed. Then construct the flat exterior `Web`,
the oriented smoothing at each actual crossing, and the global existing
`Gl2.Tangle.Diagram` expression, with a crossing-leaf bijection preserving
the same physical sheets and mirrored signs. An arbitrary permutation
expression or an independently colored smoothing is not that realization.

Consequently no `SphericalLinkRealization`, geometric `LocalTemplates`,
`SphericalMovieGeometry`, `SignedSphericalMovies`, or four-field
`ArcSphericalPresentationLaws` instance is constructed. Movie coverage and
completeness, signed comparisons, matching rounding, coherent multi-input
split-ball presentations and the Laurent arc-input assembly remain.
`exists_derivedGluingTheory` remains sorry. Main.lean and PLAN.md are
unchanged. Worker p127's merged radial matching and disk-foam work is
integrated unchanged. No new sorry, axiom, native_decide, cited statement,
admission, structure field, substitute geometric hypothesis, dependency
change or upstream Lean/Lake patch is added.

## Paper check

The exterior decomposition and alternating sectors are consistent with
F 1189–1195 and 1272–1275. No new discrepancy is established there.

The independent report at
`/home/kim/spc4-work/decisions/ref-f-framing-check.md` was read when it
arrived. Its relevant conventions and limitations are recorded in PI-013
and PI-015, whose severities and open status are unchanged. At F 1276–1279,
writhe must include mixed-component crossings: total writhe is the sum of
the component framings plus twice the pairwise linking numbers. A Hopf-link
merge to a twice-framed unknot distinguishes this from the sum of component
self-writhes. For F 1297–1298, simultaneous negation of an adjunction unit
and counit preserves both snake identities while negating the bend. Thus
those identities alone do not identify independently normalized bends.
The rounded-ball comparison still needs its sign calibration and the
appropriate movie or sweep-around comparison, with Koszul signs on graded
input reordering and composition. The signed Lee comparison at F 1302–1306
also remains unproved here. The referee's further ETW/MWW grading-convention
remarks are not asserted as new Lean results.

## Validation

After integration of main through `5283ad070` and the final Lean edits,
`python3 scripts/generate-lint-imports.py` ran immediately before full local
`nice -n 10 lake build` (35,963 jobs), which passed without warnings, and
again immediately before full local `nice -n 10 lake lint`, which passed.
All six new modules occur in the generated lint imports. The full build and
lint also passed before the final integration, and at baseline.

All 113 named new definitions and theorems were checked individually with
`#print axioms`: only `propext`, `Classical.choice` and `Quot.sound` occur;
none depends on `sorryAx`. Every source module is under 1,000 lines (the
largest has 325). Protected-file byte comparisons, local note links,
generated-import inclusion, unique paper-issue identifiers and
`git diff --check` passed. The union-merge duplicates of PI-013, PI-014 and
PI-015 were consolidated, preserving main's most recent findings and the
new construction evidence.

Candidate filenames were checked against main and the available open PR
heads, including fetched fork heads, before each module was added. Shared
packages only; sequential Lake processes within disk, memory and load
limits. No dependency was compiled from source. No GitHub comments. Only
this worktree's build output is removed after the final push.
