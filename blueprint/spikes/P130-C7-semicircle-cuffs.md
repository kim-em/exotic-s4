# C7 semicircle parametrizations and full helical wall paths

Worker `p130-c7-semicircle-cuffs`, stacked on
[#2188](https://github.com/kim-em/exotic-s4/pull/2188) at `9a0f8283e`.
Draft [#2204](https://github.com/kim-em/exotic-s4/pull/2204), target main.
Keep draft and auto-merge disabled. The prerequisite stack must merge first.
Bar splitting belongs to p129 and is excluded.

## Proved construction

[PlanarHandlebodySemicircleIntervals.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleIntervals.lean)
parametrizes the upper or lower semicircle by

```text
z(x) = x ± i sqrt((x-a)(b-x)).
|z(x)-c|² = (a+b-2c)x + c²-ab.
```

Every wall centre is real. Thus the fixed region cuts out a compact convex
set in the real parameter, with all defining inequalities affine. Whenever
nonempty, this set is exactly the interval from its infimum to its supremum.
The graph recovers every point of the chosen semicircle from its real part.

[PlanarHandlebodySemicircleArcs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleArcs.lean)
specializes this to every labelled edge, including reference edges. Both
diameter centres are absent from the planar region. The surviving interval
contains the explicit right wall point and the second point with real
coordinate `b-1`. At the latter the imaginary part squared is `b-a-1 ≥ 2`,
which excludes every unit hole; the separate outer-radius bound is proved.
The extrema are strictly ordered. Affine interpolation gives a closed embedded
path whose image is exactly the entire previously defined `drawingArc`.
Both actual cap lifts are closed embedded paths, cover exactly the earlier
cap subsets and retain simultaneous disjointness, including endpoints.

[PlanarHandlebodySemicircleEndpoints.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleEndpoints.lean)
identifies the left extremum explicitly. At a positive left rank it is
`a+1/(b-a)` and lies on the assigned unit circle. At rank zero, put
`R=outerRadius g` and `a=-R-3`; the extremum is `(R²+ab)/(a+b)` and lies
on the outer circle. The right extremum is the existing `b-1/(b-a)`.
Both cap paths have exact left and right wall-junction equations and angular
parameters. The unordered pair of actual endpoint walls equals the pair
of original edge vertices under `hamiltonianWallEquiv`. This retains the
original triangulation incidence and the checked relabelling of the basis.

[PlanarHandlebodySemicircleHelices.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleHelices.lean)
proves injectivity of the physical endpoint assignment indexed by edge and
left/right end. Distinct ends on one wall have distinct angles. Full wall
paths run from actual height `-1` to actual height `1`. Each inner wall uses
`u exp(2πi(1-t))`, hence one clockwise turn, and the outer wall keeps `u`
constant. Every segment is closed embedded and all labelled segments are
simultaneously disjoint. At each height their relative angular displacement
is exactly the original one. This preserves their angular order during the
motion; it does not identify the initial circular orders with all original
oriented triangle incidences.

A cap can meet a wall segment only at its endpoint on that cap, with the
specified angle. Cap arcs and wall segments belonging to different edge
labels are disjoint. Ascending along the left wall, crossing the upper cap,
descending along the right wall and returning along the lower cap gives a
full continuous closed loop, also represented as a continuous map from
`Circle`. The entire loop images are pairwise disjoint. The reference-wall
path is exactly vertical, and closing it by the reverse vertical path is
nullhomotopic in the actual boundary. This checks its zero angular
contribution; it does not compute the entire face-zero cuff word.

## Exact stopping point

The full circle maps are **not yet proved to be embeddings or smooth**.
The next construction is a simultaneous local reparametrization and rounding
of the cap-wall junctions, retaining the parallel wall segments and avoiding
all other labelled curves. The cap graph is continuous at the junction;
its logarithmic height formula is only already proved smooth on the open
planar interior. The existing smooth extension of a vertical wall curve
does not identify that extension with these particular semicircles or their
helical tangents. The curve-rounding theorem also needs the actual regular
interior arcs, immersions and crossing coordinates. None of these facts is
assumed here.

Still required after this: smooth embedded cuff annuli; the complete solid
loop classes, with actual access paths, equal up to conjugacy to the original
ordered differences in `hamiltonianFreeBasis`; the whole face-zero convention;
and complementary smooth pants with coverage, sides, incidence, circular
orders and every exact peripheral parameter. Parallel angles alone do not
calculate those nonabelian words. Neither the partial-turn class theorem
nor the checked decision-12 isomorphism supplies the missing connecting-path
calculation.

No source input of #2149 is discharged and items 6–7 remain conditional.
There is no unconditional `ReducedDetectionPin`. The bar splitting remains
p129's separate task. Main.lean, PLAN.md, Detection.lean,
PlanarHandlebodyFunction.lean and the entire External/DiffTopKnotBar.lean
are byte-for-byte unchanged from #2188. No new sorry, axiom, native_decide,
cited statement, admission or geometric existence hypothesis is introduced.

## Landing and paper check

The [P106 landing note](P106-C7-planar-pants.md) now lists exactly 58 C7
source versions beyond main `265700e18088a99c58341645b91d0b277cafe262`:
P125's 54 and these four modules. The eight updated roots visit 1,217
project modules. All 24 bypassed exterior modules and optional
`KnotBarSolidSphereComparison` remain excluded. The inherited older
`WebBoundary.lean` is the additional non-C7 byte difference; retain main's
version. This is an import audit, not a separately built selective
cherry-pick or a completed C7 landing set.

No false assertion or newly established gap was found at X 1489–1496 or
1512–1522. The remaining construction is the existing PI-040 formalization
obligation. The semicircle and helical formulas are implementation choices,
not additional claims attributed to the paper.

## Verification

After the final Lean edit, `python3 scripts/generate-lint-imports.py`
ran immediately before full local `nice -n 10 lake build` (35,513 jobs),
which passed without warnings, and again immediately before full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All four new
modules are included. All 108 new public definitions and theorems were
checked with `#print axioms`: only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx` or custom axiom.

The four modules have 155, 319, 293 and 338 lines. Focused elaboration,
protected-file byte comparisons, local note links, unique paper-issue
identifiers, exact landing-table comparison, excluded-import checks and
`git diff --check` passed. Baseline full build and lint also passed.
Filenames were checked against main and every fetched open PR head,
including the current main at `92fa2653901c714681531fc13c19bbc4e244ccd5`.
Shared packages only; one Lake process at a time within disk, available-memory
and load limits. No dependency was compiled from source and no upstream
Lean/Lake patch was used. This worktree's own build output is removed
after the final push. The PR remains draft with auto-merge disabled.
