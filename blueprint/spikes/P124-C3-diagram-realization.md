# C3 finite arc decomposition and planar vertex squares

Worker `p124-c3-diagram-realization`; PR
[#2186](https://github.com/kim-em/exotic-s4/pull/2186), continuing merged
[#2177](https://github.com/kim-em/exotic-s4/pull/2177). The task is literal C3,
in the order of [#2122](https://github.com/kim-em/exotic-s4/pull/2122), with
[#2146](https://github.com/kim-em/exotic-s4/pull/2146)'s consumer scope.
Worker p123's embedded disk fillings are excluded. No other worker's Lean
files are edited.

## Proved

[`SmoothLinkCuts.lean`](../../ExoticS4/Lib/Movie/SmoothLinkCuts.lean) constructs
one finite angular cut set on the original positive component circles. It
contains every actual over- and under-sheet argument and the extra cuts
`-π`, `0`, `π`. Consecutive cut intervals have positive length less than a
full period. Every original source point lies on a closed interval, and
every non-cut point lies in a unique open interval. The actual spatial
closed arcs are closed embeddings and cover exactly the selected smooth
link. The projections of all open arcs simultaneously are injective,
including across different components. Crossingless closed components and
the empty link are retained. This uses #2177's selected actual projection
and its existing positive framed ambient comparison; no new projection or
normal-field witness is substituted.

[`SmoothLinkGraph.lean`](../../ExoticS4/Lib/Movie/SmoothLinkGraph.lean) retains
the actual finite source vertices and their actual planar images. The
source vertices identify the two angular lifts at the argument cut. Every
source vertex has exactly one incoming and one outgoing arc in its original
positive component order. At a physical crossing the projected vertex has
exactly its two labelled source sheets. No projected open arc meets any
projected vertex; the open arcs cover exactly the complement of the
projected vertices in the link projection. Any meeting with a different
source strand occurs at an arc endpoint. The module also constructs
simultaneous vertex neighborhoods with pairwise disjoint closed balls and
the full already proved one-arc or physical-crossing coordinate trace.

[`SmoothProjectionSquares.lean`](../../ExoticS4/Lib/Movie/SmoothProjectionSquares.lean)
constructs arbitrarily small closed coordinate squares inside the actual
smooth coordinate domains. Each parametrization is a closed embedding;
the vertex lies in its actual planar interior. The actual planar frontier
is exactly the image of the parameter-square boundary. Its intersection
with the full actual link consists of exactly two regular-arc ports or
four distinct labelled physical-crossing ports. `exists_disjoint_vertex_squares`
chooses all these closed squares simultaneously with disjoint images,
including the regular cuts on crossingless components. The four crossing
ports are enumerated in clockwise **coordinate** order. No claim identifies
that order with the oriented physical-plane order without the crossing
coordinate determinant and checkerboard calculation.

## Autonomous decisions and exact stopping point

Use all crossing-sheet arguments as a common finite subdivision, even on
components not incident to a given crossing. These harmless extra regular
cuts make coverage and original component order explicit. The cut at zero
prevents an individual closed spatial arc from having the two identified
argument-cut endpoints. Choose vertex squares inside disjoint neighborhoods,
rather than assuming their round-ball boundaries have the required number
of intersections. Prove actual frontiers before identifying physical ports.
These choices introduce no geometric existence hypothesis.

This advances global diagram realization but does not construct its final
expression. The squares can meet an original source arc in subintervals
near its endpoint or, at regular cuts, across the adjacent source arcs;
this PR does not yet choose all trimmed exterior intervals and their exact
port attachments. The next construction must parametrize those exterior
arcs, propagate their checkerboard directions, determine the cyclic
checkerboard orders on every actual square, and construct the flat exterior
web and planar cut/gluing expression in the existing `Gl2.Tangle.Diagram`.
Each crossing leaf must then be identified with the same actual crossing
and mirrored sign. The present source order and coordinate port order are
not substitutes for those planar checkerboard orders. No suitable global
planar decomposition theorem has been applied here. Arbitrary permutation
gluings would not complete this step.

Consequently no geometric `SphericalLinkRealization` or `LocalTemplates`
instance is constructed. Movie coverage/completeness,
`SphericalMovieGeometry`, `SignedSphericalMovies` and the four
`ArcSphericalPresentationLaws` remain. Matching rounding, coherent
multi-input split-ball presentations and the final Laurent arc-input
assembly remain steps 2–4. `exists_derivedGluingTheory` is still sorry.
Main.lean and PLAN.md are unchanged. No new sorry, axiom, native_decide,
cited statement, admission, dependency change, upstream Lean/Lake patch
or substitute geometric hypothesis is added.

## Paper check

F 1189–1195 and 1272–1275 are consistent with the finite source subdivision
and the exact local planar cuts proved here. No new false assertion or
missing paper step is established. PI-013 records the construction and its
remaining scope, rather than a new paper discrepancy.

F 1276–1282's vector/covector sign and comparison with the actual blackboard
normal remain #2172's proved results. The absolute self-writhe, normal-push-off
intersection formula and positive-curl quantum shift are not verified by
this subdivision. F 1294–1306's signed cup/cap snake identities, rounded-ball
evaluation, substitution and transport of all labelled input balls also
remain unverified. PI-013 and PI-015 remain open. No new cited result is
introduced to replace these calculations.

## Validation

After the final Lean edits and integration of main through `eb3fbc5c8`,
`python3 scripts/generate-lint-imports.py` ran
immediately before full local `nice -n 10 lake build` (35,925 jobs), which
passed, and again immediately before full local `nice -n 10 lake lint`,
which passed. All three new modules occur in the generated lint imports.
Baseline full build and lint also passed. The individual kernel-axiom audit
of all 77 named new definitions and theorems found only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.
Main and the complete file lists of all 68 open PRs were checked for the
three candidate filenames; there were no collisions. Shared packages only;
sequential Lake processes within the disk, available-memory and load limits.
No GitHub comments. This worktree's own build output is removed after the
final push.
