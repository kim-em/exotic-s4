# P119: helical wall segments for the direct C7 construction

Worker `p119-c7-helical-cuffs`; draft [#2174](https://github.com/kim-em/exotic-s4/pull/2174).
Based on [#2160](https://github.com/kim-em/exotic-s4/pull/2160) at `ceed829643`,
with the prerequisite branch content retained and `main` as the PR target.
Keep draft and auto-merge disabled. No GitHub comments.

**Incomplete.** The local helical construction checks out, with the orientation
and cap-height qualifications below. The full edge cuffs, their two-generator
classes and complementary smooth pants are not constructed. No source input
of #2149 and no unconditional item 6–7 is discharged. This partial result is
not proposed for standalone landing.

## Verified local construction

[PlanarHandlebodyWallHelices.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallHelices.lean)
uses the original intrinsic boundary and original wall collar, with no new
existence hypothesis. For wall `i` and initial angle `u`, the curve is

```text
r ↦ wallCollar i (u * exp(2π(1-r)), 2r-1),  0 ≤ r ≤ 1.
```

It extends smoothly to every real `r`. The closed single-turn segment is a
closed embedding. Distinct initial angles give disjoint images for the whole
segment, including endpoints; distinct walls give disjoint images for any
initial angles. Thus a finite collection of distinct attachment angles can
be used simultaneously without a general-position argument. No planar
attachment angles indexed by the C7 edges are chosen in this PR.

The angular endpoints are exactly `u`, and the transverse collar parameters
are -1 and 1. Their actual heights are -1/2 and 1/2, by the existing
`2/π * arctan` coordinate. The ascending segment turns clockwise.
`wallHelixPath_homotopic` separates this path into one clockwise angular
loop at the lower level followed by the vertical path. This is the explicit
product-path homotopy, with endpoints fixed. `wallHelix_return_class` cancels
the vertical return in the boundary fundamental groupoid.

For inner wall `i`, `wallHelixBasedLoop_class` proves that this whole closed
loop, based using `wallLevelTail i (-1)` in the original solid, is exactly
`cutDualLoop i`. Reversing it gives its inverse. These equations retain the
whole loop, both copies of the actual tail and the fixed original basis.
They do not rely on a crossing count or a free-group automorphism. The
outer wall can be traversed vertically; no assertion that its angular loop
is trivial is made.

## Construction check and precise stopping point

The orientation prescription is consistent with X 1493–1496. In the proposed
traversal, take the ascending turn at `i` clockwise and the descending turn
at `j` counterclockwise. The angular contributions then have positive and
negative disk-dual signs respectively. As functions of increasing height,
all helices on a given wall have the same angular displacement, which is
why they are disjoint.

The proposed horizontal placement at heights `±(1-δ)` requires correction
for this particular solid. Its equation is
`expNegInvGlue (t²-1) = planar g z`. The new
[PlanarHandlebodyCapHeights.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapHeights.lean)
proves that between heights -1 and 1, intrinsic boundary membership is
equivalent to `planar g z = 0`. Above an interior planar point the cap height
is strictly greater than 1. Thus neither `α × {1}` nor `α × {1-δ}` is a
boundary arc over interior points of `α`. The product homeomorphism sends the
sharp top and bottom faces to the curved caps at `±height g z`; its continuity
alone does not prove smoothness of the resulting path at a wall junction.
Moving only the helical endpoints to heights ±1/2 does not resolve this.
This is a correction to the proposed formalization, not a discrepancy in X.

The first missing construction is a simultaneous labelled planar arc system
for the prescribed sphere triangulation in the fixed region with collinear
unit holes, together with its endpoint angles and relative path calculations.
`KnotBarPantsSphere` proves a topological sphere realization, and
`KnotBarPantsDualGraph` embeds its dual graph in a sphere. Neither supplies
this smooth arc system with the fixed hole positions and disk-dual basing.
Planarity by itself does not perform the necessary based calculation:
transporting a wall turn along a planar arc retains that arc as a conjugating
path. Its winding must be controlled before asserting the prescribed whole
cuff class up to conjugation. The local generator theorem here does not
establish any two-hole cuff equation.

One must next lift the arcs across the actual caps, join them smoothly to the
helices, and construct disjoint annular cuff collars. For the proposed
triangulation system, doubled truncated triangular regions are the intended
pants, but no smooth parametrizations of those regions, complement coverage,
both-side incidence or exact positive leg equations are proved here. In
particular the existing `SurfacePantsComplement` fields remain unfilled;
Euler characteristic or a peripheral group identity would not fill them.
No general-position bands are attempted.

[#2167](https://github.com/kim-em/exotic-s4/pull/2167) is not used. Its arcs
cross the retained outer wall, connect opposite boundary regions and share
segments when the first hole agrees. They do not construct the proposed
planar triangulation arc system. Reusing them would not establish its
simultaneous disjointness or cap geometry.

## Assembly, landing and assumptions

The approved decision-12 `exists_planarPositiveDiffeomorph`, its complete
external file and the conditional #2149 assembly are unchanged. The
supplied-splitting constructor remains ready to consume a full source
`SurfacePantsComplement` and its solid cuff-class equations. The actual
bar splitting is separately pursued by worker p116 in
[#2168](https://github.com/kim-em/exotic-s4/pull/2168); no file from it is
imported here. Its existence would not fill these missing source inputs.

The exact file-selective import set for the current **conditional** assembly
and these partial wall results is maintained in
[P106](P106-C7-planar-pants.md). It is not a completed C7 landing set. The
existing exterior geometry files are retained and bypassed by this route;
#2167's new arc file is unnecessary for this branch. There is no unconditional
final minimum to certify while the full source pants remain unconstructed.

No new sorry, axiom, native_decide, cited statement, admission or geometric
hypothesis is added. All public theorems in the two new modules have only
`propext`, `Classical.choice` and `Quot.sound` as kernel axioms. The inherited
three standard topology admissions and Detection's joint-existence admission
remain. Main.lean, PLAN.md, Detection.lean and External/DiffTopKnotBar.lean
are unchanged from #2160. No paper error is established at X 1489–1496 or
1512–1522; PI-040 records the still incomplete source geometry.

## Validation

After the final Lean edit, regenerated `ExoticS4/CILint.lean` immediately
before full local `nice -n 10 lake build` (35,487 jobs), which passed without
warnings, and again immediately before full local `nice -n 10 lake lint`,
which passed for `ExoticS4.CILint`. Both new modules occur in the generated
import list. All 14 public theorems were audited with `#print axioms`;
none depends on `sorryAx`. Focused elaboration, protected-file comparisons,
local note links, unique paper-issue identifiers, exact 41-file table
comparison and `git diff --check` passed. Filenames were checked against main,
57 local C7/main references and all 46 open C7 PR branches in the initial
query. The Lean modules contain 172 and 40 lines. Only shared packages were
used, with sequential Lake processes and the required disk, memory and load
checks. No dependencies or upstream Lean/Lake were changed. The worktree's
own build output is removed after the final push.
