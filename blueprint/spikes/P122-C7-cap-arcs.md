# P122: cap arcs for the direct C7 construction

Worker `p122-c7-cap-arcs`; draft
[#2182](https://github.com/kim-em/exotic-s4/pull/2182), based on
[#2174](https://github.com/kim-em/exotic-s4/pull/2174) at `67c0267e3e`.
The PR targets main; #2174 and its prerequisites must merge first.
Keep draft and auto-merge disabled. No GitHub comments.

**Incomplete.** The two actual cap graph maps, their smooth open interiors,
the entire endpoint-path comparison, smooth embedded vertical wall
extensions through both cap junctions and a concrete family of disjoint gap
arcs are proved. The full labelled triangulation drawing, compatible smooth junctions
to the helical segments, complete cuffs with prescribed two-generator
classes, complementary smooth pants and their peripheral parametrizations
remain unconstructed. No complete source input of #2149 and no unconditional
item 6–7 is discharged. This partial result is not proposed for standalone
landing. The bar splitting remains separate work by p120.

## Actual curved cap graphs

[PlanarHandlebodyCapGraphs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapGraphs.lean)
defines the actual boundary points `(z, ±height g z)`. Each cap graph is a
closed embedding of the entire closed planar region, retaining its planar
coordinate exactly. The top and bottom caps are disjoint, including their
junction circles. The graph maps preserve and reflect disjointness of
arbitrary planar subsets and complete planar paths, including endpoints.
Embedded planar paths remain closed embedded cap paths.

At a circular wall point the graph map has exactly the original angle and
actual height +1 or -1, expressed by `wallJunction` and
`capGraph_wallJunction`. Every cap point has absolute height at least one.
Thus #2174's helices, whose endpoints have actual heights ±1/2, still need
extensions to the junction circles; their existing endpoints are not the
endpoints of these cap arcs.

The vertical homotopy `capDeformation` runs through the actual solid and
fixes every planar coordinate. `capPath_homotopic_square` compares the whole
lower and upper cap paths, retaining both endpoint traces. At planar wall
points those traces are exactly `(wallPoint i u, 2t-1)`. This is an equality
of the relevant relative path classes in the solid. It does not remove the
relative planar winding of a connecting arc or establish any two-generator
cuff word.

## Smooth cap interiors

[PlanarHandlebodyCapSmooth.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapSmooth.lean)
proves the explicit identity

```text
height g z = sqrt (1 - (log (planar g z))⁻¹),  planar g z > 0.
```

The proof uses the original defining equation, rather than a replacement
solid. The logarithm is negative and the radicand is strictly positive.
The graph function is smooth on the whole open planar interior. Both cap
graphs are smooth in the actual intrinsic boundary atlas. They are open
embeddings, with smooth inverse given by the original planar coordinate;
`capInteriorDiffeomorph` retains these two actual smooth maps. All statements
exclude the junction circles. No smoothness at a junction follows from
continuity of the height or the closed graph embedding.

## Smooth local wall extensions

[PlanarHandlebodyCapJunctions.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapJunctions.lean)
proves `exists_smoothWallEmbedding` for every actual wall label and angle.
It constructs an open height domain containing the entire closed interval
`[-1,1]` and a smooth embedding into the actual boundary. The height of its
value is exactly its parameter. For every parameter in `[-1,1]`, its planar
coordinate is exactly the chosen wall point. It therefore extends the full
vertical wall segment smoothly across both junction circles into the curved
caps, with injective differential even at the junctions.

The construction uses Tau Ceti's already proved local-section theorem,
`IsRegularPoint.exists_contMDiffOn_section`, applied to the existing regular
planar defining function at the wall point. If `s` is this local section,
the actual curve is `(s(expNegInvGlue(t²-1)), t)`. The defining equation
vanishes identically. The flat transition is zero on `[-1,1]`, so the curve
is exactly vertical there. Smoothness is proved in the intrinsic boundary
atlas, and the actual smooth height projection proves the immersion and
embedding properties. The section is constructed, not supplied as a new
geometric hypothesis. No cited statement or admission is added. The
local-section dependency was unpacked from the shared cache; no dependency
was compiled from source.

These extensions are constructed individually. Their simultaneous
disjointness and attachment to the specified cap drawing and to #2174's
helices have not been proved. In particular no claim is made that the local
section follows the real gap arcs near their endpoints.

## Explicit disjoint cap arcs

[PlanarHandlebodyCapArcs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapArcs.lean)
constructs the actual planar gaps

```text
t ↦ 3i + 4 + t ∈ ℂ,  0 ≤ t ≤ 1,  i : Fin (g-1).
```

They lie between the rightmost point of hole `i` and the leftmost point of
hole `i+1`. The proof checks every other hole and the outer circular wall.
These whole planar arcs are injective and pairwise disjoint. Their lifts to
either cap are closed embeddings and pairwise disjoint, and every top lift
is disjoint from every bottom lift, including when their planar projections
coincide. Both endpoints meet the exact adjacent walls at angles +1 and -1,
with actual cap-wall junction heights ±1. The open arc interiors have
`planar g z > 0`, and the lifts restricted to the open parameter interval
are smooth in the intrinsic boundary atlas.

This is a partial explicit family, not the edge set of the fixed C7
triangulation. It includes no outer-wall arc and makes no face-zero word
claim. No new geometric existence hypothesis or structure field stands in
for the missing drawing.

## Exact remaining work

The first unfinished global step is still the simultaneous labelled planar
arc system for the prescribed triangulation in the fixed planar region,
with distinct attachment angles at every incident hole and controlled
relative classes in the original disk-dual basis. The existing sphere
realization and embedded dual graph do not identify that punctured sphere
with this region with its fixed holes and basing paths. The consecutive-hole
family proved here is not that identification and is not asserted to extend
to it. No such identification is inferred from planarity alone.

The planar graph coordinates are smooth only off the walls. The new
vertical wall extensions are smooth across both junctions, but are not yet
joined simultaneously to the selected cap arcs or to #2174's ±1/2 helix
endpoints. Those compatible smooth joins remain to be constructed. Complete smooth cuff annuli,
the classes `x_i x_j⁻¹` with face zero trivial, and simultaneous complementary
pants with coverage, both-side incidence and every exact parametrized leg
equation are still missing. An algebraic peripheral relation alone would not
supply the consumed `SurfacePantsComplement` geometry.

The unchanged decision-12 theorem and #2149 assembly can transport that full
source geometry once constructed. No source input is replaced, and no new
cited statement, admission, sorry, axiom or native decision procedure is added.
The three inherited standard topology admissions and Detection's joint
existence admission remain. Main.lean, PLAN.md, Detection.lean and
External/DiffTopKnotBar.lean are unchanged from #2174. No worker's bar-splitting
branch is imported.

## Landing and verification

[P106](P106-C7-planar-pants.md) now gives exactly 45 source versions for the
current conditional assembly and partial wall/cap results, relative to main
`c0540f1be9462e1d13a90e0892f43ad98a49f294`. A recursive import audit from the
six documented roots visits 1,202 project modules. Its required source
versions are exactly P119's 41 files and these four cap modules. The sole
additional raw byte difference is the inherited older WebBoundary.lean;
retain main's version. The bypassed exterior geometry and #2167's arcs are
still excluded. This is an import audit, not an independently built selective
cherry-pick, and it does not certify an unconditional final C7 landing set.

After the final Lean edit, `python3 scripts/generate-lint-imports.py` ran
immediately before full local `nice -n 10 lake build` (35,497 jobs), which
passed without warnings, and again immediately before full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All four new
modules occur in the generated import list. All 53 public declarations in
the new modules were checked with `#print axioms`; the only kernel axioms
reported are `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
Focused elaboration, protected-file byte comparisons, note links, unique
paper-issue identifiers, the exact 45-file table comparison and
`git diff --check` passed. The four Lean modules contain 143, 165, 158 and 92
lines. Baseline full build and lint also passed. Candidate filenames were checked
against main, 49 available C7/main references and the initial open PR list.
Only shared packages are used, with sequential Lake processes and the
required disk, available-memory and load checks. The worktree's own build
output is removed after the final push.

## Paper check

No false assertion or newly established paper gap was found at X 1489–1496
or 1512–1522. The cap-height correction concerns this explicit formal model;
the proved graph maps implement that correction. The incomplete simultaneous
source geometry remains the existing PI-040 formalization obligation, whose
row is updated with the exact partial result. No new issue ID is introduced.
