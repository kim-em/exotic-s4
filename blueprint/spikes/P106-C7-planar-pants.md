# P106: smooth wall circles and the remaining planar source pants

Worker `p106-c7-planar-pants`; draft [#2152](https://github.com/kim-em/exotic-s4/pull/2152),
stacked on [#2149](https://github.com/kim-em/exotic-s4/pull/2149) at `7bd4fbd1a`.
Keep draft, auto-merge off, and land the C7 stack by hand.

**Incomplete.** This PR proves the whole-circle classes at every transverse
level of every existing smooth inner wall. It does not construct the full
edge-indexed source pants and does not make audit items 2 or 6–7 unconditional.
There is no unconditional final landing route to certify yet.

## What is proved

[PlanarHandlebodyWallLevelWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallLevelWords.lean)
uses the existing `wallCollar` without rebuilding its coordinates. For every
wall label and real transverse parameter `s`, `wallLevelCircle` is a smooth
closed embedded circle. Distinct wall/level pairs have disjoint images. The
motion from level zero to level `s` is an explicit homotopy through embeddings
in the actual intrinsic boundary. Naturality of the fundamental groupoid
compares the entire loops using the actual trace of this motion.

For inner wall `i`, `wallLevelTail` is the original solid tail followed by
this trace. `wallLevelBasedLoop_class` proves that the whole positively
parametrized angular circle has class `(cutDualLoop i)⁻¹`, at every level.
`wallLevelBasedLoop_symm_class` proves the positive disk-dual class for the
reversed whole loop. The moving basepoint and both copies of the tail are
retained. These results apply to all genera, not just the three reference
walls. They use no Heegaard or decision-12 admission.

## Exact stopping point

Only the three edges incident to face zero have the corresponding single-wall
words. The other `3g-6` edge words involve two different nonreference vertices.
The existing `cuffWord_not_isConj_innerWall` in
[KnotBarWallCuffObstruction.lean](../../ExoticS4/Paper/Manifold/KnotBarWallCuffObstruction.lean)
excludes a single inner-wall generator in either direction, even after changing
the basing path. The new level calculation shows that moving to another
transverse level does not change this obstruction. It does not exclude more
general embedded curves passing through several wall regions.

A simultaneous construction must still connect the wall geometry into smooth
embedded edge curves, prove their disjointness and their two-generator
classes, and parametrize all complementary open pants with the prescribed
incidence and exact leg parameters. Neither the existing based angular
products nor a boundary of a product cutting disk supplies those curves: the
former revisit their basepoint and the latter are nullhomotopic in the solid.
The first nonreference smooth cuff annulus in a full compatible system remains
unconstructed. No smooth classification statement, source-existence hypothesis,
or new structure field is added in its place.

Consequently the `SurfacePantsComplement` and solid cuff-class hypotheses of
`exists_knotPantsRealization_of_initialSplitting` and
`ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants` remain
explicit. The inherited conditional stabilization, prescribed words, smooth
transfer by the unchanged approved `exists_planarPositiveDiffeomorph`, and
two-bar assembly are exactly those of #2149. Neither `Detection.lean` nor its
joint-existence admission changes.

The separately developed [#2148](https://github.com/kim-em/exotic-s4/pull/2148),
following [#2145](https://github.com/kim-em/exotic-s4/pull/2145), now constructs
selected surface disks and disjoint negative products. At checked tip
`9d77b7e90`, its description explicitly leaves the enlarged exterior
identification, actual-foot attachment, full bar splitting, complete disk
systems and Section 6.4 decomposition open. There is no full exterior-first
`BarHeegaardSplitting` constructor to import. Its input therefore remains
explicit; copying the disk-selection files would not discharge it.

## Framed surgery ribbons

The standing review at
`/home/kim/spc4-work/decisions/ref-c7-ribbon-check.md` checks that X 976–978 and
1445–1455 records these ribbons for [M]. X 923–925 and 964–965 explicitly identify
that purpose. They are unnecessary for `Main.lean`, `KnotBarPantsRealization`
and `ReducedDetectionPin`. Their absence is not an outstanding C7 obligation
for Main; the contrary classifications in older P75/P103 discussions are
superseded by this review. This PR does not build them or add a ribbon field.

The first part of X 1445–1451, constructing the bar splitting from the exterior
and the boundary one-handle, remains independently relevant to X 3421–3541 and
Theorem 6.8. Omitting the ribbons does not discharge that decomposition. PI-040
records both distinctions.

## Minimal files for the current proved route

Updated by [P141](P141-C7-access-words.md), draft
[#2235](https://github.com/kim-em/exotic-s4/pull/2235), based on #2220 at
`d0f937e3daff89c4697a3e87f1a426596f832319`. #2167's opposite-face arcs remain unused and excluded.

This is the **file-selective dependency set for the current conditional
assembly and partial wall and cap results**, relative to main at
`265700e18088a99c58341645b91d0b277cafe262`. It is not a completed C7 landing.
A recursive import audit from `DetectionPlanarPants`,
`PlanarHandlebodyWallComplement`, `PlanarHandlebodyWallHelices`,
`PlanarHandlebodyCapHeights`, `PlanarHandlebodyCapArcs`,
`PlanarHandlebodyCapJunctions`, `PlanarHandlebodySemicircleEmbedding`,
`KnotBarHamiltonianBasis`, `SurfacePantsCuffRegularity` and
`PlanarHandlebodyLowerCuffWords` visits 1,224 project modules. The table
contains exactly 65 required C7 source versions beyond that main revision:
P136's 62 and P141's three modules. The inherited
older `WebBoundary.lean` is the additional non-C7 byte difference; retain
main's version, which includes `BicoloredWeb.reverse`.

P130 parametrizes the full semicircle arcs, identifies both junctions in
the Hamiltonian order and constructs simultaneous disjoint full wall
paths. P136 proves that each entire continuous helical circle map is a
closed embedding. Its full class in the solid is the left angular turn
times the inverse right turn transported along the actual lower cap arc.
With the displayed right-based tail the nonreference class is
`c x_i c⁻¹ x_j⁻¹`, where `c` is an explicitly defined actual access loop;
its word in the fixed basis remains uncomputed. For reference edges the
whole standard circle traversal has exactly the prescribed `cuffWord`
in `hamiltonianFreeBasis`, allowing inversion. This proves the full
face-zero cuff statement rather than merely a zero outer-wall turn.

The consumer's smooth annuli force its exact cuff parametrizations to be
smooth embeddings; this implication is now proved. The continuous cuffs
therefore still need simultaneous smooth joins and smooth annular
coordinates, followed by all complementary smooth pants with exact
peripheral parameters. The upper-page difference words remain open. No
source input of #2149 is discharged and items 6–7 remain conditional.

P141 checks that both caps already use exactly the same parametrized planar
arc for every edge. The vertical rectangle is nullhomotopic, while the two
helical turns retain their access-path comparison. For every lower-page
edge, new compatible basing paths lie in the actual contractible central
region; the corresponding access loop is proved nullhomotopic. The entire
continuous circle, with its standard angular traversal, has the prescribed
original `cuffWord` in `hamiltonianFreeBasis`, up to conjugation and inversion.
Face zero is included by P136's reference-edge theorem. No arc or helix is
changed. Nullity of P136's original, arbitrarily angularly based access loop
is not asserted.

Upper-page access words remain uncomputed. For every refinement, seed edge
16 has diameter endpoints 9 and 15, and its actual arc contains `12+3i`,
which is outside `PlanarCore`. Thus the same central contraction does not
cover all edges. This is not a proof that an upper cuff has the wrong class
or that its actual access loop is nontrivial. Matching cap projections alone
has not supplied the missing comparison with the fixed disk-dual tails.
Simultaneous smooth joins, full smooth annuli and complementary pants with
coverage, original triangle incidence and exact peripheral relations remain
unconstructed. No source input of #2149 is discharged and items 6–7 remain
conditional. The independent bar splitting is p140's #2231.

These are the versions in the stacked tip. This is an import audit, not a
separately built selective cherry-pick.

| Source draft PR | Files needed beyond that main revision |
|---|---|
| [#2062](https://github.com/kim-em/exotic-s4/pull/2062) | [BarRelativeStabilization.lean](../../ExoticS4/Paper/Manifold/BarRelativeStabilization.lean), [KnotBarInitialSplitting.lean](../../ExoticS4/Paper/Manifold/KnotBarInitialSplitting.lean) |
| [#2064](https://github.com/kim-em/exotic-s4/pull/2064) | [ClosedHandles.lean](../../ExoticS4/Lib/HomotopySphere/VanKampen/ClosedHandles.lean), [BarHeegaardFreeGroup.lean](../../ExoticS4/Paper/Manifold/BarHeegaardFreeGroup.lean), [KnotBarStabilization.lean](../../ExoticS4/Paper/Manifold/KnotBarStabilization.lean) |
| [#2069](https://github.com/kim-em/exotic-s4/pull/2069) | [KnotBarStabilizedBasis.lean](../../ExoticS4/Paper/Manifold/KnotBarStabilizedBasis.lean) |
| [#2080](https://github.com/kim-em/exotic-s4/pull/2080) | [PlanarHandlebodyProduct.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyProduct.lean), [SmoothPlanarHandlebody.lean](../../ExoticS4/Paper/Manifold/SmoothPlanarHandlebody.lean) |
| [#2083](https://github.com/kim-em/exotic-s4/pull/2083) | [PlanarHandlebodyFunction.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyFunction.lean), [PlanarHandlebodyWalls.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWalls.lean), [KnotBarModelWalls.lean](../../ExoticS4/Paper/Manifold/KnotBarModelWalls.lean) |
| [#2086](https://github.com/kim-em/exotic-s4/pull/2086) | [PlanarHandlebodyCuts.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCuts.lean), [PlanarHandlebodyCutCircles.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCutCircles.lean), [KnotBarModelCuts.lean](../../ExoticS4/Paper/Manifold/KnotBarModelCuts.lean) |
| [#2089](https://github.com/kim-em/exotic-s4/pull/2089) | [PlanarHandlebodyCore.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCore.lean), [PlanarHandlebodyFreeGroup.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyFreeGroup.lean), [PlanarHandlebodyHandles.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyHandles.lean), [KnotBarModelFreeGroup.lean](../../ExoticS4/Paper/Manifold/KnotBarModelFreeGroup.lean) |
| [#2092](https://github.com/kim-em/exotic-s4/pull/2092) | [ClosedHandlePaths.lean](../../ExoticS4/Lib/HomotopySphere/VanKampen/ClosedHandlePaths.lean) |
| [#2101](https://github.com/kim-em/exotic-s4/pull/2101) | [PlanarHandlebodyEuler.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyEuler.lean), [PlanarHandlebodyBoundaryConnected.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyBoundaryConnected.lean), [PlanarHandlebodyBoundaryCover.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyBoundaryCover.lean) |
| [#2102](https://github.com/kim-em/exotic-s4/pull/2102) | [PlanarHandlebodyWallCuts.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallCuts.lean) |
| [#2108](https://github.com/kim-em/exotic-s4/pull/2108) | [PlanarHandlebodyWallCollars.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallCollars.lean), [PlanarHandlebodyWallCrossings.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallCrossings.lean) |
| [#2110](https://github.com/kim-em/exotic-s4/pull/2110) | [PlanarHandlebodyWallLoopPaths.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallLoopPaths.lean), [PlanarHandlebodyWallLoopWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallLoopWords.lean) |
| [#2134](https://github.com/kim-em/exotic-s4/pull/2134) | [DiffTopKnotBar.lean](../../ExoticS4/External/DiffTopKnotBar.lean), [BarHeegaard.lean](../../ExoticS4/Paper/Manifold/BarHeegaard.lean), [BarPositiveIdentification.lean](../../ExoticS4/Paper/Manifold/BarPositiveIdentification.lean), [KnotBarPositiveIdentification.lean](../../ExoticS4/Paper/Manifold/KnotBarPositiveIdentification.lean), [KnotBarModelPantsRealization.lean](../../ExoticS4/Paper/Manifold/KnotBarModelPantsRealization.lean), [PlanarPositivePantsTransport.lean](../../ExoticS4/Paper/Manifold/PlanarPositivePantsTransport.lean), [SurfacePantsComplement.lean](../../ExoticS4/Paper/Manifold/SurfacePantsComplement.lean), [SurfacePantsTransport.lean](../../ExoticS4/Paper/Manifold/SurfacePantsTransport.lean) |
| [#2149](https://github.com/kim-em/exotic-s4/pull/2149) | [DetectionPlanarPants.lean](../../ExoticS4/Paper/DetectionPlanarPants.lean), [KnotBarStabilizedModelPants.lean](../../ExoticS4/Paper/Manifold/KnotBarStabilizedModelPants.lean) |
| [#2152](https://github.com/kim-em/exotic-s4/pull/2152) | [PlanarHandlebodyWallLevelWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallLevelWords.lean) |
| [#2160](https://github.com/kim-em/exotic-s4/pull/2160) | [PlanarHandlebodyWallComplement.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallComplement.lean) |
| [#2174](https://github.com/kim-em/exotic-s4/pull/2174) | [PlanarHandlebodyWallHelices.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWallHelices.lean), [PlanarHandlebodyCapHeights.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapHeights.lean) |
| [#2182](https://github.com/kim-em/exotic-s4/pull/2182) | [PlanarHandlebodyCapGraphs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapGraphs.lean), [PlanarHandlebodyCapSmooth.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapSmooth.lean), [PlanarHandlebodyCapArcs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapArcs.lean), [PlanarHandlebodyCapJunctions.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapJunctions.lean) |
| [#2095](https://github.com/kim-em/exotic-s4/pull/2095), now used by P125 | [FiniteStellar.lean](../../ExoticS4/Lib/Simplicial/FiniteStellar.lean), [KnotBarPantsSeedSphere.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsSeedSphere.lean), [KnotBarPantsSphere.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsSphere.lean), [KnotBarPantsDualGraph.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsDualGraph.lean) |
| [#2188](https://github.com/kim-em/exotic-s4/pull/2188) | [KnotBarPantsHamiltonian.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsHamiltonian.lean), [KnotBarPantsTwoPage.lean](../../ExoticS4/Paper/Manifold/KnotBarPantsTwoPage.lean), [PlanarHandlebodyCapDrawing.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCapDrawing.lean), [KnotBarHamiltonianBasis.lean](../../ExoticS4/Paper/Manifold/KnotBarHamiltonianBasis.lean), [KnotBarTriangulationEdges.lean](../../ExoticS4/Paper/Manifold/KnotBarTriangulationEdges.lean) |
| [#2204](https://github.com/kim-em/exotic-s4/pull/2204) | [PlanarHandlebodySemicircleIntervals.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleIntervals.lean), [PlanarHandlebodySemicircleArcs.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleArcs.lean), [PlanarHandlebodySemicircleEndpoints.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleEndpoints.lean), [PlanarHandlebodySemicircleHelices.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleHelices.lean) |
| [#2220](https://github.com/kim-em/exotic-s4/pull/2220) | [PlanarHandlebodyJunctionWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyJunctionWords.lean), [PlanarHandlebodyHelicalLoopClasses.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyHelicalLoopClasses.lean), [PlanarHandlebodySemicircleEmbedding.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodySemicircleEmbedding.lean), [SurfacePantsCuffRegularity.lean](../../ExoticS4/Paper/Manifold/SurfacePantsCuffRegularity.lean) |
| [#2235](https://github.com/kim-em/exotic-s4/pull/2235) | [PlanarHandlebodyCuffAccess.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCuffAccess.lean), [PlanarHandlebodyLowerJunctionWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyLowerJunctionWords.lean), [PlanarHandlebodyLowerCuffWords.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyLowerCuffWords.lean) |

The original relative-Heegaard admission from
[#2043](https://github.com/kim-em/exotic-s4/pull/2043) is retained in #2134's
final external file. The initial-splitting construction from
[#2045](https://github.com/kim-em/exotic-s4/pull/2045) is retained in #2062's
final `KnotBarInitialSplitting`. Those are provenance prerequisites; they do
not add another current file beyond the table. A whole-branch merge preserves
the existing stack history, including unused exterior work. A selective landing
would need to preserve the approved admission statements and their provenance.

For the specifically requested later drafts:

| Draft | Use by the current direct source route |
|---|---|
| [#2120](https://github.com/kim-em/exotic-s4/pull/2120) | No module from its own face-prism basis changes. |
| [#2126](https://github.com/kim-em/exotic-s4/pull/2126) | No module from its own exterior annulus/triangle changes. |
| [#2137](https://github.com/kim-em/exotic-s4/pull/2137) | No module from its own exterior cuff-word changes. |
| [#2141](https://github.com/kim-em/exotic-s4/pull/2141) | Its merge brings in #2134, whose eight required files are listed above; its own hexagon-coordinate changes are unused. |
| [#2144](https://github.com/kim-em/exotic-s4/pull/2144) | Its two local hexagon-rounding modules are unused. |

All 24 exterior modules listed by P103 are absent from the recursive imports
of all ten audited root modules. They remain in the repository. All filenames below
are under `ExoticS4/Paper/Manifold/`:

```text
KnotBarClosedFaceDisks
KnotBarFacePrisms
KnotBarFacePrismBoundary
KnotBarFacePrismCore
KnotBarFacePrismHandles
KnotBarFacePrismBasis
KnotBarExteriorBoundary
KnotBarExteriorDecomposition
KnotBarExteriorIntersections
KnotBarExteriorLegs
KnotBarExteriorLegWords
KnotBarExteriorMeridianPaths
KnotBarExteriorCuffWords
KnotBarMeridianAnnuli
KnotBarMeridianAnnulusCoordinates
KnotBarMeridianAnnulusHomotopy
KnotBarMeridianCuffs
KnotBarAnnulusInverse
KnotBarBoundaryIncidence
KnotBarEdgeLinks
KnotBarTruncatedPantsRegions
KnotBarHexagonCoordinates
KnotBarHexagonRounding
KnotBarHexagonPeripheralRounding
```

The optional `KnotBarSolidSphereComparison` is also not imported.
P125 reduces `KnotBarTriangulationEdges` to its actual combinatorial
imports, so using edge-label injectivity no longer pulls that optional
comparison into this route. `KnotBarEdgeLinks` now explicitly imports
`KnotBarCuffNontrivial`, whose endpoint inequality it previously obtained
transitively. This one-line repair is needed when building the entire
stack, but is not imported by these ten roots and does not add a
selective source version to the table. The
boundary-handle route is a separate unfinished input. A future successful
source construction may change the minimum, so this note makes no claim that
these are all files required by a future unconditional proof.

## Original P106 verification and paper check

The 11 new public declarations have only `propext`, `Classical.choice` and
`Quot.sound` as kernel axioms, with no `sorryAx`. The three inherited standard
topology admissions and Detection's joint-existence admission remain. The
approved external file, Main.lean and PLAN.md are unchanged from #2149. No
sorry, axiom, native_decide, new cited statement or dependency change is added.

No false claim in X 1489–1496 or 1512–1522 was found. The unfinished simultaneous
source pants are the existing PI-040 formalization obligation. The ribbon
review corrects the formalization's scope, not the paper. After the final Lean edit, `python3 scripts/generate-lint-imports.py` ran
immediately before the full local `nice -n 10 lake build` (35,479 jobs), which
passed without warnings, and again immediately before the full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. The new module is
included. Baseline full build and lint also passed. Protected-file comparisons,
local note links, unique paper-issue IDs, the exact 38-file import audit,
absence of all 24 bypassed modules and `git diff --check` passed. The new Lean
module has 119 lines. Its filename was checked against main and 49 fetched C7
branches before creation. Shared packages only, one Lake process at a time,
within disk, available-memory and load limits. No dependency or upstream
Lean/Lake changes. This worktree’s own build output is removed after pushing.


P111’s recursive import audit visits 1,198 project modules. Relative to main
`33fed60fbf51044525c0dc0d25fcc11f167a5fd9`, the 39 versions in the table
are the exact selective set for the conditional assembly, wall classes and
inner-wall complement results. An additional raw byte difference is the
inherited older `ExoticS4/Lib/Gl2/Blanchet/WebBoundary.lean`, which lacks
main’s `BicoloredWeb.reverse` abbreviation. Retain main’s version of that
file. The audit excludes all 24 exterior modules above and the optional
`KnotBarSolidSphereComparison`. It is not a separately built reduced
cherry-pick. The new module and #2156’s obstruction are not needed by the
existing conditional assembly itself; neither is a substitute for the
missing simultaneous pants construction. Do not land #2156 on its own.
No final unconditional C7 landing set is established.

Worker p110’s [#2159](https://github.com/kim-em/exotic-s4/pull/2159) is a
documentation-only audit, not a whole-bar splitting constructor. It follows
the actual C7 surface into `InitialPageMarking` and the Section 6.4 sewing.
It does not discharge the compatible splitting input, and P111 imports no
files from that draft. The already-existing whole-bar conditional theorem
in #2149 remains valid; it does not construct C8 for the selected marking.
