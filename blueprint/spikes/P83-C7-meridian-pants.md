# P83: boundary meridian annuli and truncated-triangle regions

Worker: `p83-c7-meridian-pants`. Explicit stacked base:
[#2120](https://github.com/kim-em/exotic-s4/pull/2120),
`codex-p78-c7-exterior-rounding-cuffs-construction` at `35b75d1b8`.
[#2126](https://github.com/kim-em/exotic-s4/pull/2126) remains draft with
no auto-merge; #2120 must merge first. No GitHub comments.

The task order is the actual boundary annuli and pants with their leg
parametrizations and incidence, then actual based cuff conjugacy, then
smooth rounding. Step 5, pending decision 12 and ribbons are excluded.
This PR completes the annuli and constructs the closed triangle regions
and their unoriented leg circles. It does **not** complete the pants
decomposition or either of the subsequent tasks.

## The whole actual frontier

[ShrunkStarCoordinates.lean](../../ExoticS4/Lib/Simplicial/ShrunkStarCoordinates.lean)
proves that a shrunken closed vertex star is exactly the superlevel set
where its original barycentric coordinate is at least `3/4`.
[KnotBarFacePrismBoundary.lean](../../ExoticS4/Paper/Manifold/KnotBarFacePrismBoundary.lean)
therefore gives exact membership in the compact cap-and-prism union,
including the polar fibres. A contraction of each truncated triangle
towards its own barycentre, together with motion towards the middle
height, approaches every proposed boundary point from outside the union.
It proves actual frontier membership, rather than just containment in
the compact exterior.

[KnotBarExteriorBoundary.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorBoundary.lean)
proves the converse using the suspension quotient and the strict
barycentric inequalities. The actual frontier is exactly the union of
all original truncated-triangle boundary pieces. These include the two
horizontal cap copies and the entire vertical face-disk boundary sectors.
This covering is proved **before** removing the meridian collars.

## All actual meridian annuli

[RectangularCircle.lean](../../ExoticS4/Lib/Topology/RectangularCircle.lean)
uses the maximum-norm unit circle and affine square coordinates, retaining
all four sides. It also supplies a homeomorphism from the usual circle;
no smooth assertion at the square corners is made.
[KnotBarTriangulationEdges.lean](../../ExoticS4/Paper/Manifold/KnotBarTriangulationEdges.lean)
proves that different edge labels have different actual endpoint sets.
[KnotBarMeridianCuffs.lean](../../ExoticS4/Paper/Manifold/KnotBarMeridianCuffs.lean)
places the whole rectangular meridian over every truncated original edge
on the actual frontier, and proves closed embedding and disjointness.

[KnotBarEdgeLinks.lean](../../ExoticS4/Paper/Manifold/KnotBarEdgeLinks.lean)
proves that each actual edge link is a zero-sphere and chooses its two
vertices. Their order is an auxiliary Boolean choice, independent of
positive peripheral orientations.
[KnotBarMeridianAnnulusCoordinates.lean](../../ExoticS4/Paper/Manifold/KnotBarMeridianAnnulusCoordinates.lean)
uses transverse radius `ρ = |2r−1|/16`, the positive and negative normal
weights, and endpoint weights

```
3/4 − (1/2 + ρ)s,    1/4 − ρ + (1/2 + ρ)s.
```

The sphere points stay in the original two incident triangles. The
endpoint weights lie between `3/16` and `3/4`, while the other weights
are at most `1/16`. These bounds recover the original edge from its two
large coordinates, and recover both strip parameters from the actual
sphere point. Continuity across the common edge is proved in the original
finite-coordinate topology.

[KnotBarMeridianAnnuli.lean](../../ExoticS4/Paper/Manifold/KnotBarMeridianAnnuli.lean)
constructs all `3g−3` actual closed embedded annuli on the frontier, proves
their whole closed images pairwise disjoint, and identifies their central
circles pointwise with the original edge meridians. These are dual-edge
meridian annuli, rather than the lateral surfaces of the face prisms.

## Closed triangle regions and actual leg incidence

[KnotBarBoundaryIncidence.lean](../../ExoticS4/Paper/Manifold/KnotBarBoundaryIncidence.lean)
identifies geometric edge containment with the original `pants` incidence.
Its two actual link triangles are exactly the two originally incident
labels. It proves injectivity of the original triangle vertex sets and a
bijection `edgeLinkSideEquiv` between original triangle legs and the two
actual annulus endpoints, preserving the given edge. This geometric side
choice is not identified with the positive orientation in `cuffSide`.

[KnotBarTruncatedPantsRegions.lean](../../ExoticS4/Paper/Manifold/KnotBarTruncatedPantsRegions.lean)
cuts each truncated triangle back to coordinates at least `1/16`. It
constructs `2g−2` nonempty closed embedded double-hexagon regions on the
actual frontier and proves them pairwise disjoint, retaining all vertical
face-disk sectors.
[KnotBarExteriorLegs.lean](../../ExoticS4/Paper/Manifold/KnotBarExteriorLegs.lean)
constructs the whole unoriented leg circle for each original triangle side,
proves closed embedding and containment in its correct region, and proves
that every actual annulus endpoint circle occurs with this incidence.
The three legs in each region are pairwise disjoint.

## Remaining ordered work

The following have **not** been proved:

1. The union of these annuli and central regions is the whole frontier,
   with intersections exactly the corresponding leg circles. The earlier
   covering by the larger truncated-triangle pieces does not give this
   smaller covering automatically. For a point with a small third
   coordinate `ρ ≤ 1/16`, the explicit inverse strip parameter should be
   `s = (3/4−x_i)/(1/2+ρ)`, with normal parameter `(1−16ρ)/2` or
   `(1+16ρ)/2` on its selected link side. Those inverse and intersection
   equations still need Lean proofs, including exhaustion of the square
   perimeter coordinates.
2. A parametrization of each double-hexagon region by the chosen standard
   compact pair of pants, agreeing with the leg maps and their positive
   orientations. Closed embedding, three displayed circles and a finite
   count do not establish this identification. The cyclic sign comparison
   with `cuffSide` and `basedLegWord_relation` is still needed.
3. A based loop along each actual central meridian and its homotopy to
   the corresponding two-face loop. Only then may #2120's proved
   `exteriorPrismDifferencePath_edge_word` be applied to obtain the actual
   cuff word up to conjugacy. No such new cuff-word theorem is declared.
4. Compatible smooth local coordinates and rounding. The inherited sphere
   and disk homeomorphisms are not diffeomorphisms, and none of the new
   topological maps upgrades them to smooth maps.

There is no new structure field, unconsumed mathematical hypothesis,
admission, sorry, axiom or native_decide. Main.lean, PLAN.md, Detection and
its realization interfaces, ExoticS4.lean and all dependencies are unchanged.
The inherited relative Heegaard and stabilization admissions and
Detection's joint-existence admission are not discharged.

## Paper check and validation

X 1489–1496 has the correct exterior-side convention, edge-meridian
incidence and difference words. No new false assertion was found. PI-040
records these additional constructions and remains IMPLICIT for completion
of the oriented pants and the marked smooth identification at 1512–1522.
Its ribbon-placement discussion at 976–978 and 1445–1455 is unchanged;
PI-042 is unchanged. Missing Lean constructions are not a new paper error.

Final full local `nice -n 10 lake build` passed (35,439 jobs), without
warnings. Final full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each command and includes all twelve new
modules. All 146 new public named declarations were checked with
`#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx`. Baseline and interim full build and lint also passed.

Every new filename was checked against main and the stack. The twelve new
Lean files have 83, 78, 110, 136, 211, 129, 358, 190, 86, 162, 166, 90
lines; all are below 1,000 lines. Note links resolve, paper-issue IDs are
unique, and `git diff --check` passes. Prepared shared packages only; one
Lake process at a time and the prescribed disk, memory and load checks.
Worktree build output is removed after the final push.
