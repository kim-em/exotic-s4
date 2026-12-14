# C7 collar reparametrization after retained-annulus straightening

Worker `p120-c7-collar-reparam`, draft
[#2176](https://github.com/kim-em/exotic-s4/pull/2176), explicitly stacked on
[#2168](https://github.com/kim-em/exotic-s4/pull/2168) at `0173490b82`.
Target main. Keep draft and auto-merge disabled. All prerequisites of
#2168 must merge first. No GitHub comments.

The collar absorption in step 1 is proved. The actual feet are explicitly
transported to disjoint closed rectangles on the original boundary torus.
Transport from those rectangles to #2148's selected lower disks, the
complete compatible bar splitting, stabilization and the adapter to #2149
remain open. The same-splitting requirement of
[#2159](https://github.com/kim-em/exotic-s4/pull/2159) is retained.
The independent planar cuffs belong to p119 and are excluded.

## The retained product is an explicit collar

[`SatelliteRetainedAnnulusRadial.lean`](../../ExoticS4/Paper/Manifold/SatelliteRetainedAnnulusRadial.lean)
parametrizes the concrete straightened retained region from #2168.
Translate its midpoint to zero and let

`C = [-1/2,1/2] + {v in C : |v| < 1/4}`,

where the segment is real. Let `G` be the Minkowski functional of `C` and
let `B` be the Minkowski functional of the open radius-two disk centered
at `-1/2`. The function measuring distance to the real segment is proved
by explicit clamping of the real coordinate. Its inequalities identify
membership in `C` and its closure, so the retained region in the original
outer disk is exactly `1 <= G(z-1/2)`. The two inner semicircles and the
joining segments are included in this comparison.

For the original outer circle parameter `w`, put `u = 2w - 1/2`.
The annulus parametrization is

`F(w,t) = 1/2 + ((1 + (G(u)-1)t) / G(u)) u`.

One has `B(u)=1` and `G(u)>1`. Both directions of the homeomorphism are
explicit. For a retained point put `v=z-1/2`, `a=B(v)` and `g=G(v)`.
The inverse angle is `(a^(-1)v+1/2)/2` and its depth is

`t = a(g-1)/(g-a)`.

The strict inequality `a<g` proves the denominator is nonzero. The bounds
`g>=1` and `0<a<=1` put this depth in the closed unit interval. The formulas
prove both inverse identities; compactness supplies inverse continuity.
At depth one the image is exactly `2w`, with the original outer-cuff
parameter. No classification of annuli is invoked.

`retainedCollarCoordinates` combines this map with #2168's straightening
and rearranges the product factors into `((angle,height),depth)`. It sends
`retainedAnnulus q` to `(q,1)` pointwise. Both actual feet have inner gauge
one, so `retainedCollarCoordinates_foot` sends each to
`((collarFootAngle i q,q.height),0)`, including all rectangle edges.

[`SatelliteCollarReparametrization.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarReparametrization.lean)
transports the exact complement pushout to these product-collar
coordinates. Its collar inclusion is closed embedded and meets the
original exterior exactly at the depth-one face. The comparison preserves
the original exterior and both actual feet.

## Explicit absorption in the actual exterior

[`SatelliteCollarAbsorptionPlane.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarAbsorptionPlane.lean)
uses longitude `x` and inward normal coordinate `y+1`. The original
rectangle is `|x|<=2, |y|<=1`; the added collar rectangle is
`|x|<=1/2, -2<=y<=-1`. Define the positively homogeneous functions

- `R(x,y) = max(|x|/2, |y|)`;
- `Q(x,y) = max(2|x|, max(y,-y/2))`;
- `A(x,y) = min(R(x,y), Q(x,y))`.

The unit sublevel of `A` is exactly the union of those two rectangles.
The maps `z -> (A(z)/R(z))z` and `z -> (R(z)/A(z))z`, with their defined
value zero at zero, are inverse homeomorphisms of the plane. The bounds
`R<=2A` and `A<=R` prove continuity at zero. Restriction gives the required
homeomorphism of the closed sections. It fixes the two side edges, the
top edge and the bottom edge outside the attaching interval. On the
inner edge its exact value is `(x,-2) -> (x/2,-1)`.

[`SatelliteCollarAbsorptionEmbedding.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarAbsorptionEmbedding.lean)
embeds the target rectangle by the actual map

`(w,x,y) -> knotBoundaryCollar ((w, Circle.exp x), y+1)`.

The longitude range `[-2,2]` lies strictly inside `(-pi,pi)`, so the
principal argument proves injectivity, including the edges. The source
rectangle union is mapped into the actual cut complement by the original
exterior on its upper rectangle and the actual retained collar on its
lower rectangle. The two maps agree on their common face and paste
continuously. The exact collar/exterior overlap proves injectivity, so
the source is closed embedded as well. The entire retained product, not
just a small neighborhood of its outer cuff, is included.

[`SatelliteCollarAbsorption.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarAbsorption.lean)
pastes this local homeomorphism with the identity outside the open
longitude-normal rectangle. That rectangle is proved open in the actual
exterior, including its zero normal slice. Both closed covers have the
same overlap, proved pointwise using the fixed-edge calculation. Their
pushouts produce

`cutComplementHomeomorph p hp : cutComplement p hp ≃ₜ Exterior p hp`.

`cutComplementHomeomorph_source` identifies its full local formula.
`cutComplementHomeomorph_exterior_of_notMem` proves pointwise identity
outside the open rectangle. This is an actual exterior comparison, not
the original exterior inclusion, which omits retained-product points.

The exact foot formula is

`cutComplementHomeomorph (feetInComplement (i,q))`
`  = knotBoundary (collarFootAngle i q, exp((q.height-1/2)/2))`.

The transported rectangles are proved closed embedded and pairwise
disjoint in the original torus, including all edges. The normal coordinate
is zero. This proves absorption and the first boundary identification of
the feet without a new geometric hypothesis.

## Remaining construction and stopping point

The missing next map must carry these two explicit torus rectangles to
`S.surfaceDiskBoundary i` from #2148, with disk parametrizations matched,
and extend through a boundary collar. It must be constructed for the
given exterior splitting `S`, preserving its original smooth splitting
surface and the required old co-core neighborhoods. No such ambient
boundary transport is supplied here or replaced by an existence field.
The present fixed physical collar rectangle has not been chosen relative
to `S`, so this PR asserts no pointwise preservation of `Sigma_K` by that
particular absorption map. A version localized in a sufficiently small
negative collar, followed by the compatible disk transport, is needed
before constructing the new splitting. The arbitrary topological
complete-compression product is not asserted to be smooth.

After that transport, construct the smooth tube joining the two selected
surface disks, the complete positive and negative disk systems of sizes
`h+1` and `h-1`, and their complete-compression homeomorphisms. Smoothness
is required for the surface embedding and ambient co-core neighborhoods;
the collar absorption proved here is topological. Stabilizations must be
performed in the exterior while preserving the Section 6.4 data, and the
adapter must use #2149's supplied-splitting assembly instead of #2045's
whole-bar constructor. Those steps are not constructed in this draft.

## Assumptions and paper check

No new `sorry`, axiom, `native_decide`, cited statement, admission,
structure field or substitute geometric hypothesis. The inherited
relative Heegaard existence and Detection's joint-existence admissions
remain. `External/DiffTopKnotBar.lean`, including
`exists_relativeHeegaardSplitting`, is unchanged from #2130.
`Main.lean`, `PLAN.md`, dependencies and upstream Lean/Lake are unchanged.

No false assertion or new paper discrepancy was established at X
1445–1451, 1456–1461, 3421–3425 or 3532–3541. The boundary-disk transport,
smooth compatible splitting and stabilization are still formalization
obligations. PI-040's independent framed surgery-ribbon qualification at
X 976–978 and 1445–1455 remains open. The paper-issues table is unchanged.

## Validation

All five new modules pass focused elaboration. After the final Lean edit,
CILint was regenerated immediately before full local
`nice -n 10 lake build` (34,945 jobs), which passed without warnings,
and again immediately before full local `nice -n 10 lake lint`, which
passed. All 64 new public declarations were checked individually with
`#print axioms`; none uses `sorryAx` or any axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.
All new filenames were checked against main and all 63 listed open PR
heads before publication. Shared packages only, within disk, memory and load limits. The axiom
audit was briefly started while the lint command was still finishing;
both completed successfully. This was a lapse in the one-Lake-process
rule, and no further overlapping Lake commands were launched. The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. The worktree's own build output is
removed after the final push.
