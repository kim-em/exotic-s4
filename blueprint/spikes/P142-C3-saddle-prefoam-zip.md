# C3 saddle disk and its elementary prefoam

Worker `p142-c3-saddle-prefoam-zip`; [PR #2240](https://github.com/kim-em/exotic-s4/pull/2240).
This builds on [#2230](https://github.com/kim-em/exotic-s4/pull/2230), at
`5f1178b10ca2e85555a379109433ba36db2a6043`. The target is main. #2230 has merged, and current main through
`67d6e95f52` is merged into this branch. The completed scope is the first requested step of the movie route
for [#2033](https://github.com/kim-em/exotic-s4/issues/2033).

## Entire saddle disk

`FoamSaddlePatches` cuts the same compact saddle from #2230 into its four
closed pieces, indexed by a chronological half and a branch sign. Put
`e = endSign upper`, `b = branchSign negative`, `a = e*timeCoefficient t`.
On each piece `a` is nonnegative. Its signed difference coordinate is
`u = b*(x-e*y)`. Its squared radius satisfies

```
s - 2*a*cutoff(s) = u².
```

The left side is strictly increasing in `s`, since the cutoff is
nonnegative and decreasing. The intermediate value theorem on `[u²,1]`
gives every difference coordinate in `[-1,1]`. Its inverse determines
the nonnegative signed sum `sqrt(2*s-u²)`, and therefore both original
spatial coordinates. No monotonicity of the chronological coefficient
is needed or asserted.

`FoamSaddlePatchCoordinates` uses this calculation to prove a
homeomorphism of each complete closed piece with `[-1,1] × [0,1]`, using
the signed difference and `2*e*(t-1/2)`. Compactness proves continuity of
the inverse. Both chronological and vertical collars are included.

`FoamSaddleTriangleCoordinates` constructs an explicit piecewise linear
homeomorphism of this rectangle with the closed triangle
`{(X,Y) : 0 ≤ X, 0 ≤ Y, X+Y ≤ 1}`. The two halves of the bottom edge map
to its two radial edges. Both inverse identities are proved. The other
three edges map exactly to `X+Y=1`.

`FoamSaddleDiskIdentification` signs these triangles in the four
quadrants. The same chronological half's opposite branches intersect
only at the critical point. Opposite chronological halves meet at
`t=1/2`, where `x*y=0`; every triangle map fixes its actual central arms
pointwise. The finite closed cover therefore gives one continuous map
on the entire saddle. An overlap argument proves global injectivity,
and the four triangle parametrizations prove surjectivity onto
`{|X|+|Y| ≤ 1}`. This is the actual global homeomorphism
`saddleDiamondHomeomorph`, with no omitted component or genus hypothesis.

## Boundary and computed prefoam

`FoamSaddleDiskBoundary` proves that the homeomorphism sends exactly
`t=0`, `t=1`, or `‖p‖=1` to `|X|+|Y|=1`. The extreme difference values
are exactly the vertical sides. This retains both chronological ends
and every side interval in the same boundary cycle.

`FoamSaddleFacet` uses the proved radial homeomorphism between Euclidean
and sum-norm unit balls to parametrize the entire actual saddle by the
standard closed disk. The parametrization is closed embedded and its
range is exactly `saddle`. Exactly its unit circle maps to the complete
geometric boundary. The standard complex circle gives one closed
embedded boundary parametrization whose range is exactly that boundary.

The `PresentedFoam.disk` facet is now realized by that proved disk
parametrization, with its one computed boundary label realized by the
same entire boundary circle. `range_saddleFacet`,
`isClosedEmbedding_saddleFacet`, `saddleFacet_boundary`, and
`range_saddleMarkedCircle` prove the facet and boundary identification.
The abstract facet is undotted with one boundary circle and Euler
characteristic one. With four blue endpoints, the boundary shift in
BHPW (2.18), l.608–615 is two, so the saddle has degree one. Planar
placement preserves the whole closed embedded disk. The reversed
abstract prefoam is realized by the entire chronologically reflected
disk, retaining #2230's actual reflected markings and collars.

The disk and boundary identifications are topological; the boundary
circle has corners at chronological/vertical junctions. No new smooth
parametrization through these corners or compact manifold-with-corners
atlas is claimed. #2230's ambient smooth regular-level surface and
unique height critical point remain unchanged. The global disk type and
complete boundary identification justify the elementary cut-facet
prefoam; smoothing a corner does not enter the proof of these identities.

## Geometric zip and unzip carriers

`FoamZipModel` makes partial progress on the next requested generator.
The two blue subsets cut the same saddle by `x ≥ y` and `x ≤ y`.
Their union is exactly the original saddle and their intersection is
exactly `binding = saddle ∩ {x=y}`. The binding lies at heights at least
one half. The whole red region is

```
R = {(p,t) in closedDisk × [1/2,1] :
       p₀=p₁ and p₀*p₁ ≤ a(t)*b(||p||²)}.
```

It is compact. Its intersection with the entire blue saddle is exactly
the same binding, with no additional intersection. Every red point has
squared spatial radius strictly below one half. Thus the red region
misses the entire prescribed radial side annulus.

The red incoming collar is empty. Its entire outgoing section is the
fixed diagonal interval `p₀=p₁`, `||p||² ≤ arcRadiusSq 0`. A smooth
compact-interval embedding covers exactly that interval; its two
endpoints are the upper blue-arc midpoint positions
`endArc true true 0` and `endArc true false 0`. The whole carrier
`saddle ∪ R` has exact incoming and outgoing product collars of width
one quarter and a common positive radial side collar from both original
blue end markings. Disjoint input disks give disjoint whole placed
carriers. The reflected red region and whole carrier have the exchanged
chronological collars.

This is not yet a completed embedded zip/unzip generator. A smooth
parametrization of the binding, the transverse ordered three-facet
local model and the disk parametrizations of both cut blue pieces and
the red region remain. Their boundary attachments must then be compared
with `ThetaPrefoam.foam`, retaining the positive and negative blue
sides. In particular the red region is not assigned disk genus by an
assumption, and the outgoing carrier is not promoted to a fully marked
bicolored disk-web object by supplying unproved incidence data. The
blue underlying saddle and red region are actual subsets, not a new
geometric existence hypothesis. The zip/unzip diagrams and the
pocket/saddle decomposition were checked against BHPW l.1555–1581 and
PDF pp.31–32; the depicted ordered prefoam identification is not yet
proved in Lean.

## Remaining work

Complete the smooth ordered zip/unzip binding and cut-facet
identifications just described. The full
movie quotient by local relations (2.6)–(2.10), the cylinder expansion,
cup spanning, closed-pairing independence, equality of the local-relation
kernel and evaluation radical, `roundHomEquiv` with the same `FoamCat0`
coefficients, `round_comp`, `round_place`, `round_reflect`, and quotient
associativity, units and interchange remain. Geometric placement and
reflection of the identified disk do not assert those quotient laws.

## Paper check

BHPW l.1007–1067 was checked against the intended next argument. Lemma
3.8(3.3) uses complementary dot subsets and the sign `sgn(ω)`, including
the regular/dual-dot sphere evaluations at l.1033–1035. The cylinder
identity (3.4) uses the actual geometric equality
`ω × [0,1] = sgn(ω) Iω Iω!` and neck cutting, at l.1036–1038. The proof
of Theorem 2.10 then deduces independence from (3.3) and spanning from
(3.4) and closed-foam evaluation, at l.1040–1057. The degree calculation
at l.1058–1067 is for cup foams with closed boundary webs; the four-ended
saddle instead uses the endpoint shift in (2.18). None of the cylinder,
spanning or quotient identities is assumed in this construction. No
discrepancy was established at these lines or l.458–487, 597–627. The
remaining binding generators and quotient comparisons are formalization
obligations. No new paper-issue row is warranted; existing PI-013 and
PI-015 remain.

## Validation

After the last Lean edit and the merge of main through `67d6e95f52`,
full local `nice -n 10 lake build` passed (36,107 jobs), and full local
`nice -n 10 lake lint` passed. `python3 scripts/generate-lint-imports.py`
was run immediately before each. All seven new modules occur in the
generated imports. All 144 new public named declarations were checked
with `#print axioms`; only `propext`, `Classical.choice` and `Quot.sound`
occur, without `sorryAx`. `Main.lean`, `PLAN.md` and dependency pins are
unchanged. There is no new sorry, axiom, `native_decide`, admission,
cited statement, structure field or geometric existence hypothesis.
Filenames were checked against main and all open PR heads before
authoring. No GitHub comments were posted.
