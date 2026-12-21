# P76: C7 closed face disks and the exterior construction

Worker: `p76-c7-exterior-model`. Base: [#2117](https://github.com/kim-em/exotic-s4/pull/2117),
`codex-p75-c7-design-audit-exterior` at `69bcdb85c`. Draft; auto-merge disabled.

This continuation proves the initial **topological** part of step 1 of the
[P75 audit](P75-C7-design-audit.md), uniformly at genus `27+n`.
Neither `exists_c7_face_prism_exterior` nor `c7_exterior_cuff_word` is proved
or declared. The order of the task is retained: step 2 has not been started
in place of the missing smooth construction in step 1.

## Closed disks from the finite stellar geometry

[ShrunkStar.lean](../../ExoticS4/Lib/Simplicial/ShrunkStar.lean) constructs the
actual affine contraction `x ↦ x/4 + 3v/4` of a finite closed vertex star.
It is a closed embedding onto a compact set, lies in the corresponding
open star, fixes its original vertex, and has exactly that vertex as its
unique maximal barycentric coordinate. The sets at distinct vertices are
disjoint. The whole closed star, including its link, is retained.

[KnotBarClosedFaceDisks.lean](../../ExoticS4/Paper/Manifold/KnotBarClosedFaceDisks.lean)
uses the already proved stellar two-sphere and its circular vertex links
to parametrize these closed regions by the closed two-ball. The radial
coordinate on the original star is `1 - x_v`, and after contraction the
original coordinate is `1 - ‖z‖/4`. Thus the complete radius-one boundary
circle has the exact equation `x_v=3/4`; its range is precisely the points
of that disk satisfying this equation. Each circle is closed embedded.

The singleton simplicial-neighbourhood identity for barycentric subdivision
proves that the **whole** chosen closed disk lies in `sphereDualFace v`.
This identifies the face label, rather than merely showing avoidance of
the graph. All closed disks are compact, pairwise disjoint, and avoid the
specified embedded dual graph. Their centres agree with the original
`sphereFaceCentre v`, including vertex zero. No open face is substituted
for a closed disk, and no smoothness is inferred from a homeomorphism.

## Closed prisms and caps in the specified three-sphere

[KnotBarFacePrisms.lean](../../ExoticS4/Paper/Manifold/KnotBarFacePrisms.lean)
puts each entire disk times a closed interval into the actual ambient
three-sphere using the existing suspension homeomorphism. The time
coordinate is `(1+2s)/4`; it never reaches either pole. Every prism is
compact and closed embedded, and different prisms are disjoint.

The two closed polar caps have last coordinate at least `1/2` and at most
`-1/2`, respectively. The prism height is `1/2-s`. Consequently its
intersection with each cap is exactly its full corresponding end disk,
as an equality of sets. The caps are compact and disjoint. Their union
with all the closed prisms is compact and disjoint from the specified
equatorial graph; its complement is exactly the middle open band outside
all the prisms. These statements do **not** assert that this complement
has the required rounded regular-neighbourhood structure.

Every original complete face-crossing path lies in this compact union.
The actual point inclusion into the open graph complement is a closed
embedding, and maps each compact-union path pointwise to the original
`graphComplementFacePath v`. This retains the full nonconstant face-zero
reference path. It is not yet a fundamental-group isomorphism or a basis
of the compact union.

## First missing construction

The remaining obstruction is a construction in Lean, not a contradiction
of the paper. The current sphere placement is supplied only as a
homeomorphism by `KnotBarPantsSphere.lean:226–230`, and the graph placement
uses it in `KnotBarPantsDualGraph.lean:161–172`. The disk parametrizations
above are homeomorphisms as well. None carries the smooth local information
required to apply the regular-level rounding construction through its
images. The smooth polynomial construction of #2080 applies to its own
explicit planar coordinates; it does not prove smoothness of an image
under these sphere homeomorphisms.

To finish step 1, construct compatible local smooth coordinates from the
finite stellar geometry, parametrize the two caps as smooth balls, round
the seams while preserving the disk and annulus intersection equations,
and construct the vertex pants. Prove that the resulting compact smooth
exterior and rounded graph thickening have the same boundary. In particular,
the lateral surfaces of these **face prisms** are not being called the
required **dual-edge meridian annuli**.

Then, in step 2, prove contractibility of the two balls joined through
face zero, instantiate `ClosedHandles` on the remaining prisms, and
homotope each actual embedded meridian through its two adjacent faces.
Only then do `referencePath_difference`, `cuffSide`, and
`basedLegWord_relation` identify the based cuff classes with the ordered
difference words and their required peripheral orientations. No algebraic
basis comparison is substituted for those geometric homotopies.

No optional round-model adapter, marked identification with actual positive
handlebodies (step 5), or surgery ribbons were attempted. Main.lean,
PLAN.md, Detection and its realization interfaces are unchanged. No new
admission, structure field, or additional mathematical hypothesis is added.
The existing relative-splitting and stabilization admissions elsewhere in
the stack, and Detection's joint-existence admission, remain unchanged.

## Paper check and verification

X 1489–1496 has the correct exterior-side convention and face-difference
words. No false statement of X was found. PI-040 remains IMPLICIT for the
unformalized smooth meridian pants at these lines and the marked smooth
identification at 1512–1522; the existing surgery-ribbon discussion at
976–978 and 1445–1455 is unchanged. The missing Lean smooth construction
above is not evidence of a new paper error.

Full local `nice -n 10 lake build` passed (35,383 jobs), without warnings;
full local `nice -n 10 lake lint` passed. The generated CILint imports were
regenerated immediately before each command and include all three new
modules. Kernel axiom checks of all 84 new public named declarations report
only `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`.
`git diff --check` passes, active paper-issue IDs are unique, and the three
new Lean files have 122, 250 and 316 lines. Only the shared prepared package
tree is used, with one Lake process at a time and the prescribed resource
checks. The worktree build output is removed after the final push.
