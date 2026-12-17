# P78: the compact C7 exterior core and face-zero basis

Worker: `p78-c7-exterior-rounding-cuffs`. Explicit stacked base:
[#2118](https://github.com/kim-em/exotic-s4/pull/2118),
`codex-p76-c7-exterior-model-construction` at `4a6996fc4`.
[#2120](https://github.com/kim-em/exotic-s4/pull/2120) stays draft, with
no auto-merge. The prerequisite must merge first. No GitHub comments.

The task is steps 1–2 of the [P75 audit](P75-C7-design-audit.md): smooth
exterior and rounding, face-zero basis, meridian annuli and pants, and based
cuff equations. Smoothness does not follow from the inherited sphere
homeomorphisms. This PR takes the explicitly permitted topological fallback
and completes the compact-union basis. Neither
`exists_c7_face_prism_exterior` nor `c7_exterior_cuff_word` is proved or
declared. There is no step 5 identification and no surgery-ribbon work.

## The actual contractible core

[SuspensionFamilies.lean](../../ExoticS4/Lib/HomotopySphere/VanKampen/SuspensionFamilies.lean)
descends continuous families through the actual unreduced-suspension
quotient, including its polar fibres. It proves that suspension preserves
homotopies, that the suspension of a constant map contracts to a pole, and
hence that the suspension of a contractible space is contractible. The time
families also give explicit ambient point maps, rather than an abstract
homotopy-type comparison alone.

[KnotBarFacePrismCore.lean](../../ExoticS4/Paper/Manifold/KnotBarFacePrismCore.lean)
embeds the full suspension of each original closed face disk in the same
ambient three-sphere. Its actual range is contractible. For each face, the
union of both original caps and that original full prism has the exact
suspension-coordinate condition

```
t ≤ 1/4 or 3/4 ≤ t or x ∈ sphereClosedFaceDisk v.
```

The interval collapse is `t ↦ proj_[0,1](2t−1/2)`, interpolated linearly
with the identity. It fixes the poles, preserves both caps throughout,
preserves the whole core, and ends in the suspended closed face disk.
Factoring the endpoint map through that contractible subspace gives a
nullhomotopy of the actual core identity. In particular, both caps joined
through face zero form a contractible core. No homeomorphism of this core
to a ball, smooth ball parametrization, or rounding is inferred from
contractibility.

## Closed handles and the face-zero basis

[KnotBarFacePrismHandles.lean](../../ExoticS4/Paper/Manifold/KnotBarFacePrismHandles.lean)
constructs `exteriorClosedHandles n` on the actual compact subspace
`closedFacePrismUnion n`. Its core is the actual two-cap face-zero core.
Each other full closed prism is a closed embedded product with the original
closed two-disk. They are pairwise disjoint and meet the core exactly in
their complete two end disks. They and the core cover the whole compact
union. Thus #2064's `ClosedHandles.exists_freeGroup_mulEquiv` proves a free
basis indexed by all nonreference vertices. This is an application to the
specified compact union, not to the open graph complement or another solid.

[KnotBarFacePrismBasis.lean](../../ExoticS4/Paper/Manifold/KnotBarFacePrismBasis.lean)
uses the original complete `closedFacePrismFacePath` paths from #2118,
including the nonconstant face-zero reference. Their based relative loops
are preserved by the **actual point inclusion** into the open graph
complement. Since those images are all the original graph-complement free
generators, the inclusion-induced homomorphism is surjective. The compact
union and graph complement both have the same finite free rank. The proved
Hopfian theorem in `TauCeti.GroupTheory.FreeGroup.Hopfian` therefore makes
that actual inclusion-induced homomorphism injective as well.

This determines `exteriorPrismFreeBasis n` with the existing `BasisLabel n`
labels. Each generator is precisely its original compact face path returned
along the original face-zero path. The inclusion commutes with the **whole**
basis homomorphism and #2098's `graphComplementFreeBasis n`, not only its
rank. `referencePath_difference` gives each ordered two-face loop exactly
the word `vertexWord i * (vertexWord j)⁻¹`, hence `cuffWord e` for the ordered
endpoints of each triangulation edge. These loops are not asserted to be
embedded boundary cuffs.

The use of Hopficity is an implementation choice: it avoids identifying
arbitrary central tails in the closed-handle van Kampen cover. Its two
geometric inputs have both been proved: the compact closed-handle
decomposition and pointwise preservation of all actual face paths. An
abstract isomorphism of two free groups alone would not establish this
point-map comparison.

## Remaining geometric construction

The next unmet part is task (3): the full **boundary** system of `3g−3`
meridian annuli and `2g−2` complementary pants. A concrete topological route
is to use truncated edges and truncated triangles in the finite stellar
sphere: realize the boundary of the compact cap-and-prism union, construct
disjoint strips around the truncated edges in their two incident triangles,
and double the truncated triangular regions across the relevant face-disk
boundary sectors. One must prove the whole-boundary covering and incidence
equations, give actual annulus and pants parametrizations, and check their
positive leg orientations using `cuffSide` and `basedLegWord_relation`.
Those finite-coordinate constructions and equations are not present yet.

Then homotope each **actual boundary meridian**, with its based tail,
through its two adjacent face prisms to the two-face loop. Only at that
point does `exteriorPrismDifferencePath_edge_word` prove the requested cuff
conjugacy. The lateral annuli of the face prisms are not these dual-edge
meridian annuli. No set of arbitrary loop representatives is substituted
for embedded disjoint boundary annuli or complementary pants.

Smooth rounding remains separate: construct compatible smooth local disk
and vertex-pants coordinates, round the seams preserving the required
intersection equations, and identify the resulting smooth exterior and
rounded graph thickening along their common boundary. The inherited sphere
homeomorphisms and the disk homeomorphisms are not diffeomorphisms. The
regular-level construction for the existing planar model does not prove
smoothness after those maps. No smoothing theorem is assumed or admitted.

The first geometric deliverables in steps (1), (3), and (4) therefore remain
open. The topological core, compact-union basis, actual inclusion-induced
isomorphism and difference-path word equations are proved. Main.lean,
PLAN.md, Detection and its realization interfaces, and all dependency files
are unchanged. No new structure field, hypothesis, sorry, axiom or admission.

## Paper check and verification

X 1489–1496 checks out: the exterior-side convention and face-zero
difference words are correct. The construction still needs the boundary
meridian pants, not the positive compression-disk boundaries. This missing
Lean construction is not evidence of a new error in X. PI-040 is updated
with the compact basis and remains IMPLICIT for the geometric and marked
smooth constructions. Its framed-placement discussion at 976–978,
1445–1455 and marked identification at 1512–1522 is unchanged; PI-042 is
unchanged. The inherited relative-splitting and stabilization admissions,
and Detection's joint-existence admission, remain unchanged.

Final full local `nice -n 10 lake build` passed (35,411 jobs), without
warnings; full local `nice -n 10 lake lint` passed. CILint was regenerated
immediately before each command. All 64 new public named declarations were
checked with `#print axioms`: only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`. `git diff --check` passes, and all paper-issue
IDs are unique. The four new modules have 94, 264, 132 and 171 lines. Shared prepared
packages only, one lake process at a time within the disk/memory/load limits.
Worktree build output is removed after the final push.
