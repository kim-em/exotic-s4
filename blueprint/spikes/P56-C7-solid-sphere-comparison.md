# C7 sphere-path comparison with the chosen solid

Worker: p56-c7-solid-sphere-comparison. Base: [#2095](https://github.com/kim-em/exotic-s4/pull/2095), commit `e8db0efaba6330fd632dbf2c0acd996be8382d95`.
Continuation: [#2098](https://github.com/kim-em/exotic-s4/pull/2098).
This PR stays draft, stacked on #2095, with auto-merge disabled. Knot bars only.

## The actual graph-complement group

[The polar regions](../../ExoticS4/Lib/HomotopySphere/VanKampen/SuspensionCover.lean)
are open subsets of the actual suspension quotient. For the union `F` of the
open faces, the northern region consists of `[x,t]` with `t<1` and either
`t<1/2` or `x∈F`. Its contraction is `[x,t] ↦ [x,(1-s)t]`.
The southern region is its reflection. Both contractions descend continuously
through the suspension quotient. In particular these are not merely thickened
hemispheres, which would retain unwanted graph directions across the equator.

[The face cylinders](../../ExoticS4/Lib/HomotopySphere/VanKampen/SuspensionFaceRegion.lean)
are proved homeomorphic to the original open face times `(0,1)`. They are
contractible. The two polar regions intersect exactly in the disjoint union
of these cylinders. Their union omits exactly the equatorial graph.

[The open star cover](../../ExoticS4/Lib/HomotopySphere/VanKampen/SuspensionStarCover.lean)
has one side and one overlap per original face. Its specified paths are the
actual northern and southern halves of the face crossings. Their concatenation
is proved equal as an actual path to the original full crossing, preserving
the two common pole endpoints. [Van Kampen](../../ExoticS4/Lib/HomotopySphere/VanKampen/SuspensionFreeGroup.lean)
then gives a free basis on the nonreference faces; its specified loops cross
the selected face and return through the preferred face.

[KnotBarSphereComplement](../../ExoticS4/Paper/Manifold/KnotBarSphereComplement.lean)
identifies this union with #2095's actual `SphereGraphComplement n`, by the
original sphere suspension homeomorphism. The map preserves all crossing
paths pointwise, including their common endpoints. Thus
`exists_graphComplementFreeBasis` proves the actual complement-group assertion
at X 1493–1496 for every genus `27+n`. The graph remains the original embedded
barycentric dual graph, and its faces retain their original labels. No compact
regular-neighborhood exterior or deformation retraction is substituted for,
or asserted by, this argument.

## Completed face-zero comparison

[KnotBarSolidSphereComparison](../../ExoticS4/Paper/Manifold/KnotBarSolidSphereComparison.lean)
uses the existing `basisVertexEquiv n` to give `graphComplementFreeBasis n`.
Its generator at `j` is exactly the relative class of the actual path through
face `basisVertex j`. Face zero uses its whole actual crossing path; its
relative loop is one by path cancellation.

The concrete isomorphism

```text
sphereSolidGroupEquiv n :
  PathGroup (SphereGraphComplement n) (graphComplementNorth n) ≃*
  PathGroup (ModelHandlebody n) (modelCutBasepoint n)
```

is `(graphComplementFreeBasis n).symm.trans (modelCutFreeBasis n)`.
`sphereSolidGroupEquiv_vertexLoop` sends every actual sphere face loop to
`modelVertexLoop v`, and `sphereSolidGroupEquiv_diskDual` sends every
nonreference face to its original `modelCutDualLoop j`. These are based
classes of specified actual paths on both spaces, not conclusions inferred
from the finite labels or intersection counts alone.

`sphereSolidPathEquiv n` also compares relative path homotopy classes with
the two endpoint pairs matched: north/south in the graph complement and
`modelCutBasepoint n`/`modelReferenceEnd n` on the solid. It is obtained by
returning along the actual reference, applying the group isomorphism, then
following the target reference. `sphereSolidPathEquiv_facePath` sends every
whole actual face-path class to `modelVertexPath v`.
`sphereSolidPathEquiv_reference` sends face zero to the whole nonconstant
`modelReferencePath n`. This completes task (1) in the explicitly allowed
form of an equivalent based-fundamental-group comparison; it does not assert
a diffeomorphism or a continuous comparison map between the ambient spaces.

The ordered actual two-path loop at vertices `v,w` has exactly
`vertexWord v * (vertexWord w)⁻¹` in this free basis. Its image is the class
of the solid's ordered `modelVertexDifferencePath v w`. At an oriented edge
this is exactly `modelCutFreeBasis n (cuffWord e)`, with the existing endpoint
order. An actual embedded boundary cuff has not yet been identified with
that loop, so this equation does not complete task (3).

## Exact remaining task (2)

The missing construction is a compatible smooth diffeomorphism from
`ModelSurface n` to `ModelBoundary n`, with all original annular coordinates,
complementary pants and leg parameters, and an actual geometric comparison
of their inclusions with the graph complement and the chosen cutting disks.
The source is the actual glued smooth pants surface of #2072; the target is
the intrinsic boundary of the chosen smooth planar solid. The existing
`transportedComplement` theorem assumes a diffeomorphism and does not
construct this one. The `g+1` circular wall annuli are not the `3g-3` edge
meridians of the triangulation. Neither the new based-group isomorphism nor
the Euler characteristic identifies those boundary curves.

No full marked diffeomorphism or compact smooth graph exterior has been
constructed here. No extra conditional geometric record replaces it, and no
additional standard fact has been established unavoidable. The earlier PL
regular-neighborhood prerequisite is recorded precisely in [P33](P33-C7-planar-exterior-ribbons.md);
that assertion alone supplies no smooth parametrizations or marked solid
comparison. It is not admitted or used in any new theorem.

In order, task (3) still requires a based homotopy from each actual oriented
boundary cuff to the ordered two-path loop. Task (4) still requires both actual
surgery ribbons and equality on their full transverse framing intervals at
X 976–978 and 1445–1455. Decision 11 stays open with #2072's unchanged
`Cη ∘ F_* ∘ β_V = β_T ∘ A` interface; no handlebody automorphism realization
is proved or admitted. Main.lean, PLAN.md, Detection, realization interfaces
and dependency files remain unchanged. The inherited relative Heegaard,
stabilization and Detection admissions remain unchanged. No GitHub comments.

## Paper check and validation

No new false assertion of X was found. PI-040 now records the completed
based-group and relative-path comparison at X 1493–1496, retaining the full
marked pants, actual oriented cuffs and both framed ribbons at X 976–978,
1445–1455, 1489–1496 and 1512–1522. PI-042 is unchanged.

Full local `nice -n 10 lake build` passed (35,313 jobs), without new warnings.
Full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated
immediately before each final command and imports all six new modules. All
91 kernel audits report only `propext`, `Classical.choice` and `Quot.sound`,
with no inherited admission in any new declaration. No sorry, axiom,
native_decide, external admission, structure field or unused hypothesis is
added. `git diff --check` passed and active paper-issue IDs have no duplicates.
The six new Lean files have 276, 75, 228, 70, 119 and 153 lines. Shared
prepared packages only, one lake process at a time, with prescribed disk,
memory and load checks. Worktree build output is removed after pushing.
