# C7 reference paths and the disk-dual basis

Worker: p50-c7-face0-pants-words. Base: [#2089](https://github.com/kim-em/exotic-s4/pull/2089), commit `3558f8697`.
Continuation: [#2092](https://github.com/kim-em/exotic-s4/pull/2092).
This PR stays draft with auto-merge disabled and targets #2089's branch. Knot bars only.

## Proved path comparison

[ClosedHandlePaths.lean](../../ExoticS4/Lib/HomotopySphere/VanKampen/ClosedHandlePaths.lean)
proves `crossingWithTails_reference` for the existing closed-handle decomposition.
Let `U` be its contractible central open region, `p` the original core basepoint,
and `q` any point of `U`. Choose independently a path in `U` from `p` to the
lower overlap, a path in `U` from `q` to the upper overlap, any path between
those endpoints in the open handle, and a reference path in `U` from `p` to `q`.
The resulting path from `p` to `q`, followed by the inverse reference, is exactly
the original disk-dual stable letter. Contractibility proves independence of
all four choices. No inference from intersection counts is used.

The same module proves the fundamental-groupoid identity
`[a b⁻¹] = [a r⁻¹] [b r⁻¹]⁻¹` for paths with common endpoints. Multiplication
uses the repository's traversal convention, so the endpoint order is retained.

[PlanarHandlebodyReferencePaths.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyReferencePaths.lean)
constructs a concrete reference in the actual solid of every genus. Its planar
coordinate is #2089's lower outer-circle basepoint, and its interval coordinate
is `(2+t)/4`. Thus it joins the original interval height `1/2` to `3/4` and stays
in the compact core. The endpoints are proved distinct. The whole reference
avoids every original cutting disk; its relative class is trivial by path
cancellation, not because it is a constant path or an outer-wall circle.

For every handle, actual paths join these two reference endpoints, using
independently chosen central tails and the original straight crossing arc.
The entire path meets precisely its own original square disk, at the central
square point and at the unique path time `5/8`. Both tails avoid every disk.
The parameter follows from the two nested path concatenations. Returning along
the reference gives exactly #2089's `cutDualLoop`. These paths need not be
embedded or smooth, and no transversality assertion is made.

[KnotBarModelReferencePaths.lean](../../ExoticS4/Paper/Manifold/KnotBarModelReferencePaths.lean)
constructs `modelVertexPath v` and its relative class `modelVertexLoop v` on the
actual chosen solid in every genus `27+n`. Vertex zero uses the entire concrete
reference; every nonreference vertex uses its existing `basisHoleEquiv` disk.
The full original unit-disk crossing formula is proved for every nonreference
path. The exact comparison is

```lean
modelVertexLoop v = modelCutFreeBasis n (vertexWord v)
```

and `exists_modelReferenceFreeBasis` states that all nonreference relative
classes form a free basis. The actual loop `modelVertexDifferencePath v w`
is the concatenation of the two paths, the second reversed. Its based class
is exactly `modelCutFreeBasis n (vertexWord v * (vertexWord w)⁻¹)`. The edge
specialization is exactly `modelCutFreeBasis n (cuffWord e)`, with the existing
ordered endpoints. This loop has not been identified with an embedded cuff.

## Exact stopping point

Task (1) has a proved path comparison and a concrete relative free basis,
but the full face-zero comparison is not complete. There is still no realized
C7 sphere triangulation and dual graph whose actual face crossings are these
paths, or are based-homotopic to them through the required central and handle
regions. The finite labels alone do not provide that placement. The generic
comparison theorem now permits independently chosen geometric tails and handle
arcs, so a future construction need not match the arbitrary paths chosen by
`PathConnectedSpace.somePath` pointwise.

Task (2) still needs the full boundary diffeomorphism from `ModelSurface n`
to `ModelBoundary n`, carrying annular coordinates, complementary pants and
all leg parameters, together with its compatibility with the cutting disks
and the realized graph. Connectedness and the Euler characteristic of the
abstract pants surface do not construct this map. An arbitrary unmarked
surface identification would not prove the inclusion-induced cuff classes.
Task (3) still needs the based homotopy between each oriented boundary cuff
and the ordered two-path loop constructed here. The difference-word calculation
alone does not identify any embedded cuff. Task (4) still needs both actual
surgery ribbons, with equality on their entire transverse framing parameters
at X 976–978 and 1445–1455. None is placed by this PR.

The ball-complement identification is omitted under decision 06: none of
these proofs consumes it. No additional standard fact has been established
unavoidable; no new admission or conditional geometric record is substituted
for the missing construction. Decision 11 remains open with #2072's unchanged
interface `Cη ∘ F_* ∘ β_V = β_T ∘ A`. No handlebody automorphism realization is
proved or admitted. Main.lean, PLAN.md, Detection, realization interfaces and
dependency files are unchanged. The inherited relative Heegaard, stabilization
and Detection admissions remain unchanged. No GitHub comments were posted.

## Paper check and validation

No new false assertion of X was found. PI-040 records the new reference-path
comparison as partial progress and retains the geometric face-zero placement,
marked pants, actual cuff classes and both framed surgery ribbons at
X 976–978, 1445–1455, 1489–1496 and 1512–1522. PI-042 is unchanged.

Full local `nice -n 10 lake build` passed (35,135 jobs), without new warnings.
Full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated
immediately before each command and includes all three new modules. All 31
kernel audits report only `propext`, `Classical.choice` and `Quot.sound`, with
no inherited admission in these declarations. No sorry, axiom, native_decide,
external admission, structure field or unused hypothesis is added.
`git diff --check` passed; active paper-issue IDs have no duplicates. The three
new Lean files have 73, 137 and 150 lines. Shared prepared packages only,
one lake process at a time, with prescribed disk, memory and load checks.
The worktree build output is removed after pushing.
