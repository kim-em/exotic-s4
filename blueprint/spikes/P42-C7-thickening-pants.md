# C7 wall annuli on the smooth planar thickening

Worker: p42-c7-thickening-pants. Base: draft
[#2080](https://github.com/kim-em/exotic-s4/pull/2080), commit `87f81b347`.
Continuation: [#2083](https://github.com/kim-em/exotic-s4/pull/2083).
This PR remains draft, stacked on #2080, with auto-merge disabled. Knot bars only.

## Chosen model and removal of the unused quotient

The sole C7 three-dimensional model in this branch is
`Pants.ModelHandlebody n = PlanarHandlebody.Solid (Pants.genus n)`, with the
smooth structure and orientation constructed in #2080. The dependency audit
found no consumer of #2077's `ExplicitHandlebody.lean` outside
`KnotBarModelHandles.lean`, and no consumer of that latter file. Both are
removed under decision 06. In particular the quotient's free basis and
co-core disks are removed, and **no free basis or co-core disk system for the
smooth thickening is claimed**. Its product homeomorphism remains available.
The cuff-orientation correction and positive peripheral relations of #2077
remain in place. No comparison to the discarded quotient is a prerequisite.

## Proved circular wall coordinates

[PlanarHandlebodyWalls.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyWalls.lean)
constructs the outer wall and all `g` inner walls in the actual intrinsic
smooth boundary of `Solid g`. If a wall has centre `c` and radius `r`, its
closed annulus is the displayed map

```text
Circle × [-1,1] → ∂H_g,    (u,t) ↦ (c + r u,t).
```

The map is a closed embedding. Distinct walls have disjoint images. The open
restriction `Circle × (-1,1)` is an open embedding, is smooth in the intrinsic
boundary atlas, and has a smooth inverse. These maps are bundled as
`openWallDiffeomorph`; their inverse height is exactly `t` and their inverse
angular coordinate is `r⁻¹(z-c)`. Their open images are precisely
`|z-c|=r`, `-1<t<1`, and together exhaust the boundary at those heights.

Invariance of domain proves openness of the displayed injection between
surfaces. This uses the proved Tau Ceti theorem
`Continuous.isOpenEmbedding_of_injective` (source reference: Hatcher,
*Algebraic Topology*, Theorem 2B.3). Smoothness in both directions is proved
from the explicit formulas, the regular-sublevel atlas, and the induced
boundary atlas. No classification or smoothing theorem is assumed.

[KnotBarModelWalls.lean](../../ExoticS4/Paper/Manifold/KnotBarModelWalls.lean)
specializes these annuli to every C7 genus `27+n`. The existing
`Pants.vertexEquiv n`, followed by `finSuccEquiv' 0`, labels all walls: vertex
zero labels the outer wall and conventional vertex `j+1` labels inner wall
`j`. The entire closed annuli remain embedded and pairwise disjoint, and the
open annuli retain their smooth coordinates. This labeling is not a
fundamental-group calculation: the outer wall loop is **not** asserted to be
the trivial reference crossing `x₀`.

## Exact stopping point

Task (1) is still incomplete. These are the `g+1` circular walls, not the
`3g-3` edge-meridian cuffs of X 1490–1496. There is no map from
`Pants.ModelSurface n` into `Pants.ModelBoundary n`, no C7 planar graph drawn
on that boundary, and no proof that its annular complement has the prescribed
`2g-2` pants with the required leg parameters. The existing coordinate-transfer
theorem of #2072 consumes a diffeomorphism; it does not construct one.

The next required construction is an orientation-compatible diffeomorphism

```text
Pants.ModelSurface n → ∂(PlanarHandlebody.Solid (27+n))
```

realizing the planar dual-graph pants and all corrected annular coordinates,
with a specified system of cutting arcs and product disks on the thickening
for the subsequent fundamental-group comparison. An arbitrary surface
diffeomorphism would transport pants coordinates, but would not identify
their inclusion-induced conjugacy classes with the prescribed edge words.
The present branch does not construct either map. No new standard theorem
is asserted unavoidable; no new admission or conditional geometric record
is introduced to replace this missing construction.

Accordingly task (2), the face-zero free basis, its comparison with the hole
basis and actual co-core disks, remains unproved on the chosen thickening.
Task (3), the oriented cuff difference words in the actual handlebody with
X's endpoint order, also remains unproved. The already proved abstract
positive peripheral relations are unchanged. The two actual framed surgery
ribbons at X 976–978 and 1445–1455 are not constructed. Task order is retained;
no result about a later abstract word calculation is claimed to complete the
missing boundary geometry.

Decision 11 remains open with #2072's unchanged interface
`Cη ∘ F_* ∘ β_V = β_T ∘ A`. No automorphism realization is admitted or proved.

## Paper check and validation

No new false assertion of X was found. PI-040 remains open for the marked
planar-graph construction at X 1489–1496, its use at 1512–1522, and the actual
ribbon placements at 976–978 and 1445–1455. The extra geometry has not been
reclassified as an unavoidable standard fact. PI-042 is unchanged.

There are no new admissions, geometric obligations or structure fields. Main.lean,
PLAN.md, the realization interface and dependency files are unchanged.
The stack's inherited Heegaard/stabilization and Detection admissions remain.
Final full local `nice -n 10 lake build` passed (35,115 jobs) without new
warnings. Final full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each command and includes both new modules.
All 18 kernel audits of the wall embeddings, disjointness, openness,
smoothness, exact ranges, inverse formulas, diffeomorphisms and C7 labeling
report only `propext`, `Classical.choice` and `Quot.sound`. `git diff --check`
passed. The two new Lean files have 295 and 73 lines; all changed Lean files
are below 1,000 lines. Active paper-issue IDs have no duplicates. No GitHub
comments were posted. Full worktree build output is deleted after pushing,
as required by the shared brief.
