# C7 product cutting disks and circular representatives

Worker: p44-c7-marked-pants-identification. Base: draft
[#2083](https://github.com/kim-em/exotic-s4/pull/2083), commit `7ca9ca43c`.
Continuation: [#2086](https://github.com/kim-em/exotic-s4/pull/2086).
This PR remains draft, stacked on #2083, with auto-merge disabled.
Knot bars only.

## Explicit geometry on the chosen solid

[PlanarHandlebodyCuts.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCuts.lean)
constructs `g` actual disjoint closed arcs in the planar region used by #2080.
For hole `i` write `cᵢ = 3i+3`, `R = 3g+3`, and
`bᵢ = sqrt(R²-cᵢ²)`. The arc is

```text
aᵢ(s) = cᵢ + (1 + (bᵢ-1)s) I,       0 ≤ s ≤ 1.
```

All estimates, membership in the multiply punctured disk, closed embeddings
and pairwise disjointness are proved for this formula, for arbitrary `g`.
The distance from its own centre is its positive imaginary coordinate;
the distance from any other centre is at least three. Its only planar
boundary points are `s=0` on its own inner circle and `s=1` on the outer
circle.

Using #2080's actual product homeomorphism, the module constructs

```text
Dᵢ(s,t) = (aᵢ(s), (2t-1) h_g(aᵢ(s))),       0 ≤ s,t ≤ 1.
```

These are pairwise disjoint closed embedded squares in `Solid g`, and each
meets the intrinsic smooth boundary exactly along its perimeter. Replacing
the square by the standard closed unit disk in `ℂ` gives `cutUnitDisk`; its
image is unchanged and its boundary intersection is exactly `‖z‖=1`.
These are topological disk embeddings in the actual smooth solid. No smoothness
of these disk parametrizations, regular disk neighborhoods, simultaneous
compression to a ball, or complete co-core system is asserted.

[PlanarHandlebodyCutCircles.lean](../../ExoticS4/Paper/Manifold/PlanarHandlebodyCutCircles.lean)
constructs the circles

```text
γᵢ(u) = (cᵢ + (3/2)u, 0),       u ∈ Circle.
```

Each circle is a closed embedding, smooth in the actual solid atlas, and
avoids its intrinsic boundary. The exact geometric intersection theorem is

```text
γᵢ(u) ∈ image Dⱼ  ↔  i=j and u=I.
```

The intersection exists at the displayed parameters
`s = (1/2)/(bᵢ-1)` and `t=1/2`, with both strictly interior. This is proved
from the coordinate formulas, not assumed from a disk-system record. No
smooth transversality theorem or fundamental-group conclusion is inferred.

[KnotBarModelCuts.lean](../../ExoticS4/Paper/Manifold/KnotBarModelCuts.lean)
specializes all of this to every C7 genus `27+n`. The existing
`Pants.BasisLabel n` is bijective with the actual holes, using the existing
nonreference vertices. The conventional index of the corresponding vertex
is exactly the hole index plus one, and `vertexWallEquiv` assigns that vertex
to that inner wall. This agrees with #2083's outer-wall assignment at vertex
zero. It proves no equation identifying that outer wall loop with `x₀=1`.
All C7 disk embeddings, disjointness, boundary intersections, smooth circular
representatives and the single-intersection formula are proved with these
labels. The labels do not supply a free basis theorem.

## Exact stopping point and required continuation

Task (1) is still incomplete. There is no constructed realization of the C7
triangulation and its dual graph in the planar region, nor a diffeomorphism
from `Pants.ModelSurface n` to the intrinsic boundary carrying its full
marked pants, annular coordinates and leg parametrizations. The new arcs
join the holes to the outer boundary and provide concrete geometry needed
for the subsequent comparison. They are not the `3g-3` edge cuffs. Neither
the disjoint disk embeddings nor their single-intersection circles establish
the missing marked boundary map.

For task (2), even a free basis on the chosen thickening still needs a proof:
construct compatible disk neighborhoods, prove simultaneous cutting yields
a ball, produce the based paths, and identify the induced free basis with
the two-vertex graph and face-zero reference crossing in X 1493–1495. No
complete smooth co-core system or basis is claimed in this PR. Task (3)
requires comparing the actual inclusion-induced oriented cuff classes with
`Pants.cuffWord`, with X's ordered edge endpoints. Task (4) still requires
both actual surgery ribbons and equality on their entire transverse framing
parameters at X 976–978 and 1445–1455. No arbitrary circular representative
is substituted for either ribbon.

This is partial geometric progress supporting the first requested task;
it does not claim any of the four tasks completed. No additional standard
fact has been established unavoidable, and no admission or conditional
geometric structure is introduced to replace the missing construction.
Decision 11 remains open with #2072's unchanged interface
`Cη ∘ F_* ∘ β_V = β_T ∘ A`; no automorphism realization is proved or admitted.

## Paper check and validation

No new false assertion of X was found. PI-040 remains open for the marked
pants and based meridians at X 1489–1496 and 1512–1522 and the actual framed
ribbons at X 976–978 and 1445–1455. The new disks and circular representatives
are recorded as partial progress, not as a resolution. PI-042 is unchanged.

No new sorry, axiom, native_decide, admission, structure field or unused
hypothesis is added. The stack's inherited Heegaard existence, stabilization
and Detection admissions remain unchanged. Main.lean, PLAN.md, realization
interfaces and dependency files are unchanged. No GitHub comments.

Full local `nice -n 10 lake build` passed (35,121 jobs), without new warnings.
Full local `nice -n 10 lake lint` passed. CILint was regenerated immediately
before each command and includes all three new modules. All 18 kernel audits
of the endpoint characterization, embeddings, disjointness, boundary
intersections, smooth circles, single intersections and C7 label compatibility
report only `propext`, `Classical.choice` and `Quot.sound`. `git diff --check`
passed. The three Lean files have 245, 196 and 107 lines. Active paper-issue
IDs have no duplicates. One lake process at a time and the prescribed disk,
load and available-memory checks were respected. Worktree build output is
removed after pushing.
