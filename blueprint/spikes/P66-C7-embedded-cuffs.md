# C7 reference edge cuff annuli on the actual boundary

Worker: p66-c7-embedded-cuffs. [#2108](https://github.com/kim-em/exotic-s4/pull/2108), based on [#2105](https://github.com/kim-em/exotic-s4/pull/2105) at `71a4a1600`. The continuation stays draft, targets #2105, and has auto-merge disabled. Nothing in this continuation has merged.

## Proved scope

Task (1) remains incomplete. Three disjoint smooth circles and their complete smooth annular coordinates are constructed on the actual intrinsic model boundary, indexed by exactly the edges incident to vertex zero. They are candidate cuffs for that subsystem; no compatible extension to the entire marked pants decomposition is proved. They reuse the three actual circular walls at vertices 1, 2 and 19, rather than identifying a separate surface or applying a group isomorphism to boundary points.

`PlanarHandlebodyWallCollars.lean` constructs the real transverse coordinate `2 / π * arctan t` on every actual open circular wall, with inverse `tan (π / 2 * h)`. Its product with the original angular parameter is a diffeomorphism onto that open wall. The associated open partial homeomorphism has source `Circle × ℝ`, exactly that wall as target, smooth forward and inverse maps, and the original wall core as its zero section. Distinct targets are disjoint. Parameters `±1` have actual heights `±1/2`.

`KnotBarReferenceCuffs.lean` proves that the three labels `(0,1)`, `(0,2)` and `(0,19)` exhaust all edges incident to vertex zero after every subdivision. It assigns the actual smooth embedded wall core circles and the full annuli to these labels, proves disjointness and retains every original angular parameter. The free-word identity for each reference edge is the inverse of its nonreference vertex word. This algebraic statement is not asserted to compute the placed circle's class.

`KnotBarReferenceLegs.lean` retains all six original pants-leg occurrences through `cuffSideEquiv`, with exact edge incidence and the corrected orientation. It constructs six pairwise disjoint smooth embedded parallel circles at heights `±1/2`, inverting precisely those angular parameters prescribed by `cuffSide`. An explicit homotopy in the actual boundary moves every corrected core to its corresponding parallel circle. Its ambient height at time s is `2 / π * arctan (s * ε)`, for `ε = ±1`. These are actual parallel circles, not images of complementary pants maps. The algebraic leg words retain exactly the same inversion convention.

`PlanarHandlebodyWallCrossings.lean` explicitly moves each original straight disk crossing to the upper arc of its actual circular wall. At transverse coordinate zero, the closed handle is exactly the wall core at angle

```
u(r) = (2r - 1) + sqrt(1 - (2r - 1)^2) i.
```

The longitudinal parameter is the original `r(t) = (1 + 4t) / 6`. The homotopy lowers the planar transverse coordinate from `1/2` to zero, fixing the vertical interval height at `1/2` and retaining r(t). Both endpoint motions stay in the original central region. The boundary arc meets exactly its own product disk, at original disk coordinates `(0,1/2)` and unique time `1/2`. The upper semicircle is traversed from left to right; no orientation of the whole circular generator is inferred just from the one intersection.

`KnotBarReferenceCrossings.lean` specializes these actual arcs to the three reference-edge circles. Their basis positions are exactly the nonreference endpoint labels. The displayed arc is pointwise the original cuff at the displayed angular parameter; its intersection theorem retains every original unit-disk coordinate and the unique time. This is a local arc comparison, not the whole-circle cuff-word homotopy.

## Exact remaining construction

The first remaining geometric statement, requested in X 1489–1496, is still the following: for every n, construct the full `3g-3` edge-indexed smooth annular embeddings into this intrinsic boundary, with pairwise disjoint images, and `2g-2` complementary smooth pants parametrizations carrying `indexedPants n`, both sides of every edge and every corrected leg parameter, where `g = 27+n`. The current three annuli and six parallel circles do not supply those complementary pants, and their compatibility with a full extension has not been proved. There are `3g-6` other edge labels.

An explicit approach was examined using the given planar circular walls and the original handle strips. It supplies the three reference circles and the disk-crossing deformation above. It does not place a nonreference edge cuff or a complementary pair of pants with the required incidence. A double of a planar joining arc alone would have trivial image in the solid; it cannot be substituted for the nontrivial difference word. No standard existence theorem is asserted to resolve this missing paper-specific construction, and no new admission or replacement hypothesis is introduced.

Task (2) remains open even for these candidate reference cuffs: the entire oriented circle, with its return arc and basing paths, must be compared in the solid with #2105's boundary difference. Moving a crossing arc and counting its disk intersection do not prove that whole-circle comparison. The remaining cuff words and all actual cuff homotopies remain open.

Tasks (3) and (4) remain open: place both actual framed braid-axis and small-meridian surgery ribbons on a common splitting, retaining the full ambient maps at every angular and transverse parameter (X 976–978, 1445–1455); then assemble the stabilized basis and the independent words on both knot bars. The wall annuli here have not been identified with those surgery ribbons. The product bar and the proved generation, narrowness and eigenvalue-ratio-independence results are unchanged.

Decision 11 retains its exact interface `Cη ∘ F_* ∘ β_V = β_T ∘ A` and is neither proved nor admitted. `KnotBarPantsRealization.lean`, `Detection.lean`, `Main.lean` and `PLAN.md` are unchanged. No new structure field, unused mathematical hypothesis, sorry, axiom, native_decide or external admission is added. The inherited external relative-splitting and stabilization admissions and Detection's joint existence admission remain unchanged. No GitHub comments are posted.

## Paper check

No new false assertion of X is established. PI-040 remains IMPLICIT at X 976–978, 1445–1455, 1489–1496 and 1512–1522. It now records the three candidate annuli, six actual parallel circles and the actual wall-crossing deformation, while the full marked pants, whole-circle oriented homotopies, surgery ribbons and assembly remain unverified. PI-042 is unchanged.

## Validation

Full local `nice -n 10 lake build` passed (35,329 jobs), without warnings. Full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated immediately before each command and includes all five new modules. All 65 new public named declarations were audited in the kernel: their dependencies contain only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`. `git diff --check` passed, active paper-issue IDs are unique, and the protected files are unchanged. The five new Lean files have 64–137 lines. The prepared shared packages were used, with one lake process at a time and the prescribed disk, available-memory and load checks. The worktree build output is removed after the final push.
