# C7 model on the actual planar-solid boundary

Worker: p60-c7-pants-on-actual-boundary. [#2102](https://github.com/kim-em/exotic-s4/pull/2102), based on [#2101](https://github.com/kim-em/exotic-s4/pull/2101) at `d14def966`. This continuation remains draft, stacked on #2101, with auto-merge disabled. Nothing in this stack has merged.

## Scope: task (1) is incomplete

The surface has been redefined in place: `ModelSurface n` is definitionally `ModelBoundary n`, the actual intrinsic smooth boundary of the chosen planar solid. Its identification with that boundary is the identity diffeomorphism. The separate glued quotient, its atlas and orientation, its Euler and connectedness computations and the unused quotient-coordinate transfer have been deleted. The classification proposal in P59 has been removed. No classification theorem is used, requested or admitted.

The actual edge-indexed cuffs and complementary C7 pants have **not** been constructed. This PR constructs auxiliary vertex-wall cuts on the actual boundary and proves exactly what they give. It does not assert that they are part of the final edge-cuff system or that refining these cuts would give the specified incidence. Tasks (2), (3) and (4) consequently remain open. No earlier realization theorem is discharged by the redefinition alone.

## What is constructed

`KnotBarPantsCuffSides.lean` retains #2072's finite cuff-side bijection and its exact first-coordinate incidence, without importing a separate surface construction. `KnotBarModelCuffOrientation.lean` retains all the algebraic sign obstructions and corrected peripheral relations. Its one theorem about actual leg maps in the deleted quotient was removed. The corrected convention still reverses the third leg of the first pants; it asserts no new boundary placement.

`PlanarHandlebodyWallCuts.lean` constructs the actual height-zero core circle of every inner and outer wall. Each retains the original angular parameter, is smooth and closed embedded in the intrinsic boundary, and is disjoint from every differently labelled circle. Their union is precisely the height-zero part of that boundary.

The complement is exactly the union of the disjoint open regions h>0 and h<0. Both are path connected and each is an entire connected component of the cut boundary. Explicit deformations, expressed in the original product coordinates, give homotopy equivalences with the actual planar region and retain the planar coordinate throughout. Each region therefore has rational singular Euler characteristic 1-g. For g=27+n, `modelUpperPiece_not_pants` proves that the upper region is not homeomorphic to the standard planar pair of pants, whose characteristic is -1. Thus the existing wall annuli have not been mistaken for the 3g-3 edge annuli.

`KnotBarModelPants.lean` specializes the actual cuts to the C7 vertex labels and proves the exact complementary-set equation. Its Euler theorem now concerns the actual model boundary. `KnotBarModelPantsConnected.lean` and `KnotBarModelBoundaryTopology.lean` use the actual boundary's connectedness and compactness.

`KnotBarModelPantsTransport.lean` now transfers the actual full closed wall maps and vertex circles along a supplied boundary diffeomorphism, retaining the parameters, embeddedness, disjointness and exact complementary regions. It makes no assertion of full complementary pants. The old `transportedDecomposition S f` constructor had no callers and required coordinates of the deleted quotient; it is removed rather than supplied with an unproved source-pants hypothesis.

## Exact remaining construction

One must still construct 3g-3 pairwise disjoint smooth parametrized edge circles in this very boundary, full annular coordinates around them, and 2g-2 complementary smooth pants charts with the original `indexedPants n` incidence, both sides of every edge and the corrected leg parameters. The target has not been weakened to arbitrary incidence or to unnamed unmarked pants.

Neither #2095's actual sphere-face paths nor #2098's `sphereSolidGroupEquiv` and `sphereSolidPathEquiv` give maps on boundary points. The latter are built from the two proved free bases. They compare based groups and relative homotopy classes, not ambient spaces or embedded annuli. They cannot be applied to a subset of the sphere to define a subset of the solid boundary. The missing step is the actual cutting system and its coordinates, not a further Euler or group calculation. No unavoidable standard theorem is being claimed as a stopping prerequisite: this remains an explicit geometric construction that has not been completed.

After that construction, prove the actual oriented cuff homotopies to the ordered face-path loops with endpoints `(edge e).1`, `(edge e).2`, hence the precise existing `cuffWord e` under `modelCutFreeBasis n`. The algebraic sign repair has been retained. No new cuff homotopy is proved here.

Next construct both actual framed braid-axis and small-meridian surgery ribbons and their common initial splitting, with equality of the ambient maps for every angular parameter and every transverse parameter in [-1,1] (X 976–978, 1445–1455). The available wall ribbons have not been identified with either actual surgery ribbon. Relative stabilization preserves already supplied ribbons and supplies no initial placement.

Only then assemble the available stabilized basis and canonical independent words on both knot bars. `Characters.independentKnotPantsWords`, `KnotBarPantsRealization.ofConjugateCuffs` and `ReducedDetectionPin.ofKnotPantsRealizations` are unchanged. No generation, narrowness or eigenvalue-ratio-independence input is reopened. The product bar is unchanged.

## Preserved realization interface and decision 11

Every statement in `KnotBarPantsRealization.lean` is unchanged, including `nonempty_of_basisRealizations`. It requires geometric realizations for every free-group automorphism and returns the exact based cuff equations. There is no new hypothesis in that interface or in Detection.

Decision 11 stays open with Kim. It asks for an actual smooth handlebody identification F and a basepoint path η with the matched endpoints such that

```text
Cη ∘ F_* ∘ β_V = β_T ∘ A,
Cη(γ) = η · γ · η⁻¹.
```

This is neither proved nor admitted. After the model pants exist, restrict F to the actual boundary, transfer all coordinates and apply the existing conjugate-cuff realization constructor. Replacing the model by its own boundary changes no assertion about existence of F.

## Paper check and validation

No new false assertion of X is established. PI-040 remains IMPLICIT at X 976–978, 1445–1455, 1489–1496 and 1512–1522: marked pants, actual oriented cuff homotopies, initial surgery ribbons and their assembly remain unverified. The obsolete classification comparison is removed. PI-042 is unchanged.

No new sorry, axiom, native_decide, external admission, structure field or unused hypothesis is added. The inherited `External.DiffTop.exists_barHeegaardSplitting`, `External.DiffTop.exists_barRelativeStabilization` and Detection's joint existence admission remain unchanged. Main.lean, PLAN.md and the dependency files are unchanged. No GitHub comments are posted.

Full local `nice -n 10 lake build` passed (35,315 jobs), without new warnings. Full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated immediately before each final command and includes both new modules. All 53 public named declaration audits report only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`. `git diff --check` passed. Active paper-issue IDs have no duplicates. The seven retained or added Lean files have 17–246 lines. Main.lean, PLAN.md, KnotBarPantsRealization.lean, Detection.lean, ExoticS4.lean and dependency files have no diff from the base. One lake process at a time; shared prepared packages only; the prescribed disk, available-memory and load checks were observed. Worktree build output is removed after pushing.
