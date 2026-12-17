# C7 paths on the actual model boundary

Worker: p63-c7-edge-pants-cuffs. [#2105](https://github.com/kim-em/exotic-s4/pull/2105), based on [#2102](https://github.com/kim-em/exotic-s4/pull/2102) at `89e640157`. The PR remains draft, targets #2102's branch, and has auto-merge disabled.

## Proved scope

Task (1), the edge-indexed pants on the actual boundary, remains incomplete. This continuation constructs actual boundary paths representing all prescribed edge words, with the original endpoints and relative homotopies in the solid. It does not construct any new embedded cuff or complementary pair of pants. Tasks (2)–(4), concerning the actual cuff homotopies, surgery ribbons and knot-bar assembly, remain open.

In `PlanarHandlebodyBoundaryPaths.lean`, `upperFace` is the actual rounded upper face, obtained from the already proved sharp-boundary homeomorphism. `liftToBoundary` projects the entire solid to its planar coordinate and lifts it to that face. The explicit deformation in product coordinates is
$$
(z,s) \longmapsto (z,1-(1-t)(1-s)).
$$
The planar coordinate is fixed throughout. For a circular-wall endpoint the whole motion remains on the actual boundary, giving `wallToUpper` with its original time parameter.

For a solid path p between circular-wall points x and y, `boundaryPath` is
$$
\operatorname{wallToUpper}(x)\cdot
\operatorname{liftToBoundary}(p)\cdot
\operatorname{wallToUpper}(y)^{-1}.
$$
Its endpoints are exactly x and y in the intrinsic boundary. `boundaryPath_homotopic` proves that inclusion in the solid is homotopic to p relative to both endpoints, using the naturality square of the explicit deformation and cancellation of the final endpoint path. No approximation, isotopy extension or new standard theorem is assumed.

In `KnotBarModelBoundaryWords.lean`, the original model basepoint and reference endpoint are proved to project to the outer circular wall. They therefore define actual boundary points with exactly the old underlying solid points; they remain distinct. Every original `modelVertexPath v`, including face zero, has a `modelBoundaryVertexPath v` with these same endpoints and an actual relative homotopy in the solid. The boundary reference is nonconstant because its endpoints are distinct.

The ordered boundary difference is the actual concatenation of the path at v with the reverse path at w. Inclusion gives a homotopy to the original solid difference and hence exactly
$$
\beta(x_vx_w^{-1}).
$$
At an edge, v and w are the original ordered endpoints `(edge e).1` and `(edge e).2`, so this is precisely `modelCutFreeBasis n (cuffWord e)`. The existing `sphereSolidGroupEquiv` sends the actual sphere face-path difference to this actual included boundary class. No map on sphere points is inferred from that group isomorphism.

The boundary vertex loops define `modelBoundaryWordHom` by the universal property of the free group. Its edge-word images are already the actual ordered boundary differences in the boundary group, before inclusion. Inclusion composed with this homomorphism equals the entire original disk-dual free-basis isomorphism. Consequently this homomorphism is injective, and composition with the inverse free basis gives an explicit group-theoretic section of actual boundary inclusion. The inclusion is therefore proved surjective on fundamental groups at the original basepoint.

## Exact remaining geometry

The first remaining construction is still a system of 3g-3 pairwise disjoint smooth embedded circles in `ModelBoundary n`, with full annular coordinates and 2g-2 complementary smooth pairs of pants, retaining `indexedPants n`, both sides of every cuff and every leg parameter. The boundary paths constructed here supply no embeddedness, disjointness, annuli or complementary-pants statement. They are based representatives of the desired words.

The next comparison is a free homotopy in the actual solid from each actual oriented cuff to its ordered boundary path difference, with basing paths as needed. The new endpoint-preserving homotopies and exact edge-word theorem then identify its image under `modelCutFreeBasis`. The corrected angular convention and the algebraic peripheral relations from `KnotBarModelCuffOrientation.lean` remain unchanged. No actual cuff homotopy is proved here.

The two framed braid-axis and small-meridian surgery ribbons remain unconstructed on a common initial splitting (X 976–978, 1445–1455). Their full ambient maps, for every angular parameter and every transverse parameter in [-1,1], still need identification. Relative stabilization preserves supplied ribbons and does not supply their initial placement.

Assembly with the already proved stabilized basis and independent words on both knot bars remains open. No generation, narrowness or eigenvalue-ratio-independence assumption is reopened. The product bar is unchanged. `KnotBarPantsRealization.lean`, `Detection.lean` and the decision-11 interface are unchanged. Decision 11 still asks for an actual smooth handlebody identification F and a matched basepoint path eta with
$$
C_\eta\circ F_*\circ\beta_V=\beta_T\circ A.
$$
The group-theoretic section proved here is not such an identification. Decision 11 is neither proved nor admitted.

No unavoidable standard fact is asserted as the stopping prerequisite. The missing step remains the explicit geometric construction above; this continuation has not completed it.

## Paper check and admissions

No new false assertion of X is established. PI-040 remains IMPLICIT at X 976–978, 1445–1455, 1489–1496 and 1512–1522. The actual boundary representatives and their exact words are now constructed, while the marked embedded pants, actual oriented cuff homotopies, initial framed ribbons and assembly remain unverified. PI-042 is unchanged.

No sorry, axiom, native_decide, external admission, structure field or unused hypothesis is added. The inherited `External.DiffTop.exists_barHeegaardSplitting`, `External.DiffTop.exists_barRelativeStabilization` and Detection's joint existence admission remain unchanged. Main.lean, PLAN.md, ExoticS4.lean and dependency files are unchanged. No GitHub comments are posted.

## Validation

Full local `nice -n 10 lake build` passed (35,319 jobs), without warnings. Full local `nice -n 10 lake lint` passed. CILint was regenerated immediately before each final full command and contains both new modules. All 37 public named declarations pass kernel dependency audits with only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`. `git diff --check` passes, and active paper-issue IDs have no duplicates. The two Lean files have 121 and 251 lines. One lake process at a time, shared prepared packages only, with the prescribed disk, memory and load checks. The worktree build output is removed after the final push.
