# C7 exterior-first splitting: consumer requirements

Worker `p99-c7-boundary-handle-finish`, based on
[#2140](https://github.com/kim-em/exotic-s4/pull/2140), `6719a3fa0`.
The consumer audit was completed before constructing more smooth data and
recorded in draft [#2145](https://github.com/kim-em/exotic-s4/pull/2145).
The exterior-first splitting itself is not yet constructed.

The relevant passages are X 1445–1451, 3421–3425 and 3532–3541. The
construction should retain the exterior splitting and the additional boundary
handle separately, so that Section 6.4 can interchange the two compressions.

## Exact smoothness requirements

1. `BarHeegaardSurface` requires a compact connected oriented smooth surface,
   its rational singular Euler characteristic, and a continuous topological
   embedding in the interior of the compact bar. That embedding must be smooth
   and have injective differential at every point.
2. `BarDiskSystem` requires an ambient open partial homeomorphism for every
   co-core thickening, defined beyond the entire closed `D² × [-1,1]`.
   Both directions must be smooth on their respective open domains. Thus smooth
   disks without smooth ambient product neighborhoods are insufficient. The
   containment, pairwise disjointness, lateral-annulus intersection with the
   splitting surface, and nonseparating-boundary assertions are topological.
3. `BarHeegaardSplitting` additionally requires closed sides, their union,
   intersection and frontier equations, the boundary on the negative side, and
   complete disk systems of sizes `g` and `g-2`. The complete positive
   compression is **homeomorphic** to a ball; the complete negative compression
   is **homeomorphic** to the original boundary times `I`, with the original
   boundary exactly the zero level. Neither complete-compression map has a
   smoothness requirement. There is no smooth parametrization of either whole
   side and no smooth negative product field.
4. The consumer in [#2045](https://github.com/kim-em/exotic-s4/pull/2045),
   `exists_initialKnotBarSplittings`, returns these full splitting records,
   together with genus, compactness and boundary-exclusion conclusions. Its
   compactness and exclusion proofs are topological. Replacing its obsolete
   whole-bar existence call still requires constructing the full record above.
5. `exists_barRelativeStabilization` (on the separate pants/stabilization
   branch) takes a full `BarHeegaardSplitting`, a based positive free basis,
   and supplied smooth annular surface ribbons. It returns successive full
   splittings and smooth local cancelling disks. It does not take boundary
   handle feet, a smooth negative complete-compression map, or an exterior
   comparison. Its ribbon-preservation conclusion preserves already supplied
   parametrizations; it does not place the satellite surgery ribbons.
6. `ReducedDetectionPin.knotMarking` retains the full splitting through
   `PlacedBarPantsMarking.splitting`, together with smooth embedded pants and
   based cuff equations. It has no surgery-ribbon, boundary-handle-foot,
   exterior-comparison or smooth negative-product field. These extra data are
   needed only where the geometric construction actually uses them, or for the
   separate Section 6.4 decomposition.

Consequently a smooth diffeomorphism of the entire cut complement to `E(K)`
and a smooth product on the entire negative compression are stronger than the
consumers request. The original rectangular feet may remain topological.
Smoothness is needed for the new interior splitting surface, its junction
with the retained exterior surface, and the ambient co-core neighborhoods.
Compact round subdisks inside the foot interiors avoid all eight boundary
corners. They do not, merely by being smooth, construct the required tube to
the exterior splitting surface or its complementary compression bodies.

## Construction boundaries

`RelativeHeegaardSplitting.negativeComplete` supplies a topological product
after cutting the old negative disks. Its zero face represents the original
boundary only setwise. The new construction below normalizes this face and
controls the retained co-core end disks, without any smoothing.

The short collar from `exists_negativeCollar` is smooth and avoids all old
closed co-core neighborhoods, but does not reach the splitting surface.
Neither replacing its codomain's atlas nor pulling back the product atlas
proves smoothness in the original exterior. No such replacement is used.

No change to `exists_relativeHeegaardSplitting` from #2130 is authorized here.
No new cited statement, hypothesis replacing a construction, `sorry`, or
axiom is introduced. The independent pants and step-5 work is excluded.

## Proved constructions

`RelativeHeegaardProduct.lean` constructs `negativeBoundaryHomeomorph` and
`negativeProductHomeomorph`. The latter parametrizes the whole actual
cut-open negative side, fixing the original boundary pointwise at zero.
Positive-time points lie in the original exterior's intrinsic interior.

Invariance of domain proves that times strictly between zero and one are
ambient interior points of the cut-open side. Every closed co-core
neighborhood lies in the closure of its removed open normal slices, including
both retained end disks. Hence those interior times avoid **all** the old
closed neighborhoods. The exterior Heegaard surface is the frontier of the
negative side, so any of its points in the product occurs at time one.
Every surface point retained by the cut is therefore reached at that time.
If an upper endpoint misses the closed neighborhoods, its entire track does.

The resulting `uncutSurfaceProduct` is an actual topological embedding of
the uncut part of the original Heegaard surface times `I` into the exterior.
At time one it is the original surface inclusion pointwise. Its zero face
lies on the original boundary, its whole image avoids all old closed negative
co-core neighborhoods, and it meets the positive handlebody exactly at time
one. This discharges the topological product-to-surface step **on this uncut
subset**. No smooth product, no transported atlas and no new geometric
hypothesis are used. Nonemptiness or a prescribed-foot identification of this
subset is not inferred from the definition.

`SatelliteBoundaryHandleTube.lean` constructs a partial diffeomorphism from
an open subset of `ℂ × ℝ` into the original satellite bar with affine band
coordinates

```text
(z,t) ↦ (1/2 + Re(z)/8, 1/2 + Im(z)/8, t/8).
```

Its domain contains the entire closed `D² × [-1,1]`, including a neighborhood
of every boundary point. The corresponding compact tube is a closed embedding
and lies entirely in the intrinsic bar interior. Its complete round end disks
are disjoint closed embeddings, agree pointwise with compact subdisks in the
interiors of the two original retained rectangular feet, and survive in the
actual compact cut complement. Its round co-core is a closed embedded subdisk
of the original band co-core and misses that complement. The tube meets the
cut complement **exactly** in its two round feet. The ambient partial
diffeomorphism supplies smooth extensions and a smooth inverse throughout;
the eight boundary corners of the original proper feet are not involved.

## Exact stopping point

The cut complement is the original exterior together with the retained pants
product. An actual topological identification of this enlargement with the
chosen exterior, carrying its two attaching regions to the boundary, is still
missing. The existing inclusion of the original exterior into the complement
is not such an identification: its image omits retained pants points.

The new topological product to the uncut splitting surface does not identify
its boundary subset with the actual tube feet. Choosing the required two
surface disks and connecting those actual feet to them, with smooth ambient
coordinates where the new tube joins the retained surface, remains unproved.
The topological product's smoothness is not an obstruction asserted here;
it simply is not needed until a map is used to construct the smooth surface
or smooth co-core neighborhoods.

Consequently there is no constructed genus-`h+1` bar splitting, no complete
positive system of `h+1` disks or negative system of `h-1` disks, and no
proved whole-bar `∂H → Σ → Σ_K` decomposition with the interchangeable cuts
of X 3532–3541. The #2045 whole-bar existence consumer is unchanged rather
than replaced by an assumed constructor. The independent surgery ribbons,
pants and step-5 identification are not claimed. **Step 1 remains incomplete.**

## Paper check

No contradiction or new gap in X 1445–1451, 3421–3425 or 3532–3541 has been
established. The distinctions above concern the formal interfaces. The
satellite ribbon placement of X 976–978 and 1445–1455 remains separate, as
already recorded in PI-040.

Baseline validation: full local `nice -n 10 lake build` (34,921 jobs) and
`nice -n 10 lake lint` passed, regenerating CILint immediately before each.
After the last Lean edit, final full local `nice -n 10 lake build` (34,925
jobs) and `nice -n 10 lake lint` passed without warnings, regenerating CILint
immediately before each. Both new modules occur in its imports. A kernel
audit of all 47 new public definitions and theorems reports only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`. `git diff --check`
passed. The two Lean files have 360 and 287 lines. Their filenames were
checked against main and the fetched C7 branches before creation.
`External/DiffTopKnotBar.lean` is byte-for-byte unchanged from #2130;
`Main.lean` and `PLAN.md` are unchanged. Shared packages only, one Lake
process at a time, within the prescribed disk, available-memory and load
limits. The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. Worktree build output is removed
after the final push. The PR remains draft, with auto-merge disabled.
