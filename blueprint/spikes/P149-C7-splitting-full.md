# C7 exterior-compatible splitting: retained smooth disks

Worker p149-c7-splitting-full. Draft
[#2271](https://github.com/kim-em/exotic-s4/pull/2271) is stacked on
[#2253](https://github.com/kim-em/exotic-s4/pull/2253),
commit `e42364d7306a7ffa9c7318801991148b21eb94e8`.
It targets main; #2253 and its prerequisites must merge first.
Keep draft with auto-merge disabled. No GitHub comments.

The requested genus-`h+1` splitting is **not complete**. The new results
retain the original exterior splitting's smooth surface, both old disk
systems, and both old complete compression maps inside the actual compact
bar. They do not construct the new boundary surface or the additional disk.
The cuffs and pants belong to p148 and are excluded.

## Proved in Lean

[SatelliteRetainedHeegaardDisks.lean](../../ExoticS4/Paper/Manifold/SatelliteRetainedHeegaardDisks.lean)
uses the existing `BarAtlas.exterior_local` to obtain
`retainedExteriorDiffeomorph`: the actual exterior inclusion is a partial
diffeomorphism off the closed contact annulus, for the original atlases.
The old surface and every old co-core neighborhood lie in that open set.

For every supplied exterior splitting `S` of genus `h`:

| Construction | Exact conclusion |
| --- | --- |
| `retainedSurface` | The original genus-`h` surface, with its original orientation and Euler characteristic, is smoothly embedded and immersive in the intrinsic bar interior through the actual exterior inclusion. |
| `retainedDiskCoordinates` | Smooth ambient product coordinates and their smooth inverses extend beyond each entire closed old co-core thickening. They agree pointwise with its original coordinates followed by the exterior inclusion. |
| `retainedDiskSystem` | Both old smooth disk systems retain their disk counts, disjointness, lateral-annulus incidence with the **old** surface, and individually nonseparating boundaries. |
| `retainedDiskSystem_cutSide` | Cutting the old disks commutes exactly with exterior inclusion, including the retained end disks. |
| `retainedCutSideHomeomorph` | The actual cut-open image in the bar is homeomorphic to the old cut-open side, pointwise through exterior inclusion. |
| `retainedPositiveCompression` | The old positive compression in the bar is homeomorphic to a ball; its disk count is still `h`. |
| `retainedNegativeCompression` | The old negative compression in the bar is homeomorphic to the **original torus** times `I`; its disk count is still `h-1` and its zero-face condition is preserved. |
| `exteriorConnectingHandle_disjoint_retainedNegativeDisks` | The complete new handle misses every retained old negative neighborhood, including its end disks. |
| `retainedPositiveDisks_subset_attachedPositive` | All retained old positive neighborhoods lie in the attached positive side. This does not assert the new surface-incidence equation. |
| `retainedSurfaceDiskCoordinates_ambient_smooth` and `_immersive` | The two selected attaching disks have smooth immersive parametrizations in the actual bar, on open neighborhoods of their entire closed disks. |
| `exteriorConnectingHandle_end_range_retained` | Both end images of the topological handle are exactly those smooth disk images, even with the existing upper-end reparametrization. |

All assertions hold for any supplied exterior splitting. These constructions
invoke no Heegaard-existence theorem, new geometric hypothesis or admission.
No structure or structure field is added. In particular, no replacement atlas
on the bar and no smoothness of a complete compression map is used.

## Exact remaining construction

The p99 distinction is essential: smoothness is needed for the new surface
inclusion and for ambient co-core coordinates. The two complete compression
homeomorphisms need not be smooth. The results above discharge these
smoothness checks for the **retained** data in the fixed bar atlas.

The negative products in #2253 are defined from the supplied topological
`negativeComplete`. Their upper disk images are smooth, as now proved, but
this does not make the lateral products smooth near their upper ends.
The annulus comparisons and Alexander isotopy in `SatelliteHeegaardSubhandle`
are also topological. Consequently, smoothness of the end disk images does
not prove smoothness of the entire handle boundary or a smooth ambient
neighborhood of its full co-core.

The next step must construct a smooth replacement of this tube, with rounded
junctions to the retained surface and a comparison carrying the cut-open
complement and its old disk systems to that replacement. The current
smooth round tube in the original band supplies local ambient coordinates,
but its round feet do not match the complete transported lower disks.
The existing local diffeomorphism, collar and tubular-neighborhood results
apply to already smooth maps; they do not provide the needed relative
smoothing of the complete topological tube. No applicable proved relative
smoothing construction was found in the available library. No additional
cited statement is introduced to replace it.

Even after that step, the following must be proved:

- A smooth genus-`h+1` surface with the actual inclusion, Euler characteristic,
  and both side/frontier equations.
- A complete positive system of `h+1` disks with compression to a ball.
  The old `h` positive disks cannot be reused unchanged without checking
  their incidence with the two attaching disks: #2253 proves the exact
  avoidance equivalence, not that avoidance holds for the chosen disks.
- A complete negative system of `h-1` disks compressing the enlarged negative
  side to the **new genus-two bar boundary** times `I`. The retained torus
  product is only the old part of that compression.
- Exterior-supported stabilizations made before attaching the boundary
  handle, retaining the prescribed surgery curves and framings
  (X 1456–1461; the compatible construction is stated at 1449–1455).
  The existing stabilization input for arbitrary whole-bar splittings does
  not assert this exterior support.
- A `BarHeegaardSplitting` on the actual marked collared factor, then its
  application to `ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants`
  in #2149. That consumer requires the full splitting, so the old surface
  and compression maps above cannot replace #2045's constructor yet.

No constructor taking the missing new splitting as a hypothesis is added.
The obsolete whole-bar constructor is not imported or modified. Step 1 remains
incomplete at the smooth replacement of the complete tube.

## Verification and paper check

Baseline full local `nice -n 10 lake build` (34,993 jobs) and
`nice -n 10 lake lint` passed, regenerating `ExoticS4/CILint.lean` immediately
before each. After the last Lean edit, full local `nice -n 10 lake build`
(34,995 jobs) and full local `nice -n 10 lake lint` passed without warnings,
regenerating `ExoticS4/CILint.lean` immediately before each command. The
new module occurs in the generated imports. A kernel audit of all 19 public
declarations reports only `propext`, `Classical.choice` and `Quot.sound`,
with no `sorryAx`. Focused elaboration and `git diff --check` passed. Candidate own filenames were checked against main and all 90 open
PR heads. `Main.lean` and `PLAN.md` match main. The entire
`External/DiffTopKnotBar.lean` matches #2130 byte for byte; in particular
`exists_relativeHeegaardSplitting` is unchanged. No new cited statement,
`sorry`, axiom, `native_decide`, dependency change or Lean/Lake patch is added.

No new discrepancy is established at X 1445–1451, 1456–1461, 3421–3425 or
3532–3541. The compatible choice is stated in the paper. The missing Lean
smoothing and adapter are formalization work, not evidence of a paper gap;
the paper-issues table is unchanged. Existing PI-040 remains relevant to the
separate surgery-ribbon and pants realization.
