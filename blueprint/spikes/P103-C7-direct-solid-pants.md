# P103: direct pants on the smooth planar handlebody

Worker `p103-c7-step5-shortcut`; base [#2144](https://github.com/kim-em/exotic-s4/pull/2144),
`6c9649fec`. This audit was completed before implementing the assembly, within
the first thirty minutes. The boundary-handle construction of p102 is separate.

The direct route is mathematically sufficient: construct the entire marked
smooth pants decomposition on `PlanarHandlebody.Solid (Pants.genus n)` and
apply the approved `exists_planarPositiveDiffeomorph`. No comparison with the
face-prism exterior is then required. This assertion is a dependency audit,
**not a construction of those source pants**. The existing individual walls
and angular product loops do not constitute such a decomposition.

## Exact source and target requirements

The constructors in [KnotBarModelPantsRealization.lean](../../ExoticS4/Paper/Manifold/KnotBarModelPantsRealization.lean)
take the following data, all of which are consumed.

* `c r : C(Circle, Pants.ModelBoundary n)` is a whole parametrized cuff.
  There are `3g-3` cuffs and `2g-2` pants, with `g=27+n` and incidence
  `Pants.indexedPants n`.
* `SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) c` supplies disjoint
  annular open partial homeomorphisms from all of `Circle × ℝ`, with zero
  section `c`; smoothness of both directions; disjoint open complementary
  pants diffeomorphic to `PantsShear.pants`; and equality of their union with
  the complement of the cuff images. For each leg it supplies its side,
  whether its circular parameter is reversed, and the exact equality of
  its parametrized loop with the annular coordinate at height `1` or `-1`.
  Every cuff has exactly one incident leg on each side. Thus smoothness,
  simultaneous disjointness, complement coverage and parametrized legs are
  requirements, beyond the conjugacy classes of the circles.
* `σ r : Path (Pants.modelCutBasepoint n) (c r 1).val` bases each cuff in the
  **solid**, not necessarily in its boundary. The source class is
  `σ r · c r(Circle.expLoop) · (σ r)⁻¹`, after boundary inclusion. It must be
  conjugate to `modelCutFreeBasis n (cuffWord ((edgeEquiv n).symm r))`.
  Here `cuffWord e = vertexWord i * (vertexWord j)⁻¹` for the globally ordered
  endpoints of `e`, and `vertexWord 0 = 1`. Global cuff orientation is fixed
  in this equation; the individual positive peripheral parameters may be
  reversed. There is no requirement that all three positive legs have the
  globally ordered orientations. Conjugacy permits arbitrary choices of
  source tails; it does not permit replacing a word by its inverse without
  reversing the circle parameter too.
* The target is a supplied `BarHeegaardSplitting T` of the same genus, an
  actual positive point, a positive free basis, and a path `δ` from the
  actual marked bar basepoint to that point. Its based inclusion is
  surjective on the unreserved generators, with the seven reserved images
  trivial. These are outputs of the existing stabilization construction.
  The prescribed words may be the canonical `independentKnotPantsWords`.

`exists_smooth_marked_positive_identification` already proves audit item 5
for this source: choose the initial group isomorphism
`β_M⁻¹ ∘ A ∘ β_T` in the appropriate composition order, then apply the
approved decision-12 theorem. The resulting `F` has its actual smooth
boundary restriction and a path `η` from the target point to `F(v_M)`.
The equation is `Cη ∘ F_* ∘ β_M = β_T ∘ A`, with
`Cη(γ)=η·γ·η⁻¹`. The cuff tail after transfer is `δ`, then the ambient image
of `η`, then the image of `σ`, with the boundary endpoint cast. Transfer
preserves every annulus, complementary pants map, side and leg equation.
`ofConjugateCuffs` subsequently adjusts tails to make the ambient marked
word equations exact; it does not change the pants or their smoothness.

`ReducedDetectionPin` retains, for each of the two bars, a zoned
triangulation, the actual relative splitting, its full smooth
`BarPantsDecomposition`, and the exact based ordered difference equations
for `knotBarMarkingWord`. `ofKnotPantsRealizations` obtains these from
realizations with `R.words = independentKnotPantsWords`. Generation,
narrowness and independence are proved by existing algebraic adapters.
There is no field for `V_n`, an ambient sphere realization, an exterior
comparison, a disk bounded by each cuff, or surgery ribbons. There is no
requirement that the handlebody diffeomorphism extend across the negative
compression body or preserve surgery ribbons.

X 1489–1496 constructs the exterior in order to obtain just such a pants
system, incidence and cuff words. X 1512–1522 uses its handlebody genus,
free basis and these conjugacy classes to prescribe the ambient images by
Nielsen moves. Within these passages there is no later use of the embedding
of that auxiliary exterior in `S³`. The two complete compression disk
systems belong to the actual splitting and are separate from the meridian
disks on the graph-neighbourhood side. The surgery-ribbon placement at
976–978 and 1445–1455 remains a separate paper-construction requirement;
its absence from `ReducedDetectionPin` does not prove it.

## What can and cannot be reused directly

`PlanarHandlebodyWalls`, `PlanarHandlebodyWallCollars`, the whole wall-loop
paths and words, and the model disk-dual basis are useful source geometry.
However, there are only `g+1` walls. A single inner wall represents one
generator or its inverse. `KnotBarWallCuffObstruction` proves that no
nonreference edge difference is conjugate to any such wall, with either
orientation and arbitrary basing. The outer wall is not the trivial face-0
crossing. `KnotBarAngularEdgeLoops` gives all ordered words and peripheral
relations, but its products return to their common basepoint between
factors and do not supply embedded, disjoint cuffs. The three existing
reference annuli may be replaced together with the remaining curves.
Neither a free-group isomorphism nor transporting an arbitrary smooth
atlas constructs the missing simultaneous smooth pants.

If these direct source pants are constructed, the following **exterior
geometry modules** are unnecessary for this route (retain all files):

```
KnotBarClosedFaceDisks       KnotBarFacePrisms
KnotBarFacePrismBoundary     KnotBarFacePrismCore
KnotBarFacePrismHandles      KnotBarFacePrismBasis
KnotBarExteriorBoundary      KnotBarExteriorDecomposition
KnotBarExteriorIntersections KnotBarExteriorLegs
KnotBarExteriorLegWords      KnotBarExteriorMeridianPaths
KnotBarExteriorCuffWords     KnotBarMeridianAnnuli
KnotBarMeridianAnnulusCoordinates
KnotBarMeridianAnnulusHomotopy
KnotBarMeridianCuffs         KnotBarAnnulusInverse
KnotBarBoundaryIncidence     KnotBarEdgeLinks
KnotBarTruncatedPantsRegions KnotBarHexagonCoordinates
KnotBarHexagonRounding       KnotBarHexagonPeripheralRounding
```

All names in this list are under `ExoticS4/Paper/Manifold/`. It is a list of
modules whose exterior geometry is bypassed, not a claim that the current
import graph has already stopped importing them. The finite sphere and
triangulation incidence remain useful for indexing. The existing optional
group comparison `KnotBarSolidSphereComparison` is also unnecessary to
transport direct source pants. No new `V_n → Solid g` comparison module
needs to be created. Nothing here makes p102's actual boundary-handle
splitting or the separate framed satellite annuli unnecessary for checking
the paper's full construction.

## Status

The source `SurfacePantsComplement` and its solid cuff-class equations are
not yet instantiated. Consequently audit item 2, unconditional item 6 and
unconditional item 7 remain open. Item 5 for the smooth planar source is
already a proved consumer of decision 12. Its cited theorem and the whole
plain `External/DiffTopKnotBar.lean` file remain unchanged.

No false assertion in X 1489–1496 or 1512–1522 was found. The missing
simultaneous smooth source construction is an existing formalization
obligation in PI-040, not a counterexample to the paper. The three inherited
standard-topology admissions and Detection's joint-existence admission
remain; no new cited statement or admission is proposed.
