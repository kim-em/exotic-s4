# C7 bar splitting: consumer and abstract-attachment audit

Worker `p107-c7-bar-splitting-shortcut`, starting from
[#2148](https://github.com/kim-em/exotic-s4/pull/2148), `9d77b7e90`,
with main `7d3b8c402` merged. Draft, auto-merge disabled. Step 1 is
incomplete. This audit was completed before further geometric construction.

## Section 6.4 consumers

No Lean declaration currently derives the handle interchange of X 3532–3541
from an exterior-first Heegaard splitting. The current algebraic interfaces
already accept the maps that this geometry is meant to construct:

* `VacuumSewing.vertFromMid` in
  [`Sewing.lean`](../../ExoticS4/Paper/Sewing.lean) is a supplied chain map
  from the full-middle pairing to `N ⊗ᴸ_R K`. Its docstring explicitly
  includes the handle interchange, cap transformations and change of index.
* `Sewing.ExteriorSpanModel` in
  [`C8SupportAssembly.lean`](../../ExoticS4/Paper/Sewing/C8SupportAssembly.lean)
  supplies `funClv`, `mapClvR` and `mapClvL`; its `vertFromMid` is their bar
  pushforward. The record has no embedded exterior, boundary handle,
  disjoint attaching disks or geometric interchange theorem.
* `Sewing.knotCapPairOfPlacement` in
  [`KnotCapExcision.lean`](../../ExoticS4/Paper/Sewing/KnotCapExcision.lean)
  evaluates and composes supplied placed kernels. It does not construct the
  decomposition of a knot bar into those kernels.

Thus none of these declarations consumes an `E(K)`-first property of
`BarHeegaardSplitting`. C7's marking consumes the complete splitting, its
positive handlebody, smooth embedded pants and based cuff equations.
The splitting record alone contains neither the exterior surface nor a
distinguished boundary handle. The old #2045
`exists_initialKnotBarSplittings` takes arbitrary marked bars and applies
the obsolete whole-bar existence theorem. It cannot retain an exterior
which is not one of its inputs. Its file is on the separate pants stack,
not in #2148 or main.

The eventual geometric construction for Section 6.4 must retain the actual
exterior surface `Σ_K`, the whole-bar surface `Σ`, and the two presentations
of the same compression between `∂H` and `Σ_K`: first through `Σ`, then
through the actual boundary torus `∂E(K)`. The additional handle feet must
be disjoint from the exterior compression feet. These are used to identify
the placed cap modules, transport the representative loops and denominator
tests away from the feet, and construct the comparison over the full torus
category. A mere homeomorphism of the whole bar or equality of genera does
not identify the constituent cap modules or their boundary parametrizations.
No new unconsumed structure fields are proposed here.

The supplied-splitting assembly in
[#2149](https://github.com/kim-em/exotic-s4/pull/2149),
`ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants`,
accepts complete bar splittings without an exterior-first condition.
Its unmarked specialization `nonempty_of_planarPants` still calls #2045's
constructor. This is a conditional C7 marking construction; it neither
constructs nor consumes the geometric interchange in Section 6.4.

## What the two knot bars actually are

Both `satelliteMarkedBarSpaceZero.space` and
`satelliteMarkedBarSpaceOne.space` in
[`SatelliteKnotBarAssembly.lean`](../../ExoticS4/Paper/Manifold/SatelliteKnotBarAssembly.lean)
are the outward completion of `MarkedSatellite.Bar p hp`, through
`satelliteKnotBarPiece` and `CompactBarCompletion.knotBarPieceFromCore`.
The parameters differ; the construction is the same.

[`MarkedAnnulusAttachment.lean`](../../ExoticS4/Paper/Manifold/MarkedAnnulusAttachment.lean)
defines that compact bar as the topological pushout of `Pants × I` and
`Exterior p hp` over their meridional annuli. Its smooth structure is the
specific glued atlas of `SatelliteBarAtlas.lean`.
[`MarkedBarCompletion.lean`](../../ExoticS4/Paper/Manifold/MarkedBarCompletion.lean)
proves that the completed bar's closed piece is homeomorphic to this
compact pushout. It does not give a diffeomorphism from an abstract
exterior-plus-one-handle presentation.

Abstract attachment is mathematically valid after proving a suitable
comparison to this actual smooth bar. That comparison is not supplied by
how the bar is defined in Lean. In particular, the existing
`BandDisk.attachmentHomeomorph` reconstructs the actual bar from its
**cut complement**, not from the original `Exterior p hp`. Its feet are
in that complement and disjoint from the original exterior. The complement
is the original exterior together with a retained pants product. The
original exterior inclusion therefore cannot be used as the required
identification of the cut complement with `E(K)`.

Consequently the proposed shortcut does not yet bypass the missing
comparison and smooth surface construction. Using an arbitrary splitting
of the whole bar would supply the C7 marking's unmarked input but would
lose the data needed for X 3421–3425 and 3532–3541. No such substitution
is made. No file of the six drafts is made unused by this audit; all are
retained. The exact inherited file list and construction outcome will be
recorded in the PR body.

## Construction outcome

No complete bar-splitting constructor was obtained. The construction stops
at the global comparison of the actual compact cut complement with the
knot exterior. The existing `attachmentHomeomorph` does not perform that
comparison, and the selected negative products do not identify the actual
feet with their boundary disks. In particular, their topological product
parametrizations do not by themselves construct the required smooth
junction with the retained splitting surface.

Consequently this PR proves no new Lean theorem. The full genus-`h+1`
splitting with complete systems of `h+1` and `h-1` disks, the geometric
Section 6.4 interchange and replacement of #2045's consumer remain open.
Neither an abstract comparison nor generic whole-bar existence is added
as a substitute hypothesis. The audit does not establish impossibility
of either construction; it identifies the exact missing proofs.

All Lean modules contributed or updated by the six drafts are retained:

| PR | Lean files under `ExoticS4/` |
| --- | --- |
| #2130 | `External/DiffTopKnotBar.lean`, `Paper/Manifold/RelativeHeegaard.lean`, `Paper/Manifold/KnotExteriorInitialSplitting.lean`, `Paper/Manifold/BarBoundaryHandleDisjointFeet.lean` |
| #2133 | `Paper/Manifold/KnotExteriorInitialSplitting.lean`, `Paper/Manifold/RelativeHeegaardCollar.lean`, `Paper/Manifold/SatelliteBoundaryHandleFeet.lean` |
| #2138 | `Paper/Manifold/SatelliteBoundaryHandleCut.lean`, `Paper/Manifold/SatelliteBoundaryHandleAttachment.lean` |
| #2140 | `Paper/Manifold/SatelliteBoundaryHandleSmooth.lean`, `Paper/Manifold/SatelliteBoundaryHandleCorners.lean`, `Paper/Manifold/SatelliteBoundaryHandleRounding.lean` |
| #2145 | `Paper/Manifold/RelativeHeegaardProduct.lean`, `Paper/Manifold/SatelliteBoundaryHandleTube.lean` |
| #2148 | `Paper/Manifold/RelativeHeegaardDisks.lean`, `Paper/Manifold/RelativeHeegaardAttachmentDisks.lean` |

## Constraints and validation

Only the surface embedding and co-core neighborhoods require smoothness;
the complete compressions may be topological. `exists_relativeHeegaardSplitting`
and its orientation argument are unchanged from #2130. Surgery ribbons
are outside the task, as is p106's planar pants construction.

Baseline full local `lake build` (35,739 jobs) and `lake lint` passed after
regenerating `ExoticS4/CILint.lean` immediately before each command.
Final full local `nice -n 10 lake build` (35,739 jobs) and
`nice -n 10 lake lint` also passed, regenerating the lint imports immediately
before each. `git diff --check`, local note links, unique paper-issue IDs,
and byte comparisons of the protected files passed. The audit filename
was checked against main and the fetched open C7 references before creation.
No new admission, cited statement or mathematical assumption is introduced.
No false assertion of X is established at 1445–1451, 3421–3425 or
3532–3541. The missing comparisons above are formalization obligations.
