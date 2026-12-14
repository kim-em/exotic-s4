# C7 splitting consumers and the positive handle attachment

Worker p147-c7-splitting-consumer. Initial consumer audit completed on
14 December 2026 at 04:50 UTC, within fifteen minutes of starting.
Base: #2242 (`f7a854a298`); assembly audited: #2149 (`7bd4fbd1a1`).
The source-pants construction on #2245 belongs to p145 and is excluded.

The task concerns X 1445–1451, 1456–1461, 3421–3425 and 3532–3541.
There are two distinct questions: which projections are evaluated by the
existing proofs, and which mathematical conditions are required to apply
their opaque standard-topology inputs. Merely carrying a full splitting
as an index does not evaluate all its projections; it nevertheless requires
constructing an inhabitant of that type. An audit of projections alone
cannot remove those conditions from the cited theorems.

## Exact projections in the supplied-initial-splitting assembly

`DetectionPlanarPants.lean` in #2149 calls
`exists_knotPantsRealization_of_initialSplitting`, then constructs
`ReducedDetectionPin.ofKnotPantsRealizations`. For an initial splitting `S`:

| Splitting field | Use in #2149 and its transparent prerequisites |
| --- | --- |
| `surface` | Empty ribbon family for stabilization; actual surface for transported pants and the returned marking. |
| `positive` | Actual positive subspace, based fundamental group, positive inclusion and marked diffeomorphism. |
| `positiveDisks` | The free-basis proof uses `disk`, `source_contains`, `disk_subset`, `disk_disjoint`, and chart continuity/injectivity. It constructs the cut-open core and the closed handle decomposition. |
| `positiveComplete` | Positive basepoint and core point, compactness and contractibility of the cut-open core, hence the free-basis proof. |
| `negative` | No separate projection in the transparent marking construction; retained in the full splitting required by stabilization and positive identification. |
| `positive_closed`, `negative_closed`, `covers`, `meets`, `boundary_negative`, `positive_frontier`, `negative_frontier` | No separate projection in the supplied-splitting assembly; retained in that same full-splitting contract. |
| `negativeDisks`, `negativeComplete`, `negative_boundary` | No separate projection in the supplied-splitting assembly; retained in that same full-splitting contract. |

`BarHeegaardFreeGroup.lean` proves the initial basis. Its basis proof does
not use `positiveDisks.disk_smooth`, `disk_symm_smooth`, `meets_surface`, or
`nonseparating`; these are still part of a genuine smooth disk system.
The target construction calls `exists_barRelativeStabilization` and
`exists_planarPositiveDiffeomorph`, whose arguments are full splittings.
Their admitted proofs cannot be unfolded to justify weaker statements.
No cited statement is changed here.

For the returned stabilization, the assembly evaluates `splitting`,
`point_mem`, `extendedBasis`, `new_images`, and `positive_surjective`.
`old_images`, `initial`, `step`, `avoids_point`, `avoids_ribbons`, `ribbons`
and `ribbons_preserved` are not separately projected by that assembly.
Their absence from this algebraic calculation does not establish that
stabilizing in an arbitrary part of the bar preserves the decomposition
needed in Section 6.4.

The smooth positive identification uses `toHomeomorph`, `boundary`,
`boundary_eq`, and its induced based map. `local_extension` is not a
separate projection in pants transport. The target surface's smooth atlas
is required by `boundary` and the transported smooth pants. Its carrier
and actual inclusion are used by the ambient cuff equations.

## The two named downstream consumers

`ReducedDetectionPin.knotBarMarking` (`Detection.lean:425` in #2149)
assigns the entire supplied `splitting` at line 448 and `embeddedPants`
at line 449. It evaluates no side or disk-system projection of that
splitting. Its word, triangle, generation, narrowness and independence
arguments are algebraic.

`InitialPageMarking.chart` (`SewingWidth.lean:36`) evaluates only
`splitting.surface.carrier`. `chart_eq` (38–40) evaluates
`splitting.surface.incl`, and `cuffSlice_eq` (48–49) evaluates the actual
`embeddedPants.cuff`. No side, co-core or compression homeomorphism is
projected by these fields. The surface has the inherited topology and
smooth structure used by the marking; it is the very surface placed in
the bar. There is no comparison transporting these fields from an
independently chosen whole-bar splitting.

## Remaining construction requirements

| Item | Consumed? | Decision |
| --- | --- | --- |
| Smooth modified splitting surface | Yes: smooth pants, marked boundary diffeomorphism, actual C7 surface and C8 placement. | Retain. A topological parametrization is insufficient. |
| Smooth ambient neighborhoods of every new co-core | Required by the full splitting contract of the existing stabilization and identification inputs; not directly by the final page. | Do not add independent neighborhood hypotheses or admissions. They remain necessary for this particular adapter. |
| Avoidance of the old positive disk neighborhoods by the added handle | Not needed to define the attached positive side or its single-handle decomposition. Needed only for the proposed extension of those particular old disk neighborhoods unchanged. | Drop it from the construction of the positive attachment. Do not infer it from retaining the old positive side. |
| Complete positive disks and compression to a ball | Yes for #2149's existing initial free-basis proof and full-splitting contract. | Retain for that adapter; a proof of the attached positive group's free basis could replace the initial basis calculation but would not supply the smooth-identification contract. |
| Complete negative disks and compression product | No projection by the final marking/page. Required by the existing full-splitting input; the original exterior negative product is also used in constructing #2242's handle. | No additional negative-system structure. Do not delete the genuine compression-body requirement from the unchanged cited input. |
| Stabilization | Yes: seven trivial-image generators and sufficient target genus. | Retain. Exterior support and the same splitting surface remain necessary for the intended Section 6.4 construction, even though #2149 does not project that support. |
| Adapter | Yes: must return the actual supplied splitting to `nonempty_of_initialSplittings_and_planarPants`. | A generic existence call on the whole bar does not replace the exterior construction. |

The least data for the *final* marking are a smooth embedded genus-`g`
surface and actual based smooth pants with the prescribed words. They are
already expressed by `BarHeegaardSurface` and `BarPantsDecomposition`.
There is no reason to introduce another record of identical data. However,
#2149 obtains their existence using a positive handlebody and the full
splitting arguments of the two existing cited inputs. There is no proved
conversion from the weaker surface data to those arguments. No new
weaker existence assumption is introduced.

## Concrete continuation and boundary of the result

The attached positive side is the union of the original positive
handlebody and #2242's entire embedded connecting handle in the actual bar.
The handle meets the old side in exactly its two end disks, independently
of its incidence with the old positive co-core neighborhoods. This gives
a closed one-handle decomposition with the old positive side as core.
A compact quotient presentation and the standard deformation of the outer
handle thirds can therefore be constructed without extending the old
positive disk system. `SatellitePositiveHandleAttachment.lean` implements this with fourteen
public definitions and theorems: the compact attached side, its embedded
handle, compact old core, core map and homeomorphism, closed one-handle
decomposition and quotient presentation, homotopy equivalence from the
complement of the closed middle third to the old positive side, and the
actual co-core in the attachment. That co-core misses both this complement
and the old core. The intersection of the attached positive side with the
old negative co-core neighborhoods is exactly the image of their original
intersection with the old positive side.

This uses `ClosedHandles.lean` (491 lines) from #2064 verbatim; it is also
identical to that file in #2149. It is a shared prerequisite, not another
construction of that library. No module containing the obsolete whole-bar
existence admission is imported. The new attachment module has 141 lines.
Candidate own filenames were checked against main and 77 open PR heads
before creation.

The unresolved step is a smooth boundary of this attached positive side
in the actual bar atlas. The connecting handle in #2242 is topological;
in particular its radial end comparison is not proved smooth. The
homotopy equivalence obtained from its closed handle decomposition does
not supply a smooth boundary, a smooth ambient co-core neighborhood, a
complete relative splitting, or the compatible exterior stabilization.
It also does not yet prove a free basis of the attached positive side;
its old core need not be contractible, so `ClosedHandles`' theorem for a
contractible core cannot be applied to claim rank `h+1`.
There is consequently no adapter to #2149 and no replacement of #2045's
constructor in this draft. Assuming a full splitting here would restate
the task as a hypothesis. The source-pants work remains p145's.

## Paper check

No false statement or new omission was established at X 1445–1451,
1456–1461, 3421–3425 or 3532–3541. The compatible choice is explicit in
the paper. The unresolved smoothing and adapter are formalization work,
not a newly discovered paper defect. The paper-issues table is unchanged.
