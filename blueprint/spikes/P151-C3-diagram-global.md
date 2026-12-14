# C3 global diagram and framing comparison

Worker `p151-c3-diagram-global-2` resumed the preserved worktree after the coordinator restart.
The construction uses the simultaneous squares and collars from merged
[#2248](https://github.com/kim-em/exotic-s4/pull/2248).
The literal C3 route is the signed closed-link movie route in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122).

`nonempty_derivedGluingTheory_of_exists_laurentArcInputs` takes a square root of minus one in
the algebraic closure of the coefficient field and `Nonempty (ArcDiskGluingInputs ...)` for
its Laurent pigments. The square root, transcendence and invertibility of two are available.
The `Diagram` type has flat, signed crossing, tensor, incoming-end permutation and closure
constructors. This lets the existing regular and crossing pieces be tensored with
`exteriorDiagram` and closed using their checkerboard incidence. It needs neither a new
subdivision of the projection nor a general open-prefoam associator.

| Consumer | Proved here or inherited | Remaining |
| --- | --- | --- |
| Closed boundary and spherical link realization | `MorseModel.closedBoundary`, `referenceDiagram_represents`, and `referenceDiagram_empty_complex` supply the closed boundary, a realization at every specified pole, and the exact vacuum endpoint. | The realization needs compatible representatives for the actual spherical movie presentations and flat rounded matchings. |
| Global diagram | The simultaneous disjoint squares, regular arcs, flat exterior, physical crossing leaves, both collared smoothings and checkerboard incidence were available. `vertexPortEquiv`, `vertexExteriorArcEquiv` and `physicalGluing_port` give a bijective gluing using each physical point. `range_exterior_union_vertices` proves exact coverage of the original projection. | Relative placements and simultaneous changes of the pieces through movie events. |
| Framing and crossing signs | `globalCrossingEquiv` identifies the leaves with actual over and under sheets. `globalDiagram_crossingSign` gives the mirrored sign. The decoration uses the transported normal phase via `globalFramedDiagram_correction`. The component sum counts self-crossings and total writhe also counts mixed crossings. | Identify the total with the geometric normal push-off and prove the relative intersection calculation of F 1276–1279. |
| Quantum grading | The raw crossing complexes already carry the crossing shifts. `globalFramedDiagram_term_shift` adds only the sum of the actual integer framing corrections to every stored cube shift, giving quantum exponent minus that sum. | Target-complex comparisons and signed normalization through geometric surface presentations. |
| Local and spherical movies | `globalVertexContext` retains the complement of one vertex square and has the original assembled diagram upon plugging in its local diagram. Existing `DiagramContext.map_homotopic` applies to any supplied signed homotopy there. | `Label`, `LocalTemplates`, full framed contexts for changing clips, `SphericalMovieGeometry` including existence and relative completeness, and signed local and sweep-around comparisons. |
| Presentation laws | The empty-link complex comparison is proved. The existing conditional constructors supply the cylinder and Koszul reindexing once the relevant movie data and laws are given. | Radial identity, shifted composition and filling-isotopy compatibility including the collar twist. |
| Rounded matching links | The algebraic `arcRoundedDiagram` and `arcRoundShift` already exist. | Construct the geometric rounded links, prove the one-arc comparison and choose compatible flat representatives. For a nonempty link the current reference expression has outer constructor `Diagram.close`, while `arcRoundedDiagram` is `Diagram.flat`. The literal `round_diagram` field therefore cannot be fulfilled by this choice of reference expression. |
| Coherent multisplit | The existing assembly reduces nullary and unary cases given the signed movie laws. | Actual split-link presentations and exterior cobordisms, with isotopy and grafting compatibility in arity at least two. |

F 1297–1298 claims the two bends agree by the snake identities. The next comparison would
need the two independently realized collar bends to induce the same signed map from the
same open Hom to the vacuum Hom of the same rounded-link complex, after the endpoint
identifications and the `(0, -m)` shift for a matching with `2m` ends. In a chain comparison,
the two transported maps must be chain homotopic with the calibrated sign and the prescribed
Koszul factors for any input labels. This requires matching the geometrically rounded collar
cup and cap to the movie maps and comparing the two closures by a signed sweep-around.
Snake identities allow simultaneous sign reversal of the unit and counit, so they cannot
establish that comparison. The existing PI-015 records this gap. PI-013 still records the
normalization and geometric intersection requirements at F 1272–1283. The constructor mismatch
for the Lean rounding field is an implementation issue. No new paper discrepancy was found.
