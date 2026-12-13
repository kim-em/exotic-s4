# C3 consumers and smooth normal graphs

Worker p100-c3-arc-movies-normal-graphs, based on open
[#2142](https://github.com/kim-em/exotic-s4/pull/2142). The requested list names
four PRs, not five: [#2124](https://github.com/kim-em/exotic-s4/pull/2124),
[#2129](https://github.com/kim-em/exotic-s4/pull/2129),
[#2136](https://github.com/kim-em/exotic-s4/pull/2136), and #2142.
The audit below was completed before starting the new Lean construction.

## Exact consumers

* `nonempty_derivedGluingTheory_of_exists_laurentArcInputs` chooses a square root
  of -1 and an `ArcDiskGluingInputs`, then applies `toDerivedGluingTheory`.
  It does not inspect polygon meshes, vertices, tubes or their parametrizations.
  That constructor uses the arc disk category, stationary turn, signed spherical
  evaluator, presentation laws, matching bends and split-presentation coherence.
* `SphericalLinkRealization` is an arbitrary predicate of the **actual** framed
  link, its pole and decorated diagram. `diagram_represents` certifies it;
  the evaluation algorithm does not destruct this proof. This is the geometric
  specification, and replacing it with `True` would discard the required link
  identification. No consumer requires its realization to pass through polygons.
* `LocalTemplates.additional` is retained in `AdditionalTemplate.model` and is
  an input to the signed evaluator. `morse` certifies the actual `Morse` endpoints;
  `exterior` certifies the protected exterior for `FramedMovie.inContext`.
  `toAlgebra` erases the latter two certificates when forming the Morse map or
  plugging the context. Erasure is intentional: geometry must establish them
  first. They cannot be replaced by `Unit` as a geometric construction.
* `SphericalMovieGeometry` retains `pole`, `diagram`, and `diagram_represents`;
  its `quantumDegree`, isotopy invariance and `represents_degree` identify the
  shift used by each presentation. `Presentation`, `film`, `represents` and
  `presents` choose the map of every spherical cobordism. `move`, `localMove`
  and `complete` reduce any two isotopic presentations to local comparisons.
  `shiftedTarget` and `targetNormalization` give the actual outgoing chain
  complex and its shift. Each of these computational or proof fields is used.
* `SignedSphericalMovies.evaluator` supplies all additional chain maps;
  `localComparison` proves homotopy invariance of non-sweep moves after
  placement. `sweepAround` supplies the collar comparison and K.7 identity.
  `evaluate` passes their maps through `Reduced.mapFromShift`; `mapCobordism`
  chooses a presentation. `evaluate_eq_of_isotopic` consumes completeness,
  degree invariance and these local homotopies.
* All four `ArcSphericalPresentationLaws` fields are used by
  `toSphericalFunctorialityOf`: `emptyDiagram` fixes the vacuum;
  `radial_presentation` proves identity; `comp_presentation` proves composition
  after quantum shifts up to chain homotopy; `filling_isotopic_or_twist`
  supplies the remaining comparison of ambient filling isotopies, including
  an inner-collar twist with identity map. Relative movie completeness alone
  does not prove the last field.
* The remaining `ArcDiskGluingInputs` fields are `round`, `round_oneArc`,
  `round_diagram`, `multiSplit`, `isotopy_compat` and `graft_compat`.
  They identify rounded matching Homs with these same link state spaces and
  extend evaluation to every labelled ball using actual split inputs and
  exterior cobordisms. The last two fields compare permutations and grafts
  in arity at least two. They cannot be inferred from one-input movies.

## Shorter route

Polygons are not required by these consumers. A smooth perturbation of the
original circles with an immersed planar projection having only finitely many
transverse double points, no triples, and the correct oriented framed diagram
would bypass polygon rounding and its cyclic-edge parameter comparison.
A zero normal section gives the original circle, **not** genericity of its
projection. The available `exists_regular_projection` in
`SphericalLinkPolygons` and Tau Ceti is a polygon theorem. The existing
projection–height perturbation results concern parametrized surface families
and require further specialization to the compact circle configuration space;
they do not directly supply the missing whole-link smooth projection theorem.
No geometric realization field is weakened just because its proof is erased.

The useful first replacement is a normal-graph theorem for a jointly smooth
finite-dimensional deformation which equals the original circle at parameter
zero. The tube projection can be inverted near the entire zero-parameter
circle by the inverse function theorem and compactness. This constructs the
section and reparametrization from the deformation, rather than assuming them.
A subsequent generic perturbation theorem would supply the deformation used
for diagrams. Its genericity and finite crossing incidence remain separate.

## Paper check

F 1189–1195 uses framed web movie functoriality and perfect closures.
F 1272–1275 applies the signed equivariant functor to **mirrored** diagrams;
1276–1282 additionally compares writhe with the original normal push-off.
1283 prescribes the Koszul interchange sign. F 1294–1302 uses compatible bends,
snake identities, the actual ball evaluation and substitution. F 1303–1306
moves the entire labelled filling, including its input balls. These are the
existing PI-013/PI-015 obligations. No new false paper assertion is established.
Polygon rounding is a choice of formalization route, not a paper hypothesis.

## Status

Baseline full local `nice -n 10 lake build` (35,697 jobs) and `lake lint`
passed, regenerating CILint immediately before each. The construction and final
validation will be recorded here. C3 remains sorry. Main.lean and PLAN.md are
unchanged. The independent round-Hom construction of p97/#2143 is excluded.
