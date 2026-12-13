# C3 consumers and smooth normal graphs

Worker p100-c3-arc-movies-normal-graphs, branched from
[#2142](https://github.com/kim-em/exotic-s4/pull/2142). That prerequisite is now merged. The requested list names
four PRs, not five: [#2124](https://github.com/kim-em/exotic-s4/pull/2124),
[#2129](https://github.com/kim-em/exotic-s4/pull/2129),
[#2136](https://github.com/kim-em/exotic-s4/pull/2136), and #2142.
The audit below was completed before starting the new Lean construction.

The four earlier constructions are: #2124, positively parametrized original
smooth circles and pole projection with ordered normal derivatives; #2129,
simultaneous inscribed polygons and physical crossing pairs; #2136, simultaneous
supported topological polygon isotopy and disjoint framed tubes; #2142, a smooth
whole-link comparison for already supplied small normal sections, retaining the
entire ordered defining equation on positive normal discs.

## Exact consumers

* [`nonempty_derivedGluingTheory_of_exists_laurentArcInputs`](../../ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean) chooses a square root
  of -1 and an `ArcDiskGluingInputs`, then applies `toDerivedGluingTheory`.
  It does not inspect polygon meshes, vertices, tubes or their parametrizations.
  That constructor uses the arc disk category, stationary turn, signed spherical
  evaluator, presentation laws, matching bends and split-presentation coherence.
* [`SphericalLinkRealization`](../../ExoticS4/Lib/Movie/SphericalEvaluation.lean) is an arbitrary predicate of the **actual** framed
  link, its pole and decorated diagram. `diagram_represents` certifies it;
  the evaluation algorithm does not destruct this proof. This is the geometric
  specification, and replacing it with `True` would discard the required link
  identification. No consumer requires its realization to pass through polygons.
* [`LocalTemplates.additional`](../../ExoticS4/Lib/Movie/FramedVocabulary.lean) is retained in `AdditionalTemplate.model` and is
  an input to the signed evaluator. `morse` certifies the actual `Morse` endpoints;
  `exterior` certifies the protected exterior for `FramedMovie.inContext`.
  `toAlgebra` erases the latter two certificates when forming the Morse map or
  plugging the context. Erasure is intentional: geometry must establish them
  first. They cannot be replaced by `Unit` as a geometric construction.
* [`SphericalMovieGeometry`](../../ExoticS4/Lib/Movie/SphericalEvaluation.lean) retains `pole`, `diagram`, and `diagram_represents`;
  its `quantumDegree`, isotopy invariance and `represents_degree` identify the
  shift used by each presentation. `Presentation`, `film`, `represents` and
  `presents` choose the map of every spherical cobordism. `move`, `localMove`
  and `complete` reduce any two isotopic presentations to local comparisons.
  `shiftedTarget` and `targetNormalization` give the actual outgoing chain
  complex and its shift. Each of these computational or proof fields is used.
* [`SignedSphericalMovies.evaluator`](../../ExoticS4/Lib/Movie/SphericalEvaluation.lean) supplies all additional chain maps;
  `localComparison` proves homotopy invariance of non-sweep moves after
  placement. `sweepAround` supplies the collar comparison and K.7 identity.
  `evaluate` passes their maps through `Reduced.mapFromShift`; `mapCobordism`
  chooses a presentation. `evaluate_eq_of_isotopic` consumes completeness,
  degree invariance and these local homotopies.
* All four [`ArcSphericalPresentationLaws`](../../ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean) fields are used by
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

## Proved replacement and stopping point

[`SmoothFamilyNormalGraphs.lean`](../../ExoticS4/Lib/Movie/SmoothFamilyNormalGraphs.lean)
constructs a smooth circle reparametrization and a normal section from **any
jointly smooth finite-dimensional deformation equal to the original circle at
parameter zero**. Neither normal-graph form, embeddedness of the deformation,
a projection diffeomorphism nor an isotopy is assumed. The inverse function
theorem gives one partial diffeomorphism near the entire zero-parameter circle;
compactness supplies a uniform parameter ball in both its source and target.
Its fibre maps are genuine circle diffeomorphisms. Their positive orientation
follows from the preconnected parameter ball and their identity slice at zero.
The normal section can be made smaller than any prescribed positive radius.

`exists_framedSmoothDeformations` applies this to every original component,
chooses one parameter bound for the finite family (including the empty link),
and consumes #2142's comparison. It constructs one compactly supported
ambient diffeotopy. Its endpoint is the actual deformation after the proved
positive reparametrizations. On entire positive normal discs it is the
explicit normal translation, and pulling back the original defining equation
is exactly the ordered normal coordinate at every time. The sections and norm
bounds are constructed conclusions, not extra existence assumptions.

[`SmoothLinkProjectionGenericity.lean`](../../ExoticS4/Lib/Movie/SmoothLinkProjectionGenericity.lean)
specializes the polynomial incidence construction to curve configurations
without an extra movie-time variable. Independent polynomial values at distinct
original points prove universal transversality. Parametric Sard supplies one
dense set of coefficients for any countable collection of component tuples.
For a projected triple the source has dimension three and the target four;
regularity therefore excludes zeros. Reading each whole circle through the
surjective exponential parameter gives triple avoidance for all components
and all original circle points, with no lower separation bound.

The actual perturbation is `x ↦ x + lift(P_a(x))`, where `P_a` is a quadratic
polynomial and `π ∘ lift = id` for the fixed linear planar projection `π`.
The coefficient space is finite-dimensional and the family is jointly smooth
on the original circles. `exists_no_triple_ambient_perturbation` selects a
coefficient inside both the normal-graph parameter ball and any requested
positive coefficient bound. Thus one actual smooth perturbation has no
projected triples and has one simultaneous smooth ambient comparison with
positive component parameters and the transported original normal equation.
This theorem constructs its coefficient; it does not assume genericity or
its ambient comparison.

The first remaining construction on this shorter route is to select the
**same coefficient** so the projected curves are immersions and the double
point equations are transverse, then prove finiteness using compactness and
local injectivity near the configuration diagonal. Triple avoidance alone
does not imply any of these. `dense_forall_regular_curveIncidence` can also
supply the double-incidence part, but no combined selection with projected
immersion or finite-crossing theorem is claimed here.

No polygon is rounded or identified with this perturbation: the consumers do
not require that intermediate choice. No `SphericalLinkRealization`, actual
`FramedDiagram` or `LocalTemplates` is instantiated. Crossing-sheet incidence,
blue orientation, mirrored crossing signs, integral framing correction,
movie coverage/completeness, signed presentation laws, composition up to
chain homotopy and filling-isotopy comparison (including inner-collar twists)
remain. Matching rounding, coherent multisplit and assembly, steps 2–4, were
not reached. The literal C3 sorry, C9 and Detection's joint-existence sorry
remain, as do inherited external standard-topology admissions. No sorry,
axiom, cited statement, unused mathematical hypothesis or structure field is
added. Main.lean and PLAN.md are unchanged. The independent round-Hom work of
p97 was excluded; its merged #2143 is integrated unchanged from main.

## Validation

After the final Lean edit and integration of main through `0ef5d7c02`, the
full local `nice -n 10 lake build` passed (35,703 jobs) and full local
`nice -n 10 lake lint` passed for `ExoticS4.CILint`. The import file was
regenerated immediately before each command and includes both new modules.
The kernel audit of all 19 new declarations reports only `propext`,
`Classical.choice` and `Quot.sound`; none depends on `sorryAx`. The Lean files
have 242 and 222 lines. `git diff --check` passes, documentation links resolve,
and paper-issue IDs are unique after integrating main.

Only the prepared shared packages were used. Disk, memory and load checks
passed before builds. A short read-only axiom-audit command briefly overlapped
the end of lint, contrary to the one-Lake-process rule; after confirming lint
had exited, the audit was rerun sequentially and passed. No GitHub comments.
The Lean skill required by the brief was read from
`/home/kim/.claude/skills/lean/SKILL.md`. Worktree build output is removed after
the final push.
