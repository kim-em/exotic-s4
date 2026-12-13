# Finite smooth circle presentations for literal C3

Worker `p81-c3-signed-arc-movies`, branched from main `63ca549ef`,
updated through main `c9fe06c96` (including #2121).
Follow the ordered literal-C3 route in
[the route audit, #2122](https://github.com/kim-em/exotic-s4/pull/2122).
This PR proves a geometric prerequisite of step 1; it does **not** prove
`exists_signed_arc_movies` or discharge `exists_derivedGluingTheory`.

## Constructed on the actual framed link

[SphericalLinkCircles.lean](../../ExoticS4/Lib/Movie/SphericalLinkCircles.lean)
constructs, for every `FramedLink L`, the following data and theorems without
additional hypotheses.

* `count L` is the cardinality of the actual connected-component quotient.
  `componentClass` enumerates it, and `componentPoint` chooses one original
  point on each component. The choices include the empty case, with
  `count_empty : count FramedLink.empty = 0`.
* `parametrization` applies the existing oriented one-manifold theorem to
  each actual component. Its initial point and regular-level orientation
  are proved. `spherical` is its composite with the original inclusion in
  four-space, proved to be a smooth embedding. Distinct components have
  disjoint ranges, and every original point occurs.
* `smoothLink` is consequently a `TauCeti.SmoothLinkEmbedding` with range
  **equal** to `linkSupport L`. `homeomorphSupport` identifies the entire
  finite union of parameter circles with that original carrier, and
  `coe_homeomorphSupport` proves its exact ambient point map.
* For **every** admissible pole `p`, `projected` and `poleSmoothLink` give
  smooth embedded component circles in three-space with pairwise disjoint
  images and range **equal** to `p.support`. `lift_projected` recovers
  the original four-dimensional point. The immersion proof uses this
  equality and the original component immersion; it is not inferred from
  a homeomorphism. `exists_smoothLink` and `exists_poleSmoothLink` expose
  the corresponding unconditional existence statements.
* The original ordered equation is `p.equation`, unchanged by the choice
  of parametrization. `framingDerivative_projected` proves its full
  derivative pullback formula, and `surjective_framingDerivative` proves
  that both normal coordinates remain independent. The derivative
  annihilates the actual tangent line, and
  `tangentRange_eq_framingKernel` identifies its kernel **exactly** with
  that line, using the constructed immersion and rank–nullity.
* `transition_projected` preserves the original parameters under a change
  of admissible pole. `framingDerivative_transition` retains both ordered
  framing covectors, using the actual stereographic coordinate change.
  This is a coordinate comparison, not a spherical movie comparison or
  an ambient isotopy of pole charts.

This uses the existing regular-level carrier atlas and framing/radius
orientation in `LinkCharts`, `LinkOrientation` and `LinkCircles`, and
`LinkPole`'s actual stereographic carrier and normal-equation comparisons.
There is no new structure field, admission, or unused mathematical hypothesis.
The component enumeration and positively oriented circle parametrizations
are noncanonical choices. The same chosen circles are used in all pole
charts. No identification with an independently chosen outward-first
sphere orientation or a diagram's blue-arrow convention is asserted.

## First remaining construction and later steps

The first missing construction is still a geometrically realized
`FramedDiagram` for **every** original link, with the physical crossing
sheets, blue orientation and integral normal-framing correction identified.
The finite smooth link above supplies the input to such a construction.
`PolygonProjection` proves regular projections of polygonal families;
it does not convert this actual smooth framed family into a polygonal
family with a compatible framing and a proved simultaneous relative
isotopy. TauCeti's single-knot inscribed-polygon theorem supplies a
componentwise topological ambient isotopy, which does not itself give a
simultaneous framed link/movie comparison.

After diagram realization, step 1 still needs the actual `LocalTemplates`,
finite decorated movies presenting every spherical cobordism, relative
completeness with pole changes, and the normalized signed chain maps and
local homotopies. `SphericalMovieGeometry.presents` and `.complete` are
not supplied by the constructed circle family. `SmoothSphericalDescent`
assembles such data only after `FramedSmoothCompleteness` and its explicit
translation are supplied. The current projection-genericity and local
singularity libraries do not instantiate these global inputs.

The empty **diagram**, radial presentation, shifted composition up to
chain homotopy and ambient filling-isotopy comparison (including the
inner-collar twist) in `ArcSphericalPresentationLaws` therefore remain.
`count_empty` is a geometric empty-component theorem, not the empty-diagram
law. No target declaration is added with the missing conclusions as
hypotheses. The route's subsequent rounding, coherent multi-input split
presentations and `ArcDiskGluingInputs` assembly are not reached. The C3
sorry in `Theory.lean`, C9 and Detection's joint existence remain unchanged.
Main.lean, PLAN.md and the dependency pins are unchanged.

## Paper check

F 1189–1190 cites foam relations and framed web movie functoriality. The
scope distinction in PI-013 remains: the ordinary closed-link route needs
the signed blue-tangle functor, while a full spatial action also needs
open planar foam compatibility. F 1191–1195's perfect completion and
extension by exactness do not construct geometric presentations of smooth
links or prove their movie completeness.

For F 1272–1275, ETW Theorem 4.5 (local text 1830–1835) gives the canopolis
functor in the homotopy category; Remark 4.21 (2399–2402) explains the
integral normalization. These support the stated cited inputs, not an
existing Lean instance with the project's mirrored and shifted endpoints.
F 1276–1282's writhe/push-off and framed grading comparison remains to be
matched to those geometric endpoints. The existing algebraic R1 module
checks the positive curl's quantum shift, with its explicit opposite
`FoamCat` shift convention, but the present construction adds no geometric
crossing-sign or writhe comparison. F 1283 uses the ordinary Koszul tensor
sign, already encoded in the algebraic complexes.

F 1287–1302 additionally uses the same signed functor for bending, the
snake identities, ball evaluation and substitution. F 1303–1306 applies
this to the unfiltered Lee theory and carries entire labelled fillings
under motion. Those comparisons, and the PI-015 qualification on their
signed marking, remain open. This PR has found **no new false paper
assertion** and adds no new paper admission. Missing Lean diagram and
movie constructions are not counterexamples to F. PI-013 is updated with
the precise proved geometric prerequisite and its limits.

## Validation

Full local `nice -n 10 lake build` passed on the merged main base
`c9fe06c96` (35,617 jobs, no warnings), and full local
`nice -n 10 lake lint` passed. `scripts/generate-lint-imports.py` ran
immediately before each final command and includes the new module. All
51 new named public definitions and theorems have only `propext`,
`Classical.choice` and `Quot.sound` in their kernel axiom sets; none
depends on `sorryAx`. The new Lean file has 419 lines.

`git diff --check` passes, relative documentation links resolve, active
paper-issue IDs are unique after consolidating PI-013's union-merge
duplicate, and the final diff leaves Main.lean, PLAN.md and dependencies
unchanged. Prepared shared packages only, one Lake process at a time,
within the prescribed disk, memory and load limits.
