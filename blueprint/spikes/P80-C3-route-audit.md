# C3 route audit

Worker `p80-c3-route-audit`; main **`63ca549ef`**, including #2119 and
[#2114](https://github.com/kim-em/exotic-s4/pull/2114), which merged during
this audit. No Lean changes. **Recommendation:** discharge the literal C3
statement through the existing signed closed-link movie constructor. For
[#2033](https://github.com/kim-em/exotic-s4/pull/2033), prove composition
on the required rounded Hom spaces and equality in the foam quotient;
a full raw-prefoam associator for arbitrary marked sewings is stronger
than the consumers require. Capping alone does not eliminate open seams.

## Exact target and consumers

The entire statement in [Theory.lean](../../ExoticS4/Lib/Gluing/Theory.lean) is

```lean
theorem exists_derivedGluingTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (DerivedGluingTheory k) := by
  sorry
```

`DerivedGluingTheory` has exactly four fields:
`gl2 : Gl2DiskTheory k`, `disks : CoherentDiskAlgebra k gl2`,
`lasagna : LasagnaTheory k`, `marking : SignedBallMarking disks lasagna`.
There is no prefoam-composition, spatial-action, excision or manifold-evaluation field.

| Field / consumer | Exact requirement and scope |
| --- | --- |
| `gl2` ([interface](../../ExoticS4/Lib/Interfaces/Gl2Disk.lean)) | A **dg category** for every `2m` endpoints, matching generators, Hom cohomology in `h = 0`, finite graded pieces and the rank formula `arcRank`, and generation. Category composition is associative as an equality of morphisms. This is not a genus-zero restriction. `exists_gl2DiskTheory` already constructs it. |
| `disks` | Only `turn : ∀ m, DGFunctor (gl2.disk m) (gl2.disk m)` and quasi-full-faithfulness. No planar operation or coherence field. `CoherentDiskAlgebra.stationary` already supplies this literal requirement. |
| `marking.evaluator` | A `FunctorialGl2Theory` on the **same** disk theory; split links, Künneth state isomorphisms, and an actual split input ball plus exterior presenting **every geometric ball**, including arity zero. Matching Hom bends, their quantum shifts and homological grading; the one-arc equatorial unknot and framing; `oneArcParts`; `turnedBend (turn.mapH x) = bend x`; cylinder evaluation; and homogeneous input reindexing by `(-1)` to the Koszul exponent. |
| `marking` and `lasagna` | `label ℓ : lasagna.algebra.H ℓ ≃ₗ[k] evaluator.signed.linkHomology ℓ`, preserving homological grading, and `label ℓ (ev B) = evaluator.op B.geometry (⨂ i, label (B.link i) (B.label i))` for **all labelled balls**. Lasagna evaluation respects signed isotopy and substitution, is multilinear, and satisfies the radial identity. No genus bound on fillings. A scalar lasagna theory cannot substitute: `Spikes.U17.no_scalar_marking` proves the one-arc obstruction. |
| [Detection](../../ExoticS4/Paper/Detection.lean), especially `exists_detectionSetup` | Calls C3 over `ℚ`, then base-changes to `ℂ`. Uses `G.lasagna` for ordinary classes and `G.gl2` for the C9 comparison; `VacuumSewing G` uses the same signed marking. C8 separately supplies the chosen `ClosedEvaluation`: signed isotopy/substitution, additivity/scalars, the transverse cut-pairing identity and the positive-filling/vacuum pairing (including torus pairs). These are **not** proved by C3. A closed three-dimensional cutting face or empty endpoint configuration does not imply its local disk seams are closed webs. No Detection theorem calls `MarkedWebSewing` or a raw-prefoam associator. Its joint-existence sorry remains. |
| [AnnularClosure](../../ExoticS4/Paper/AnnularClosure.lean) | `exists_annularComparison` asks for some `G, A` with `AnnularComparison G.gl2 A`. Its `_signed : AdmitsSignedDiskComparison k` argument is currently unused by the proof. That predicate mentions `G.marking.evaluator`, `G.lasagna`, `G.marking.label` and an integral signed-ball comparison, not open composition. The remaining sorry asks for `AnnularComparisonPlacement`, which includes its own `G`, signed operations and marked excision. It does not obtain these from C3; Detection separately ties C9 to its chosen `G`. |
| C9's [actual assembly](../../ExoticS4/Paper/AnnularComparisonAssembly.lean) and #2033 | `SignedCutOperations` has a closed unit and chain stacking maps on **full traces** of disks of all admissible signed boundary sizes. `SignedPowerExcision.toPowerHom_stack_words` tests arbitrary pairs of words of independent bar lengths; `MarkedExcision.sew_insert` compares stacking with the independently placed two-hole exteriors. The latter is on homology, the former is a chain equality. Ball homology or bar length zero alone cannot provide them. #2033 additionally requires the signed **open** geometric marking, composition, planar substitution, reflection, motions and their pasting, then spatial recovery. |

For #2033, seams are disk webs with signed blue/red ends (the ordinary
marking first uses blue words), not just closed webs or vertex-free circles.
Even matching arcs have open ends. Arbitrary genera and dots must be
retained, or reduced by **proved** neck-cutting/local relations to the cup
basis; no consumer justifies imposing genus zero. Handles can be created
when genus-zero facets are sewn along several boundary components.

The needed strictness is equality **after the foam relations**, or in a
faithfully identified coefficient category. Raw surfaces need only agree
up to their canonical identifications. Spatial placement needs coherent
associators/unitors and interchange. `SignedCutOperations` itself states
no associativity law; strictness of the existing `IdentityBandCut` /
`TraceCategory` implementation is not a hidden field of C3. Nor does a
quasi-isomorphism of complexes make a chain map injective.

## The two proof lines

“Closed common web” below means a full-incidence `BicoloredWeb.Embedding`,
which may include trivalent vertices. It does **not** mean merely circles,
nor does it require the output foam to have empty boundary.

| Line | On main | Still missing; is it consumed? |
| --- | --- | --- |
| Evaluation, closed seams | [#2082](https://github.com/kim-em/exotic-s4/pull/2082): `SignedSaddle.foam_eval_signed`, both signs of BHPW (2.10), against every compatible whole-boundary closure. [#2090](https://github.com/kim-em/exotic-s4/pull/2090): `ComplementaryPrefoam.eval_eq` for partial sewing along a closed common web, and `SignedSaddle.partial_eval_signed`. All genera, dots and internal circular bindings are allowed. | These are actual scalar equalities, not yet preservation of partial composition in both radicals. `WebPrefoam.webStatePairing` descends the **scalar pairing**, not composition. Closed-seam results are useful subcases, not the open disk action. |
| Evaluation, open seams | [#2093](https://github.com/kim-em/exotic-s4/pull/2093), [#2096](https://github.com/kim-em/exotic-s4/pull/2096), [#2099](https://github.com/kim-em/exotic-s4/pull/2099), [#2103](https://github.com/kim-em/exotic-s4/pull/2103), [#2106](https://github.com/kim-em/exotic-s4/pull/2106), [#2109](https://github.com/kim-em/exotic-s4/pull/2109): complementary selections, full marked sewing and contracted-to-actual cut-surface comparison. Now merged #2114 constructs `D.complementaryPrefoam` on the entire original input web and proves blue-corner compatibility. | For every actual closing test `H`, prove `Z(close(D.webPrefoam, H)) = Z(close(F, D.complementaryPrefoam))`, and independence of the complementary functional from the varied first filling. Need complete **closed** binding/facet comparisons, ordered attachments, genera and dots; #2109's complementary cut-surface isomorphism is not that comparison. Then both signed insertions and radical preservation in both arguments. Consumed by the **abstract-prefoam route** to #2033; no direct field or theorem dependency forces this fully general result for literal C3. |
| Associativity | Closed seams already have `PartialComposition.closedAssociator`. Open [#2087](https://github.com/kim-em/exotic-s4/pull/2087), [#2091](https://github.com/kim-em/exotic-s4/pull/2091), [#2094](https://github.com/kim-em/exotic-s4/pull/2094), [#2097](https://github.com/kim-em/exotic-s4/pull/2097), [#2100](https://github.com/kim-em/exotic-s4/pull/2100), [#2104](https://github.com/kim-em/exotic-s4/pull/2104), [#2107](https://github.com/kim-em/exotic-s4/pull/2107), [#2111](https://github.com/kim-em/exotic-s4/pull/2111): subdivisions, induced sewings, flattening and specified refinement isomorphisms. [#2113](https://github.com/kim-em/exotic-s4/pull/2113), [#2116](https://github.com/kim-em/exotic-s4/pull/2116): actual interval/mixed cut-surface associators, Euler/genus/dot equality and suppression. [#2119](https://github.com/kim-em/exotic-s4/pull/2119): full original binding-side boundary expansion and successor conjugacy. | Still no full open `WebPrefoam.Iso`: transport the expansion through the second sewing and construct the other first sewing with original whole circles restored, retaining newly closed bindings separately. [#2121](https://github.com/kim-em/exotic-s4/pull/2121) claims this continuation and is open at this audit. Rounded-Hom composition, units/coherence and interchange remain. #2033 consumes quotient associativity and coherent placement, **not this particular raw isomorphism**. Literal C3 already has associative coefficient-category composition. |

## Ordered route: literal C3

These are proposed proof targets, not new assumptions or claims of existence.
The shortest existing assembly is
[`ArcDiskGluingInputs`](../../ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean),
not the construction of all abstract marked foams.

1. **`exists_signed_arc_movies`:** construct actual
   `LocalTemplates`, `SphericalLinkRealization`, `SphericalMovieGeometry`,
   `SignedSphericalMovies`, `ArcSphericalPresentationLaws`. Prove empty
   diagram, radial identity, composition up to chain homotopy and ambient
   filling-isotopy comparison (including inner-collar twists). Use the
   existing `FunctorialGl2Theory.ofArc`, local movie comparisons and
   `ArcSphericalPresentationLaws.toSphericalFunctoriality`. Coefficient
   composition is already matrix multiplication in `Tangle/Foam.lean`;
   this step still needs the actual geometric realization and signed
   movie laws. It does not follow from naming these records.
2. **`exists_arc_rounding`:** construct `round` and prove `round_oneArc` and
   `round_diagram` for the same movie data. Existing `ofArcBend`,
   `arcRoundShift`, `ofArcBend_grade`, vacuum and equatorial-unknot
   comparisons then supply the bend, grading and framing fields.
3. **`exists_coherent_multiSplit`:** construct `MultiSplitMovieData` and
   prove `ArcDiskGluingInputs.isotopy_compat` / `graft_compat` for
   arity at least two. Use `ClosedDiskMovies.splitInputs`, `splitInner`,
   `splitOrder`, `splitPermCobordism`, `splitGraftCobordism` and the
   factorization reductions in `MultiInputKhovanovBridge`. Prove that the
   exterior presents the actual ball, that permutation realizes Koszul
   reordering, and that grafting realizes substitution. The nullary/unary
   reductions are already in `SmallDiskMovieLaws`; they still depend on
   step 1's functoriality.
4. **`Nonempty (ArcDiskGluingInputs ...)`**, assembling steps 1–3; then
   apply `nonempty_derivedGluingTheory_of_exists_laurentArcInputs`.
   `exists_laurentPigments` supplies the coefficient choice;
   `ArcDiskGluingInputs.toDerivedGluingTheory` supplies the stationary
   turn, one-arc splitting, cylinder/reindex laws and signed ball marking.
   This removes exactly C3's sorry, not C8/C9 or #2033. No unrestricted
   open-prefoam associator or radical-descent theorem is an input here.

## Ordered route: what #2033 still needs

Use the same evaluator as above. Restrict new geometric composition
lemmas to the disk-web Homs and planar placements used below, closed
under their compositions and reflection; do not first require invariance
for every independently marked abstract boundary.
Names in these lists are proposed declarations unless already cited as
existing. Write `HomQ(ω,ω')` for the geometric local-relation quotient;
the notation below specifies theorem targets, not an assumed Lean interface.

1. **`roundHomEquiv : HomQ(ω,ω') ≃ₗ[k] coefficientHom(ω,ω')`:** for
   required disk webs with boundary `Σ`, identify geometric foams with
   corners, modulo local relations, with states on `-ω ∪ ω'`, with shift
   `#Σb/2` (BHPW (2.19)). Identify those states faithfully with the **same**
   `FoamCat₀` coefficient Homs. Use the cup/reflected-cap basis, the closed
   signed equations, and `MatchingModel.homEquiv_comp` on matching
   generators; its existing matrix-model equivalence is not already an
   embedded-foam comparison. If using radicals, prove their kernel equals
   the local-relation kernel; the current universal quotient alone does
   not give this identification.
2. **`round_comp`, `round_place`, `round_reflect`:** prove
   `ρ(f ≫ g) = ρ(f) ≫ ρ(g)` and the corresponding tensor/regluing and
   reflection equations for the map `ρ` of step 1, retaining grading. For an
   abstract-prefoam implementation, prove the closed-test equality in
   the evaluation row above on these seams, and complementary-test
   independence in each argument; then use `webStateSpace_mk_eq_iff`
   for descent and both signs of `foam_eval_signed`. #2114 supplies the
   actual complement; `MarkedBindingQuotient`, #2119's expansion and
   `ClosedPrefoam.eval_congr` supply the comparison ingredients. The
   necessary closed binding/facet comparison remains unproved. Per facet,
   use `2 - 2*g - b = ∑ (2 - 2*gᵢ - bᵢ) - e`, with `e` the glued
   regular intervals and zero correction for whole-circle gluing. This is
   a smaller target than a universal open-prefoam category.
3. **`quotient_assoc`, `quotient_unit`, `quotient_interchange`:** prove
   `(f ≫ g) ≫ h = f ≫ (g ≫ h)`, both unit laws, and the planar
   interchange equation in these quotient Homs. Apply
   the faithful comparison from steps 1–2 to matrix associativity, the
   identity projector and tensor/regluing laws, or prove equality against
   every closing test directly. A raw `WebPrefoam.Iso` is an optional
   sufficient proof. If pursuing it, finish precisely the residual
   construction claimed by #2121 using `MixedSewing.surfaceAssociator`
   and `MarkedWebSewing.boundaryExpansion`. Neither scalar
   complementary equality alone nor the current surface associators
   prove all these laws.
4. **Signed open marking and planar motion:** prove the cup/cap snake,
   dot, signed bending/ordinary-ball comparison and naturality on the
   split generators, extend to perfect closures, construct (2.1) and
   prove its pasting/unit equations. Then apply F Lemma 2.1's spatial
   recovery with the geometric tangle assignment. `CoherentDiskAlgebra`
   currently has no statement encoding this full action.
5. **Full-bar self-gluing and physical calibration:** construct
   `SignedCutOperations`, the quasi-isomorphisms `toPowerHom`, their
   unit and `toPowerHom_stack_words` equations at every length, and
   `MarkedExcision.sew_insert` for the supplied exteriors. Use the
   existing `MeridionalExcisionAssembly` word/chain reductions and signed
   ball marking; then the C9 assembly applies once its other geometric,
   heart and defect inputs are supplied. `SignedDiskReduction` and
   `AdmitsSignedDiskComparison` do not replace these maps.

**Why capping is not a completed shortcut.** BHPW (2.19) is an isomorphism
of modules. Stacking the rounded Homs still sews proper intervals at the
product ends. Already for one blue arc, the rounded boundary is a circle
and the stacking seam is a proper arc, not an embedded closed component.
`BicoloredWeb.Embedding` cannot select it. Replacing it by a closed seam
requires a proved cup/cap snake and composition comparison, exactly the
adapter in steps 1–2. Once proved, use the coefficient model to obtain
quotient associativity; do not infer the comparison from the bare module
isomorphism. General circle-cut independence can be deferred when using
fixed product collars and proving their required motion comparisons.

## Paper check and remaining assumptions

BHPW 514–523 has the two signs proved by #2082; 774 explicitly leaves
the calculation as an exercise. No contradiction found there, at the
stacking definition 597–627, or in ordered evaluation 728–740. Arbitrary
genera matter in its proof by neck cutting at 775–779. The full embedded
quotient/basis comparison (594–595, 616–620, 757–779) is **not yet checked
in Lean for this adapter**; closed abstract evaluation is not that theorem.

F 1189–1195 and 1272–1306 require signed framed movie functoriality and
its compatible open ordinary marking. The translation of signs, mirrored
diagrams, shifts and Lee marking remains the existing
[PI-013/PI-015](../paper-issues.md) qualification/gap. F 1323–1394 needs
the motion and pasting proof, 1026–1180 the spatial recovery, 263–266
the full-bar self-gluing comparison, and 1539–1545 the marked turn
comparison. These paper-specific steps have not been verified by the
two C3 proof lines. The literal stationary-turn constructor is supported
by the narrower current interface; it is not a verification of them.
No new paper error or admission is asserted. C3, C9 and Detection's
joint-existence sorries, and inherited standard topology admissions,
remain unchanged. This draft must retain auto-merge disabled.
