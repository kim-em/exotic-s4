# S3-05n. Bigraded shift equivalences, equivariant flag square, rounded dot cocenter nonvanishing, and matching generators

Continuation of `S3-05l` (PR #1383) on C9 (`exists_annularComparison`).

## 1. Degree-two character vanishing (`CharacterShiftReading.lean`, `AnnularComparisonAssembly.lean`)

Bigraded shift `(a, b)` on `GComplex k` (`GComplex.bidegShift`) scales the
differential and parity by `(-1)^a` so cocycles and coboundaries are unchanged
(`bidegShiftHEquiv`) and `Hdeg h q ≃ Hdeg (h + a) (q + b)`. On right dg modules
this descends to a self-equivalence `DGCat.derivedBidegShiftEquiv C a b` of
`C.DerivedRightModules` whose restriction to `(2j, -2j)` agrees with
`EvenShift.lean`'s `evenShift j`.

Derived Yoneda (`derivedBidegShiftHomEquiv`) canonically identifies
`(C.bidegShiftedRepresentable c a b ⟶ Q.obj M) ≃ (M.obj c).Hdeg (-a) (-b)`.
For a compact object `X` on `D : DefectRealization C one`, an isomorphism
`D.L.obj X ≅ C.bidegShiftedRepresentable one (-h) (-q)` is equivalent to a pair
of mutually inverse homogeneous shift morphisms `u ∈ H^{h,q}(one, a)` and
`v ∈ H^{-h,-q}(a, one)` on `a = (D.realization X).1` (`splitArrows_of_bidegShift`,
`bidegShiftIsoOfSplitArrows`), and directly yields `CharacterLiftsVanish n`
in nonzero perverse degrees (`AnnularComparisonPlacement.characterLiftsVanish_of_bidegShift`).

Separately, `AnnularProjectedRadialComparison` and
`characterLiftsVanish_of_projectedRadialComparison` route idempotent-projected
foam Hom complexes through `RadialClosure.gradedSummandMate`
(`perfectRadialVacuumTest`), avoiding the unprojected one-arc obstruction
`no_oneArc_end_embedding`. In addition, `AnnularComparisonPlacement` discharges
its `wire : RadialWireComparison` field unconditionally via
`Annular.radialWireOfScalar p.reconstruction 1` (X 4755–4794).

## 2. Equivariant left realization square and flag duality (`EquivariantFlagSquare.lean`)

On the rank-two flag atlas `Proj(Sym V)` over any commutative ring `R`,
`flagAtlasNegOne_acyclic` proves `H^i(ℙ¹, O(-1)) = 0` for all `i : ℕ`, and
`flagAtlasSymTwo` / `flagAtlasSymTwo_frame` / `flagAtlasSymTwo_higher` identify
`H⁰(ℙ¹, O(2)) ≃ Sym² V` frame-independently with vanishing higher direct images
(X 4709–4725).

Given the four adjunctions `p : pull ⊣ push`, `a : parallel ⊣ coeff`,
`r : radial ⊣ flag`, `j : place ⊣ close` and the equivariant left realization
square `square : pull ⋙ radial ≅ parallel ⋙ place`, the canonical comparison
`restrictionComparison : p^* D → D_T` automatically satisfies the untwisted
`FlagMorphismComparison` whenever `p.unit.app (coeff.obj one)` is an isomorphism
(`untwistedComparisonOfUnitIso`). The single equivariant square
`EquivariantQuotientMovie` identifying the universal flag-atlas quotient movie
`univQuot` with the geometric crossing quotient `q : place(wire) → L` constructs
the twisted `FlagMorphismComparison` (`twistedComparison`), yielding both
direct-image equations of (7.3) (`flagConeEquations`). Relative duality
`push ⊣ pShriek`, the trace isomorphism, `Rp_*(O(-1)) = 0`, and generation by
`O, L` then prove that the relative duality mate `C ⟶ pShriek(D⟨2,2⟩)` is an
isomorphism (`isIso_relativeDualMate`, `coneIsoRelativeDual`, X 4709–4717).

## 3. Rounded dot placement and cocenter nonvanishing (`RoundedDotReading.lean`)

`Strict.Trace.descendTraceFunctional` descends any graded trace functional
(killing internal coboundaries and graded commutators) to total Hochschild
cohomology `(Trace.complex (Bimodule.diagonal C)).H`. For
`matchingDisk hT Matching.oneArc`, commutativity of `k[X]/(X²)` yields
unconditional nonvanishing of the length-zero one-arc dot in the normalized
Hochschild cocenter (`oneArcTraceDot_ne_zero`, X 4731–4734).

For any `p : AnnularComparisonPlacement k`, `oneArcDot` selects the nonzero
`(0, 2)` class from `hom_rank 1 oneArc oneArc 2 = 1`, `roundedDotBall` realizes
it as a labelled four-ball via `MarkedMeridionalCut.exists_ball`, and
`roundedDotCut` constructs the concrete `SeamVolume.DiskCut` closing into
`(p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).H` via
`p.excision.glue balancedTwoCut`. Placing this cut through
`twoStrandArrowEquiv` / `placeRoundedDot` and invoking
`DefectRealization.mono_of_disk_reading` establishes the monic adjoint inclusion
for the actual signed dot cylinder (`AnnularComparisonPlacement.mono_of_roundedDot`).

## 4. DG matching functors on generators (`MatchingFunctorGenerators.lean`)

`MatchingGenerators hT r J` presents a `DGCat.DGFunctor (matchingDisk hT r) J`
strictly from single-sheet dots and undotted matching arrows (`toDGFunctor`),
with `ofDGFunctor` showing no extra obligations are introduced and `ofFoam`,
`ofZeroDisk`, and `ofOneArcDot` providing concrete instances. When `J = T.disk m`
for a `Gl2DiskTheory k` with `obj = T.web`, `diagonal_quasiIso_of_topDot`
reduces diagonal quasi-isomorphism `(F.map a a).QuasiIso` in all bidegrees to
the single nonvanishing check `cls (topDot a) ≠ 0` in `H^{0, 2m}`, wiring
directly into `bound_of_matching_generators` and `adjoint_iso_of_matching_generators`
(as well as `bound_of_foam_functor` / `adjoint_iso_of_foam_functors` via
`fromArcDGOn`, X 4454–4467, 4721–4745).

## Remaining gap in `exists_annularComparison`

Constructing `p : AnnularComparisonPlacement.{0, 1} k` (now without `wire`)
and `p.CharacterLiftsVanish 2` still requires building the geometric annular core
category, signed power excision, represented heart, Tannakian reconstruction,
defect realization, and radial boundary from the signed disk comparison
(`AdmitsSignedDiskComparison k`).
