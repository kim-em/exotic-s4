# S3-05o. Character-lift vanishing, terminology cleanup, and derived adjunction

Continuation of `S3-05n` (PR #1406) on C9 (`exists_annularComparison`).

## 1. Direct Hom vanishing (`VacuumLifts.lean`, `AnnularComparisonAssembly.lean`)

`AnnularComparisonPlacement.ReadsCharacters` has been renamed to
`AnnularComparisonPlacement.CharacterLiftsVanish` and restated together with
`VacuumLiftTests` as the mathematical fact actually consumed by
`VacuumLiftTests.vanishes`: for every rotation weight `q`, the Hom space from
the realization of the degree-`n` rotation-character lift to the annular unit
vanishes (`Subsingleton (D.L.obj (vacuumLift n q) ⟶ C.derivedRepresentable one)`).
This removes the unused `Subsingleton ↥((C.Hom one one).Hδ n)` hypothesis from
`VacuumLiftTests.vanishes` and removes the unused `scalarCut` fields from
`AnnularComparisonGeometry`.

## 2. Standard terminology sweep

Private jargon ("reading", "chart" outside manifold coordinate charts, "bank",
"envelope" outside standard Karoubi/idempotent completion) has been replaced by
plain mathematical statements across `ExoticS4/Paper/Annular*.lean`,
`ExoticS4/Paper/MatchingFunctorGenerators.lean`, `ExoticS4/Lib/Annular/`, and
`blueprint/spikes/S3-05*.md`. Minimal consistent declaration renames
(`AnnularRadialComparison`, `AnnularProjectedRadialComparison`,
`no_oneArc_end_embedding`, `bidegShiftHomEquiv`, `splitCharacterEmbedding`,
`FlagMorphismComparison`, `untwistedComparisonOfUnitIso`, `twistedComparison`,
`insertCutBall`, `SignedPowerExcision.toPowerHom`,
`VacuumSectionComparison.equiv`) are updated at all call sites.

## 3. Deriving character-lift vanishing from the adjunction `RΓ(J, D) = End(1) = k` (`RealizationAdjunction.lean`)

In X 4316–4353 and X 4923–4929, the realization functor `L` is exact and
preserves internal grading shifts, with right adjoint `R` and `D = R(1)`. In the
Lean interface `DefectRealization`, however, `D.L` is typed as a bare functor
`D.coordinates.Compact ⥤ C.DerivedRightModules` without cohomological shift or
internal-weight compatibility, so `CharacterLiftsVanish 2` cannot be deduced
from `DefectRealization` alone without either dg induction or grading
compatibility of `D.L`.

`ExoticS4/Lib/Annular/RealizationAdjunction.lean` formalizes both adjunction
derivations of `CharacterLiftsVanish` and `RΓ(J, D) = End(1) = k`:

1. **Derived dg induction–restriction adjunction (X 4330–4343, 4923–4929).**
   For any dg functor `F : DGFunctor C₀ C`, right-module restriction strictly
   commutes with bigraded shifts (`restrictRightBidegShiftIso`,
   `derivedRestrictRightBidegShiftIso`), so by uniqueness of left adjoints
   derived induction commutes with bigraded shifts
   (`derivedInduceRightBidegShiftIso`,
   `derivedInduceRightBidegShiftedRepresentable`). Combining
   `F.derivedAdjointOnRepresentable one` with `derivedBidegShiftHomEquiv` gives
   `F.derivedInduceBidegShiftHomEquiv`:
   `Hom(F_!(u₀[a]⟨b⟩), one) ≃ H^{-a, -b}(Hom_C(F(u₀), one))`.
   When `F(u₀) = one` and `k → End(1)` is a quasi-isomorphism, this Hom space
   vanishes for every `n ≠ 0` and every `q` (`derivedInduceBidegShift_vanishes`),
   giving `AnnularComparisonPlacement.characterLiftsVanish_of_dgAdjunction` and
   `exists_comparison_of_dgAdjunction`.

2. **Grading compatibility on `GradedArcCoordinates.Compact` (X 3868–3888, 4325–4353, 4923–4929).**
   Cohomological shift `shiftCompact n` and rotation-character twist
   `twistCompact q` (multiplying the comodule coaction on the right by the
   group-like element `B.vacuumCharacter q`) are endofunctors of `B.Compact`
   satisfying `(B.shiftCompact (-n)).obj ((B.twistCompact q).obj unit) ≅ B.vacuumLift n q`
   (`vacuumLiftIsoShiftTwist`). Given just the two generator compatibilities
   `shiftOne : shiftCompact 1 ⋙ D.L ≅ D.L ⋙ derivedBidegShift 1 0` and
   `twistOne : twistCompact 1 ⋙ D.L ≅ D.L ⋙ derivedBidegShift 2 (-2)`
   (`GradedRealizationCompat D`, also inherited from a dg induction factorization
   via `GradedRealizationCompat.ofDGInduction`), integer induction yields
   `D.L.obj (vacuumLift n q) ≅ one[-(n - 2q)]⟨-2q⟩` (`vacuumLiftIso`) and
   `Hom(vacuumLift n q, D.defect) ≃ H^{n - 2q, 2q}(End(1))`
   (`vacuumLiftHomEquiv`) for all `n, q : ℤ`. On any
   `AnnularComparisonPlacement`, this proves `CharacterLiftsVanish n` for every
   `n ≠ 0` (`characterLiftsVanish_of_gradedRealization`), builds the full
   all-degree isomorphism `RΓ(J, D) = End(1) = k`
   (`vacuumSectionComparisonOfGradedRealization`), and discharges C9
   (`exists_comparison_of_gradedRealization`).

## Remaining gap in `exists_annularComparison`

Constructing `p : AnnularComparisonPlacement.{0, 1} k` together with
`p.CharacterLiftsVanish 2` (or `GradedRealizationCompat p.defect` / a dg
realization functor `F`) still requires building the geometric annular core
category, signed power excision, represented heart, Tannakian reconstruction,
defect realization, and radial boundary from `AdmitsSignedDiskComparison k`.
