# Bounded-below derived invariants of rational comodules

For X lines 4345–4353 and 4923–4926,
[`BarDerivedInvariants.lean`](../../ExoticS4/Lib/ArcGroup/Reduction/BarDerivedInvariants.lean)
proves that the signed rational bar totalization computes
`(fixedFunctor k H).rightDerivedFunctorPlus`. The construction uses the
bounded-below cochain and derived categories in Mathlib.

- `barTotalizationPlus` preserves the lower bound of a coefficient complex.
  The earlier `quasiIso_barTotalization_map` applies to a morphism using the
  minimum of the two lower bounds. Hence bar totalization descends through
  `DerivedCategory.Plus.Q` to `derivedBarTotalization`.
- `derivedBarTotalizationUnit` is induced by the inclusion of fixed vectors
  into bar degree zero. The earlier `quasiIso_fixedToBarTotalization` makes
  this unit invertible on bounded-below complexes of injectives.
  Mathlib's injective derivability criterion then identifies the descended
  functor as a right derived functor. In this criterion,
  `CochainComplex.Plus.exists_quasiIso_injective` provides a replacement by
  a K-injective complex of injectives with the same strict lower bound.
- `derivedInvariantsIsoBar` is natural on the derived category, and
  `derivedInvariantsIsoBar_unit` identifies the Mathlib unit on each cochain
  representative with the original fixed-vector inclusion.

[`BarDerivedVacuum.lean`](../../ExoticS4/Lib/Annular/BarDerivedVacuum.lean)
uses the existing `vacuumFixedEquiv` on maps from the trivial comodule.
Evaluation at one is natural in the coefficient comodule, so
`derivedVacuumHomIsoBar` compares the right derived linear Hom functor to
the same bar totalization. The formula `derivedVacuumHomIsoBar_unit` sends a
cochain of maps from the trivial comodule to its values on one in bar
degree zero via the natural isomorphism `vacuumHomIsoFixed`.

PI-072 still requires the comparison between the Ind-derived coefficient
category and the rational comodule model and the corresponding equivariant
base change at the point atlas.
