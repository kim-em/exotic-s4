# Filtered colimits of Hom from finite rational comodules

For the rational representation category in X 4345–4353,
[`FiniteComoduleFilteredColimits.lean`](../../ExoticS4/Lib/Annular/FiniteComoduleFilteredColimits.lean)
proves that, given a finite-dimensional rational comodule `V` over a field
`k` and a small filtered diagram `F`, the canonical map
`colim_j Hom(V, F(j)) → Hom(V, colim_j F(j))` is a natural isomorphism of
`k`-vector spaces. Its stage maps are postcomposition with the colimit
structure maps. Given a colimit cocone, every morphism from `V` to its
vertex factors through a stage as a comodule morphism. Two factorizations
of the same morphism agree after passage to a common stage.

The forgetful functor creates colimits. A linear factorization becomes
compatible with the coaction at a later stage by finite presentation and
preservation of colimits by tensoring with the coalgebra. The result
specializes to finite-dimensional objects of `GradedArcCoordinates.Rep`.
This supplies the degree-zero rational Hom comparison for PI-072. The
bounded-below atlas and rational-cochain comparisons remain open
(X 4673–4717, 4923–4929).
