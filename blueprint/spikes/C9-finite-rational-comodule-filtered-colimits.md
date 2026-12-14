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
This supplies the degree-zero rational Hom comparison for PI-072.

[FiniteComoduleInd.lean](../../ExoticS4/Lib/Annular/FiniteComoduleInd.lean)
proves that the poset of finite-dimensional subcomodules of any rational
comodule is filtered and that its inclusion cocone is colimiting. The
forgetful functor reflects colimits. In vector spaces the inclusions are
jointly surjective by the finite subrepresentation property, and any
vector mapping to zero is already zero at its own stage. If the comodule
is finitely presentable, its identity factors through one of these
inclusions, so its underlying vector space is finite-dimensional.

TauCeti's equivalence for finitely accessible categories now identifies
the ordinary Ind-completion of a small model of the finite-dimensional
rational comodules with all rational comodules. The equivalence is
additive for the transported abelian structure, and its composite with
the Ind Yoneda embedding is naturally isomorphic to the finite
comodule inclusion (X 4345–4353).

[FiniteComoduleIndDerived.lean](../../ExoticS4/Lib/Annular/FiniteComoduleIndDerived.lean)
localizes the degreewise exact equivalence to obtain a triangulated
equivalence from the bounded-below derived category of the ordinary
Ind-completed heart to the bounded-below derived category of rational
comodules. It preserves and reflects every standard cohomological bound.
The localization comparison commutes with shifts, and the comparison
on complexes concentrated in degree zero recovers the ordinary heart
equivalence (X 4345–4353).

The comparison with the bounded-below part of the stable Ind-completion
of the bounded derived category and the derived point-atlas pushforward
remain open (X 4345–4353, 4673–4717, 4923–4929).
