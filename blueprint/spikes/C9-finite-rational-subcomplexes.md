# Filtered colimits of finite rational subcomplexes

For the finite-dimensional coefficients in Paper X 4345–4353,
[`FiniteRationalSubcomplex`](../../ExoticS4/Lib/Annular/FiniteRationalSubcomplex.lean)
indexes the subcomplexes by families of subcomodules closed under the differential.
The zero subcomplex and termwise sums give finite joins. Each sum has finite-dimensional
terms and support contained in the union of the two supports.

Given a vector in one degree, `exists_finite_subcomodules_stable_under_d`
produces a subcomplex containing that vector with finite-dimensional terms and
support in the given degree and its successor. The inclusion cocone is therefore
colimiting in every degree. The underlying module
colimit is computed by joint surjectivity and injectivity of the inclusions, and
its descent map commutes with the coaction on vectors from every stage.
`HomologicalComplex.isColimitOfEval` gives the colimit in cochain complexes.
Given a cochain map, the corestrictions to the termwise images are compatible
with inclusion and induce the given map on the colimit. Given a complex whose
terms vanish below a fixed degree, every finite subcomplex has the same lower
bound because its terms embed into the corresponding ambient terms.
