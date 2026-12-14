# Filtered colimits of finite rational subcomplexes

For the finite-dimensional coefficients in X 4345–4353,
[`FiniteRationalSubcomplex`](../../ExoticS4/Lib/Annular/FiniteRationalSubcomplex.lean)
indexes the subcomplexes by families of subcomodules closed under the differential.
The zero subcomplex and termwise sums give finite joins. Each sum has finite-dimensional
terms and support contained in the union of the two supports.

Assume that each vector of each term belongs to one of these subcomplexes.
The inclusion cocone is then colimiting in every degree. The underlying module
colimit is computed by joint surjectivity and injectivity of the inclusions, and
its descent map commutes with the coaction on vectors from every stage.
`HomologicalComplex.isColimitOfEval` gives the colimit in cochain complexes.
For a cochain map, the corestrictions to the termwise images are compatible
with inclusion and induce the given map on the colimit. Coverage is the
hypothesis supplied by the separate finite-subcomplex existence result.
