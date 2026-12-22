# Filtered colimits of finite rational subcomplexes

Paper X, §7.2, l.4352 uses the exhaustion of a bounded-below complex by finite
subcomplexes in its discussion of rational cohomology and derived realization
(X ll.4345–4353, PI-072).
[`FiniteRationalSubcomplex`](../../ExoticS4/Lib/Annular/FiniteRationalSubcomplex.lean)
gives this exhaustion for every integer-indexed cochain complex of comodules over a
coalgebra over a field. It indexes subcomplexes by families of finite-dimensional
subcomodules with finite support that are closed under the differential.
The zero subcomplex and termwise sums give finite joins. Each sum has finite-dimensional
terms and support contained in the union of the two supports.

Using the finite subrepresentation property (X l.4347),
`exists_finite_subcomodules_stable_under_d` places each vector in a finite subcomplex
supported in its degree and the successor degree. Joint surjectivity and injectivity
of the inclusions give the module colimit in every degree. The descent map commutes
with the coaction on vectors from every stage, giving the colimit in comodules.
`HomologicalComplex.isColimitOfEval` gives the colimit in cochain complexes.
Given a cochain map, the corestrictions to the termwise images are compatible
with inclusion and induce the given map on the colimit. If the ambient terms
vanish below a fixed degree, every finite subcomplex has the same lower bound
because its terms embed into the corresponding ambient terms.
