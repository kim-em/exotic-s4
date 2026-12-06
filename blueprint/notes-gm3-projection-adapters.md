# GM.3: projection splitting and open-coordinate adapters

`ExoticS4/Lib/Movie/ProjectionAtlasAdapters.lean` removes two supplied inputs of
#261/#279 on compact chart cores, without changing those theorem statements.

Given a surjective continuous linear projection, finite-dimensionality of its
target constructs a continuous linear right inverse. The caller no longer
supplies a splitting. A jointly smooth embedded family on a boundaryless
manifold has smooth restrictions to the inverse standard charts, proved from
`contMDiffOn_chart_symm`. The caller no longer supplies smooth Euclidean
coordinate restrictions or extensions outside the chart.

For a smooth map on an open coordinate domain, a constructed compactly
supported cutoff produces a globally smooth extension that agrees on a
neighborhood of every point of the compact source core. Applying #279 to
countably many such extensions gives one arbitrarily small supported ambient
perturbation. A germ-congruence adapter transfers both the actual difference
equations and their derivatives to the original coordinate maps. It retains
literally the same displacement, support, bound and diffeomorphisms.

`exists_supportedProjectionAtlasPerturbation_charts` assembles these steps for
the actual standard atlas and proves preservation of the entire embedded
source. Its inputs are joint family smoothness, slice embeddedness, projection
surjectivity, countably many chosen chart pairs and compact source cores, a
common compact ambient track in the allowed parameter/spatial interior, and
source distinctness on the configuration cores. The existing chart adapter
still gives protected exterior/end collars and full framed-germ transport.

The theorem does not construct a compact-core exhaustion of a chosen geometric
region, make a nongeneric protected exterior generic, give a C⁵ stability
budget, or control higher jets or flag strata. It uses continuation-sheet
charts with a boundaryless source, as Astra recommends. Singular-diagonal
model calculations are in #300; generic charts and exceptional-model
exhaustiveness remain open. No sorry or axiom is added; there is no assumed
transversality or derivative surjectivity.

No new paper defect was found. F 587–588 and 599–601 still compress the
genericity and geometric-comparison obligations detailed in the GM.3 notes.
