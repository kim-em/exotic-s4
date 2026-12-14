# Bounded-below rational bar totalization

For the rational cochain comparison of X 4345–4353 and 4923–4926,
[`BarTotalization.lean`](../../ExoticS4/Lib/ArcGroup/Reduction/BarTotalization.lean)
applies the existing Hochschild functor to a cochain complex of rational
comodules. In bidegree `(p,q)` the term is $K^q \otimes H^{\otimes p}$. The two differentials
commute in the bicomplex, and the coefficient differential in the total complex
has sign `(-1)^p`. For a lower bound `b` on the terms of `K`, total degree `n`
is the coproduct over `0 ≤ p ≤ n − b`, including the empty coproduct for
`n < b`.

`quasiIso_barTotalization_map` proves that a coefficient quasi-isomorphism
`K ⟶ L` with common lower bound `b` induces a quasi-isomorphism on the
totalizations. Exactness of tensor over the field gives a quasi-isomorphism in
each bar column. The filtration by bar degree at least `p` has successive
quotient the `p`th column shifted by `[-p]`. In total degree `n` the
filtration vanishes for `p > n − b`. The long exact sequences give injectivity
on cohomology by descending induction on the filtration. The surjectivity
induction uses this injectivity in the adjacent degree.

`quasiIso_barTotalization_augmentation` applies the result to the augmentation
of `Reduction.Standard` extended by zero to integer degrees. For a general
bounded-below injective replacement `K ⟶ I`, the next comparison is the
inclusion of the fixed-vector complex of `I` into its bar totalization.
Its proof uses `isZero_cohomology_of_injective` in positive bar degrees and
the identification of degree-zero bar cohomology with fixed vectors. PI-072
still requires the comparison with the Ind-derived coefficients and
equivariant base change at the point atlas.

For X 4345–4353 and 4923–4926,
[`barTotalizationColimitIso`](../../ExoticS4/Lib/ArcGroup/Reduction/BarTotalizationFilteredColimits.lean)
identifies the colimit of the signed rational bar total cochain complexes with
the signed bar totalization of the coefficient colimit. A common lower bound
makes the finite coproduct index uniform in each total degree. Evaluation,
forgetting the coaction, tensoring on the right, and taking the resulting finite
coproduct preserve the colimit. The forward map is induced by the coefficient
colimit inclusions and is natural in the diagram. This proves the rational
cochain comparison for small filtered colimits with a common termwise lower
bound. The comparison with the Ind-derived category and the equivariant
base-change assertion in PI-072 remain open.

For X 4345–4353,
[`barCohomologyColimitIso`](../../ExoticS4/Lib/ArcGroup/Reduction/BarCohomologyFilteredColimits.lean)
identifies the filtered colimit of the degree-`n` cohomologies of the signed
rational bar totalizations with the degree-`n` cohomology after taking the
coefficient colimit. This holds for every integer `n` under the same common
termwise lower bound. The proof uses exactness of filtered colimits of vector
spaces and preservation of the coefficient colimit by signed bar totalization.
The map on each stage is induced by the coefficient colimit structure map, and
the comparison is natural in morphisms of coefficient diagrams.
