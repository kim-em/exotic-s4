# Finite subextensions of rational comodules

For the rational comodule comparison in X 4345–4353 (PI-072),
[`exists_finite_comodule_subextension`](../../ExoticS4/Lib/Annular/FiniteComoduleSubextension.lean)
proves that any short exact sequence of comodules over a field with finite-dimensional
quotient $V$ contains a finite-dimensional short exact sequence over $V$.
In $0 → U → M → V → 0$, a linear section of the quotient map has finite-dimensional
image. TauCeti's `Subcomodule.exists_finite_subcomodule_of_fg` puts that image in a
finite subcomodule $M_0$. The inverse image $U_0$ under the original injection is
finite-dimensional because the restriction of the injection embeds it into $M_0$.
The restricted sequence is short exact, and its inclusions into the original sequence
give a morphism of short exact sequences with identity on $V$.
