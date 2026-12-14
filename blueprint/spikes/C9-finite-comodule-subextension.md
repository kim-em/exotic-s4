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

## Ext comparison

For the finite-subextension step in X 4347–4349, given finite-dimensional comodules $X$ and $Y$
over a field,
[`finite_comodule_mapExt_bijective`](../../ExoticS4/Lib/Annular/FiniteComoduleExt.lean)
proves that the exact inclusion induces a bijection on $\operatorname{Ext}^n(X,Y)$
in every degree. The lemma `exists_finite_epi_mk₀_comp_eq_zero` applies the finite
subextension theorem to the kernel sequence of an ambient effacing epimorphism.
The resulting finite-dimensional epimorphism also effaces the ambient class.

Full faithfulness gives degree zero. In positive degrees the contravariant long exact
sequence for the kernel of an effacing epimorphism expresses the class as a Yoneda
product with the kernel sequence. For surjectivity, the preceding degree lifts the
other factor. For injectivity, the preceding degree lifts the ambient factor in the
image of restriction to the kernel, and injectivity in that degree identifies the
lift with the finite-dimensional factor. Exactness then gives the required vanishing.
