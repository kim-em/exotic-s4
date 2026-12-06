The two-word denominator has a signed degree-zero representative on the marked splitting surface. Its cone becomes acyclic under the page Hom fraction comparison. The full geometric construction of the page comparison remains open. X 3390–3395 and 3737–3741 correct the earlier assignment of this test to the exterior vacuum algebra.

## The two-word test

Fix a characteristic-zero field, a supplied `MatchedPin` and its marked bar 45. Take (g) to be the first cuff of the first marked pair of pants and take the second word to be (g^2). Both are eligible by the surjectivity of the handle constituent, since X 1998–2003 tests every word on bar 45. Put (t=\operatorname{tr}(\rho(g))^2). The cuff marking gives transcendence over `ℚ` (X 1464–1475). In particular (g\ne 1), so (g\ne g^2).

Use (f=X_{g,0}+X_{g^2,0}) over `ℚ`. Both terms have bidegree zero. The order-zero coefficients are the one-color residues of exponent −1 (X 2002–2024, F 3124–3144). The (SL_2) trace relation gives (\operatorname{tr}(\rho(g^2))=t-2). Thus the pin value is (t+(t-2)^2\ne0), since the rational polynomial (T+(T-2)^2) has value 4 at 0. Only powers of this (f) are inverted in the two-word result.

The individual rational shifts at **every** external word can all pass without this test passing. On a one-object category concentrated in degree zero with endomorphism algebra (k) and regular left and right caps, read (g) as (t), (g^2) as (-t), and every other order-zero variable as its prescribed pin value. Read the other orders as zero. For every word and every rational (c) different from its pin value, the difference is nonzero. At the changed variable this follows from transcendence of (-t). The joint polynomial acts by zero on the vacuum and both caps. The construction separates the independent shift conditions from joint inversion at this same pin. It is a model of those algebraic conditions. It imposes no sweep relation between the two readings.

## Which vacuum carries the fractions?

X 2023–2024 localizes the page categories and their cap modules. X 2274–2276 designates the exterior interface by `U` and the localized Heegaard pages by `A`. X 3131–3140 restricts to the vacuum on the splitting surface and retains the leg localizations in the other cuts. X 3390–3395 explicitly takes joint primary fractions on the splitting surface and leg fractions at the exterior. In the final reduction, X 3732–3741 places the substituted denominator tests on the handle surface. The exterior algebra `R` and the cap of `O` still use the original leg localizations. Invertibility on a module formed by contracting the localized page does not imply invertibility on the exterior regular module.

On the marked page, `cuffPath` follows the specified tail to the embedded cuff and returns along the reverse tail. Its bar reading is conjugate to the pin's original cuff because the two tails reach the same point. Traversing this path twice reads its square. Consequently the two based page variables have exactly the pin values in the calculation above. For each ordinary generating tuple, place the signed order-zero chains and add them before applying the localization functor. Embedding the ordinary chains as one-term twisted complexes gives a genuine endomorphism of each tuple in the finite pretriangulated hull. The Verdier quotient by the thick closure of these cones inverts that endomorphism at every tuple, independently of the Hom fraction formula. [Verdier quotient](../../ExoticS4/Paper/PageVerdierCone.lean)

In the supplied localized dg model, composition by the signed image on cohomology agrees with the action of the two-word polynomial. Its Yoneda cone at the empty tuple is acyclic by the supplied target Hom fraction comparison. The right and left cap Kan maps pair with the corresponding representables and augment the resulting bars. Their quasi-isomorphism uses the supplied cap base-change comparisons. [Marked paths](../../ExoticS4/Paper/PageCuffCone.lean) · [Chains and Kan maps](../../ExoticS4/Paper/PageVacuumCone.lean)

On the exterior, the separate assignment `extWord` still specifies two sweeps. Adding their signed order-zero readings and applying `locEnd` represents the exact class `vacuumPolynomialClass pin.jointTest`. Evaluating the Yoneda cone at any object computes the cone of postcomposition there. No geometric identification of these exterior readings with the two marked page paths has been given. Acyclicity on `R` would require extra data. `VacuumPinAction.ofPinned` and its restriction theorems remain available for a model which explicitly supplies `ExteriorPinned`. [Exterior cycle](../../ExoticS4/Paper/VacuumSweepCone.lean)

II.5 and II.14 stay at TRL 3. Identifying the supplied localized dg model with the idempotent-completed quotient for all denominators, proving its generator Hom fraction comparison, and constructing the two cap base-change comparisons remain open. The derived page-action theorem removes the extra unit field from the sewing and the extra exterior fraction action from the detection constructor. The independent exterior chain assignment remains part of the sewing interface.

## The completed joint quotient

For the one-color rational tests, each Laurent variable of order `j` moves the
ordinary Hom class by bidegree `(-2j, 2j)`. Composition adds these degrees.
Weighted homogeneity therefore places every permitted polynomial applied to the
ordinary identity in bidegree zero, even when a monomial contains nonzero orders.
Choose a homogeneous cycle representing that class. Its endomorphism on every
internally translated tuple defines a cone. The Karoubi envelope of the
Verdier quotient by the thick closure of all these cones inverts every test.
The construction uses the ordinary polynomial action and its specified signed
generators from the sewing interface. [Ordinary denominator arrows](../../ExoticS4/Paper/PageDenominatorArrow.lean)

For a target tuple, suppose the target-minus-source action of each denominator
is locally nilpotent on ordinary shifted Homs, as asserted at F 3163–3169.
In the exact Hom sequence of a generating cone, a power kills the kernel term
and another power kills the cokernel term. Maps out of that cone are therefore
individually killed by target powers. This property, imposed in every shift,
is thick. A Verdier denominator out of the target then divides an ordinary
target product by exactness of its triangle. Thus every roof to the tuple clears,
and two ordinary maps agree exactly when some such product equalizes them.
Full faithfulness of the Karoubi inclusion preserves both conclusions.
[End comparison](../../ExoticS4/Lib/Strict/VerdierEndComparison.lean) · [Roof calculation](../../ExoticS4/Paper/PageVerdierFractions.lean)

The same `Strict.LowerWidth.completedQuotient` accepts the preceding width
stage at X 2223–2228. Width reduction takes place after page localization.
The geometric proof of local nilpotence, the enhanced comparison with
`initialSewing.localized`, and the two geometric cap comparisons remain open.

## Source fractions and geometric descent

For a numerator between translated tuples, a sufficiently large source power
moves across a single target denominator. If postcomposition kills the numerator,
a source power kills it as well. Induction on products gives source clearing
and the equality criterion in the same quotient under the same ordinary end
comparison. Evaluation by homogeneous cycles is a monoid map in the homotopy
category, so each clearing product at either end is the evaluation of one
permitted rational polynomial (F 3155–3177).
[Polynomial evaluation](../../ExoticS4/Paper/PageDenominatorAction.lean) · [Both fraction formulas](../../ExoticS4/Paper/PageSourceFractions.lean)

In the supplied localized page, the image of each ordinary test acts on every
localized Hom by its prescribed unit action. Its Yoneda cone is objectwise
acyclic. A homogeneous representative of the inverse gives an isomorphism
on every internally translated tuple. The resulting geometric finite-hull
functor kills the thick closure of the test cones and descends through the
idempotent-completed Verdier quotient. Its factorization is natural on the
whole ordinary finite hull (F 3151–3164).
[Geometric images](../../ExoticS4/Paper/PageDenominatorImage.lean) · [Comparison functor](../../ExoticS4/Paper/PageQuotientComparison.lean)

The localized action and its compatibility with the ordinary classes are
supplied by the marked sewing. Invertibility in the geometric page uses these
fields; it does not establish the geometric Hom fraction comparisons. The
enhanced equivalence, ordinary end comparison on the placed Hom complexes,
and cap base-change comparisons still require geometric constructions.

## The placed end actions and the detection dependency

For a word on page $i$, cut the source and target lifted links using the same marked excision. In (1.1) the two end arrows act by composition in the relative category. If their difference preserves bar length, project that chain operator to each internal layer. For a closed layer chain $z$ it suffices to exhibit a primitive of a power of the projected operator applied to $z$. Subtracting the differential of its inclusion removes the top layer of a total cycle. Iterating over its finite length kills its class. This works in every Laurent order because the signed coefficient has even homological degree. Marked excision preserves composition and identifies the resulting operator with the two specified face readings. The proof applies to the two-sided bar of (1.1). The cyclic self-gluing model needs its own comparison. [Marked cut and layer primitives](../../ExoticS4/Lib/Gluing/PageEndSlide.lean)

On a tensor presentation of a tuple Hom, one active page and the other three entries suffice. The two pure-tensor placement equations carry the face difference to the ordinary tuple difference. A power kills each pure tensor, and the generalized zero eigenspace contains their finite sums. Associativity makes every placed target insertion commute with every source insertion. The two ordinary rational polynomial actions then give the end comparison after checking only the variables that occur in the polynomial. For a contractible based word the actual placed difference is zero in every order on every tuple Hom, since its order-zero coefficient is four times the identity and its other coefficients vanish. [Placed end actions](../../ExoticS4/Paper/PagePlacedEndActions.lean)

For a general cuff, the earliest missing construction in this calculation is the signed band slide at F 2736–2747 and its identification with the two end compositions on strings at F 2748–2755. On a closed page one must also identify the original coefficients after filling the omitted disk (F 2712–2717, 2770–2786; PI-099). The single-slot functors in `DetectionPageSewing.place` identify the object and its placed coefficients. They give no spanning comparison on Homs when the exterior and several page entries change. Such a comparison is needed at F 3124–3125, 3164–3169. These geometric inputs are still open. The conditional ordinary polynomial theorem does not discharge the shifted finite-hull hypothesis of #1062.

The algebraic obstruction can be tested at the actual rational pin. Put $B=k\otimes_{\mathbb Q}k$. Use the two inclusions of $k$ into $B$ to evaluate the entire pin, one at each end of a degree-zero Hom $B$. For instance, take two objects with endomorphism rings $B$, forward Hom the regular bimodule $B$, and reverse Hom zero. The identity functor already gives both ordinary fraction descriptions because every permitted denominator maps to a unit at each end. Both readings satisfy every rational trace relation of the pin. For the marked bar-45 cuff let $t$ be its transcendental squared trace (X 1464–1475). The permitted denominator given by its order-zero variable acts at the two ends by $t\otimes 1$ and $1\otimes t$. Their difference to any power is nonzero on the forward arrow $1$. Indeed the tensor square of $\mathbb Q[X]\hookrightarrow k$, $X\mapsto t$, is injective. Before the embedding, evaluating the two variables at 1 and 0 sends every power of their difference to 1. This tests the fraction data alone. A geometric counterexample would additionally have to realize the marked slides. [Full-pin test](../../ExoticS4/Spikes/PageEndPinTest.lean)

The downstream checks use three distinct stages.

- **Width reduction.** X 2023–2036 defines $W^{\rm ini}$ by page localization. X 2223–2245 kills the positive-width contribution using the leading pole coefficient in the successive width quotient and the support of the two-sided sewing. The regular module of the exterior vacuum algebra is never tested against a joint splitting-page cone here.
- **Cleaving.** At X 3390–3395 only the splitting-surface vacuum takes joint primary fractions. At X 3732–3741 the substituted handle tests act on $B_H$, and $K$ is the restriction of the exterior cap to the leg-localized $R$. The functor at X 3763–3774 takes denominators to their substituted polynomials and changes the index inside the construction of $N$. It then pairs with $K$.
- **C10, C11 and detection.** X 6042–6062 explicitly changes $R$ and both modules a second time, using the slot squared traces and then their first jets. X 7624–7632 takes the corresponding fractions on the omitted-seam module. X 7972–7985 and 8003–8014 use the resulting localized algebras. X 8146–8155 proves the injection there, and X 8156–8180 follows the marked vacuum forward. In Lean, `DetectionSetup.torus_detection` uses `toFin_torusClass` and `PageEstimate.scalFin_injective`. The additional `ExteriorPinned` hypothesis occurs in the optional exterior fraction construction. No acyclicity of the original exterior Yoneda cone is needed for this route. The geometric comparisons for the later slot and first-jet localizations remain separate obligations (PI-027).

For the enhanced comparison in F 3151–3157, #1062 supplies a functor **out of the homotopy-category quotient**. An enhanced quotient and a comparison on its mapping complexes with the chosen page model still have to be constructed. For F 3177–3184, the right cap uses the covariant representable and the left cap the contravariant representable. Their bar augmentations are quasi-isomorphisms by co-Yoneda. The preceding maps to the two localized bars use `pos_baseChange` and `neg_baseChange` respectively. Even the identity localization of a one-object field category leaves a prescribed cap map $k\to k\oplus k$, $x\mapsto(x,0)$, with nonzero cokernel. Identifying each specified localized cap with induction of its own ordinary cap is additional geometric data.
