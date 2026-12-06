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
