# Sweep algebra: proved content and remaining inputs

This directory proves algebraic consequences of F Sections 3–5 independently of
`SweepTheory`, the coherent disk algebra, and the derived gluing theory. Every
declaration is proved or defined without `sorry`, `axiom`, or `native_decide`.
It does **not** construct geometric sweeps or remove the dummy-interface problem
in `blueprint/astra-skeleton-review-2.md`, finding 1. Interface repair is owned by
PR #91; these files do not modify `Sweep.lean`.

| File | Proved content | Paper F |
|---|---|---|
| `Crossing.lean` | Positive/negative block differentials have equal curvature; invertible scalar passage intertwines them; cleared maps specialize through complementary summands | l.1641–1661, 1741–1745 |
| `ParallelCurvature.lean` | Shifted crossing saddles and perturbations have the signed port curvature. Reflection uses the negative transpose on the perturbation | l.1599–1606, 1638–1661 |
| `ParallelPassage.lean` | The cleared and regular passages on the actual parallel resolution cylinders intertwine the crossing matrices, with complementary coincidence coefficients | l.1734–1745 |
| `SignedBend.lean` | Planar sewing of the negative transpose, disjoint Morse interchange, and signed adjoint circle matrices in compatible grid references | l.1633–1640, 1775–1780, 2659–2687 |
| `Trace.lean` | Abstract polarized trace, conjugation invariance, recurrence; with 2 invertible, multiplicative unit determinant and paired trace times determinant equals trace squared; matrix identities and matrix representation model | l.2461–2464, 2609–2619 |
| `Pole.lean` | Regularized numerators interpreted as Laurent series; pole bounds, product and leading coefficient, specialization, units modulo an ideal, constant residue test | l.2485–2491, 2817–2827, 3125–3138 |
| `Width.lean` | Monotone lower-width ideals; inverse modulo the ideal; bijective action on modules annihilated by the ideal; filtration lowering implies local nilpotence | l.2805–2811, 2920–2933, 3069–3079 |
| `PolynomialComparison.lean` | Locally nilpotent scalar actions form an ideal; polynomial differences of commuting end insertions are locally nilpotent | l.2475–2479, 3165–3172 |
| `Localization.lean` | Elementwise geometric series; unit minus a commuting locally nilpotent map is a unit | l.3161–3176 |
| `WeightChange.lean` | Finite-order inverse, nilpotent perturbation of units, collision substitution, commuting projectors, red homology correction | Sections 3.5–3.6 and 4.1–4.2 |
| `Character.lean` | Integral extension from squared traces to traces; lift of a square-algebra point over its algebraic closure, with the same pin tests | l.3095–3112, 3120–3145 |

The multicolor total-residue and moment lemmas are already in
`ExoticS4/Lib/Algebra/Toolkit.lean` (F:4.3). The pole model here handles each
separated center individually. A pole bound is allowed to be nonsharp. No
finite-dimensionality or uniform nilpotence exponent is silently assumed.

## Inputs needed to apply these results to geometry

1. **Curved saddles and passage (F:3.1–3.2).** The parallel shaded chart has both
   curvature blocks, with normalization `a = -1` for its chosen saddles
   (l.1641–1661). The two actual shifted saddle entries and their reflected
   curvature are checked in these coordinates. The regular and cleared
   passages intertwine the parallel matrices. The geometric comparisons
   still require identification with arbitrary placed oriented foams,
   transport around chart loops, and both normalized annular bends
   (l.1746–1780, 2669–2687).
2. **Gluing and collisions (F:3.5–3.6).** Construct scalar-extension comparisons
   for disk systems, caps and closed evaluations (l.2055–2086). Identify the
   finite-order comparisons with the collision substitution, prove finite
   nilpotent reduction detects their cones and generation (l.2131–2152), and
   pass to ordered completions/localizations compatibly with successive
   collisions (l.2153–2171). Polynomial substitution alone is not a collision
   expansion on cohomology.
3. **Mixed diagrams (F:4.1–4.2).** Construct the digon projectors and prove their
   compatibility between disk charts, subdivision and placement; split them
   compatibly with local triangles (l.2280–2330). Prove the red crossing,
   reconnection and orientation-reversal moves preserve the object and lifts
   (l.2371–2392). `exists_red_correction` assumes divisibility of the blue
   homology class by two; `red_class_unique` assumes doubling is injective.
   Neither theorem turns a homology equality into an isomorphism of tangles.
4. **Sweep construction (F:4.4).** Construct cyclic insertion and recovery of
   coefficients in the original theory by clearing poles and finite-order
   reduction (l.2500–2559); prove commutativity, the geometric polarized trace
   identity (l.2560–2619), lift compatibility, collar transport, and bidegrees.
   The algebra accepts a `RankTwoTrace`; it does not manufacture one on a face
   category. Its matrix model is an independent consistency check.
5. **Width and the leading coefficient.** For balanced plain wires at separated
   weights, prove each oriented sweep regularizes after `m/2` passages
   (l.2812–2827); prove the selected smoothing is tensor-invertible and the
   consecutive smoothing cones factor through width `m-2`, without increasing
   other widths (l.2849–2923); identify the regularized insertion with the cyclic
   stacking trace (l.2828–2848, 2924–2933). This must give units for the actual
   oriented leading coefficients in the quotient. Then `leading_mul_unit_mod`
   gives the paired unit. To use `bijective_smul_of_unit_mod`, identify the
   coefficient-ring ideal with operators factoring through smaller width and
   prove it annihilates the module under consideration. The ordinary ideal
   quotient here is **not** asserted to be the geometric Verdier quotient.
   In particular, an invertible matrix need not have invertible trace; the
   paper uses a *tensor-invertible object* and its invertible adjunction maps.
6. **Cap transport/compression (F:5.2).** Supply the sewing bar model and prove
   the two insertions agree on its rectangle/product-face cohomology, so their
   difference lowers the exhaustive bar-length filtration (l.3061–3079).
   `LengthFiltration.locallyNilpotent` proves the ensuing algebraic implication.
7. **Character realization and localization (F:5.2–5.3).** Still required:
   square-root normalization/descent of the unpaired trace algebra, descent to
   deck-displacement zero (l.3100–3109). The rank-two pseudocharacter
   realization theorem (l.3109–3112) is proved in `VertexRealization.lean` over
   algebraically closed fields of characteristic zero. `exists_trace_point` carries out the
   intervening lying-over step for the algebra generated by the trace values. For
   localization, supply a common commutative action algebra and the generator
   end comparisons; `PolynomialComparison.lean` proves their polynomial extension.
   Still identify compact-generator Homs into telescopes with ordinary fractions,
   and identify cap Kan extension with those fractions (l.3155–3179).
   `isUnit_unit_sub` supplies the geometric-series step once the commuting
   local-nilpotence hypotheses hold. Weight-change and sewing compatibility
   still require the categorical comparisons (l.3180–3233).

## Paper check

No contradiction was found in the matrix/trace computations formalized here.
The geometric cone factorizations (l.2860–2923), the filtration-lowering
comparisons (l.3061–3079), and the descent to deck-displacement zero for the projective characters
(l.3100–3112) remain unverified by this development. These are obligations,
not newly proved theorems or claimed counterexamples to the paper.
