# S3-08 full-pin slice and its point estimate

The input is the finite-type domain of the ordered mod-41 pin in the
[S3-08 spike](S3-08-pin-point-count.md), with the smooth, regularity and face-open
factors inverted. Keep the six zone trace squares and every cycle trace square
for the chosen exponent differences. Specialization must act on the entire
algebra, including the matched representation matrices and all four common-meridian
eigenvalues (X 1507–1511, 1523–1545, 1567–1590).

## Pinned library survey

- Mathlib supplies Noether normalization, going-up, rational function fields and
affine point evaluations. Tau Ceti supplies function-field places, finite constant
extensions, geometric integrality, genus, Riemann–Roch spaces, and finiteness of
normalization over a polynomial ring, including inseparable extensions. [Mathlib Noether normalization](https://github.com/leanprover-community/mathlib4/blob/9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52/Mathlib/RingTheory/NoetherNormalization.lean) · [Tau Ceti function fields](https://github.com/TauCetiProject/TauCeti/tree/1b626015c500a5dcdeedabfe87e3fcd52cf28248/TauCeti/FieldTheory/FunctionField) · [Finite normalization](https://github.com/TauCetiProject/TauCeti/blob/1b626015c500a5dcdeedabfe87e3fcd52cf28248/TauCeti/RingTheory/IntegralClosure/MvPolynomial.lean)
- Tau Ceti has scheme rational-point counts and elliptic Frobenius, zeta and Hasse
theory. The pinned sources have no curve zeta-function Riemann hypothesis or
Hasse–Weil lower bound for a general smooth projective curve. [Rational-point counts](https://github.com/TauCetiProject/TauCeti/blob/1b626015c500a5dcdeedabfe87e3fcd52cf28248/TauCeti/AlgebraicGeometry/RationalPoint/Count.lean) · [Elliptic zeta](https://github.com/TauCetiProject/TauCeti/blob/1b626015c500a5dcdeedabfe87e3fcd52cf28248/TauCeti/AlgebraicGeometry/EllipticCurve/Isogeny/Frobenius/Zeta.lean) · [Elliptic Hasse bound](https://github.com/TauCetiProject/TauCeti/blob/1b626015c500a5dcdeedabfe87e3fcd52cf28248/TauCeti/AlgebraicGeometry/EllipticCurve/HasseBound.lean)
- The Stepanov files provide interpolation and auxiliary-polynomial nonvanishing
for a Kummer form `Y^e = f(X)`. Both residue knot curves of the actual twists have
genus greater than one, and the full slice also carries the matching and eigenvalue
extensions. No single Kummer presentation with the requisite irreducibility was
found. A lower bound for one constituent double cover does not bound the count on
the full slice. [Stepanov files](https://github.com/TauCetiProject/TauCeti/tree/1b626015c500a5dcdeedabfe87e3fcd52cf28248/TauCeti/FieldTheory/Finite/Stepanov)

## Slice construction and count

The through-points Bertini argument of the original spike gives one choice of
curve after descent. The constants may be enlarged here, which also permits the
following explicit quotient construction using tools already in Mathlib.

1. Noether-normalize the principal-open algebra `A` over `k[Z₁,…,Zₙ]`. For each
   selected trace `f` choose a monic relation over that polynomial ring. Specialize
   the coefficients at the origin to get a nonzero polynomial `P_f` over `k`.
   Then `P_f(f)` vanishes on the full fiber over the origin and is nonzero in `A`
   by transcendence. The ideal it generates contracts to a nonzero ideal in the
   polynomial ring. Choose one nonzero element in every contraction and multiply.
2. Use the monomial path `Z_i ↦ t^(N^i)` with zero-based indices and `N` larger than
   the total degree of the product. The image of the product is nonzero, since
   its monomials have distinct base-`N` exponents. This map onto `k[t]` sends
   `t = 0` to the origin. Choose a prime of `A` above its kernel by lying-over.
   The quotient is a domain finite over `k[t]`. There `P_f(f)` is nonzero, as
   the chosen element in its ideal is nonzero. Going-up gives a specialization
   above `t = 0` where `P_f(f)` vanishes. If `f` were algebraic over `k`, the
   nonzero `P_f(f)` would be a unit, a contradiction. Thus all listed traces vary
   on the same component, even for cycle powers divisible by 41.
3. Take the full algebraic constant field `B` of the quotient's function field
   `L`. It is finite over `k` and `L/B` is regular. Adjoin `B` to the model and take
   the integral closure of `B[t]` in `L`. It contains the entire quotient of `A`.
   For the chart of `f`, clear denominators by one nonzero polynomial `d_f(f)`,
   so each scaled affine generator is integral over `B[f]`. The algebra generated
   by the scaled generators over `B[f]` is finite and torsion-free, hence free.
   Invert the product of the `d_f(f)` on the normalized model. On this common
   principal open, the value of `f` and the scaled generators determine each
   original generator, so restriction to each chart is injective on points over
   every field. This bounds each fiber by the chart rank, including inseparable
   traces. Evaluation on the original `A` yields all pin coordinates.
4. Apply a lower estimate on the common open with uniform constants. For a smooth
   projective completion of genus `g` and `R` geometric points removed, the input
   is `q + 1 ≤ #U(F_q) + R + 2g√q` for every finite extension of the common
   constants. The conditional count then supplies at least `q/2+1` usable points
   in every sufficiently large odd extension degree. The proof uses the common
   model's full point set and all six bounded trace fibers.

The shortest verified mathematical route for the last step is classical
Hasse–Weil on the normalization. For a Lean proof from the pinned libraries,
Bombieri's elementary argument is the route to investigate after the slice,
using Riemann–Roch spaces and a Frobenius auxiliary function. An upper bound
on its own is insufficient. A proof must also construct the lower bound, for
example by applying the upper bound to the twists of a Galois cover as in
Bombieri. A plane presentation of this slice does not yet specialize that
argument to the existing Kummer lemmas. [Bombieri, Counting points on curves over finite fields](https://www.numdam.org/article/SB_1972-1973__15__234_0.pdf)

The paper uses Lang–Weil on the full model and one common test field at
X 1537–1558. This construction follows the S3-08 choice of increasing odd test
degrees from one common enlarged constant field. The quadratic-character
comparison at X 1595–1603 is preserved by the odd degrees.

## Lean handoff

`pinResidueAlgebra` builds the opened algebra from a generic residue realization,
including generator matrices and the four invertible eigenvalues. The six zone
squares and any finite list of nonzero cycle powers are specified by
`pinResidueTraceSq`. The Chebyshev degree argument proves trace variation for all
nonzero exponents in characteristic 41 once the underlying meridian trace varies.
The supplied realization must still be linked to the two selected generic branches
with their matching matrices and the nonvanishing factors of the original spike.
[Residue algebra](../../ExoticS4/Paper/Characters/PinResidueModel.lean) · [Trace list](../../ExoticS4/Paper/Characters/PinResidueTraces.lean)

`exists_normalized_pin_slice` produces the prime quotient, exact finite constants,
normalized model, specialization from the opened algebra and common affine trace
charts. `PinTraceChart.card_fiber_le` derives their uniform fiber estimates using
#862. `PinSliceHasseWeilLowerBound` is the remaining point estimate on that one
open, with `g` and `R` fixed across extensions. Under it,
`card_pin_tests_of_trace_charts` proves the degree threshold and the `q/2+1` count.
[Normalized slice](../../ExoticS4/Paper/Characters/PinSliceModel.lean) · [Trace charts](../../ExoticS4/Paper/Characters/PinTraceCharts.lean) · [Conditional point count](../../ExoticS4/Paper/Characters/PinSliceTests.lean)
