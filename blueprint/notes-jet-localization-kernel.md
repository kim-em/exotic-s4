# The arc derivative on ordinary localizations of the jet ring

This note concerns the universal tangent-vector test in the proof of Proposition 14.2 of
paper X (X l.≈8324–8327): "Passing to the union and taking the indicated ordinary
localizations preserve the assertion. The derivative of an ordinary function on the product
at a universal arc evaluates its differential on an arbitrary tuple of tangent vectors. Thus
an ordinary function it kills is constant over `k`, by geometric integrality and
characteristic zero." Its conclusion is used at X l.≈8362–8363.

[JetDerivationKernel.lean](../ExoticS4/Lib/Algebra/JetDerivationKernel.lean) proves that the
arc derivative `∂ t_{v,n} = (n + 1) t_{v,n+1}` on the jet ring `R = k[t_{v,n}]` of affine space
has kernel `k` in characteristic zero.
[JetLocalizationKernel.lean](../ExoticS4/Lib/Algebra/JetLocalizationKernel.lean) extends this
to the localizations `S⁻¹R` at multiplicative sets `S` of ordinary functions (polynomials in
the order-zero coordinates `t_{·,0}`), for a field `k` of characteristic zero. These are the
jet rings of principal open subsets of affine space.

The arc derivative extends to every localization by the quotient rule
(`localizedJetDerivation`, `localizedJetDerivation_algebraMap`). If `S` consists of ordinary
functions, any `k`-derivation of `S⁻¹R` extending the arc derivative has kernel `k`
(`derivation_eq_zero_iff_of_algebraMap`, `ker_derivation_eq_range_of_algebraMap`,
`ker_localizedJetDerivation`). The proof reduces `∂(a / s) = 0` to `∂a · s = a · ∂s` in `R`
(`eq_C_mul_of_jetDerivation_mul_eq`). Differentiating in the top jet coordinate `t_{v,n+1}` of
`a` shows that `a` is ordinary, since `∂s` only involves jet orders at most one. The
coefficient of `t_{v,1}` then gives `∂_v a · s = a · ∂_v s` for every coordinate `v`, that is,
the differential of the rational function `a / s` vanishes on the universal tangent vector.
In characteristic zero such a rational function is constant
(`MvPolynomial.exists_eq_C_mul_of_mul_pderiv_eq`; write `a / s` in lowest terms in the
factorial ring `k[σ]`, then the denominator divides its own partial derivatives, which
therefore vanish by `MvPolynomial.pderiv_eq_zero_of_dvd`).

This discharges the hypothesis `ker ∂ = k · 1` of `ProfileKernel.ker_derivation` for these
rings: `ker_derivation_tensor_profileAlgebra` states that a `k`-derivation of
`S⁻¹R ⊗_k P` with `D (a ⊗ 1) = ∂a ⊗ 1` has kernel `1 ⊗ P`, spanned by the sign idempotents
(X l.≈8359–8363).

Not treated: the jet rings of smooth geometrically integral charts other than principal
opens of affine space, the passage to the union over finite jet orders, the products of arc
algebras over the recipients, and the identification of the length-zero cable piece with
`A₀₀ ⊗_k P` (X l.≈8345–8358). The hypothesis that `k` is a field is needed: over `ℤ` the
element `1 / 2` of the localization at the constant `2` is killed by the arc derivative but is
not in `ℤ`.
