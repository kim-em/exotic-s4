# Theorem 5.A against the product-bar sphere

Spike `fable-prodbar`. Sources: X 624–632 (the product bar), X 1091–1163 (matched pin,
Proposition 3.2), X 2032–2252 (Theorem 5.A), X 8156 (proof of Theorem 1.2), M 923–1053
(Lemma 6.1). Lean: `ExoticS4/Spikes/ProductBar.lean`,
`ExoticS4/Paper/Characters/AffineRigidity.lean`. Computer algebra:
`scripts/check-product-bar.py` (sympy).

The sphere `X_prod` has `S¹ × Σ₁,₁ × I` in all three handle-bar positions. The handed
expectation was: all four polygon traces vary, images are dense, seam triples are generic,
and only external rigidity fails, so `X_prod` is a control on which the proof of Theorem 5.A
must break exactly where rigidity is used. That expectation is wrong in the form that
matters. Summary:

1. Rigidity on open subsets of `P¹` (Proposition 3.2(2) as stated) fails on `X_prod`.
   Proved in Lean (`ProductBar.not_externalRigid`).
2. The one-colour proof of Theorem 5.A uses rigidity only for families on the whole affine
   line (X 2206–2207). Proved in Lean for the pole-exclusion chain: `external_integral_series`
   and everything below it now assume `MatchedPinData.AffineRigid` only.
3. Rigidity on the affine line holds at a very general matched point of `X_prod`. Proved
   in Lean (`ProductBar.externalAffineRigid`) under the hypothesis `AffineGeneric`, which
   consists of countably many closed conditions, and with no hypotheses at an explicit
   matched rational point where the first form fails (`ProductBar.rigidity_forms_differ`).
4. Hence `X_prod` does not test the use of rigidity in Theorem 5.A, and no step of
   X 2044–2252 was found to fail on it. Unless a later section uses the knots in a way not
   found here, the one-colour argument of the paper applies to `X_prod`. Whether `X_prod`
   is standard is not decided here. That question is now the sharpest available test of
   the whole argument.

## 1. Character data of the product bars

Each bar group is free on the self meridians `a`, `b`; the external meridian is `[a, b]`
and the longitude-type element is `ab` (`ProductBar.barGroups`). With
`κ(p, q, r) = p² + q² + r² − pqr − 2` the trace of a commutator, and polygon traces
`(x, y, X, Y)` for polygons `0, 1, 2, 3` (trace table X 1128–1133), the ordinary-trace
matched variety is

```
V₄ :  κ(x, y, z₁) = x,   κ(X, Y, z₂) = y,   κ(X, x, z₃) = Y
```

for bars `03`, `12`, `45` with `(tr a, tr b)` equal to `(x, y)`, `(X, Y)`, `(X, x)`. Each
equation is quadratic in its own `z`, so `V₄` is a `(Z/2)³` cover of the affine space of
`(x, y, X, Y)`. All four polygon traces are independent, the free-group images are Zariski
dense at a general point, and the seam triples are general. That part of the expectation
holds.

The product bar is the unknot bar with longitude coefficient formally equal to one:
`[a, ab] = a [a, b] a⁻¹` (`ProductBar.ext_conj_long`), so `h ≡ 1` in X (3.5) with the
meridian trace free. Topologically `X_prod` is the member `X(U¹, U¹)` of the family with
two unknots and the framing changed by one, and is obtained from the unknot member by
multiplicity-one surgeries on the two tori on which knot surgery produces `X(K₀, K₁)`.

The paper works with squared traces. The squared-trace matched variety near a general
point is `V₄/σ`, where `σ : (X, z₂, z₃) ↦ (−X, −z₂, −z₃)`. In the knot case the
corresponding sign is absorbed by the rigid meridian trace. Here it is free, and the
natural 4-form `dx dy dX dY / (w₁w₂w₃)`, `wᵢ = ∂κ/∂zᵢ`, is `σ`-anti-invariant. This is
where non-rigidity comes from.

## 2. Rigidity on open subsets of the line fails (Lean)

`theorem ProductBar.not_externalRigid` : for representations `ρ` of the three product
bars with polygon-matched ordinary traces and the four open conditions `Nondegenerate`,
`¬ ExternalRigid barGroups ρ`. `ExternalRigid` is the statement of `MatchedPinData.Rigid`
as a property of the representations (`MatchedPinData.rigid_iff` is `Iff.rfl`), so
`ProductBar.not_rigid` gives `¬ pin.Rigid` for any `MatchedPinData` on these bars.

The family: fix bar `03`. On bars `12` and `45` replace the first generator `Aᵢ` by the
projective class of `Aᵢ (nᵢ + νᵢ Bᵢ)`. Multiplication by an element of the commutant of
`Bᵢ` leaves `[Aᵢ, Bᵢ]` alone, so polygons `1` and `3` keep their traces and polygon `0`
is untouched. With `X = tr A`, `yᵢ = tr Bᵢ`, `Zᵢ = tr AᵢBᵢ`, `wᵢ = 2Zᵢ − Xyᵢ` and a
parameter `m`:

```
nσ = X (m w₁ − w₂)            (twist coefficient on bar 45)
nτ = m nσ                      (twist coefficient on bar 12)
n₁ = X²(m² − 1) − (mZ₁ − Z₂)² − X y₂ (mZ₁ − Z₂)
n₂ = n₁ + (mZ₁ − Z₂)(m w₁ − w₂)
```

`trace_identity` and `det_identity` say that the two twisted first generators have the
same trace `T` and the same determinant `D`, so polygon `2` stays matched with squared
trace `T²/D`. `variation_identity` gives
`T² − X²D = nτ (n₁ X w₁ + nτ (Z₁² − X²))`, which is not zero. The family is regular off
the four roots of the quartic `D` and passes through the base point at `m₀ = w₂/w₁`,
where both twist coefficients vanish. Only polygon `2` moves.

The Lean proof builds the family over `Localization.Away D`, maps to the algebraic
closure of `RatFunc L`, takes a square root of `D` to normalise determinants, and
contradicts the constancy asserted by rigidity for the external word `a` of bar `12`.
No `sorry`, no new axioms.

Matched representations satisfying `Nondegenerate` exist over `ℚ`
(`ExoticS4/Spikes/ProductBarPoint.lean`): with polygon traces
`(x, y, X, Y) = (257/16, 17/4, 5/2, 17/4)`,

```
bar 03:  a ↦ [0, −1; 1, 257/16],   b ↦ diag(4, 1/4)
bar 12:  a ↦ diag(2, 1/2),         b ↦ [17/4, −1; 1, 0]
bar 45:  a ↦ diag(2, 1/2),         b ↦ [0, −1; 1, 257/16]
```

For `B = diag(u, u⁻¹)` and `A = [a, b; c, d]` the commutator has trace
`2 − bc(u − u⁻¹)²`, linear in `bc`, which makes the matching equations solvable over `ℚ`.
No commutator has trace two, so the three representations are irreducible.
`ProductBar.not_externalRigid_point` is the resulting statement with no hypotheses, over
every field of characteristic zero. Block 3 of the script exhibits a second point,
`(x, y, X, Y) = (3, 5, 7, 11)`, in a tower of quadratic extensions.

## 3. What the proof of Theorem 5.A consumes

Rigidity is invoked once, at X 2205: "External rigidity makes these quotients constant
on the projective line minus the reduced roots." The next sentence (X 2206–2207): "In
the individual test there is only a single root and the domain is an affine line, as
required also in residue characteristic." The multi-root denominator
`D(s) = ∏ⱼ (s + zᵢ − zⱼ)ᵐ` (X 2176–2179) belongs to the affine residue test for weights
that can collide. One colour has one centre, the denominator is `sᵐ`, the reduced family
is a polynomial in `1/T`, and its domain is `A¹` with the pin at `1/T = 0`. The proof of
Theorem 1.2 says "Work in one color in characteristic zero" (X 8156).

So the chain to Theorem 1.2 consumes only: every map `A¹ → Spec A_ext` through the pin,
coming from matched representations at its generic point, is constant. In Lean this is
`MatchedPinData.AffineRigid`, the case `bad = ∅` of `MatchedPinData.Rigid`. This PR
restates the pole-exclusion chain on that hypothesis, on a `MatchedPinData` rather than
a `MatchedPin`:

- `external_family_constant_of_affineRigid` (`Characters/PinPoint.lean`),
- `no_unit_low_coefficient` (`Characters/ReducedPoint.lean`),
- `external_low_coeff_zero` (`Characters/ExternalPoles.lean`),
- `external_integral_series` (`Characters/ExternalIntegrality.lean`).

The former statements follow by `MatchedPin.affineRigid`.

The chain is connected to Theorem 5.A. `SignedStringAt` (`SewingWidthSupport.lean`) no
longer has regularity of the selected collar as a field. Its field `pinned` supplies, at
each common point on the support of the string, a `PinSeriesReading`
(`Characters/ExternalIntegrality.lean`): a Laurent-series point of the external algebra
over a valued field, integral numerators over `Xᵈ` reducing to the pin values, and a point
of the string ring with kernel in the prime which reads the collar coefficients as the
coefficients of one external series (X 2143–2182, 2221–2222). `PinSeriesReading.mem_of_neg`
puts the principal part in the prime from `AffineRigid` alone, and
`SignedStringAt.regular` applies it with `MatchedPin.affineRigid`. So
`VacuumSewing.thm_5A` consumes rigidity of the pin, in the affine-line form only. What
`signedWidthTests` still assumes is the output of the geometric test X 2044–2204 (the
reading) and of the categorical test X 2221–2243 (quotient, inverse, cap equations).

For the knot bars `affineRigid_of_marked_satellites` gives the hypothesis. The proof of
`rigid_of_marked_satellites` uses regularity of the family at the pin parameter only, so
on the knot bars every rational curve through the pin has constant external coordinates.
On the product bars rational curves through a matched point exist (Section 2) while
affine lines through a very general point do not (Section 4, in Lean). The pole exclusion
sees only affine lines.

## 4. Rigidity on the affine line holds on the product bars

Proved in Lean by Vieta descent, see the end of this section. The geometric argument
first.

Claim: at a very general point of the squared-trace matched variety of `X_prod`, every
family as in `AffineRigid` is constant.

(i) The squared-trace character of bar `03` moves in the quotient of the cubic surface
`S₀₃ : κ(x, y, z) = x` by `(y, z) ↦ (−y, −z)`. The closure of `S₀₃` in `P³` meets the
plane at infinity in the triangle `xyz = 0`; its singular points `(2, ±√3, ±√3)` are du
Val. The residue form `dy dz / (2x − yz − 1)` has simple poles along the triangle and is
invariant under the sign change, so the quotient is log Calabi–Yau, of logarithmic
Kodaira dimension zero. A surface with a nonconstant affine line through a general point
has logarithmic Kodaira dimension `−∞`. The affine lines on the quotient therefore lie in
countably many curves, and a very general point is on none. The bar `03` coordinates are
constant.

(ii) With `(x, y)` fixed, bar `12` moves in the Fricke cubic `κ(X, Y, z₂) = y` with `Y`
free, modulo `(X, z₂) ↦ (−X, −z₂)`. The residue form is invariant under this sign change
(script, Block 4), so again the logarithmic Kodaira dimension is zero and the bar `12`
coordinates are constant.

(iii) With `x, X, Y` fixed bar `45` has finitely many characters.

An elementary route: Vieta descent. For a polynomial solution `(p, q, r)(T)` of a Fricke
relation of degrees `(a, b, c)`, the top-degree terms force the largest degree to equal
the sum of the other two; the Vieta involution in the largest coordinate lowers the
total degree; the terminal case has one coordinate constant and equal to a special
algebraic value.

Step (ii) is proved in Lean in this form, in squared coordinates
(`ExoticS4/Spikes/FrickeDescent.lean`). With `P = X²`, `Q = Y²`, `R = z₂²` and
`S = XYz₂ = P + Q + R − 2 − c`, the squared-trace characters with commutator trace `c`
form the cubic surface `Σ_c : (P + Q + R − 2 − c)² = PQR`, and the Vieta involution in
`R` is `R ↦ PQ − 2S + R`. The two roots have product `(S − R)²`, which bounds the degree
without leading coefficients. `exists_special`: a polynomial point of `Σ_c` over an
algebraically closed field is constant, or some word of Vieta involutions carries it to a
point with a constant coordinate equal to `0`, `4` or `2 + c`. With a constant coordinate
`η` outside these values the curve is a conic `(U + b)(V + a) = ab − d²` with nonzero
right side, `d = η − 2 − c`, and both factors are units of `L[T]`.
`constant_of_veryGeneral`: a point of `Σ_c` none of whose Vieta images has a coordinate
in `{0, 4, 2 + c}` lies on no affine line.

Step (i) is `ExoticS4/Spikes/FrickeDescentSelf.lean`. With `ξ = tr [a, b] = ± tr a`,
`Q = y²`, `R = z²` and `W = ± yz` the quotient surface is `W² = QR`,
`ξ² + Q + R − ξW − 2 − ξ = 0`, with Vieta involutions `ξ ↦ W + 1 − ξ`,
`Q ↦ ξ²R − 2ξW + Q`, `R ↦ ξ²Q − 2ξW + R`. `SelfPoint.exists_special`: a polynomial point
is constant, or a word of involutions carries it to a point with `ξ` constant in
`{0, 2, −2, −1}` or with `Q` or `R` constant in `{0, 3, 4}`. With `ξ = a` constant the
curve lies on `Σ_a` with coordinate `a²`; with `Q = η` constant it is a conic
`F G = −η²(η − 3)²`.

The assembly is `ProductBar.externalAffineRigid`
(`ExoticS4/Spikes/ProductBarAffine.lean`): if the squared traces of three representations
of the product bars satisfy `AffineGeneric`, every family as in `AffineRigid` through
them is constant. A family regular on the affine line has polynomial squared traces; on
bar `03` the commutator trace and `W` are polynomials (`exists_selfPoint`); bar `12` then
has constant commutator trace and gives a polynomial point of a squared Fricke cubic; on
bar `45` three of the four coordinates are matched to constants (step (iii)). All words
follow from `tr_mem_of_free_pair`. `ProductBar.affineRigid` is the statement for a
`MatchedPinData`.

`AffineGeneric ρ` says: `tr ρ₀(a) ≠ 0`; every point of the bar `03` surface over the
squared traces of `ρ₀` is very general; and the squared traces of `ρ₁` are a very general
point of each `Σ_c` containing them with `c = ± tr ρ₀(b)`. Each condition is the vanishing
of a nonconstant function on an irreducible surface (a coordinate composed with an
automorphism), so the conditions hold at a very general point over an uncountable field.

They also hold on an explicit region over any ordered field
(`ExoticS4/Spikes/FrickeFuchsian.lean`). If `x, y, z > 2` and `c = κ(x, y, z) < −2`, the
Vieta partner `z′ = xy − z` satisfies `(z − 2)(z′ − 2) = (x − y)² + 2 − c > 0`, so all
coordinates stay above `2`, squared traces stay above `4`, and `2 + c < 0`
(`Fuchsian.veryGeneral`). On the bar `03` surface the region is `x < −2`, `|y|, |z| > 2`:
`(x + 2)(x′ + 2) = (y + z)² + 4` and `(y ∓ 2)(y′ ∓ 2) = (x ∓ z)² + 2 − x`
(`SelfPoint.Fuchsian.veryGeneral`). These are the holonomies of hyperbolic one-holed
tori. `affineGeneric_of_fuchsian` turns the inequalities into `AffineGeneric`.

`ProductBar.rigidity_forms_differ` (`ExoticS4/Spikes/ProductBarFuchsian.lean`) is the
resulting statement with no hypotheses. At the polygon-matched rational representations

```
bar 03:  a ↦ [−9/4, 13/5; 1, −8/5],   b ↦ diag(−2, −1/2)
bar 12:  a ↦ diag(2, 1/2),            b ↦ [5, 2; 1, 3/5]
bar 45:  a ↦ diag(2, 1/2),            b ↦ [3/20, −8/5; 1, −4]
```

with polygon traces `(x, y, X, Y) = (−77/20, −5/2, 5/2, 28/5)`, rigidity on open subsets
of the line fails and rigidity on the whole affine line holds.

The pole-exclusion chain itself (`external_integral_series`) still takes marked knot bar
presentations `KnotBarPresentation` as an argument, through the realization of points of
the external algebra by matched representations (X 2130–2138,
`exists_matched_of_external_point`). The product bars have no such presentation. To run
the Lean chain on `X_prod` one needs that realization for bars with a single vertex,
where no gluing occurs.

Special affine lines exist, for instance `{z = 2, x − y = const}` on
`κ(x, y, z) = const² + 2` (script, Block 4). They do not pass through a very general
point. The family of Section 2 has four punctures and does not contradict the claim.

Unchecked: the precise form of the squared-trace quotient at points where polygon
traces match only up to sign; the statement about log Kodaira dimension is used for
normal surfaces with quotient singularities.

## 5. X 2044–2252 read with X_prod

| Lines | Step | On `X_prod` |
| --- | --- | --- |
| 2044–2057 | Symbols, polynomial equations at the pole bounds of F Theorem 4.4. | No dependence on the bars. |
| 2058–2073 | Common points; F Lemma 5.1. The implication "a function vanishing at every support prime and acting invertibly kills the module" is sound (minimal primes over annihilators). | No dependence. |
| 2074–2084 | Trace identities, compressions, polygon readings by F Lemma 5.2. | Same paths of tori. The product bar has a compression system (disks `α × I`), each crossing the external strip twice. |
| 2086–2095 | Nine words with nondegenerate Gram minor in one vertex group. PI-050. | Each bar group is one free group with dense image. Easier than the knot case. |
| 2096–2118 | Realization over the Laurent closure; kill puncture and belts; van Kampen. | Same. |
| 2119–2129 | `A_ext` of finite type. | Same. |
| 2130–2138 | A point of `Spec A_ext` with regular semisimple gluing meridians comes from matched representations. PI-051. | No gluing is needed: one vertex per bar. The lift from squared to ordinary traces is the `(Z/2)`-quotient of Section 1. The quoted sentence "In characteristic zero the domain may be any nonempty open subset of `P¹`" is false here (Section 2). "In residue characteristic we use `A¹`" is the form that survives. |
| 2143–2162 | Homogeneous prime, valuation, pin field. | No dependence. |
| 2163–2182 | Numerators, denominator `D`, Gram determinants nonzero. | No dependence. |
| 2183–2204 | Rescaling `s = bT`, reduction, reduced quotients regular at infinity with pin values. | No dependence. |
| 2205 | "External rigidity makes these quotients constant on the projective line minus the reduced roots." | **Fails** for two or more reduced roots (Section 2). |
| 2206–2207 | Single root, affine line. | **Holds** (Section 4). |
| 2208–2219 | Induction removing noncentral positions. | Uses constancy on `P¹` minus several points. Not available on `X_prod`; needed only for the affine residue test. |
| 2221–2245 | Verdier quotient, leading coefficient invertible, cofiber vanishes. PI-053, PI-n03h. | No dependence on the bars beyond regularity. |
| 2246–2252 | Fraction field, lattice, valuation ring. | No dependence. |

The quotients at 2205 are constant in the paper's own setting because Proposition 3.2(2)
is proved there for knot bars (`rigid_of_marked_satellites` in Lean). For the knot case
no problem with the use of rigidity was found: the hypothesis "comes from matched
representations at the generic point" is supplied by 2130–2138 (subject to PI-051), and
the pin is hit at `T = ∞` by 2203–2204.

## 6. Is X_prod standard? (undecided)

Update (spike `fable-twist`): see [X-twisted-unknot-family](X-twisted-unknot-family.md).
`X_prod` is the member `(±1, ±1, ±1)` of a three-parameter family; a member with one twist
number zero is diffeomorphic to the all-split sphere, so either one of the two torus
surgeries from `X_*` is trivial, and the hypotheses of the detection argument fail in
exactly those cases. The case of three nonzero twists remains undecided.

Update (spike `fable-x111`): Sections 7 to 13 have been read with product bars and nothing
needs the knots. See [X-product-bar-sections-7-12](X-product-bar-sections-7-12.md).

`productBarExternal_ne_one` records that the argument of M Lemma 6.1 does not transfer.
What was established:

- Every compressing disk of the product bar crosses the external strip at least twice:
  the pants are incompressible, disks `α × I` cross it twice, and the separating disk
  crosses it four times.
- In the decomposition of M 6.1 the exterior `O` has five one-handles and there are ten
  connecting arcs (six self, three external, one cable). The candidate cancelling
  two-handles are the four polygon meridians, the six bar compressions and the corner
  filling. For `X_prod` no triangular cancellation order exists: the external arc of bar
  `03` is crossed once only by the meridian of polygon `0`, which needs the self arc of
  seam `0` earlier, and that arc is cancelled only by a compression crossing the external
  arc twice. `H₁(O) = Z³` prevents cancelling the one-handles of `O` first.
- This shows that one specific decomposition does not simplify. It does not show that
  `X_prod` needs one-handles.

Routes not yet tried: handle slides before cancellation; a Kirby diagram from the torus
surgery description of Section 1; presenting `X_prod` as a twisted double or a Gluck
twist; invariants of the trivialized group presentation.

## 7. Consequence and its caveats

If Sections 6–13 of X use the knots only through the hypotheses checked above, the
paper's one-colour argument applies to `X_prod`. Checked for `X_prod`: `h = 1 ≠ 0`,
nonvanishing differentials at a general point, dense images, general seam triples,
narrow marking of the genus-two boundary as for bar `45`, multiplicative independence at
three ideal points, affine-line rigidity. Not re-audited: Sections 6–13 in full. Section 6
treats knot exteriors through a dense link-group Gram minor (X 3500); for `X_prod` bars
`03` and `12` would be treated as bar `45` is.

Two outcomes are possible. If `X_prod` is standard, some step of the paper must use the
knots in a way that fails for product bars, and finding that step locates what carries
the weight of Theorem 1.2 (or locates an error). If `X_prod` is not standard by the same
argument, the knots are unnecessary. Neither is established here.

## 8. Formalization targets made ready

1. Done: `AffineRigid` for the product bars under `AffineGeneric`
   (`ProductBar.externalAffineRigid`), and at an explicit matched rational point
   (`ProductBar.rigidity_forms_differ`). Done: the realization step of the
   pole-exclusion chain for bars with one vertex. The chain
   (`external_family_constant_of_affineRigid`, `no_unit_low_coefficient`,
   `external_low_coeff_zero`, `external_integral_series`, `PinSeriesReading`) now assumes
   the realization property `MatchedPinData.Realizable` of X 2130–2138 in place of the
   marked presentations of the knot bars. It follows from the presentations
   (`realizable_of_presentation`) and holds with no hypothesis when each bar has one
   vertex group (`realizable_of_surjective`,
   `exists_polygonMatched_at_squarePoint_of_surjective`). So the exclusion of poles runs
   on the product bars with no knot input: `ProductBar.realizable`,
   `ProductBar.external_integral_series_productBar`,
   `ProductBar.pinSeriesReading_mem_of_neg`
   (`ExoticS4/Spikes/ProductBarPoles.lean`).
2. A `MatchedPinData` instance on `ProductBar.barGroups`, giving a concrete model on
   which `external_integral_series` applies with no knot input.
3. Done: `SignedStringAt.regular` is derived from `external_integral_series` (Section 3).
   Remaining: construct the `PinSeriesReading` at a common point from the sweep
   coefficients (X 2044–2204).
4. Done: `ProductBar.not_externalRigid_point` (Section 2).
5. State Proposition 3.2(2) in the two forms and record which downstream theorem uses
   which: the affine residue test is the only consumer of the `P¹` form.
6. Done: the rank statement of Lemma X:10.1 for three free pairs
   (`ProductBar.Jacobian.rankNine`, `pivotJacobian_det`). The nine squared matches of
   three product bars, in the ambient space of nine handle traces and four polygon
   coordinates, have Jacobian of rank nine where `tr a₄₅`, `tr b₄₅`, the three external
   traces and the three quantities `2zᵢ − (product of the two generator traces)` are
   nonzero. The free coordinates are `x, y, X, Y`, as for `V₄` in Section 1.
7. Done: the matched equations of the twisted unknot family
   (`TwistedUnknotBar.barGroups`, `polygonMatched_equations`): bar `j` with `w_j` twists
   has longitude parameter `S_{w_j−1}(c_j)²` with `c_j` free, a pin on these bars has
   `h = S_{w₀₃−1}(c)²`, `H′ = S_{w₁₂−1}(C)²` (`MatchedPinData.h_eq`, `H'_eq`), a twist number
   zero forces the polygon trace through that external circle to be `2`
   (`polygonMatched_zero`), and there is no pin when `w₀₃ = 0` or `w₁₂ = 0`
   (`isEmpty_matchedPinData`).
