VERDICT: REPAIR — The joint test passes at every supplied matched pin and the same inverse class acts on both caps once the marked vacuum cone comparison is supplied. The current sewing fields assume joint invertibility and do not construct the comparison to the geometric quotient.

## The two-word test

Fix a characteristic-zero field, a supplied `MatchedPin` and its marked bar 45. Take (g) to be the first cuff of the first marked pair of pants and take the second word to be (g^2). Both are eligible by the surjectivity of the handle constituent, since X 1998–2003 tests every word on bar 45. Put (t=\operatorname{tr}(\rho(g))^2). The cuff marking gives transcendence over `ℚ` (X 1464–1475). In particular (g\ne 1), so (g\ne g^2).

Use (f=X_{g,0}+X_{g^2,0}) over `ℚ`. Both terms have bidegree zero. The order-zero coefficients are the one-color residues of exponent −1 (X 2002–2024, F 3124–3144). The (SL_2) trace relation gives (\operatorname{tr}(\rho(g^2))=t-2). Thus the pin value is (t+(t-2)^2\ne0), since the rational polynomial (T+(T-2)^2) has value 4 at 0. Only powers of this (f) are inverted in the two-word result.

The individual rational shifts at **every** external word can all pass without this test passing. On a one-object category concentrated in degree zero with endomorphism algebra (k) and regular left and right caps, read (g) as (t), (g^2) as (-t), and every other order-zero variable as its prescribed pin value. Read the other orders as zero. For every word and every rational (c) different from its pin value, the difference is nonzero. At the changed variable this follows from transcendence of (-t). The joint polynomial acts by zero on the vacuum and both caps. The construction separates the independent shift conditions from joint inversion at this same pin. It is a model of those algebraic conditions. It imposes no sweep relation between the two readings.

## The comparison still needed on the geometric vacuum

For every supplied sewing (S) at this pin, write (e) for the class of (S.R.id\ S.pt) and (a) for the class on (H\operatorname{End}_{S.R}(S.pt)) given by
[
a = S.locEnd_*([R_{g,-1}]+[R_{g^2,-1}]).
]
The `vacuumAction_X` equations and bilinearity identify the polynomial action with left multiplication by (a). F 3151–3153 gives a degree-zero geometric endomorphism of the vacuum in the source of the quotient. The required comparison sends it to a closed degree-zero cycle (u) on `S.R` with ([u]=a), and identifies the Hom out of the vacuum into its cone with the acyclic cone of (u\circ-) on the actual localized endomorphism complex. This is the single comparison encoded by `JointVacuumCone`. Use the marked based cuff and its square for those two residue readings, with conjugacy allowed. The current `extWord` field chooses words without proving that placement. The linear chain map `locEnd` gives the displayed image but has no identification with the quotient functor or its effect on the cone. X 3161–3170 reads both residues by regularity and uses their invertibility in the total-residue localization. F 3151–3158 supplies the intended mechanism geometrically. The check found a missing formalization of that mechanism.

From the compared cone, (u\circ-) is a quasi-isomorphism. Its action on cohomology is left multiplication by (a), so (a) is a unit. Extend the rational polynomial action to the localization at the powers of (f). If (F) is this action and (b=F(1/f)(e)), the vacuum ring satisfies (ba=ab=e). On every class (x) of the right cap the inverse acts as (x\cdot b), and on every class (y) of the left cap it acts as (b\cdot y). The two formulas hold for every fraction with its value on (e), using the given cap module laws.

For every member of `oneColorDenominators`, the geometric input is the same marking and cone comparison for its full polynomial class, with its rational coefficients chosen before scalar extension. Actual page Hom and cap Kan comparisons in F 3155–3158 are additional geometric results. At the algebraic interface `S.pinned` already assumes the full collection of units on vacuum cohomology. The older individual-shift condition cannot supply this field. A separate Lean extension can consume the existing field for the full denominator monoid.

The two-word conditional implication advances from TRL 3 to TRL 5. The single geometric cone step, II.5, II.14 and the enclosing C8 `pinAction` handoff stay at TRL 3 → 3. [Lean result](../../ExoticS4/Paper/VacuumJointFractions.lean) · [PLAN](../../PLAN.md)
