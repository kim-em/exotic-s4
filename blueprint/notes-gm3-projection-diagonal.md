# GM.3: double points without separated tracks

This implements the double-point part of Astra step 2a following #261. The new
module is `ExoticS4/Lib/Movie/ProjectionDiagonal.lean`. No height-critical-value or
slab theorem is changed; those remain GM.2's responsibility.

For a compact space-time track `K` inside the allowed parameter/spatial interior,
choose one smooth compactly supported scalar cutoff `b`, equal to one near `K`.
For a linear coefficient `T : V →L[ℝ] W`, use the actual ambient displacement

```
u_T(s,y) = lift (T (b(s,y) • y)).
```

On the common plateau, the projected difference of two perturbed sheets is
`π(e₀) - π(e₁) + T(e₀-e₁)`. Its coefficient derivative is evaluation on the
**actual ambient secant** `e₀-e₁`. For distinct source points of an embedded
family this secant is nonzero, so Hahn–Banach supplies a rank-one coefficient
variation producing any projected velocity. There is no lower bound on secant
length, no separated-neighbourhood input, and no assumed transversality.

Localized finite-dimensional transversality applies to arbitrary configuration
cores, including noncompact cores approaching the diagonal. Its measure form
selects one coefficient regular on countably many chart-pair cores at once.
The smooth compactly supported map `(s,y) ↦ b(s,y) • y` has a fixed Lipschitz
bound `L`. Consequently `u_T` has bound `‖lift‖ * ‖T‖ * L`, tending to zero with
`T`. Choose regular coefficients inside any prescribed positive budget and below
one. The existing #261 adapters then give ambient diffeomorphisms, stationary
exterior and common parameter-end collars, preservation of the entire embedded
source, and transport of the full defining germ and labelled holes.

The near-diagonal immersion argument retains movie time: `(s,x) ↦ (s,P_s(x))`
has injective derivative when `D_x P_s` is injective. Continuous differentiability
then makes this time-preserving graph locally injective. Thus nearby distinct
source points on the same sheet cannot project to the same point at the same
time, uniformly on a space-time neighbourhood. In particular, the closure of
the off-diagonal double-point locus meets the diagonal only where the spatial
projected derivative fails to be injective.

## Exact scope

The perturbation theorem takes a common compact ambient track, countably many
smooth Euclidean coordinate restrictions of the actual family, source-distinct
configuration cores, and the split projection from #261. It controls **every**
pair in those cores with one perturbation. It does not construct an atlas or
make a nongeneric protected exterior generic. The active compact core must lie
inside the allowed open parameter/spatial region. As in #261, smooth coordinate
restrictions are supplied as maps on Euclidean spaces; a local-chart extension
adapter is still needed when a caller has only maps on open chart domains.

This is not global flag genericity. Linear tilts do not independently prescribe
jets on several sheets: on collinear ambient secants `d` and `2d`, the coefficient
variations of the two differences are `T d` and `2 • T d`. Higher-degree/supported
jet perturbations and explicit stratum equations are needed for Astra step 2b.
No theorem here asserts local finiteness at projected rank drops. The rank-drop
jets, triple/higher strata, height on double curves, simultaneous exceptional
values, and exceptional germ normal forms of step 3 remain unproved. In
particular this is not a construction of `FlagGeneric` or ball completeness.

## Paper check

F lines 578–581 assume a geometric marking on ordinary cylinder fillings; lines
599–601 use that marking to respect ball movie comparisons. These lines do not
construct the projection-stratum genericity or exceptional normal forms from
the algebraic movie identities. No new false claim in the paper was found.
