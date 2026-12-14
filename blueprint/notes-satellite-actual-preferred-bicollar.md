# The preferred exterior bicollar of the satellite boundary

Paper X, §2.2, lines 652–656, specifies the cuff marking for the attachment
of the bar. Section 2.4, lines 864–883, describes the satellite bar, the two
pants on its boundary, and the separating exterior cuff. The Lean results
give a relative comparison for the preferred smooth parametrization of
that cuff on the compact rounded bar.

`exists_rescaledMarkedExternalBicollar` starts with a homeomorphism $H$
whose exterior cylinder has the prescribed rescaled polar formula at the
preferred longitude winding and final rounding time. Given an open
neighborhood of the exterior cuff, it constructs a smooth bicollar in the
rounded slit slab and pulls it back through $H$ into that neighborhood.
The pullback preserves the two signs of depth, and the smooth bicollar
restricts at depth zero to $w \mapsto D(w^{-1})$ for the preferred smooth
cuff parametrization $D$. The horizontal end calculation gives separate
local diffeomorphism statements in the native end coordinates.

The native reciprocal perimeter phase has degree $1$, and the change to
the reversed preferred parameter has degree $-1$.
On the marking that exchanges the self cuffs, the additional exterior
circle inversion yields a change of parameter of degree $1$. The relative
extension uses that degree to realize the prescribed phase and fixes both
self-cuff cylinders. Reversing the self phases then gives the positive
meridian parameters, with the two self cuffs indexed by `true` and `false`
in that order.

`nonempty_actualPreferredBicollarComparison_of_rescaled` assumes the three
literal cuff equations for $H$, its rescaled exterior cylinder formula,
and a positive radius $R$. It constructs a single comparison $K$ with
those positive self parameters and the inverse preferred exterior
parameter. On a thinner exterior band, $K$ equals the chosen smooth
bicollar with signed depth negated. It agrees with $H$ outside the open
exterior band of radius $R/2$, and the closure of the set where it differs
from $H$ lies in the band of radius $R$. The full self-cuff cylinders
retain the formulas from $H$ in the exchanged, reparametrized coordinates.
`exists_actualPreferredBicollarComparison` obtains such an $H$ from the
rescaled radial comparison for odd $p$ and each $R>0$, together with the
normalized pants formulas for that same $H$.

`ActualPreferredBicollarComparison.external_local_at_cuff` proves local
smooth invertibility at points of the strict thinner band, including the
exterior cuff. A global marked diffeomorphism still requires smooth
comparisons on the rest of the boundary, including the transition between
the thinner band and the region where $K$ agrees with $H$. The
[closed-support theorem](notes-satellite-closed-boundary-corrections.md)
can be applied once its disjoint supports, replacement maps, and coverage
of the failure of local smooth invertibility have been established for the
chosen comparison.
