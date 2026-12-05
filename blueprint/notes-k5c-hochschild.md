# Route S disk-insertion checkpoint (K.5c.4)

F lines 2591–2595 require the auxiliary-disk insertion to factor through its
Hochschild chains and take the disk object's identity class to the named insertion.
`Lib/Homological/Hochschild/Evaluation.lean` constructs a chain map from the existing
positive cyclic tensor complex using finite word values, tensor multilinearity,
homogeneity and the cyclic boundary equation. Arbitrary higher word values are
retained. The identity-class formula is proved, every chain map recovers such
components, and exterior chain maps transport all components and their cohomology
maps. In particular the target may be any coherent direct-sum bar from PR #152.

`BalancedInsertion.lean` supplies a strict specialization from linear maps on disk
endomorphisms that are closed, homogeneous and cyclically balanced. It proves all
four tensor relations and the cyclic boundary equation in every length: length zero
has no boundary, length one is cyclic balance, and the higher boundaries have
positive length. The resulting map takes the actual identity class to the class of
the supplied trace evaluated at that identity. A `BalancedInsertion` is explicitly
local algebraic input; no geometric instance or natural slide is supplied.

This is a partial acceptance result. The existing `Hochschild.complex` uses
homological-degree-zero arrows, nonnegative quantum degrees, and positive bar
letters. It is not the enhanced dg disk Hochschild coend used in F lines 2591–2595;
for that input the arrow differentials, Koszul signs and normalization comparison
must still be constructed. The degree-zero API cannot prove the perfect-hull
identity additivity or the shift signs discussed at F lines 2596–2601. The geometric
balanced insertion must supply the actual higher components before the full
acceptance test can be closed. No inconsistency in these paper passages was found.

K.9 remains separate Route S work. PR #185 constructs the natural left unit of bar
composition and explicitly leaves the bar associator, arbitrary-dg transformation
tower, ordinary/twisted traces and relative tensor dg categories unconstructed.
The local coordination note is `/home/kim/spc4-work/k5c-routeS-coordination.md`; no
live Route S mailbox was discoverable in this round. Consequently no strict trace
implementation was copied or replaced. Coherent traces, the lower-width **thick
subcategories**, higher kernel unit/substitution laws, and realization using the
gl₂ DGCat and R maps are still open. Equality of coefficient-ring ideals would not
discharge the categorical lower-width requirement.

Subsequent independent checkpoints: #200 proves categorical lower-width thick
closure and quotient transport, leaving the geometric generator comparison open.
#215 proves the normalized higher endpoint substitution algebra described in
`notes-k5c-higher.md`. Neither checkpoint supplies the full enhanced disk coend or
the geometric kernel hierarchy.
