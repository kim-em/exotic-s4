# C7 exterior-first splitting: consumer requirements

Worker `p99-c7-boundary-handle-finish`, based on
[#2140](https://github.com/kim-em/exotic-s4/pull/2140), `6719a3fa0`.
This is the initial consumer audit, completed before constructing more smooth data.
The exterior-first splitting itself is not yet constructed.

The relevant passages are X 1445–1451, 3421–3425 and 3532–3541. The
construction should retain the exterior splitting and the additional boundary
handle separately, so that Section 6.4 can interchange the two compressions.

## Exact smoothness requirements

1. `BarHeegaardSurface` requires a compact connected oriented smooth surface,
   its rational singular Euler characteristic, and a continuous topological
   embedding in the interior of the compact bar. That embedding must be smooth
   and have injective differential at every point.
2. `BarDiskSystem` requires an ambient open partial homeomorphism for every
   co-core thickening, defined beyond the entire closed `D² × [-1,1]`.
   Both directions must be smooth on their respective open domains. Thus smooth
   disks without smooth ambient product neighborhoods are insufficient. The
   containment, pairwise disjointness, lateral-annulus intersection with the
   splitting surface, and nonseparating-boundary assertions are topological.
3. `BarHeegaardSplitting` additionally requires closed sides, their union,
   intersection and frontier equations, the boundary on the negative side, and
   complete disk systems of sizes `g` and `g-2`. The complete positive
   compression is **homeomorphic** to a ball; the complete negative compression
   is **homeomorphic** to the original boundary times `I`, with the original
   boundary exactly the zero level. Neither complete-compression map has a
   smoothness requirement. There is no smooth parametrization of either whole
   side and no smooth negative product field.
4. The consumer in [#2045](https://github.com/kim-em/exotic-s4/pull/2045),
   `exists_initialKnotBarSplittings`, returns these full splitting records,
   together with genus, compactness and boundary-exclusion conclusions. Its
   compactness and exclusion proofs are topological. Replacing its obsolete
   whole-bar existence call still requires constructing the full record above.
5. `exists_barRelativeStabilization` (on the separate pants/stabilization
   branch) takes a full `BarHeegaardSplitting`, a based positive free basis,
   and supplied smooth annular surface ribbons. It returns successive full
   splittings and smooth local cancelling disks. It does not take boundary
   handle feet, a smooth negative complete-compression map, or an exterior
   comparison. Its ribbon-preservation conclusion preserves already supplied
   parametrizations; it does not place the satellite surgery ribbons.
6. `ReducedDetectionPin.knotMarking` retains the full splitting through
   `PlacedBarPantsMarking.splitting`, together with smooth embedded pants and
   based cuff equations. It has no surgery-ribbon, boundary-handle-foot,
   exterior-comparison or smooth negative-product field. These extra data are
   needed only where the geometric construction actually uses them, or for the
   separate Section 6.4 decomposition.

Consequently a smooth diffeomorphism of the entire cut complement to `E(K)`
and a smooth product on the entire negative compression are stronger than the
consumers request. The original rectangular feet may remain topological.
Smoothness is needed for the new interior splitting surface, its junction
with the retained exterior surface, and the ambient co-core neighborhoods.
Compact round subdisks inside the foot interiors avoid all eight boundary
corners. They do not, merely by being smooth, construct the required tube to
the exterior splitting surface or its complementary compression bodies.

## Construction boundaries

`RelativeHeegaardSplitting.negativeComplete` supplies a topological product
after cutting the old negative disks. Its zero face represents the original
boundary only setwise. It can be reparametrized so that this face is the
original boundary pointwise, without any smoothing. Its upper face is not
stated to lie entirely on the Heegaard surface: the retained co-core end disks
also occur in the cut-open boundary. An argument selecting and extending two
tracks to suitable surface disks must account for those end disks.

The short collar from `exists_negativeCollar` is smooth and avoids all old
closed co-core neighborhoods, but does not reach the splitting surface.
Neither replacing its codomain's atlas nor pulling back the product atlas
proves smoothness in the original exterior. No such replacement is used.

No change to `exists_relativeHeegaardSplitting` from #2130 is authorized here.
No new cited statement, hypothesis replacing a construction, `sorry`, or
axiom is introduced. The independent pants and step-5 work is excluded.

## Paper check

No contradiction or new gap in X 1445–1451, 3421–3425 or 3532–3541 has been
established. The distinctions above concern the formal interfaces. The
satellite ribbon placement of X 976–978 and 1445–1455 remains separate, as
already recorded in PI-040.

Baseline validation: full local `nice -n 10 lake build` (34,921 jobs) and
`nice -n 10 lake lint` passed, regenerating CILint immediately before each.
