# Marked crossing complement relators

Paper X, lines 947–955 and 1034–1039, describes the crossing circle and
the cap presentation. The plotted link complement is covered by the upper
and lower crossing regions. Their intersection has two path-connected
components, with the outside component preferred. At the outside
marking, the inside component gives the stable letter $t$, the inverse
normal meridian. The change of basepoint through the upper semicircle
and the cap basing identify $t$ with `capCrossingMeridian⁻¹` by
`crossingChartStar_stableLetter_capMeridian`.

Given rank-two free bases for the marked upper and lower vertex groups
and free bases of ranks three and two for the marked outside and inside
overlap groups, `CrossingChartBases` records these four bases. The vertex
bases are in traversal order. Each overlap generator is
supplied in Mathlib's composition-order fundamental group and is taken
to the same path class in the opposite group by `op`. The overlap ranks
are proved by `insideGroup` and `outsideGroup`. The two crossing regions
have rank two by `exists_nativeSideGroup`. The presentation takes bases
at the cover's own marked basepoints. Let $u_j$ and $l_j$
be the upper and lower words of an overlap generator under the two based
inclusion maps, with $j$ indexing the chosen basis of its component.
By `crossingChartStar_mapping_iff`, two vertex homomorphisms and a
prescribed image of $t$ extend uniquely precisely when their images
satisfy the three outside equations $u_j=l_j$ and the two inside
equations $u_j=t l_j t^{-1}$ in the target group.

The free group on `Fin 3 ⊕ Bool` uses `Sum.inl 0` and `Sum.inl 1` for
the upper generators in basis order, `Sum.inl 2` for $t$, and
`Sum.inr false` and `Sum.inr true` for the lower generators of indices
zero and one. The quotient is by the normal closure of the three
outside words $l_j u_j^{-1}$ and the two inside words
$t^{-1}u_j t l_j^{-1}$. These are exactly the words of the five marked
equations for the same bases. The universal properties of the marked
cover and the presented group give `CrossingChartBases.presentationEquiv`.
The equivalence takes the two vertex maps to their basis words and the
stable letter to `Sum.inl 2`. The forward and inverse generator formulas
identify each of the five symbols with its specified based loop.

Expressing the geometric overlap inclusions as explicit words in vertex
bases and comparing the resulting presentation with the cap presentation
of X, lines 1034–1039, are subsequent steps.
