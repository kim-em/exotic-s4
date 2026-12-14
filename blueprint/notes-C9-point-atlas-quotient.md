# The point atlas of the fpqc classifying stack

[PointAtlasQuotient.lean](../ExoticS4/Lib/Annular/PointAtlasQuotient.lean) specializes
TauCeti’s `ModObj.actionQuotient` to the trivial action of `Spec H` on the point over a field
`k`. It proves the fpqc stack property using the existence of small covering refinements.
The point is a locally essentially surjective atlas.

The equivalence `overlapEquivalence` is TauCeti’s
`twoFiberProductFiberEquivalenceOfUnique` for the terminal object of the slice. The
iterated 2-fibre product is the triple overlap. Its two adjacent arrows determine its object
because their common atlas point has a unique identification. The equivalence with the discrete
category of relative points of `Spec (H ⊗[k] H)` commutes with pullback. Its two adjacent faces
and its composition face use the two tensor inclusions and the comultiplication, with the right
projection traversed first. The identity degeneracy uses the counit. These are the maps of
[PointAtlasDescent.lean](../ExoticS4/Lib/Annular/PointAtlasDescent.lean).

Quasi-coherent modules on the quotient are strong transformations from the quotient
to TauCeti’s quasi-coherent pseudofunctor on the slice. Restriction to the atlas is faithful,
and its two pullbacks carry the transition induced by an isomorphism in the quotient. The
transition preserves identities and composition. The remaining abelian step is a functor to
`Descent k H`. It requires compatibility of the affine pullback comparison with the
scalar-extension composition and unit identifications used in that category.

X 4683–4684 computes bounded-below flag pushforward on the projective line after passage to
the point atlas, retaining the equivariant structures. X 4673–4717 computes the two direct
images in (7.3) and identifies the cofiber by projective-line relative duality with the line
`L⁻² ⊗ det` and shift `[1]`. Formalizing these derived comparisons remains open in PI-072.
