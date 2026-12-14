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
transition preserves identities and composition. Its restriction along any map of test
schemes is pullback conjugated by the canonical pullback composition isomorphisms for the
two atlas projections, as expressed by `atlasTransition_pullback_modules`.

`Descent.tilde_pullback_comp` compares the canonical composition of affine pullbacks with
two successive scalar extensions. The hypothesis checks the resulting scalar-extension maps
on the elements obtained from the original module. Its specialization
`Descent.restrictAtlasIso_eq_pullbackComp` identifies `restrictAtlasIso` with the canonical
pullback composition used in the point Čech nerve. Assembling the restriction functor to
`Descent k H` remains open.

Every object of the quotient has a small fpqc covering family of atlas lifts.
`exists_trivializingCover_qcohDescent` gives the equivalence with quasi-coherent descent
data along that family, using TauCeti’s effective fpqc descent theorem for schemes.
Restriction to the full sub-pseudofunctor of trivial torsors is fully faithful.
Comparing strong transformations on that sub-pseudofunctor with the affine Čech category,
and descending every affine Čech object to the quotient, remain open.

X 4683–4684 computes bounded-below flag pushforward on the projective line after passage to
the point atlas, retaining the equivariant structures. X 4673–4717 computes the two direct
images in (7.3) and identifies the cofiber by projective-line relative duality with the line
`L⁻² ⊗ det` and shift `[1]`. Formalizing these derived comparisons remains open in PI-072.
