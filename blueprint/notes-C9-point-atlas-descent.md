# Quasi-coherent descent for the point atlas

The action groupoid of the point by the affine group `Spec H` over a field
`k` has coordinate rings `k`, `H`, and `H ⊗[k] H` in degrees zero through
two. The two projections on composable arrows come from the tensor inclusions.
The unit and composition come from the counit and comultiplication. The right
projection is traversed first.

[PointAtlasDescent.lean](../ExoticS4/Lib/Annular/PointAtlasDescent.lean) gives
the quasi-coherent Čech descent category in these affine coordinates. A datum
consists of a vector space on the point and an isomorphism between its two
pullbacks to `Spec H`, with the unit and cocycle identities. A morphism is a
linear map on the point commuting with the transition after scalar extension.
Extending the transition along a point of the group gives an exact equivalence
with `PointRepresentationCat k H`. The inverse recovers the transition at the
universal point. The natural isomorphism `atlasSectionsIso` identifies the
sections at the atlas with the underlying vector space.

The Lean comparison identifies the two projections, multiplication, and
unit on the relative schemes. The affine pullback comparison identifies the
transition on `Spec H` with an automorphism of the pulled-back quasi-coherent
sheaf. Its pullbacks along the unit and the three maps out of the scheme of
composable arrows satisfy the sheaf unit and cocycle equations through
`restrictAtlasIso`.

TauCeti at `1b626015c500a5dcdeedabfe87e3fcd52cf28248` provides
`ModObj.actionQuotient`, the overlap comparison
`twoFiberProductFiberEquivalenceOfUnique`, and scheme-level fpqc descent
`qcohPseudofunctor_isStack_fpqcTopology`. That revision lacks a dedicated category
of quasi-coherent sheaves on the quotient stack. One can formulate it using
strong transformations from the quotient to `qcohPseudofunctor.over` on
the big fpqc site. The full subpseudofunctor on objects in the essential
image of the atlas retains the action groupoid arrows and places both
pseudofunctors in the same universe for the stackification comparison.
The remaining abelian step is to identify restriction from that stack
category with the affine category above, including compatibility with the
pullback pseudofunctor's composition isomorphisms. The dependency cache used for
the original check lacked compiled artifacts for the quotient, stackification,
and fpqc descent for quasi-coherent sheaves.

X 4345–4353 compares bounded-below Ind-derived calculations with rational
cochains. X 4673–4717 uses equivariant point-atlas flag pushforward and
projective-line duality with the relative canonical line and the specified
shift. These derived comparisons remain open in PI-072.

The comparison was checked at ExoticS4
`bb52888323b89e26b8b63bcb946f404e51db6ad3` with Lean `4.37.0-rc1` and
Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`. The targeted Lean
check and `runLinter --no-build ExoticS4.Lib.Annular.PointAtlasDescent`
passed. The axiom audit of the equivalence, short exactness, atlas evaluation,
scheme overlap maps, and sheaf unit and cocycle reported only `propext`,
`Classical.choice`, and `Quot.sound`.
