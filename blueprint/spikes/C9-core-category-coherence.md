# Planar band associativity and the C9 core category

The core category is the first dependency of the remaining C9 construction
(X 1742–1765, 3931–3996; F 299–311, 354–374). The current
`AnnularCoreGeometry` also bundles pure labels, surface categories and a
localized seam. Constructing only its parallel objects does not construct
that record. The grading and realization results in #1891 and #1930 and the
radial connecting-line results in #1923 do not supply this category.

`CutPentagon.lean` proves the pentagon for the existing planar stacking of
actual foam morphisms. The two composites have the same matrix: composition
of relabelling foams composes their arc bijections, and stacking takes their
disjoint union. The two bijections on four summands agree. The argument uses
the support condition on actual foams, so no assumption on independence of
matrix entries or nonvanishing of the coefficient ring is required. Applying
the reduction functor proves the same pentagon for reduced foams
(X 1752–1760, 3980–3993, 4030–4062; F 1196–1200).

The next required construction is a signed band enhancement. `PlanarStack`
composes the concrete cut webs, and `PlanarStack.objAssocIso` is a natural
isomorphism, rather than an equality of objects. The strict trace theorem in
`IdentityBandGluing.lean` requires a `Strict.DGBicat`, including unit and
associativity equations on objects and the full bigraded chain maps. For
example, stacking with `seamUnit B` adds its `B ⊕ B` arc labels.
`obj_ne_left` proves that, with nonempty `B`, no raw band object can satisfy the strict right-unit object equation: the cardinality of its arc
labels is positive and stacking adds it to that of the original web.
Subdivision cylinders, their unit coherence, and a strictification or a trace construction for the weak band structure are
needed. The pentagon just proved supplies associativity coherence, but does
not supply these additional comparisons.

`DerivedGluingTheory` records a disk turn and the signed ordinary ball
marking; it does not carry the spatial disk action assumed in F 288–290 and
299–311. Its definition already records that limitation. Choosing an
arbitrary strict band category, transporting its products from pairwise Hom
isomorphisms, or using planar disk closure would not identify the geometric
annular category or prove its signed excision comparison. In particular, the
positive-length class of the two-foot cut cannot be recovered by replacing
the full trace with the disk endomorphism complex.

C9 remains open: one must construct the signed band enhancement and its
geometric annular realization, prove marked excision, and then construct the
surface and seam data, heart, reconstruction, enhanced realization,
projection and radial inputs on that same category. No new paper error was
found in the passages checked here. PI-072 (X 4345–4353, 4673–4717,
4923–4929) and PI-074a (X 4721–4745) are unchanged.
