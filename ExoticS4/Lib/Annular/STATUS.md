# Annular cut construction: partial prerequisite

Worker `annular`, ledger III.2c / III.2f; paper X, lines 3980–4067.

## Constructed, without new sorry or axioms

- `Hochschild/Words.lean`: actual homogeneous arrows of a `DGCat`, positive composable
  paths, and cyclic words. Only arrows of homological degree zero are used. Composition
  is the input category's composition, with its quantum grading and associativity.
- `Hochschild/Boundary.lean`: the cyclic Hochschild boundary on formal sums in every bar
  length. The initial face moves the base object; the last face multiplies the cyclic
  coefficient on the other side. Length one gives `gf - fg`.
- `Hochschild/Chains.lean`: the quotient by tensor multilinearity in the coefficient and
  every bar position, its universal property, and the induced homogeneous submodules.
  No trace relation is imposed on this chain module. Actual words have `h = -length`
  and `q = coefficient.weight + sum(letter.weight)`; the quotient has no chains in
  `h > 0` or `h + q < 0`.
- `Hochschild/Identities.lean`: the three length-two faces and their concrete cancellation.
- `Hochschild/Differential.lean`: square-zero of the raw boundary in **all** bar lengths,
  using categorical associativity before any tensor quotient. The internal/last-face map
  squares to zero and the cyclic first-face map satisfies `F² = FT + TF`.
- `Hochschild/Descent.lean`: every face preserves tensor multilinearity, in the coefficient
  and at every positive bar position. The induced `Hochschild.boundary` on `Chains` has
  square zero in every length.
- `Hochschild/Grading.lean`: tensor relations are homogeneous, the quotient degrees form
  an internal direct sum, and the parity operator is defined from this decomposition.
- `Hochschild/Complex.lean`: every face has bidegree `(1,0)`; the actual quotient,
  internal grading, parity, and square-zero boundary assemble into `Hochschild.complex`.
- `Normalization.lean`: degree-zero dotted arrows are undotted and diagonal; degree-zero
  endomorphisms are scalar identities and off-diagonal degree-zero Homs vanish. The map
  from matchings to arc objects is injective. The quotient of the full arrow module by
  its degree-zero part is linearly equivalent to its positive-weight submodule
  (`reducedHomEquivPositive`), identifying the relative bar-letter module.
- `ArcChains.lean`: restrict `Arc₀.dgCat` to noncrossing matching objects, and specialize
  the cyclic tensor `GComplex` to that category, with proved chain support. Also proves nonnegativity of all dotted
  basis degrees and vanishing of negative-degree arc Homs.

- `Hochschild/Unreduced.lean`: cyclic tensor chains permitting zero-weight bar letters,
  their actual multilinearity quotient, and the degenerate tensor submodule.
- `Hochschild/Normalization.lean`: projection to positive words respects every tensor
  relation. Inclusion and projection split; the normalization endomorphism is idempotent,
  and its kernel is exactly the degenerate submodule. `normalizationEquiv` identifies
  the quotient by degenerates with the positive cyclic tensors.
- `GComplexTransport.lean`, `Hochschild/RelativeComplex.lean`: the proved linear
  equivalence puts the actual positive cyclic differential, internal grading and parity
  on the relative quotient itself. The maps in both directions are inverse chain maps,
  and the differential on surviving words uses the already proved cyclic faces.
- `RelativeChains.lean`: specializes this quotient `GComplex` and its inverse chain maps
  to matching objects, proves that matching identities in any suspended bar position
  are degenerate, and proves both chain support bounds. The degree-zero identity theorem
  above identifies the removed arrow module with the matching-idempotent part.

- `Hochschild/LengthZero.lean`: diagonal coefficient functionals descend through all
  tensor multilinearity relations, and split the inclusion of named object identities.
- `IdentitySector.lean`: specializes those functionals to actual undotted disk coordinates,
  proves independence of the matching identity tensors, proves that they span precisely
  bidegree `(0,0)`, and constructs free-module equivalences for both positive and relative
  normalized chains. The equivalence has its named-generator formula proved.
- `Paper/PlanarHom/AnnularIdentityRank.lean`: the existing crossingless-matching count gives
  `catalan m` for both chain sectors and both `H^{0,0}` sectors. The elementary cohomology
  argument in `AnnularBound.lean` is factored as
  `GComplex.finrank_Hdeg_zero_of_adjacent`, independent of a cut-model instance or the
  Brundan–Stroppel input.

No existing file under `Lib/Gl2/` was edited. These constructions use the already proved
arc multiplication; they do not assume a replacement multiplication or a cut model.

## Cut-presentation operations and unreduced differential

- `PlanarStack.lean` explicitly exchanges the two copies of the middle boundary in
  `(A ⊕ B) ⊕ (B ⊕ D)` and closes them, retaining `A ⊕ D`. The actual FoamCat
  morphisms satisfy identity, composition/interchange and biadditivity; both middle
  successor formulas are proved. Complex stacking uses the existing signed planar
  tensor and preserves chain homotopy equivalences.
- `OrientedCore.lean` retains the cut and a componentwise tangle direction as
  `SeamedWeb`. `core P` is the straight-interval presentation of parallel oriented
  cores, with its direction, successor and signed seam-crossing formulas proved.
  `cutDGCat` uses PR #165's actual all-quantum-degree FoamCat Hom complexes.
  `closeDisk` is the existing sewing functor on actual foams; it is explicitly a
  disk shadow, not an annular category or a geometric comparison.
- `Hochschild/UnreducedBoundary.lean`, `UnreducedDifferential.lean` and
  `UnreducedDescent.lean` construct the unreduced cyclic differential, prove all-length
  square-zero before multilinearity, and descend it through every tensor relation.
  This differential is independent of the transported normalized differential.
- `Hochschild/UnreducedInclusion.lean` proves that the existing inclusion of positive
  cyclic tensors commutes with that independently constructed differential in every
  length. This is an actual chain embedding; no cyclic normalization
  quasi-isomorphism is inferred from it.
- `Hochschild/UnreducedUnits.lean` proves actual source/target unit laws for
  homogeneous arrows and the identity-insertion contraction of the **open** raw
  internal/last-face bar complex, in every length. This does not contract the
  cyclic degenerate subcomplex.

## Remaining construction and later external input

1. Check preservation of cyclic degenerates using the scalar-identity degree-zero
   theorem, and contract that cyclic degenerate subcomplex. The unreduced cyclic
   differential and the open bar contraction above do not yet prove that the
   existing relative normalized quotient is quasi-isomorphic to the unreduced bar.
2. Construct the geometric annular dg category from cut presentations. The supplied
   `PlanarStack` pairing now gives explicit planar stacking, and `core P` retains
   orientations and the seam. Associativity/unit comparisons for different cut
   presentations, the annular isotopy quotient, bending and transverse-braiding
   comparisons remain open. Sewing to `FoamCat ... Empty` discards the seam and
   supplies only a disk category, so that operation cannot be substituted for the
   annular category. The all-quantum dg category of cut foam generators alone
   does not supply the category-valued trace or its shuffle composition.
3. Construct the chain comparison from `Ann.Hom (core P) (core Q)` to normalized
   matching chains and prove it is a quasi-isomorphism (X l.3980–3993). Merged
   PR #191 proves an injective graded realization `arcToFoam`, but explicitly
   leaves its surjectivity, the integral generated-lattice normal form, and the
   FoamCat₀–Arc₀ equivalence/dg comparison open. It therefore does not yet supply
   the matching-category equivalence needed here. The length-zero
   `AnnularComparison` also does not supply the full comparison. No
   `AnnularCutModel` instance is asserted.
4. For the later `δ = 0` concentration theorem, supply the Brundan–Stroppel corner
   embedding and maximal-length cycle bound, X l.3996–4012. They remain external;
   this additional input is not a field or prerequisite of `AnnularCutModel`.

III.2c's general spine/vertex actions and III.2e's Alexander–Whitney/Eilenberg–Zilber
comparison (X l.4035–4067, 4115–4127) are also open. The new code neither adds an
assumed comparison nor moves a missing proof into a new structure field.
`SeamedWeb.direction_next` only specifies compatible orientation of the input
presentation; it does not assert an embedding, an isotopy theorem, or a cut formula.

No contradiction in the paper was found. X l.3980–3993 and 4035–4067 invoke geometric
comparisons not yet proved here; this is an implementation gap, not a counterexample.
