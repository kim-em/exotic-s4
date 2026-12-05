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

No existing file under `Lib/Gl2/` was edited. These constructions use the already proved
arc multiplication; they do not assume a replacement multiplication or a cut model.

## Remaining construction and later external input

1. Promote the proved relative bar-letter identification to the full normalized/unnormalized
   Hochschild chain comparison, including the degenerate subcomplex and its contraction.
   The degree-zero identity theorem and the arrow-module quotient equivalence are now proved;
   no chain-level normalization equivalence is yet bundled.
2. Construct the annular dg closure, including stacking composition, identities, core
   objects for oriented words `P,Q`, and the orientation/bending comparisons. The current
   `Arc₀` API supplies disk composition, not annular stacking. X:3982–3993 also uses
   transverse braiding and an identification with the blue foam/disk category; the
   layer-one arc model does not supply that geometric comparison. Merged Route S PR #156
   constructs bar composition of strict dg bimodules, but explicitly leaves reassociation
   and its coherence open (K.0); no coherent dg bicategory trace (K.9) is constructed.
   Bar-worker PR #159 concerns change of rings, not that trace. These interfaces cannot
   yet supply annular stacking or oriented core objects.
3. Construct the named chain comparison (and prove it a quasi-isomorphism) from
   `Ann.Hom (core P) (core Q)` to the normalized complex. The current
   `AnnularComparison` only has length-zero closure, a trace relation, and a cohomology
   spanning property; it supplies no full comparison map. The cut formula invoked at
   X:3980–3984 is not proved by the cyclic tensor construction.
4. For the later `δ = 0` concentration theorem, supply the Brundan–Stroppel corner
   embedding and maximal-length cycle bound, X:3996–4012. They remain external, as
   before. This additional input is not a field or prerequisite of `AnnularCutModel`.

III.2c's general spine/vertex actions and III.2e's Alexander–Whitney/Eilenberg–Zilber
comparison (X:4035–4067, 4115–4127) are also untouched. None of III.2c/III.2f's requested
model or geometric quasi-isomorphism is discharged by this prerequisite PR. No new
`AnnularCutModel` is asserted, and no proof obligation is hidden in a new structure field.

No contradiction in the paper was found. The line references above identify unformalized
inputs, rather than counterexamples to paper statements.
