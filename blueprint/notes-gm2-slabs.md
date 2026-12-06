# GM.2 regular flows and intrinsic Morse slabs

Scope: F text lines 587–598 and 698–713; continuation of distinct critical heights
(#266). This is a proved **partial** step 2, not an adapted movie theorem. The
projection strata and their genericity remain exclusively codex-gm3-* work.

`Movie/RegularSlabs.lean` constructs `RegularSlabFlow` on a whole compact saturated
band of a smooth real function on a boundaryless continued sheet. Its stored flow
is jointly smooth, globally descending, and has unit speed through the band.
`bandProduct` is a product homeomorphism of the closed band preserving height;
`interiorProduct` is a smooth diffeomorphism of the open band for the actual
regular-level atlas. Both use the stored flow, rather than independently chosen
endpoint equivalences. No cornered smooth structure on the closed band is claimed.

`ascendingIsotopy` follows that same flow backwards in any supplied smooth
embedding of the sheet. `exists_ambientLevelMotion` extends the actual paths of
the compact lower level to a compactly supported ambient diffeotopy, with the
explicit smooth time change from isotopy extension. It fixes a supplied closed
protected set disjoint from the **entire embedded band**. This is an ambient
motion of levels, not a simultaneous relative ambient straightening of the whole
two-dimensional band. It does not assert a spatial three-dimensional link
isotopy: that additional height-preserving construction is still required.

`Movie/MorseSlabs.lean` constructs `ElementaryMorseSlab`: exactly one critical
point strictly inside the compact slab, a nondegeneracy certificate, and an actual
smooth normalized Morse chart whose source lies in the open slab. Every other
height, including both endpoints, is regular. In dimension two the Morse index
is 0, 1 or 2, giving the intrinsic birth, saddle or death quadratic form.
This does not instantiate the oriented/framed `LocalTemplates.morse` interface.

`nonempty_intrinsicSlabPartition` constructs a finite ordered decomposition of a
compact band between regular values into regular-flow and single-point Morse
slabs, assuming distinct critical heights only on that band. `IntrinsicSlabPartition`
is a finite recursive gluing with the shared join height retained; `intervals`
flattens it to a finite list, and `covers` proves no height is omitted. No compact
source or supplied finite decomposition is assumed. `exists_open_intrinsicSlabPartition`
requires only that the original height be Morse **on the band**. It constructs an
open Morse neighbourhood, keeps its original induced atlas, and proves that its
whole band maps onto exactly the original band by the inclusion. Thus it does not
silently assume a globally Morse extension of a cut-piece height.

Autonomous choices and exact remaining obligations:

- Require compactness of a saturated height band in the continued sheet. The
  compactness of `RegularContinuation.portion` alone does not imply this; coupon
  holes and other sheet ends must be handled with explicit relative collar data.
- Retain analytic paths and the exact smooth time change. Unrelated stills or
  endpoint diffeomorphisms cannot replace them in GM.3's strip comparison.
- Still construct a height-compatible ambient product trivialization, with its
  allowed endpoint identifications and protected exterior/collars. The present
  lower-level extension is not such a trivialization. In particular, a literal
  cylinder with equal spatial endpoint links cannot be claimed relative to two
  fixed unequal embedded endpoint links.
- Still identify the intrinsic Morse charts with actual oriented/framed birth,
  death and saddle templates in the frozen vocabulary, including exact decorated
  diagram endpoints, extending normal frames, and an unchanged exterior. The
  stored quadratic form alone supplies none of those certificates.
- Only after these adapters are proved should step 3 construct the relative
  adapted surface movie. Its reader must consume projection/event data from gm3,
  retain paths on regular strips, and include charted labelled coupons separately.

There are no new sorry declarations, custom axioms, or `native_decide` uses. No
new contradiction in the paper was found. F l.587–598 and 698–713 still compress
the unconstructed relative ambient/template adapters above. K.12, `Syntax.Presents`
and the gluing endgame remain incomplete.
