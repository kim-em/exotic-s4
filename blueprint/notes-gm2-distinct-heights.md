# GM.2 distinct critical heights

Scope: F l.587–598 (generic sheet heights, local straightening and frame transport),
and l.698–713 (relative cut pieces). Extends #242 and #247. Projection genericity
belongs to codex-gm3-* / #261 and is not changed here.

`Movie/CriticalHeights.lean` proves
`ExoticS4.Movie.exists_smallAmbientDistinctHeights`.
For a compact portion `A` of a possibly noncompact boundaryless embedded sheet,
whose height is already Morse on `A`, it constructs a smooth compactly supported
ambient scalar increment inside any prescribed open set `U`. Both its global
uniform norm and ambient Lipschitz constant can be made smaller than any positive
budget. All critical points on `A` must lie in the preimage of `U`.

The perturbation preserves the exact critical set on `A`. Near each original
critical point the new height differs from the original by an additive constant,
so the entire critical germ, with its critical index, retains its local model
up to the height translation. The critical values become pairwise distinct and
avoid any supplied finite set of boundary/cut heights. No manifold boundary
atlas is required on `A`; the source is the continued sheet, as in #247.

Construction: interpolate distinct positive constant germs on the finite ambient
critical set by smooth supported bumps. Compactness excludes new critical points
away from the locally constant regions for sufficiently small scalar coefficients.
The new critical values are affine functions of that coefficient with distinct,
nonzero slopes. Only finitely many coefficients yield collisions or a forbidden
cut height. Choose a coefficient outside this finite exceptional set in the
intersection of the regularity and quantitative-smallness neighborhoods.

`exists_displacementDiffeotopy` in `Movie/DistinctHeightRealization.lean` realizes
any Lipschitz-small displacement on the **whole ambient space**. Its explicit
formula is `y + smoothTransition(t) • u(y)`. The inverse is proved jointly smooth
using TauCeti's parametric inverse theorem. This bypasses the potentially larger
ambient motion obtained by extending only a compact surface track.

`exists_relativeEmbeddedDistinctHeights` constructs the actual ambient diffeotopy:
one compact support contained in `U`, the whole complement of `U` fixed at all
times, and global displacement less than the requested budget at **every** time.
The endpoint height is Morse, has exactly the original critical set on `A`, and
has distinct critical values avoiding the supplied finite cut set.

`RegularContinuation.exists_relativeFramedDistinctHeights` specializes to the
actual compact `SurfaceData.carrier`, including punctures and cut boundaries.
The existing `SurfaceData.map` transports its holes and entire normal defining
function by the inverse diffeomorphism. Both the equation along transported points
and equality of the full defining function on the protected exterior are proved.
Dependent filling labels and chosen coupon charts are still the separate motion
and movie-assembly interfaces; this theorem does not invent labels for Morse events.

Autonomous relative-boundary decision: the fixed exterior is **regular**, not
merely Morse. Two critical points fixed by all allowed motions cannot have equal
values separated by a relative perturbation, and a fixed critical value cannot be
moved off a prescribed cut height. Regular protected product collars are the
intended application. A more general theorem permitting fixed critical points
would need their values already separated and disjoint from the forbidden levels.
No such conclusion is claimed without that compatibility condition.

No new sorry, axiom, or native_decide. This finishes the distinct-height leaf,
not GM.2 or K.12. Regular slabs still require a relative smooth embedded product
motion; elementary slabs require the actual oriented/framed birth/death/saddle
models in the frozen vocabulary, with their exterior unchanged. An adapted
geometric surface movie and its interface to GM.3's projected slices remain open.
There is no new contradiction in F. The compressed analytic construction at
l.587–598 and relative product/cut assembly at l.698–713 remain proof obligations
beyond the portions stated above.
