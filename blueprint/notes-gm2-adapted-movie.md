# GM.2 adapted movie interface and conditional ambient product realization

Scope: F text lines 587–601 and 698–713, following #266 and #305. This is partial
GM.2: the reader is implemented first, with geometric construction obligations
exposed. No projection strata or scalar-height refinements are added.

`Movie/SpatialSlabs.lean` defines a real-height `SpatialTransport` of the spatial
ambient space, with jointly smooth inverses, identity at the lower height, one
compact spatial support, and a fixed spatial protected set. A constructed smooth
`SlabClock` equals height on the slab and the lower height outside a compact
window. `ambientMotion` suspends the family through
`(s,y) ↦ (s, motion (a + t * (clock s - a)) y)`. Its inverse is explicit. It is an
actual smooth ambient diffeotopy, preserving every height at every isotopy time,
with one compact support and the entire protected cylinder fixed. The permitted
upper endpoint identification is `motion b`; it is not asserted to be identity.

`Movie/SlabRealization.lean` retains the full defining germ in
`RelativeSlabRealization`, together with the actual path, its compact support,
protected points and height preservation. Every time slice preserves the ambient
orientation. `RegularSlabProduct` requires the spatial family to follow the same
ascending paths as `RegularSlabFlow`, and separately requires extension of the
normal defining germ from the literal lower-level product. `carrier_eq` proves
that the final suspension maps the **whole** lower product onto the embedded
saturated band, using the existing band homeomorphism. `realization` constructs
the resulting relative framed ambient product certificate. This is a proved
adapter from a supplied spatial family and normal-germ extension, not an existence
theorem deriving those data from height regularity.

`Movie/AdaptedMovie.lean` is the input GM.3 step 4 can read. `MovieTrace` is a
supplied geometric interpretation of the existing frozen syntax, independent of
the surface being read. Each regular leaf carries compact saturated-band data,
the actual flow, its `RegularSlabProduct`, a projected `FramedMovie.IsRegular`
reading, and a full-germ relative ambient realization of that reading. The regular
predicate excludes Morse events and coupons, and retains planar-isotopy and
Reidemeister template instances. Each Morse leaf carries the unique intrinsic
critical point/chart, an actual `Morse` constructor and `LocalTemplates.morse`
certificate, agreement of its index (birth 0, saddle 1, death 2), the exact framed
exterior context, and a full-germ relative ambient realization. Joins share both
the height and the exact decorated diagram. `partition` retains the original
analytic flows and charts, and `covers` proves that no height is omitted.
`regularProducts` exposes the constructed ambient paths and full-germ product
certificates for GM.3's strip comparison. `readMovie` recursively assembles the
existing `FramedMovie`, preserving exact endpoints and contexts.

`AdaptedSurfaceMovie` also records an actual smooth embedded two-dimensional
sheet in spatial dimension three, its precise height, compact saturated band,
ambient orientation, and a smooth regular normal defining germ cutting out that
band. It is data to construct, with no admitted fields.

Global realization needs a geometric seam/pasting theorem. `SlabTracePasting`
exposes both its actual ambient realization output and a `Compatible` predicate
for the chosen geometric interpretation; no instance is supplied. In particular,
shared decorated endpoints alone do not establish physical collar compatibility.
`readMovie_represents` proves full-band relative ambient realization given this
pasting adapter and compatibility at every join. It does not prove
`Syntax.Presents`, `BallMovieTargets`, or a regular-parameter-strip comparison.

Autonomous decisions and remaining work:

- Preserve actual spatial paths and full normal germs. Do not infer a framed
  realization from equal carriers, tangent kernels, framing integers or an index.
- Use the product ambient model `ℝ × V`; four-dimensional applications require
  `finrank V = 3`. An adapter to the project's `E4` ball charts is still required.
- The protected set for the product adapter is a spatial cylinder. More general
  height-dependent collars/coupon neighbourhoods need their own adapters.
- Construct `SpatialTransport` following the embedded level links with **exact
  height time**, and the extending normal-germ condition. Existing isotopy
  extension has a `unitInterval.smoothTransition` time change; the E4 level-motion
  theorem from #305 cannot simply be relabelled as this spatial family.
- Construct the oriented/framed frozen Morse models and the `MovieTrace` instance,
  including the local normal-germ comparison and exact exterior placement.
- Construct compatible trace pasting, and connect the band realization to
  `Filling`/`RealizesMotion` with the dependent labels and ball-chart germs.
- Construct saturated-band/collar adapters for arbitrary cut pieces. Charted
  coupons are still separate pieces to implement; they are excluded from regular
  strips, and are not silently turned into births/deaths.
- Projection genericity, projected regular-strip readings and their parameter
  comparisons remain gm3-owned. No supported/projection/stratum code was changed.

There are no new sorries, custom axioms or `native_decide`. The implementation
makes no new contradiction claim about the paper. F l.587–598 and 698–713 still
compress the unconstructed relative spatial/framed-template/pasting adapters;
F l.599–601 still requires GM.3's projection and comparison theorem.
