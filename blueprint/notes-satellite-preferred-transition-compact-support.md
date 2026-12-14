# Compact support of the preferred exterior transition

Paper X, §2.2, lines 652–656, specifies the cuff marking of the genus-two
boundary. Section 2.4, lines 864–883, describes the satellite bar, the two
pairs of pants, and the separating exterior cuff defined using the preferred
longitude. The results below describe the support and local smooth invertibility
of the [preferred exterior bicollar comparison](notes-satellite-actual-preferred-bicollar.md).

Given an odd `p` with witness `hp`, a reference homeomorphism `T` from the
marked genus-two surface to the intrinsic boundary of the compact rounded
satellite bar, a real radius `R`, and a comparison
`K : ActualPreferredBicollarComparison p hp T R`, write `C` for the preferred
boundary homeomorphism `K.comparison.homeomorph`.

- `transitionSupport` is the `T`-image of the closure of the set of points
  where `C` and `T` differ. `transitionSupport_properties` proves that this
  image is compact and lies in the `T`-image of the original open exterior
  band of radius `R`. It uses compactness of the marked surface and the
  support inclusion in `K`.
- Given a boundary point `y` outside `K.transitionSupport`,
  `germ_of_not_mem_transitionSupport` proves that `C` and `T` have the same
  inverse image of `y` and agree on a neighborhood of that point.
- `smoothCollarImage` is the image in the intrinsic boundary of the preferred
  smooth bicollar at signed depths `|t| < K.radius`.
  `nonsmooth_subset_reference_union_transition` places the locus where `C`
  fails to be a local diffeomorphism at the inverse image in the union of the
  reference nonsmooth locus and the physical transition support, with
  `K.smoothCollarImage` removed. The proof uses the common germs off the support
  and the local diffeomorphism theorem on the strict bicollar, with the sign
  of the depth reversed in the marked exterior coordinates.

The inclusion leaves the reference nonsmooth locus off the strict collar and
the part of the transition support off that collar as possible loci of failure
of local smooth invertibility. A global marked diffeomorphism requires smooth
comparisons on those remaining sets.
