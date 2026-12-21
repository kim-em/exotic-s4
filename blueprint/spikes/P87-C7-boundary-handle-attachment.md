# C7: boundary collar and unrounded boundary-handle feet

Worker `p87-c7-boundary-handle-attach`; starts at #2130,
`ad1a2316c91acba5ba4d379a7eacf3a34802ee06`. Draft
[#2133](https://github.com/kim-em/exotic-s4/pull/2133) is based on #2130's
branch, as explicitly requested, and has auto-merge disabled. No later
stack branch is edited. This is **partial progress on step 1**. The smooth
attached bar splitting is not constructed.

## Proved smooth collar and avoidance

`RelativeHeegaardCollar.lean` defines the finite union of the actual closed
co-core neighborhoods of a relative disk system. Invariance of the
boundary in dimension three proves that these neighborhoods lie in the
intrinsic interior. Their union is compact and misses the entire original
boundary. These results hold for both disk systems.

For every given relative splitting of a compact smooth three-manifold,
`RelativeHeegaardSplitting.exists_negativeCollar` constructs a
`TauCeti.SmoothCollar 2 ∞ M` of the whole intrinsic boundary. Its entire
image lies in the negative side and is disjoint from the positive side
and the union of the old negative co-core neighborhoods. The proof uses
Tau Ceti's proved smooth collar existence theorem and a uniform shrinking
argument over the compact boundary. It adds no admission and does not
change the cited Heegaard existence statement in #2130.

`exists_initialSatelliteExteriorSplitting_with_negativeCollar` applies
this construction to the initial splitting of the actual satellite
exterior. The splitting still inherits exactly the cited existence input;
the collar and avoidance do not introduce another input.

The collar is near the original boundary. No assertion identifies its
upper levels with the chosen splitting surface. In particular this does
not discharge all inputs of `exists_move_disjoint_boundaryHandle_feet`:
that theorem uses a smooth product in a boundaryless ambient manifold,
whereas the new collar is one-sided in the compact exterior.

## Proved unrounded feet and cut

`SatelliteBoundaryHandleFeet.lean` uses the actual `BandDisk.thickening`
in the compact satellite pushout. The two maps `foot p hp i : I × I → Bar p hp`
are its normal end disks, at normal coordinates −1/8 and 1/8. Each is a
closed embedding with compact image, and their images are pairwise
disjoint. These are rectangular disks before rounding, with no claim
that their parametrizations are smooth for the rounded bar atlas.

`cutComplement` removes the middle normal slices of the block. It contains
the original exterior constituent; together with the block it covers the
bar; and its intersection with the block is exactly the union of the two
feet. The actual rectangular co-core is disjoint from the complement.
These are set-theoretic conclusions. Compactness, a smooth atlas on the
cut complement, and its smooth identification with the exterior are not
asserted.

The feet are disjoint from the entire original exterior constituent.
Consequently they cannot simply be treated as disks on its original
boundary subset in the pushout. The exterior must first be enlarged by
the pants collar, and the resulting cut complement must be identified
smoothly with the exterior used for the chosen splitting. This is a
formal construction still required by X 1445–1451, not a counterexample
to the paper's boundary-handle description.

## Remaining ordered construction

1. Identify the cut complement with the actual exterior after adjoining
   the pants collar, round and identify the actual foot disks, and extend
   the smooth negative product to the chosen Heegaard surface away from
   the old attachments. The existing `negativeComplete` is a homeomorphism
   of a cut subset with `∂E(K) × I`; it supplies no smooth product
   parametrization on the cut subset. Neither that homeomorphism nor a
   collar near `∂E(K)` provides the required smooth extension by itself.
   No smoothing theorem making this comparison is used or admitted here.
2. Carry the actual feet through that product in the bar's boundaryless
   ambient manifold, attach the smooth boundary handle to the positive
   handlebody, and construct the resulting embedded surface.
3. Extend the positive complete disk system by the actual new co-core;
   keep and prove completeness of the negative disks. For exterior genus
   `h`, the new genus and disk counts must be `h + 1`, `h + 1`, and `h - 1`.
4. Retain the actual decomposition `∂H → Σ → Σ_K`, exterior and disjoint
   feet as data consumed by the bar splitting and subsequent C8 marking.
   Stabilizations must first be supported in `E(K)`.
5. Only after the construction exists, replace #2045's whole-bar existence
   application and rebase its initial splittings. This PR does not rebase
   #2045 or the later stack and does not supply the output as a hypothesis.

No surgery ribbons are constructed or required by this PR.

## Paper check

X 1445–1451, 3421–3425 and 3532–3541 remain consistent with the results
proved here. No false statement or new paper gap was found. The missing
smooth identifications, attachment and complete-compression proofs are
formalization gaps, so no new paper-issue row is added.

## Validation

Baseline full local `nice -n 10 lake build` (34,905 jobs) and
`nice -n 10 lake lint` passed with CILint regenerated immediately before
each. The final full local build passed (34,911 jobs), with CILint regenerated
immediately beforehand. The final full local lint also passed, with CILint regenerated immediately
beforehand. The kernel axiom audit of disk-neighborhood interior inclusion and
compactness, negative-collar existence, foot disjointness, the exact cut
intersection and co-core avoidance reports only `propext`,
`Classical.choice` and `Quot.sound`. The initial-exterior-splitting theorem
with its collar additionally inherits `sorryAx` from #2130's unchanged
existence admission. Every changed Lean file has fewer
than 1,000 lines. Main.lean, PLAN.md, Detection.lean and the external
existence file match #2130. No new `sorry`, `axiom` or `native_decide`,
no strengthened admission, no GitHub comments, and one Lake process at a
time under the brief's resource limits.
