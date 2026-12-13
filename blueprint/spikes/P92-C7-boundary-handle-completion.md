# C7: boundary-handle attachment after the exterior splitting

Worker `p92-c7-boundary-handle-complete`, based on
[#2133](https://github.com/kim-em/exotic-s4/pull/2133) at `0e7d5ec3c`.
Draft [#2138](https://github.com/kim-em/exotic-s4/pull/2138) continues step 1
of the C7 design audit. **Step 1 remains incomplete.** Auto-merge is
disabled. No other open C7 draft is modified.

The ordered construction is the smooth identification and rounding of the
actual band feet, a product extending to the exterior Heegaard surface,
attachment to the positive handlebody, completeness of both resulting disk
systems, and retention of the decomposition used in X 3421–3425 and
3532–3541. The consumer in #2045 can be replaced only after that construction.
No missing conclusion is added as a hypothesis or a cited statement.

## Proved compact cut and topological attachment

`SatelliteBoundaryHandleCut.lean` identifies the image of the open normal
slices of `BandDisk.pantsBlock` with the native pants region

```text
-1/8 < Im z < 1/8,     0 < Re z < 1.
```

The original pants inequalities imply that this is exactly the full
closed arc between the two holes at those normal levels, including every
height in the closed interval. The inverse uses `BandDisk.coordinates`.
The region misses the attaching outer annulus, so its image in the
satellite pushout is open. Thus the actual `cutComplement` is closed and
compact. This discharges the compactness left open in #2133.

The preimage of the cut complement in the pants constituent is exactly
the complement of this native middle region. The cut complement is the
union of the original exterior and that retained pants subset. Each
actual foot meets the intrinsic smooth boundary of the bar precisely
in its four edges, using the existing intrinsic-boundary identification.

`SatelliteBoundaryHandleAttachment.lean` constructs the topological
pushout of the actual block and compact complement along `Fin 2 × (I × I)`.
The pair of feet is a closed embedding in the complement. The canonical
map from this attachment to the original bar is a continuous bijection:
surjectivity uses the actual block/complement cover; injectivity uses
their exact two-foot intersection and the original block embedding.
Compactness promotes it to `attachmentHomeomorph`. Its equations agree
pointwise with the original block inclusion and cut-complement inclusion.
The original exterior remains a closed embedding in the complement, and
the same homeomorphism retains its original inclusion pointwise.

These are genuine topological attachment results, not smooth handle
charts. They do not construct a smooth atlas on the complement.

## Remaining smooth construction and the consumer

The next unresolved comparison is a diffeomorphism from the enlarged
exterior just described to the smooth exterior used for the initial
splitting, compatible with rounded foot disks. The four cuff corners
require a smooth comparison in the bar atlas; the smooth planar band
coordinates before rounding do not establish this comparison.

There is a second, independent unresolved comparison. The existing
`negativeComplete` is a homeomorphism of the cut compression body with
`∂E(K) × I`. It supplies no smooth parametrization compatible with the
inclusion into the original smooth exterior. Pulling back a product
smooth structure along that homeomorphism does not establish smoothness
of this inclusion. The short smooth negative collar from #2133 does
not reach the chosen Heegaard surface. Neither the topology of the cut
nor the new compactness result resolves that smooth extension.

Consequently the smooth attachment, resulting splitting surface, positive
complete system with the new co-core, negative complete system, and the
retained `∂H → Σ → Σ_K` decomposition remain unconstructed. The genus
and disk counts must still be `h + 1`, `h + 1`, and `h - 1` for exterior
genus `h`. The initial-splitting consumer #2045 is not replaced: there is
no exterior-first bar-splitting constructor to apply yet. No whole-bar
existence application is used as a substitute, and no surgery ribbons
are claimed.

## Orientation in relative Heegaard existence

The explicit `orientation` argument of `exists_relativeHeegaardSplitting`
is retained. It is not part of the returned marking, but it restricts the
existence statement to orientable three-manifolds. The source's oriented
handlebody/compression-body conclusion uses this restriction. Dropping
it would assert the same oriented-surface splitting for nonorientable
three-manifolds as well. A connected boundary and its Euler characteristic
do not imply orientability, even when the boundary is orientable (remove
a ball from a closed nonorientable three-manifold). Thus lack of a field
equating orientations in the result does not make this hypothesis
dispensable. The cited theorem and all callers are unchanged.

## Paper check

No false assertion or new missing paper argument was found at X
1445–1451, 3421–3425 or 3532–3541. The compactness and attachment proofs
agree with the boundary-handle description. The unresolved smooth
comparisons are formalization gaps already distinguished by #2133,
not a counterexample to the paper. No new paper-issue row is added.

## Verification

The initial full local `nice -n 10 lake build` (34,911 jobs) and
`nice -n 10 lake lint` passed, regenerating CILint immediately before each.
After the last Lean edit, the full local `nice -n 10 lake build` passed
(34,915 jobs), and full local `nice -n 10 lake lint` passed. CILint was
regenerated immediately before each command. The full build first caught
an equality-transport error, and a subsequent build caught a line-length
warning; both were fixed before the final successful checks.

The kernel audit of all 22 new public declarations reports only
`propext`, `Classical.choice` and `Quot.sound`. No new `sorry`, `axiom`,
`native_decide`, cited statement or mathematical hypothesis is introduced.
The inherited relative Heegaard existence admission is unchanged, and
the new topological results do not depend on it. `Main.lean`, `PLAN.md`
and the external existence file are unchanged. The Lean files have 168
and 186 lines. `git diff --check` passed. Shared packages only, one Lake
process at a time, with disk, memory and load checked before builds.
The worktree build output is removed after the final push.

The Lean skill required by the shared brief is not installed; the pinned
toolchain and repository checks are used. No GitHub comments were posted.
