# C7 smooth handlebody and marked boundary

Worker: p40-c7-smooth-handlebody-boundary. Base: draft
[#2077](https://github.com/kim-em/exotic-s4/pull/2077), commit `ea98ffbf5`.
Knot bars only. This continuation remains draft, with auto-merge disabled.

The starting point is the precise outstanding construction in
[P36](P36-C7-explicit-handlebody.md): a smooth oriented compact three-manifold
structure on the explicit ball-with-handles quotient, or an explicit smooth
model identified with it, together with its marked boundary diffeomorphism
from the corrected C7 pants surface. The subsequent comparisons are the
face-zero basis, the oriented cuff difference words, and the two actual framed
surgery ribbons (X 976–978, 1445–1455, 1489–1496, 1512–1522).

The first route under investigation is a regular sublevel in complex-plane
times real-line coordinates with finitely many disjoint circular holes in
the planar factor. This would avoid a general smoothing theorem for partial
boundary attachments. Constructing such a sublevel alone does not identify
its boundary with the C7 pants surface or identify its fundamental group with
the quotient's specified co-core basis.

Decision 11 and its existing interface remain unchanged. No new admission is
authorized. Main.lean and PLAN.md are unchanged. Final mathematical results,
remaining constructions, paper check and local build/lint validation will be
recorded here and in the pull request body.
