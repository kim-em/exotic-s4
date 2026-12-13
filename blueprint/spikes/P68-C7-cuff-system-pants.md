# Whole-circle classes of the C7 reference cuffs

Worker: p68-c7-cuff-system-pants. [#2110](https://github.com/kim-em/exotic-s4/pull/2110),
continuing [#2108](https://github.com/kim-em/exotic-s4/pull/2108) at `e5475876b`.
The PR targets #2108, remains draft and has auto-merge disabled. Nothing in
this continuation has merged.

## Proved

`PlanarHandlebodyWallLoopPaths.lean` constructs the complete upper angular
path `exp(π(1-t)i)` from -1 to 1 and the lower return `exp(-πti)` from 1 to -1.
Their concatenation has angle `π-2πt` at every time and degree -1. Every point
of the lower return on an inner wall lies in the actual compact core of the
original solid. The full upper path has exactly the original closed-handle
coordinates, with transverse coordinates `(0,1/2)` and longitudinal coordinate
`(cos(π(1-t))+1)/2`.

The explicit endpoint bridges have transverse coordinates `(t/2,1/2)` and
longitudinal coordinates `t/6` and `1-t/6`. They remain in the two original
central overlap regions and finish at the original disk-crossing endpoints.
Inside the embedded contractible closed handle, the complete upper path is
homotopic relative to its ends to the left bridge, the original crossing and
the reverse right bridge. All paths and embeddings are those of the chosen
solid; no separate surface or handlebody is substituted.

`PlanarHandlebodyWallLoopWords.lean` chooses a central basing path to -1 and
retains the entire lower return in the central region. The closed-handle van
Kampen calculation identifies the complete based clockwise wall loop with
its original disk-dual generator. Reversing both semicircles gives exactly
`Circle.expLoop`, with its original parameter. The resulting based positive
angular loop is proved to be the inverse generator. This determines the
whole-circle sign, rather than inferring it from a disk intersection.

`KnotBarReferenceCuffWords.lean` specializes this construction to all three
candidate reference cuffs. Boundary basing paths retain the original basepoint
and the angular point 1; inclusion carries each such path to the constructed
solid path up to homotopy relative to both ends. The full positive angular
cuff loop, including both copies of its basing path, has exactly

```
modelCutFreeBasis n (cuffWord (referenceEdge r))
  = modelCutFreeBasis n ((vertexWord (referenceNeighbor r))⁻¹).
```

Each complete based loop is homotopic in the solid, relative to the unchanged
basepoint, to #2105's actual boundary difference for that ordered edge. These
are homotopies after inclusion into the solid; no equality of these two
classes in the boundary group is asserted. No new admission enters these
proofs. Decision 11 is not used.

## First remaining construction

Task (1) is still incomplete. For every `n` and `g=27+n`, construct all
`3g-3` smooth edge-indexed annuli on this same intrinsic boundary and all
`2g-2` complementary smooth pants, with the exact `indexedPants n` incidence,
both sides of every edge and every corrected angular leg parameter. The
three existing reference annuli and six parallel circles must be compatible
with that extension; this is not yet proved. There are `3g-6` remaining edge
labels and no constructed complementary pants map.

The explicit construction considered uses the planar faces, circular walls
and closed-handle coordinates. Doubling a single planar joining arc between
walls gives, under projection to the planar region, that arc followed by its
reverse. The resulting loop has trivial image in the solid: the interval
factor is contractible. Such doubles cannot replace the nontrivial ordered
cuff differences. Joining complete wall loops instead requires actual
embedded connecting bands with compatible angular directions, disjointness
for every edge and the prescribed complementary pants. No such simultaneous
placement has been supplied here. A quotient obtained by abstractly gluing
pants, the finite incidence equivalence and a fundamental-group section do
not construct those embeddings into the actual boundary.

The precise missing paper-specific fact is therefore the marked smooth
placement just stated, with its full complementary pants and leg equations.
Its source is X 1489–1496: the boundary of the exterior of the planar dual
trivalent graph has one pair of pants per graph vertex, with edge meridians
and the ordered difference classes. Transferring that construction to this
particular smooth solid with its existing reference parametrizations remains
unproved. This is not asserted to follow automatically from a cited standard
existence theorem, and no hypothesis or admission replaces it.

Task (2) is now proved for the three candidate reference cuffs, but remains
open for the rest of the desired system. Task (3), initial placement of both
actual framed braid-axis and small-meridian surgery ribbons with their full
angular and transverse maps, remains open (X 976–978, 1445–1455). The wall
annuli have not been identified with those surgery ribbons. Task (4), assembly
with the stabilized basis and independent words on both actual knot bars,
remains open (X 1512–1522). The full-system construction blocks continuing
these steps in the requested order.

Decision 11 retains the exact interface `Cη ∘ F_* ∘ β_V = β_T ∘ A` and is
neither proved nor admitted. The realization interface and Detection are
unchanged. Main.lean, PLAN.md, ExoticS4.lean and dependency files are unchanged.
Knot bars only: the product bar and the proved generation, narrowness and
eigenvalue-ratio independence results are unchanged. No new structure field,
unused mathematical hypothesis, sorry, axiom or native_decide is added.
The inherited external relative-splitting and stabilization admissions and
Detection's joint existence admission remain unchanged.

## Paper check

No new false assertion of X is established. PI-040 remains IMPLICIT at
X 976–978, 1445–1455, 1489–1496 and 1512–1522. The three reference-cuff
whole-circle homotopies are now proved; the full marked pants placement,
other cuff homotopies, surgery ribbons and assembly remain unverified.
PI-042 is unchanged.

## Validation

Full local `nice -n 10 lake build` passed (35,335 jobs), without warnings.
Full local `nice -n 10 lake lint` passed. ExoticS4/CILint.lean was regenerated
immediately before each final command and includes all three new modules.
All 36 new public named declarations were audited in the kernel: their
dependencies contain only `propext`, `Classical.choice` and `Quot.sound`,
without `sorryAx`. `git diff --check` passed, active paper-issue IDs are unique
and the protected files are unchanged. The three Lean files have 120–177
lines. Shared prepared packages only, one lake process at a time and the
prescribed resource limits. No GitHub comments. The worktree's build output
is removed after the final push.
