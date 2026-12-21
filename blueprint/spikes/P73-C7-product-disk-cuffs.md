# C7 product disks and exterior edge meridians

Worker: p73-c7-product-disk-cuffs. [#2115](https://github.com/kim-em/exotic-s4/pull/2115)
continues [#2112](https://github.com/kim-em/exotic-s4/pull/2112) at `94d76890b`.
It remains a draft stacked on that branch, with auto-merge disabled.
Nothing in this continuation has merged.

## Proved

`KnotBarCuffNontrivial.lean` proves that the vertex-word assignment is
injective, that every triangulation edge has distinct endpoints, and that
every prescribed cuff difference is nontrivial. This includes all edges
outside the reference subsystem: their total exponent is zero, but their
free word is not the identity. Thus every complete angular edge loop from
#2112 has nontrivial class after inclusion in the actual solid and is not
nullhomotopic there. These statements hold at every genus `27+n`.

`PlanarHandlebodyDiskBoundaries.lean` constructs the complete boundary
circle of every original product cutting disk on the intrinsic boundary.
These actual circles are closed embedded and pairwise disjoint. Their
angular parametrizations retain the entire boundary of #2086's existing
closed unit-disk map, rather than a disk-crossing arc. They are topological
circle embeddings; no smoothness of the square-to-disk parametrization is
asserted. More generally, the full boundary loop of **any continuous disk
map into the solid** is nullhomotopic relative to its chosen basepoint.
Adding any solid basing path preserves this nullhomotopy and gives the
identity in the solid group.

`KnotBarDiskCuffObstruction.lean` combines these results: no based boundary
of any continuous disk in the model solid has even one prescribed C7
cuff word. This remains true after reversing the whole disk-boundary loop
and after any automorphism of the original free group. No based solid
homotopy identifies such a loop with #2112's actual angular edge loop.
The obstruction is specialized to every original embedded product-disk
boundary circle, allowing an arbitrary solid basing path.

## Why the suggested product-disk route does not realize X

The proposed route takes the cuff to be the boundary of `a_e × [-1,1]`
**inside** a positive handlebody `P × [-1,1]`. Such a cuff is nullhomotopic
in that handlebody. Changing the planar region to a regular neighbourhood
of the dual graph does not change this fact. Neither a collar, a basing
path, inversion nor an identification with another handlebody changes
triviality. Consequently these disk boundaries cannot have the required
nontrivial exterior words `x_i x_j⁻¹` in the disk-dual free basis.

In X 1489–1496, the positive model is instead the **exterior** of a regular
neighbourhood of the planar dual trivalent graph. Its edge meridians bound
disks on the graph-neighbourhood side. They do not bound disks in the
exterior whose fundamental group is used in the difference-word formula.
The paper also explicitly separates the compression disks from the pants
(X 1477–1480). The existing product disks are useful for the exterior's
free basis, but their boundaries cannot replace its prescribed edge cuffs.
This is a correction to the suggested auxiliary construction, not a
contradiction to X.

## First remaining construction

Task (1) is still open: for every `n`, construct on the chosen smooth
boundary `3g-3` disjoint edge-indexed annuli and `2g-2` complementary pants,
with incidence `indexedPants n`, corrected leg parametrizations and based
solid classes `modelCutFreeBasis n (cuffWord e)`, where `g=27+n`.
The three original reference annuli must either extend to the system or
be replaced together with their word comparisons. Individual cutting-disk
boundaries cannot supply even one of these required classes.

A valid replacement route is to construct the compact smooth dual-graph
neighbourhood and its exterior, construct the meridian annuli and vertex
pants on their common boundary, and identify the **exterior** with the
chosen model while preserving the already proved sphere-face/free-basis
comparison. An explicit construction on the chosen boundary by embedded
bands carrying the same words would also suffice. Neither simultaneous
smooth construction is supplied by this PR. The existing group isomorphism
and relative path-class comparison with the open graph complement from
#2098 do not supply a point map or boundary diffeomorphism.

Task (2) remains open for the missing embedded cuffs; #2110 and #2112's
whole-loop homotopies remain available for their original representatives.
Following the requested order, no actual framed braid-axis or
small-meridian surgery ribbon is constructed here (X 976–978, 1445–1455),
and assembly on both actual knot bars remains open (X 1512–1522).
Decision 11 retains `Cη ∘ F_* ∘ β_V = β_T ∘ A` and is neither proved nor
admitted. No new mathematical hypothesis or structure field replaces the
missing geometric construction.

## Paper check and admissions

No new error in X is established. PI-040 remains IMPLICIT at X 976–978,
1445–1455, 1489–1496 and 1512–1522; this continuation records the side of
the boundary on which the proposed disks lie. PI-042 is unchanged.
No new `sorry`, `axiom` or `native_decide` is added. The inherited standard
relative-splitting and stabilization admissions and Detection's existing
joint-existence admission remain unchanged. The realization interface,
Detection.lean, Main.lean, PLAN.md, ExoticS4.lean and dependency files are
unchanged. Knot bars only. No GitHub comments.

## Validation

Full local `nice -n 10 lake build` passed (35,347 jobs), without warnings.
Full local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated
immediately before each final command and includes all three new modules.
All 22 new public named declarations passed kernel dependency audits with
only `propext`, `Classical.choice` and `Quot.sound`; none uses `sorryAx`.
`git diff --check` passed; active paper-issue IDs are unique. The three Lean
files have 61, 111 and 72 lines. Shared prepared packages only, one lake
process at a time, within the prescribed disk, memory and load limits.
The worktree build output is removed after the final push.
