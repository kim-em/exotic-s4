# C7 collar absorption relative to the exterior splitting

Worker `p126-c7-bar-splitting-complete`, draft
[#2192](https://github.com/kim-em/exotic-s4/pull/2192), explicitly stacked on
[#2176](https://github.com/kim-em/exotic-s4/pull/2176) at `da5ef5151`.
Target main; keep DRAFT and auto-merge disabled. All prerequisites of
#2176, including #2168, #2163, #2148 and the preceding exterior-first
stack, must merge first. No GitHub comments. The independent planar
cuffs belong to p125 and are excluded.

## Proved

The actual collar absorption can be chosen after fixing the exterior
splitting, without moving its surface `Sigma_K`, its positive handlebody,
or either old co-core system. This resolves #2176's lack of support control
relative to that splitting. It does not complete step 1.

[`SatelliteBoundaryCollarScale.lean`](../../ExoticS4/Paper/Manifold/SatelliteBoundaryCollarScale.lean)
rescales the physical collar by a positive unit `delta` of the nonnegative
reals:

`c_delta(q,t) = knotBoundaryCollar(q, delta*t)`.

This remains an open embedding and agrees pointwise with the original
boundary parametrization at depth zero. The compact torus and the tube
lemma show that every open neighborhood of the boundary contains the
whole scaled collar up to closed normalized depth two. More explicitly,
if the unscaled depths below `epsilon` are in that neighborhood, take
`delta = epsilon/4`; all depths up to two are then strictly below
`epsilon`. This uses no collar uniqueness, isotopy extension, smoothing
statement or new geometric existence hypothesis.

The existing
[`SatelliteCollarAbsorptionEmbedding.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarAbsorptionEmbedding.lean)
and
[`SatelliteCollarAbsorption.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarAbsorption.lean)
now take this positive normal scale explicitly. Their planar formulas,
longitude bounds, actual retained-collar inclusion, closed covers and
exact overlaps are unchanged. Both actual feet still have the same
boundary formula, independent of the scale:

`cutComplementHomeomorph(delta)(feetInComplement(i,q))`
`  = knotBoundary(collarFootAngle(i,q), exp((q.height-1/2)/2))`.

The normal scale is an explicit parameter of the absorption maps and
lemmas; scale one specializes to #2176's construction. The scale-free
closed-embedding and disjointness statements for `absorbedFootBoundary`
are preserved, using scale one in their proofs. No other project module
called the changed absorption signatures before this PR.

[`SatelliteCollarAbsorptionRelative.lean`](../../ExoticS4/Paper/Manifold/SatelliteCollarAbsorptionRelative.lean)
chooses the scale for a **given**
`S : RelativeHeegaardSplitting (Exterior p hp) 1 h`. The closed set

`S.positive union S.negativeDisks.neighborhoods`

misses the intrinsic boundary. Its complement therefore contains a full
scaled closed absorption rectangle. The complement of that closed
rectangle is an open neighborhood of all these old subsets, and the
absorption composed with the original exterior inclusion equals the
identity throughout that neighborhood.

The resulting `relativeCutComplementHomeomorph` therefore retains,
pointwise, the original parametrization of `Sigma_K`, all positive
co-core thickenings, all negative co-core thickenings including their end
disks, and #2148's selected smooth upper disks. The entire homeomorphism
is not asserted to be smooth: its identity near the old smooth data is
what permits their retention.

The same module transports #2148's two selected disk products by the
inverse homeomorphism into the **actual cut complement**. They remain
closed embedded, pairwise disjoint and disjoint from every original
closed negative co-core neighborhood. Their upper ends are the original
smooth disks on `Sigma_K` with exactly the original parametrizations.
Their lower ends have the exact formula

`relativeSurfaceDiskProduct(i)(z,0)`
`  = relativeCutComplementHomeomorph.symm(surfaceDiskBoundary(i)(z))`.

No assertion equates these lower ends with the actual handle feet.

## Choice of disks and first remaining construction

Retain #2148's selected disks; do not select the transported rectangles
afresh. A search of this stack finds no other module consuming
`surfaceDiskBoundary` or `surfaceDiskProduct`, but the selected disks
come with an essential proved property: their upper faces are smooth
disks on the original surface and their whole products avoid every old
negative co-core neighborhood. The normalized negative-compression
product does not identify every point of its upper face with the
original surface: retained co-core end disks must also be considered.
Thus naming arbitrary transported boundary rectangles as the selected
disks does not establish the required upper faces for a fixed `S`.

The first missing map is a boundary isotopy matching the two explicit
transported rectangles to these selected lower disks, with suitable disk
parametrizations, followed by its extension in a sufficiently small
negative collar. The support must avoid the original surface and old
co-core neighborhoods; the proved small-collar control now supplies the
necessary neighborhood for such an extension. No isotopy, disk matching
or substitute existence field is introduced here. The normalized
negative product and its lower disks are topological, so a smooth disk
isotopy theorem cannot simply be applied to their parametrizations.

After that matching one must still construct the smooth attached
surface, the new positive co-core, the complete positive and negative
disk systems of sizes `h+1` and `h-1`, and both complete-compression
homeomorphisms. The Section 6.4 decomposition must use this same
`Sigma_K` (X 3421–3425, 3532–3541), as audited in
[#2159](https://github.com/kim-em/exotic-s4/pull/2159).
Stabilization in the exterior preserving these data (X 1456–1461) and
the adapter into [#2149](https://github.com/kim-em/exotic-s4/pull/2149)
in place of #2045's whole-bar constructor remain unconstructed. No
complete `BarHeegaardSplitting` or unconditional C7 input is claimed.

## Assumptions and paper check

No new `sorry`, axiom, `native_decide`, cited statement, external
admission, structure field or geometric existence hypothesis.
`External/DiffTopKnotBar.lean` is byte-for-byte identical to #2130,
including `exists_relativeHeegaardSplitting`. The inherited relative
Heegaard existence and Detection joint-existence admissions remain.
`Main.lean`, `PLAN.md`, dependencies and upstream Lean/Lake are unchanged.

No false assertion or newly established paper gap was found at
X 1445–1451, 1456–1461, 3421–3425 or 3532–3541. The paper makes the
compatible exterior-first choice explicitly. Boundary matching,
completion and stabilization remain formalization obligations.
PI-040's independent surgery-ribbon qualification at X 976–978 and
1445–1455 is unchanged; no paper-issue row is added.

## Validation

Focused elaboration passes for both new modules and both generalized
absorption modules. Baseline full local build and lint passed before
opening the draft. After the last Lean edit, full local
`nice -n 10 lake build` passed (34,949 jobs, no warnings), and full local
`nice -n 10 lake lint` passed for `ExoticS4.CILint`. CILint was regenerated
immediately before each command. All 42 new or generalized public
declarations were checked with `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`. The first lint run
found a redundant simp annotation on the selected-upper-disk theorem;
it was removed before repeating both full checks successfully.
Protected-file comparisons, note links, generated-import inclusion,
main-table paper-issue identifier uniqueness and `git diff --check` passed.
Candidate filenames were checked against main and 67 open PR heads
(68 references in total). The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. Shared packages only, one Lake
process at a time within the disk, available-memory and load limits.
Only this worktree's build output is removed after the final push.
