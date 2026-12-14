# C7 retained-annulus straightening before collar absorption

Worker `p116-c7-collar-absorption`, draft
[#2168](https://github.com/kim-em/exotic-s4/pull/2168), explicitly stacked on
[#2163](https://github.com/kim-em/exotic-s4/pull/2163) at `b5f28480c1`.
Keep draft and auto-merge disabled. The independent planar-pants
construction belongs to p115 and is excluded.

**Incomplete:** the requested collar absorption, complete exterior-compatible
bar splitting, preservation through stabilization and adapter to #2149 are
not constructed. This draft proves a concrete planar coordinate change
that preserves the original outer annulus and explicitly straightens both
actual feet. It adds no hypothesis standing in for the missing construction.

## Explicit planar homeomorphism

The new module
[`SatelliteRetainedPantsStraightening.lean`](../../ExoticS4/Paper/Manifold/SatelliteRetainedPantsStraightening.lean)
starts from #2163's actual retained planar region `R = BandDisk.retainedPants`.
For a real coordinate `x`, put

- `d(x) = max(0, min(x, 1-x))`;
- `a(x) = max(1/8, sqrt(1/16-d(x)^2))`;
- `H(x) = sqrt(4-clamp(x,0,1)^2)`;
- `l(x) = (H(x)-1/4)/(H(x)-a(x))`;
- `c(x) = 1/4-l(x)*a(x)`.

The vertical map is the explicit continuous piecewise-linear function

`v(x,y) = max(min(y/(4*a(x)), l(x)*y+c(x)), l(x)*y-c(x))`.

Its three slopes are strictly positive. It sends the inner levels
`-a(x), a(x)` to `-1/4, 1/4`, fixes the outer levels `-H(x), H(x)`, and is
the identity when `x <= 0` or `1 <= x`. The map
`z -> (Re(z), v(Re(z),Im(z)))` is a homeomorphism of the original closed
radius-two disk. Injectivity uses strict monotonicity on each vertical
fiber. Surjectivity uses the intermediate value theorem between the two
fixed outer endpoints. Compactness gives the inverse continuity.

For `0 <= x <= 1`, the condition `a(x) <= |Im(z)|` is proved equivalent
to the two original radius-quarter hole inequalities together with
`1/8 <= |Im(z)|`. Consequently the disk homeomorphism restricts to
`retainedPantsStraightening : R ≃ₜ straightenedRetainedPants`.
The target has its actual planar subspace topology. It is the closed
outer disk outside the region bounded by the left radius-quarter
semicircle centered at zero, the right radius-quarter semicircle centered
at one, and the two horizontal segments between them. This is a
coordinate description, not an appeal to surface classification.

`planarReparametrization_outerCuff` proves that every original outer-cuff
point `outerCuff w` is fixed, with the original circle parameter.
`retainedProductStraightening` crosses the planar map with the identity
on the original height interval. `straightenedAnnulus_coordinates`
retains both original outer-annulus parameters.

`straightenedFoot_coordinates` proves pointwise that the two actual
rectangular feet lie at imaginary coordinates `-1/4` and `1/4` after this
change. Their real coordinates, original arc parameters and original
product heights are preserved. The proof uses the actual band foot
coordinates, including their edges; no replacement disks are chosen.

`straightenedComplementSquare` transports #2163's proved pushout through
this specific product homeomorphism. The actual compact cut complement is
still the pushout along the original meridional annulus, now with the
straightened retained product. Its original exterior inclusion is
unchanged. `straightenedInComplement_annulus` and
`straightenedInComplement_foot` identify the annulus and both feet
pointwise in the actual complement.

## Exact remaining construction

The straightened retained region has not yet been parametrized by
`Circle x I` relative to its original outer cuff. Its inner removed region
is convex, so radial interpolation about `1/2` is a possible next explicit
construction; no existence statement for that interpolation is added here.
The boundary of the outer disk is centered at zero, so its radial endpoint
also varies with direction. Simply using the original radial coordinate
about zero would not preserve the required inner boundary.

Even after that parametrization one must construct the collar
reparametrization on the actual torus-boundary exterior and its attachment
along the selected meridional annulus, and carry the actual feet to
#2148's selected lower disks. The original exterior inclusion itself is
not the missing homeomorphism: it omits retained product points.
This PR proves no homeomorphism from `cutComplement p hp` to `Exterior p hp`.

The subsequent complete `BarHeegaardSplitting` must retain the original
exterior surface `Sigma_K`, smoothly join its two selected surface disks
to the added tube, and construct the full positive and negative complete
disk systems, of sizes `h+1` and `h-1`. The surface embedding and ambient
co-core neighborhoods must be smooth in the original atlas. The
complete-compression homeomorphisms may be topological. The present
piecewise-linear planar map asserts no smoothness at its junctions.

Further stabilizations must be made in the exterior splitting and preserve
its Section 6.4 decompositions. The same-splitting requirement of
[#2159](https://github.com/kim-em/exotic-s4/pull/2159) remains binding.
No arbitrary whole-bar existence theorem is substituted.
The adapter to
`ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants` in
[#2149](https://github.com/kim-em/exotic-s4/pull/2149) remains open.

## Assumptions and paper check

No new `sorry`, axiom, `native_decide`, cited statement, admission,
structure field or mathematical hypothesis. The new declarations do not
invoke Heegaard existence. The inherited relative Heegaard existence
admission and Detection's joint-existence admission remain.
`External/DiffTopKnotBar.lean`, including
`exists_relativeHeegaardSplitting`, is byte-for-byte identical to #2130.
`Main.lean`, `PLAN.md` and all pre-existing Lean modules are unchanged.
No dependency or upstream Lean/Lake change.

No false assertion or new omitted paper step was established at X
1445–1451, 1456–1461, 3421–3425 or 3532–3541. The missing maps and splitting
are unfinished formal constructions, not a proved paper error. The
independent framed surgery-ribbon qualification in PI-040 at X 976–978
and 1445–1455 remains open; the paper-issues ledger is unchanged.

## Validation

Baseline full local build and lint passed, regenerating CILint immediately
before each. After the last Lean edit, CILint was regenerated immediately
before full local `nice -n 10 lake build` (34,935 jobs), which passed
without warnings, and again immediately before full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. The new module
occurs in the generated imports. The new Lean module has 482 lines.
Focused elaboration, protected-file comparisons against #2163 and #2130,
local note links and `git diff --check` passed. All 24 new public
declarations have kernel axioms exactly `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx` dependency.
Candidate filenames were checked against main and all 45 locally fetched
open C7 references before publication. Shared packages only, sequential
Lake processes within the disk, available-memory and load limits.
The Lean skill was read from `/home/kim/.claude/skills/lean/SKILL.md`.
No GitHub comments. The worktree's own build output is removed after the
final push.
