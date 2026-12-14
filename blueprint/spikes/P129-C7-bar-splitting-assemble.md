# C7 boundary-handle attachment retaining the exterior splitting

Worker `p129-c7-bar-splitting-assemble`, draft
[#2202](https://github.com/kim-em/exotic-s4/pull/2202), stacked on
[#2192](https://github.com/kim-em/exotic-s4/pull/2192) at `5463ac1e2`.
The PR targets main, remains draft and has auto-merge disabled.
All prerequisites of #2192 must merge first. No GitHub comments.

Retain #2148's selected smooth upper disks and their negative products.
The intended choice is to match the actual transported feet to their
selected lower disks, rather than replace these products by arbitrary
rectangles on the boundary torus. The latter choice does not prove that
the upper disks lie on the original smooth `Sigma_K`.

## Proved

[`SatelliteBoundaryIsotopyExtension.lean`](../../ExoticS4/Paper/Manifold/SatelliteBoundaryIsotopyExtension.lean)
extends **any given** topological ambient isotopy `Phi` of the original
boundary torus through the actual physical exterior collar. At normalized
depth `t`, set `rho(t) = clamp(1-t, 0, 1)`. At isotopy time `s` the local
map is

`(q,t) -> (Phi(s*rho(t),q),t)`.

The inverse uses the inverse slice of `Phi` at exactly the same time.
Thus the level-preserving total map is a homeomorphism. The entire
isotopy extends by the identity beyond the compact collar of depth one.
Its boundary action is `Phi` at every time, and its depth coordinate is
unchanged. This is a proved construction, without an external admission
or a smoothness assumption on `Phi`.

[`SatelliteHeegaardFootMatching.lean`](../../ExoticS4/Paper/Manifold/SatelliteHeegaardFootMatching.lean)
chooses a sufficiently small physical collar after the exterior splitting
`S` has been fixed. Its whole closed depth-one collar avoids
`S.positive union S.negativeDisks.neighborhoods`. The extended ambient
isotopy fixes an open neighborhood of these sets at **every time**.
It therefore preserves the original smooth surface `Sigma_K`, every
positive co-core neighborhood and every negative co-core neighborhood.
No global smoothness of this topological ambient isotopy is asserted.

Write `H` for #2192's relative absorption and `F` for the final exterior
homeomorphism just constructed. The composed homeomorphism `F o H`
retains the original exterior inclusion on an open neighborhood of the
same old data. Its action on the actual parametrized feet is exactly

`(F o H)(feetInComplement(i,q))`
`  = knotBoundary(Phi.final(absorbedFootBoundary(i,q)))`.

The selected products are transported by `(F o H).symm`. They are closed
embedded, pairwise disjoint, avoid every old closed negative co-core
neighborhood, and have the original smooth upper disks pointwise. No new
selection of upper disks is made. Their lower-end matching condition is
proved equivalent to the explicit equation on the original torus

`Phi.final(absorbedFootBoundary(i,q))`
`  = boundaryTorus.symm(surfaceDiskBoundary(i,z))`.

This equivalence is pointwise, so an eventual square-to-disk
parametrization can be inserted for `z` with its orientation chosen as
part of the boundary matching. It does not assert that such a matching
ambient isotopy has been constructed.

## First remaining construction

Construct one torus ambient isotopy matching both complete actual foot
disks, including their boundary circles, to the selected lower disks,
with compatible parametrizations. Matching their centers alone would
not suffice. The selected lower disks have topological parametrizations
from complete negative compression; the smooth disc theorem cannot be
applied to them without further work. The proved planar annulus theorem
is available in TauCeti, but it has not been used to construct this
simultaneous parametrized disk matching. No matching isotopy is added as
a hypothesis to an existence theorem or a new structure.

The supported extension of that eventual isotopy is now constructed.
After matching, one still needs the attached smooth surface and new
positive co-core, complete positive and negative disk systems of sizes
`h+1` and `h-1`, and their complete-compression homeomorphisms. Retaining
`Sigma_K` for Section 6.4 remains essential. Compatible stabilization in
the exterior (X 1456–1461) and the adapter into #2149 in place of #2045's
whole-bar constructor also remain. No complete `BarHeegaardSplitting`
or unconditional C7 input is claimed.

## Assumptions and paper check

`exists_relativeHeegaardSplitting` remains exactly as in #2130.
`Main.lean` and `PLAN.md` remain unchanged. No new admission, axiom,
cited statement or geometric existence hypothesis is introduced.
The inherited relative Heegaard existence and Detection joint-existence
admissions remain. The independent planar cuffs belong to p125 and are
excluded.

Paper passages: X 1445–1451, 1456–1461, 3421–3425, 3532–3541.
No new paper discrepancy has been established. The paper explicitly
requires the compatible exterior-first choice; the unconstructed maps
above are formalization obligations. PI-040's separate surgery-ribbon
qualification remains unchanged, and no paper-issue row is added.

## Validation

Before opening the draft, full local `lake build` (34,949 jobs) and
`lake lint` passed. The generated lint imports were regenerated
immediately before each check. Candidate filenames were checked against
main and all 70 open PR heads.

After the final Lean edit, the full local `nice -n 10 lake build` passed
(34,955 jobs, no warnings), and full local `nice -n 10 lake lint` passed.
CILint was regenerated immediately before each command and includes
both new modules. All 26 new public declarations were audited with
`#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`,
with no `sorryAx`. Focused elaboration, protected-file byte comparisons,
paper-issue identifier uniqueness and `git diff --check` passed.
Both new Lean files are below 250 lines. Shared packages only, one Lake
process at a time within disk, memory and load limits; no dependency
was compiled from source. Only this worktree's build output is removed
after the final push.
