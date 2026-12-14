# C7 torus disk placement and the exterior splitting

Worker `p133-c7-torus-isotopy-splitting`, draft
[#2217](https://github.com/kim-em/exotic-s4/pull/2217), stacked on
[#2202](https://github.com/kim-em/exotic-s4/pull/2202) at `d0f90f97e`.
Target main; keep draft and auto-merge disabled, as requested.
#2202 and its prerequisites must merge first. No GitHub comments.
The independent planar cuffs belong to p130 and are excluded.

## Proved

The new lemmas in `RelativeHeegaardAttachmentDisks.lean` extend each
selected smooth surface disk from radius one to an open disk of radius
two in the same coordinates. Their centers are still `-2` and `2` in
`uncutSurfaceCoordinates`, whose closed radius-four disk was selected in
#2148. Both extended disks avoid every old negative co-core neighborhood;
the two open radius-two disks are disjoint. No old disk, product,
coordinate choice or existence statement is changed.

`SatelliteTorusDiskMatching.lean` proves supported shrinking of a compact
subset of a Euclidean open subset of the torus. A piecewise linear radial
rescaling of the norm shrinks a sufficiently large source ball into a
small target ball. Alexander's formula gives the ambient isotopy

`x -> t * rho(x/t)` for `t > 0`, with identity at `t = 0`.

The displacement bound proves continuity at zero. The motion fixes the
complement of the closed source ball at every time and extends by the
identity to the torus. Two such motions with disjoint Euclidean open
neighborhoods compose without disturbing either resulting disk. The
radial rescaling, Alexander isotopy and extension use proved library
results, with no new cited statement or admission.

`SatelliteHeegaardDiskShrink.lean` applies this construction to #2148's
actual selected lower disks. Compose the enlarged surface disk
coordinates with the topological negative-product boundary map and the
explicit `boundaryTorus.symm` to obtain an open embedding of the plane
into `Circle × Circle`. Openness is proved by invariance of domain;
no smoothness of the lower parametrizations is asserted. The two open
neighborhoods are disjoint and contain the whole original closed lower
disks. Their original parametrizations are used, with coordinate origins
equal to the selected disk centers. Both complete lower disks can be shrunk into independently prescribed neighborhoods
of their centers.

`SatelliteHeegaardDiskPlacement.lean` proves the unconditional placement
step, for any fixed exterior splitting `S`. First, move the two distinct
selected lower disk centers to chosen interior points of the actual
absorbed handle feet, using the proved finite-configuration ambient
isotopy construction on the connected torus. The foot interior points
are given by the square parameters `(sigmoid 0, sigmoid 0)`. Restricting
the actual foot embeddings to strictly interior square parameters gives
open embeddings of the plane into the torus, again by invariance of
domain. After moving the centers, the transported enlarged lower-disk
neighborhoods remain disjoint. Shrinking in these two neighborhoods
places both complete selected lower disks, including all boundary
points, strictly inside their corresponding actual feet:

`Phi.final '' range(selectedLowerDisk i)`
`  subset interior(range(absorbedFootBoundary i))`.

This proves containment of the complete disks, not just their centers.
It does not prove equality with the complete feet.

Finally, use the inverse boundary isotopy in #2202's comparison. The
lower face of the same selected product satisfies the exact formula

`relativeCutComplementHomeomorph(productAfter(Phi.symm)(i,z,0))`
`  = knotBoundary(Phi.final(selectedLowerDisk(i,z)))`.

`exists_selectedProductsLowerFacesInsideFeet` combines strict containment
of both lower faces with the original smooth upper disks pointwise and
an open fixed neighborhood of `S.positive` and all closed old negative
co-core neighborhoods. The selected transported products are closed
embedded and pairwise disjoint and avoid those neighborhoods, by #2202's
existing theorems applied to `Phi.symm`. No replacement of the selected
products or arbitrary new boundary rectangles is made. Global smoothness
of the ambient homeomorphisms is neither required nor asserted.

## Remaining

The immediate remaining step is to carry the nested closed lower disks
onto the entire corresponding closed foot disks by supported isotopies,
with compatible disk parametrizations. The current strict containment
reduces this to two disjoint planar disk problems. The planar annulus
theorem gives homeomorphisms of the regions between Jordan curves, but
the relative closed-disk gluing and its boundary parametrizations have
not been constructed here. Shrinking alone does not prove this equality.
No missing matching isotopy is introduced as an assumption, structure
field or geometric existence hypothesis.

After matching, one still needs the attached smooth surface and new
positive co-core, the positive and negative systems of sizes `h+1` and
`h-1`, both complete-compression homeomorphisms, compatible stabilization
in the exterior (X 1456–1461), and the adapter into #2149 replacing #2045's
whole-bar constructor. No complete `BarHeegaardSplitting` or unconditional
C7 assembly input is claimed.

## Assumptions and paper check

No new `sorry`, axiom, `native_decide`, cited statement, dependency change,
structure field or existence hypothesis. `exists_relativeHeegaardSplitting`
and all of `External/DiffTopKnotBar.lean` remain exactly as in #2130.
`Main.lean` and `PLAN.md` are unchanged. The inherited exterior Heegaard
existence and Detection joint-existence admissions remain.

No false assertion or new discrepancy has been established at X
1445–1451, 1456–1461, 3421–3425 or 3532–3541. The remaining relative
planar disk construction is a formalization obligation. PI-040's separate
surgery-ribbon qualification remains unchanged; no paper-issue row is
added.

## Validation

Baseline full local `nice -n 10 lake build` passed (34,955 jobs) and
`nice -n 10 lake lint` passed. The generated lint imports were regenerated
immediately before each command. Candidate filenames were checked
against main and all 79 open PR heads, including fork heads fetched by
PR ref.

After the final Lean edit, full local `nice -n 10 lake build` passed
(34,973 jobs) without warnings, and full local `nice -n 10 lake lint`
passed for `ExoticS4.CILint`. The import list was regenerated immediately
before each command and includes all three new modules. All 22 new public
declarations were checked with `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`. Protected-file byte
comparisons, paper-issue identifier uniqueness and `git diff --check`
passed. One Lake process at a time, shared packages only, within the
brief's disk, available-memory and load limits. Only this worktree's build
output is removed after the final push.
