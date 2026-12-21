# C7 splitting using inner disks of the boundary handle

Worker `p137-c7-splitting-from-inner-disks`, draft
[#2222](https://github.com/kim-em/exotic-s4/pull/2222). Stacked on
[#2217](https://github.com/kim-em/exotic-s4/pull/2217) at `6f8b45ea9`.
Target main; keep draft and auto-merge disabled. #2217 and its prerequisites
must merge first. The planar cuffs belong to p136 and are excluded.

## Initial matching audit

Exact matching to the **whole** original feet is unnecessary for X
1445–1451 and 3421–3425. One can attach a smaller one-handle with its
feet equal to the selected inner disks. The remaining annular region of
the original handle belongs to the negative side. Its product
identification supplies the corresponding boundary collar after
compression. The selected upper disks on `Sigma_K` and the old complete
disk systems must be retained.

There is a qualification to the notation `D' × I`: the two selected
inner disks need not be the same subset in the original cross-section
coordinates. Thus strict containment alone does not define a Cartesian
subproduct. A relative disk isotopy in the cross-section, or compatible
annulus and disk homeomorphisms, must construct a tube joining the two
inner disks. Their given disk parametrizations need not agree with the
original whole-foot parametrizations. Reparametrizing a tube end is
allowed, provided its gluing to the selected negative product is proved.
This avoids the previous requirement to enlarge both inner disks to the
whole feet; it does not assume the connecting tube or its annular
complement exists.

The desired eventual splitting has genus `h+1`, `h+1` positive co-cores
(the old `h` plus the new tube co-core) and `h-1` negative co-cores. Only
the surface embedding and co-core neighborhoods require smoothness;
global smoothness of the collar absorption and boundary isotopies is
not asserted. The resulting structure must retain the exterior surface
and disk data used by Section 6.4 before constructing its stabilization
and the adapter to #2149.

## Proved

`SatelliteHeegaardInnerFeet.lean` chooses #2217's proved boundary
isotopy and takes the inverse of each actual foot embedding on the
transported selected disk. This defines a closed embedded disk
`innerFoot i : closedBall (0 : ℂ) 1 → I × I` in the **original** square
cross-section. The pointwise equation is

`absorbedFootBoundary i (innerFoot i z) = Phi.final (selectedLowerDisk i z)`.

The selected negative product glues to it pointwise in the actual cut
complement:

`surfaceDiskProductAfterBoundaryIsotopy Phi.symm i (z, 0)`
`  = feetInComplement (i, innerFoot i z)`.

The original product is used, not an arbitrary boundary rectangle.
#2202's theorems retain its original smooth upper disk pointwise, its
closed embedding, disjointness from the other product, avoidance of
all old negative co-core neighborhoods, and an open fixed neighborhood
of the entire old positive handlebody and old negative co-cores.

`PlanarNestedDisks.lean` proves that the boundary of a planar embedded
closed disk parametrizes its whole frontier, using invariance of
interior and frontier under homeomorphisms of equal-dimensional
manifolds. That frontier is a Jordan curve; its filled hull is exactly
the original disk. The proved planar annulus theorem consequently gives
the **whole** complement of the disk's interior in a compact Jordan
domain as a closed annulus. Reparametrizing its circle coordinate makes
the inner boundary agree pointwise with the given disk-boundary map.
This step uses proved TauCeti results, without a cited statement or
admission.

`SatelliteHeegaardInnerAnnuli.lean` applies these results to the actual
square feet. Invariance of interior between the square and the actual
torus foot proves that the whole selected inner disk lies in the open
square: both original square parameters are strictly between zero and
one, including on the selected disk's boundary. Each complete square
minus the inner disk's interior is homeomorphic to `sphere (0 : ℂ) 1 × I`.
The two end circles in plane coordinates are exactly the original
square frontier and the inner disk frontier. A parametrization is chosen
with pointwise agreement on the selected disk boundary. It gives a
closed embedded annulus in the original square and in the actual foot
of the cut complement. The two actual annuli are disjoint, and each
inner boundary glues exactly to the selected negative product's lower
boundary circle. No whole-foot matching isotopy is constructed or needed
for these results.

## Remaining and construction constraints

The connecting thinner sub-handle has **not** been constructed. The two
end annuli do not by themselves give an annulus times an interval in
the three-dimensional handle. One next route is to glue each selected
inner disk and its annulus into a homeomorphism of the whole square,
normalize the outer boundary using radial extension, and use Alexander
isotopy relative to that boundary. A level-preserving homeomorphism of
the original handle would then exhibit the desired sub-handle and its
whole annulus-product complement. This is a construction target, not an
assumption or a theorem of this PR. The library's annulus theorem and
radial extension are proved; the relative gluing and interpolation have
not been assembled here.

After that, the smooth attached surface and new positive co-core
neighborhood, both complete compression homeomorphisms, and all splitting
incidence, frontier and nonseparating-boundary conditions remain. The
current selected upper disks were chosen away from old **negative**
co-core neighborhoods only (`exists_uncutSurfaceCoordinates` in
`RelativeHeegaardAttachmentDisks.lean`). The open fixed-neighborhood
statement for the old positive handlebody does not by itself prove
that its old positive co-core annuli still lie on the **new** surface
after the attaching disks are removed. Retaining the specified old
positive disk system requires this incidence argument; alternatively a
compatible adjustment of that system must be constructed. No avoidance
of the positive co-core annuli is assumed here.

No genus-`h+1` `BarHeegaardSplitting`, compatible stabilization supported
in `E(K)` (X 1456–1461), or adapter into #2149 replacing #2045 is claimed.
The original `Sigma_K` and its Section 6.4 data are retained throughout
the proved constructions. The existing exterior Heegaard-existence and
Detection joint-existence admissions remain. No new `sorry`, axiom,
`native_decide`, cited statement, dependency change, structure field or
geometric existence hypothesis is introduced. All of
`External/DiffTopKnotBar.lean`, including
`exists_relativeHeegaardSplitting`, is byte-for-byte identical to #2130;
`Main.lean` and `PLAN.md` are unchanged.

## Paper check

No false assertion or new paper discrepancy has been established at X
1445–1451, 1456–1461, 3421–3425 or 3532–3541. The smaller-handle
construction is a formalization obligation. PI-040's separate
surgery-ribbon qualification remains unchanged.

## Validation

After the final Lean edit, regenerated `ExoticS4/CILint.lean` immediately
before full local `nice -n 10 lake build` (34,981 jobs), which passed
without warnings, and again immediately before full local
`nice -n 10 lake lint`, which passed for `ExoticS4.CILint`. All three
new modules are in the generated import list. All 37 new public
declarations were checked with `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound`; no `sorryAx`. Protected-file byte
comparisons, unique paper-issue identifiers and `git diff --check` passed.
Candidate filenames were checked against main and all 70 open PR heads,
including fork heads fetched by PR ref.

Shared prepared packages only, within the disk, available-memory and
load limits; no dependency was compiled from source. Resource exception:
an initial axiom audit briefly overlapped a lint run before its exit was
confirmed. Final build, lint and kernel audit ran sequentially. Only this
worktree's build output is removed after the final push.
