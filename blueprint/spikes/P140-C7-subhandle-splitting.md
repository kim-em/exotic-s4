# C7 connecting sub-handle and exterior-compatible splitting

Worker `p140-c7-subhandle-splitting`, draft
[#2231](https://github.com/kim-em/exotic-s4/pull/2231), stacked on
[#2222](https://github.com/kim-em/exotic-s4/pull/2222) at `d39bbeb95`.
Target upstream main; #2222 and its prerequisites must merge first.
Keep draft and auto-merge disabled. The planar cuffs belong to p136.

## Constructed thinner handle

`PlanarDiskAnnulusGluing.lean` proves a homeomorphism between two spaces
covered by closed embedded pieces whose parametrizations have exactly the
same identifications on their intersections. The forward and inverse maps
are both glued continuous maps. It also proves the exact overlap of a
planar embedded disk and its complementary annulus, and chooses the
annulus with both its prescribed inner boundary parametrization and its
entire outer frontier retained (X 1445–1451).

`SatelliteHeegaardSubhandle.lean` applies this to the actual original
square handle feet. Write `d_i` for the selected inner disk and `a_i` for
the entire complementary annulus, with `a_i(u,1)=d_i(u)` on the parameter
circle. The two outer circle maps `a_i(-,0)` are homeomorphisms onto the
same square frontier. Their comparison gives a circle homeomorphism `b`.
Its radial extension `R_b` over the parameter disk matches the inner
circle change. The two piece maps therefore glue to a whole-square
homeomorphism `F` satisfying

```
F(d_0(z)) = d_1(R_b(z))
F(a_0(u,r)) = a_1(b(u),r).
```

In particular `F` fixes the square frontier pointwise. No orientation
agreement of independently selected disk parametrizations is assumed.
The chosen annuli have the same complete complementary sets as #2222;
they retain both endpoint properties in the choice used here.

The proved Alexander isotopy, transported through a disk homeomorphism
of the square, interpolates from the identity to `F` relative to the
whole original frontier. Its total homeomorphism constructs simultaneously

```
T(z,t) = (t, Phi_t(d_0(z)))
A((u,r),t) = (t, Phi_t(a_0(u,r))).
```

Both are closed embeddings. Their images cover the entire original
handle and their intersection is exactly the whole lateral cylinder
`T(boundaryDisk(u),t)=A((u,1),t)`. The annulus product is exactly the
complement of the fibrewise open disk tube; it is not a smaller selected
neighborhood. Its outer boundary is the unchanged original lateral
boundary at every time. Every whole disk cross-section of `T` lies
strictly inside the original square, including its boundary circle.

Affine interval coordinates put these maps into the actual original
band block and then the actual bar. `subhandleAnnulusProductHomeomorph`
is a homeomorphism from the **whole** annulus product onto exactly the
original actual handle minus the fibrewise open thinner tube. The entire
tube misses the intrinsic bar boundary. The tube meets the cut complement
exactly in its two feet, while the annulus product meets it only in its
two end annuli.

The originally selected negative products are reparametrized by the
identity at the first end and `R_b` at the second. Their images remain
unchanged; both whole products remain closed embedded and disjoint, and
avoid all old negative co-core neighborhoods. Both disk faces of the
actual thinner tube glue pointwise to these products. The inner boundary
of the full annulus product joins the same negative products at both
ends. Their upper faces remain the same original selected smooth disks
on `Sigma_K`, with the parameter change displayed explicitly. The
original exterior splitting `S` is never replaced.

## Remaining construction

This is a topological construction. No smoothness of the Alexander
isotopy, radial disk comparison, global collar absorption, or boundary
isotopy is asserted. A homeomorphism of the square supplied by the planar
annulus theorem does not supply smooth ambient coordinates along the new
surface or the new co-core. The next construction must supply a smooth
surface embedding and smooth co-core neighborhoods in the existing bar
smooth structure, while retaining the original exterior data. Merely
transporting a smooth atlas through an arbitrary homeomorphism would not
prove those embeddings are smooth in that structure. The available
`Movie.exists_relativeSmoothApproximation` takes a `C^N` map, and its
`N=1` form controls derivatives; this topological tube supplies no such
input. `SmoothTriangulation.Approximation` also starts with `C¹` data.
The locally flat smooth-embedding theorems establish the direction from
smooth embeddings to local flatness, not a relative smoothing of this
attached surface. The explicit corner-rounding results likewise do not
turn an arbitrary square homeomorphism into smooth surface coordinates.
No additional smoothing hypothesis or admission has been introduced.

The complete genus-`h+1` `BarHeegaardSplitting` is not yet constructed.
The old `h` positive co-cores need incidence with the new surface after
the selected upper disks are removed, or a constructed compatible
adjustment. The selected upper disks were chosen away from the old
negative co-cores only; an open fixed neighborhood of the old positive
handlebody does not by itself prove this incidence. The `h+1` positive
and `h-1` negative systems, both complete compression homeomorphisms,
frontier and nonseparating-boundary conditions still need construction.
Stabilization retaining `Sigma_K` and Section 6.4 data (X 1456–1461,
3421–3425, 3532–3541) also remains.

In #2149, `ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants`
already accepts independently supplied initial splittings. The remaining
adapter must feed the new exterior-compatible splitting, together with
its compatible stabilization, to that theorem. Its
`nonempty_of_planarPants` wrapper still uses #2045's
`exists_initialKnotBarSplittings`; this PR does not replace that constructor
with an assumed new splitting or modify the planar-cuff worker's files.

No new sorry, axiom, native_decide, cited statement, geometric existence
hypothesis, structure field, dependency change, or upstream Lean/Lake
patch is introduced. `Main.lean` and `PLAN.md` are unchanged. All of
`External/DiffTopKnotBar.lean`, including
`exists_relativeHeegaardSplitting`, is identical to #2130. The inherited
exterior Heegaard-existence and Detection admissions remain.

## Paper check and validation

No new false assertion or discrepancy established at X 1445–1451,
1456–1461, 3421–3425 or 3532–3541. The thinner handle is constructed;
the remaining smooth splitting is a formalization obligation. PI-040's
separate surgery-ribbon qualification remains unchanged.

After the last Lean edit, regenerated `ExoticS4/CILint.lean` immediately
before full local `nice -n 10 lake build` (34,985 jobs), which passed
without warnings, and again immediately before full local `nice -n 10
lake lint`, which passed. The generated imports contain both new modules.
All 70 new public declarations were checked with `#print axioms`: only
`propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`. Baseline
full build and lint also passed. The environment linter found one endpoint
lemma's simplifier priority during validation; the final source uses the
library's `1100` priority convention for Alexander-isotopy endpoints and
both full checks were repeated successfully.

Protected-file byte comparisons, unique paper-issue identifiers and
`git diff --check` passed. Candidate filenames were checked against main
and all 72 open PR heads. The new Lean files have 113 and 739 lines.
Shared prepared packages only, sequential Lake processes within the disk,
available-memory and load limits; no dependency was compiled from source.
Only this worktree's build output is removed after the final push.
