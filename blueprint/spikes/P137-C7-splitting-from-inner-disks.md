# C7 splitting using inner disks of the boundary handle

Worker `p137-c7-splitting-from-inner-disks`. Stacked on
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

## Status

This is an incomplete construction. No `BarHeegaardSplitting`,
compatible stabilization, or unconditional assembly is claimed yet.
No new admission or geometric existence hypothesis is permitted.
`exists_relativeHeegaardSplitting` remains exactly as in #2130;
`Main.lean` and `PLAN.md` are unchanged.

## Paper check

No false assertion or new paper discrepancy has been established at X
1445–1451, 1456–1461, 3421–3425 or 3532–3541. The smaller-handle
construction is a formalization obligation. PI-040's separate
surgery-ribbon qualification remains unchanged.
