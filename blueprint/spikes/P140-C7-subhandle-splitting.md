# C7 connecting sub-handle and exterior-compatible splitting

Worker `p140-c7-subhandle-splitting`, stacked on
[#2222](https://github.com/kim-em/exotic-s4/pull/2222) at `d39bbeb95`.
Target upstream main; #2222 and its prerequisites must merge first.
Keep draft and auto-merge disabled. The planar cuffs belong to p136.

The construction starts with the actual selected inner-foot disks and
whole complementary annuli of #2222 (X 1445–1451). Next, glue each disk
and its annulus to give a homeomorphism of the whole cross-section.
Normalize its outer boundary before using Alexander isotopy to connect
the end cross-sections. A disk parametrization can change under this
normalization: exact gluing to the selected negative products must account
for that change. No orientation agreement of two independently selected
disk parametrizations is assumed.

The remaining targets are the connecting sub-handle and its entire
annulus-product complement, the smooth surface and co-core neighborhoods,
the complete disk systems with incidence, compatible stabilization in the
exterior (X 1456–1461), and the adapter into #2149. The old positive
co-core annuli need an incidence argument after the upper attachment disks
are removed. Fixing the old positive handlebody alone does not prove it.

No new sorry, axiom, cited statement or geometric existence hypothesis is
authorized. `Main.lean`, `PLAN.md` and `External/DiffTopKnotBar.lean` remain
unchanged. In particular the exterior existence theorem remains exactly
as in #2130. No new paper discrepancy has been established.

Baseline validation: regenerated `ExoticS4/CILint.lean` immediately before
the full local `nice -n 10 lake build` (34,981 jobs), which passed, and
again before full local `nice -n 10 lake lint`, which passed. Final
validation will be repeated after the Lean changes. Candidate filenames
were checked against main and all 72 open PR heads.
