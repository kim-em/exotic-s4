# C7 collar absorption and the exterior splitting

Worker `p116-c7-collar-absorption`, stacked on
[#2163](https://github.com/kim-em/exotic-s4/pull/2163) at `b5f28480c1`.
Keep draft and auto-merge disabled. The independent planar-pants construction
belongs to p115 and is excluded.

The requested construction starts with the explicit annulus pushout
`BandDisk.complementAttachmentHomeomorph`. The retained planar product must
be absorbed into the boundary collar of the actual exterior, carrying its
two parametrized feet to the selected lower disks. The resulting complete
bar splitting must retain the original exterior surface and its complete
disk systems. Only the surface embedding and ambient co-core neighborhoods
need smoothness. Stabilization must preserve this data before applying
#2149's supplied-splitting assembly.

No such absorption or complete splitting is asserted by this claim.
`exists_relativeHeegaardSplitting`, `Main.lean` and `PLAN.md` remain unchanged.
No new admission or geometric hypothesis is authorized.

Initial verification: regenerated CILint immediately before full local
`nice -n 10 lake build` and again before full local `nice -n 10 lake lint`;
both passed on the unmodified #2163 base.
