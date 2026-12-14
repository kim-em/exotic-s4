# C7 exterior-compatible connecting handle and splitting

Worker `p144-c7-splitting-complete`, based on
[#2231](https://github.com/kim-em/exotic-s4/pull/2231) at `45b216fe38`.
Target upstream main; #2231, #2222 and their prerequisites must merge first.
Keep draft and auto-merge disabled. The access words belong to p141.

The task is the smooth exterior-compatible splitting of X 1445–1451,
its stabilization at 1456–1461, and the retained decomposition at
3421–3425 and 3532–3541. The initial audit confirms that #2231 supplies
a topological sub-handle, its whole annulus-product complement and
exact gluings to both negative products. It does not supply smooth
surface or co-core neighborhoods or positive-disk incidence.

The immediate construction joins those three products into one
closed embedded connecting handle with both end disks on the original
`Sigma_K`. Its intersections with the original compression bodies and
co-core neighborhoods will be determined before constructing the
modified surface. No missing smoothness or disk-avoidance conclusion
is assumed. No new cited statement is authorized.

Baseline full local `nice -n 10 lake build` (34,985 jobs) and
`nice -n 10 lake lint` passed, regenerating CILint immediately before
each. Final verification will follow the last source edit.
