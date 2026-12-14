# C7 boundary-handle attachment retaining the exterior splitting

Worker `p129-c7-bar-splitting-assemble`, stacked on
[#2192](https://github.com/kim-em/exotic-s4/pull/2192) at `5463ac1e2`.
The PR targets main, remains draft and has auto-merge disabled.
All prerequisites of #2192 must merge first. No GitHub comments.

Retain #2148's selected smooth upper disks and their negative products.
The intended choice is to match the actual transported feet to their
selected lower disks, rather than replace these products by arbitrary
rectangles on the boundary torus. The latter choice does not prove that
the upper disks lie on the original smooth `Sigma_K`.

The first construction is the extension of a topological boundary isotopy
through a sufficiently small physical collar, fixing an open neighborhood
of the original positive handlebody and all old negative co-core
neighborhoods. The boundary matching isotopy itself, the attached smooth
surface and complete disk systems, compatible stabilization, and the
adapter into #2149 remain to be constructed. No matching isotopy or
complete splitting is assumed.

`exists_relativeHeegaardSplitting` remains exactly as in #2130.
`Main.lean` and `PLAN.md` remain unchanged. No new admission, axiom,
cited statement or geometric existence hypothesis is introduced.
The independent planar cuffs belong to p125 and are excluded.

Paper passages: X 1445–1451, 1456–1461, 3421–3425, 3532–3541.
No new paper discrepancy has been established.

Before opening the draft, full local `lake build` (34,949 jobs) and
`lake lint` passed. The generated lint imports were regenerated
immediately before each check. Candidate filenames were checked against
main and all 70 open PR heads.
