# C7 complete exterior-compatible splitting

Worker p149-c7-splitting-full, based on draft
[#2253](https://github.com/kim-em/exotic-s4/pull/2253),
commit `e42364d7306a7ffa9c7318801991148b21eb94e8`.
The new draft targets main; #2253 and its prerequisites must merge first.
Keep draft with auto-merge disabled. No GitHub comments.

The task is X 1445–1451 and 1456–1461: smooth the actual modified splitting
surface, construct its complete positive and negative disk systems and
compression homeomorphisms, retain the exterior structure during stabilization,
and replace the obsolete whole-bar constructor in #2149. The cuffs and pants
belong to p148 and are excluded.

The inherited one-handle attachment is topological. The negative product is
constructed from a topological compression homeomorphism. Its upper disks are
smooth in their original surface coordinates, but this does not prove
smoothness of the product near those disks. The planar annulus comparison and
Alexander isotopy used in the thinner handle are also only topological.
A change of atlas on the bar cannot establish smoothness in the fixed bar atlas.

The first construction will retain the old smooth co-core neighborhoods in the
actual bar atlas. This uses the existing local diffeomorphism from the unglued
open exterior, restricted around the entire closed co-core thickenings. It
introduces no smoothness assumption on the negative compression homeomorphism.
The new boundary and the added co-core still require a separate construction.

Baseline verification: full local `nice -n 10 lake build` (34,993 jobs) and
`nice -n 10 lake lint` passed, regenerating `ExoticS4/CILint.lean` immediately
before each. Candidate own filenames were checked against main and all 90 open
PR heads. `Main.lean`, `PLAN.md` and `exists_relativeHeegaardSplitting` are
unchanged. No new cited statement, `sorry`, axiom or `native_decide` is added.

Paper check: no new discrepancy established at X 1445–1451 or 1456–1461.
The compatible choice is stated in the paper. The missing Lean construction
is not evidence of a gap in that argument.
