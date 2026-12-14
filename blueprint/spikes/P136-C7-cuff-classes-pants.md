# C7 continuous cuff classes and source pants

Worker `p136-c7-cuff-classes-pants`, stacked on
[#2204](https://github.com/kim-em/exotic-s4/pull/2204) at `6f11d95a9`.
Target main; keep draft and auto-merge disabled. The prerequisite stack must
merge first. Bar splitting is separate work by p133.

The initial consumer audit checks `DetectionPlanarPants.lean`,
`KnotBarStabilizedModelPants.lean` and `SurfacePantsComplement.lean`.
The last structure requires smooth annular coordinates and smooth inverses,
with the cuff exactly its zero section, in addition to the smooth
complementary pants coordinates. Thus merely embedded continuous cuffs do
not discharge the source input. Homotopy classes can be computed first.

Work in progress: separate the actual full junction helices into angular
turns and vertical paths, then use the existing cap homotopy with both
endpoint paths to compute the complete loop in the solid fundamental
groupoid. Retain the connecting cap path in every conjugation.

No new sorry, axiom, cited statement or source-existence hypothesis.
Main.lean and PLAN.md are unchanged. Baseline full local `lake build` and
`lake lint` passed, each immediately preceded by regeneration of
`ExoticS4/CILint.lean`. No completed source-pants construction or
unconditional item 6–7 is claimed.
