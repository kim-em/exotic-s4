# P111: opposite sides in the planar boundary

Worker `p111-c7-planar-pants-opposite-sides`. Based on draft
[#2156](https://github.com/kim-em/exotic-s4/pull/2156) at `020cf649ee`.
Keep DRAFT and auto-merge disabled. No GitHub comments.

This work claims the simultaneous planar boundary cuffs, their difference
classes and their smooth complementary pants requested after P108.
The initial full local build and lint passed. The geometric construction is
in progress; no unconditional C7 result is asserted.

The suggested genus-two construction cuts only the two inner wall circles.
The outer wall remains, joining the upper and lower faces. P108's cut along
*all* wall circles has two components and does not describe this new cut.
The same-orientation obstruction does not exclude the opposite-side proposal.
The new work will first check this distinction on the actual smooth boundary.

The source inputs of #2149 remain explicit until the simultaneous construction
is proved. The whole-bar splitting work of p110 is independent. No new
admission is authorized; `Main.lean` and `PLAN.md` must remain unchanged.
