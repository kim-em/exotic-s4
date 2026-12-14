# C7 upper-page access paths and smooth pants

Worker `p145-c7-upper-page-pants`, stacked on
[#2235](https://github.com/kim-em/exotic-s4/pull/2235) at
`46292b2c575dbc4a5bf33aca634af6be64413339`. Target upstream main;
keep draft and auto-merge disabled. The prerequisite C7 stack must merge
first. The Heegaard splitting in [#2242](https://github.com/kim-em/exotic-s4/pull/2242)
belongs to p144 and is excluded.

The task is the upper-page access calculation for X 1489–1496, then the
simultaneous smooth cuff annuli and complementary pants with the original
boundary parameters. These are the source inputs of
[#2149](https://github.com/kim-em/exotic-s4/pull/2149); its unconditional
items 6–7 depend on their completion.

Initial audit: planar complex conjugation exchanges the half-planes but
also moves the solid basepoint and reverses the angular wall turns. A
contraction in the reflected central region must retain that basepoint
and the induced generator comparison. It cannot silently identify the
reflected disk-dual basis with the original one. P141's actual upper
semicircle through `12+3i` is outside the original planar core.

Baseline full local `nice -n 10 lake build` (35,527 jobs) and
`nice -n 10 lake lint` passed, with `ExoticS4/CILint.lean` regenerated
immediately before each command. Final validation and exact remaining
obligations will be recorded before the final push.

No new admission, axiom or cited statement is permitted. `Main.lean` and
`PLAN.md` remain unchanged. No paper discrepancy is established by this
initial implementation audit.
