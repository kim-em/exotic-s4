# C3 checkerboard realization

Worker `p121-c3-checkerboard-realization`, continuing merged
[#2172](https://github.com/kim-em/exotic-s4/pull/2172) on main `519a8ccaca`.
The task is literal C3, ordered as in
[#2122](https://github.com/kim-em/exotic-s4/pull/2122).

The first construction connects the integral index of the actual projected
link to the winding-number jump at each regular arc. The cached Tau Ceti
normal-jump theorem allows self-crossings elsewhere on the same component.
The proof must exclude all other components and retain the positive circle
parameter, including at its principal-argument cut. No global algebraic
diagram or signed spherical movie is assumed. Worker p117 owns embedded
fillings; this work is confined to `Lib/Movie` and supporting notes.

Baseline validation: regenerated `ExoticS4/CILint.lean` immediately before
full local `nice -n 10 lake build` (35,821 jobs), which passed, and again
immediately before full local `nice -n 10 lake lint`, which passed.
Final verification will be repeated after the last Lean edit.
