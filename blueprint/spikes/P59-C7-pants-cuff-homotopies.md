# C7 boundary pants and oriented cuff homotopies

Worker: p59-c7-pants-cuff-homotopies. Base:
[#2098](https://github.com/kim-em/exotic-s4/pull/2098), commit
`2e6d3e33c127aacbf83cc29b747d9e623cfa039b`.
This continuation stays draft, stacked on #2098, with auto-merge disabled.

The tasks, in order, are the full marked pants on the chosen solid boundary,
the homotopies of its actual oriented cuffs giving the ordered difference
words, and the two actual framed surgery ribbons. The final audit records
what remains before constructing the knot-bar part of `ReducedDetectionPin`.
Decision 11 retains #2072's interface and is neither proved nor admitted.
No completion of these tasks is asserted by this initial claim.

The unmodified base passed full local `nice -n 10 lake build` and
`nice -n 10 lake lint`. `ExoticS4/CILint.lean` was regenerated immediately
before each command. Final changes require both checks again.
