# C3 oriented framed diagram construction

Worker `p112-c3-framed-diagram` claims the continuation of
[#2150](https://github.com/kim-em/exotic-s4/pull/2150), following literal C3
in [the route audit](https://github.com/kim-em/exotic-s4/blob/codex-p80-c3-route-audit-consumers/blueprint/spikes/P80-C3-route-audit.md).
The independent foam relations and rounded Hom comparison in
[#2155](https://github.com/kim-em/exotic-s4/pull/2155) are excluded.

The initial target is the actual immersed-circle diagram: isolate its two
branches at every physical crossing, preserve the original positive circle
orientations, derive the mirrored crossing signs, and compare the transported
normal framing with blackboard framing. No realization predicate or movie
existence is assumed. The required spherical movie coverage, completeness,
signed presentation laws, matching rounding and coherent split presentations
remain subsequent constructions. The literal C3 admission is unchanged.

Baseline full local `lake build` and `lake lint` passed, regenerating
`ExoticS4/CILint.lean` immediately before each. Final verification is pending.
