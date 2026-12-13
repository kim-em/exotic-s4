# C7 pants on the actual planar-solid boundary

Worker: p60-c7-pants-on-actual-boundary. Base: [#2101](https://github.com/kim-em/exotic-s4/pull/2101), commit `d14def966`.
This continuation remains draft, stacked on #2101, with auto-merge disabled.

The authorized construction replaces the separate glued C7 model surface by the actual intrinsic boundary of the chosen planar solid. It must construct the edge cuffs, their complementary pants and their annular parameters on that boundary. Equality of Euler characteristics or an abstract fundamental-group isomorphism does not supply these maps. Surface classification will not be used or admitted.

The work is claimed here before implementation. The unmodified base passed full local `lake build` and `lake lint`, with `ExoticS4/CILint.lean` regenerated immediately before each command. Final validation will be repeated after changes.

The realization interface in `KnotBarPantsRealization.lean` and decision 11 remain unchanged. The latter asks for a smooth handlebody identification F and a basepoint path η satisfying Cη ∘ F_* ∘ β_V = β_T ∘ A. No existence assertion for F is proved or admitted.
