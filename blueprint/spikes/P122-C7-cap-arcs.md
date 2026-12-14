# P122: cap arcs for the direct C7 construction

Worker `p122-c7-cap-arcs`, based on #2174 at `67c0267e3e`.
This is a draft with auto-merge disabled, targeting main. #2174 and its
prerequisites must merge first. No GitHub comments.

The task is the simultaneous cap arcs, smooth wall junctions, full cuffs and
complementary pants for X 1489–1496. The boundary caps have actual heights
`±height g z`, at least one in absolute value; they are not horizontal faces.
The source pants and their solid cuff classes in #2149 remain unconstructed.
The actual bar splitting is separate work by p120. No new admission is permitted.

Baseline full local `lake build` and `lake lint` passed, each immediately
preceded by `python3 scripts/generate-lint-imports.py`. Candidate Lean filenames
were checked against main and the available C7 branch references and open PRs.
Further results and final validation will be recorded here before the final push.
