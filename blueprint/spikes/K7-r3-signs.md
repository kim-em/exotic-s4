# K.7 RIII signs in the raw smoothing coordinates

MWW Proposition 3.13 (lines 686–694) compares twelve eligible pairs of physical resolutions
in equations (3.3) and (3.4) (lines 624–667). The corresponding raw shaded matrices in
`R3EqualGrade.lean` require a signed dictionary. An exact specialization shows a discrepancy
for **every filtered representative** satisfying the paper's parallel normalization
(lines 612–621) in these raw coordinates.

Use `r(false) = 2`, `r(true) = 2i` and the all-false boundary colouring. A state is written
in physical turnback bits in the order of the signed Lean cube. Split the `101` circle into
its shifts `+1` and `−1` using the actual cup, cap, dotted cup and dotted cap in
`ThreeSignedDelooping.lean`. In the block at this boundary colouring, a saddle in crossing
`j` has weight `2(-1)^e`, where `e` counts the preceding turnbacks. The cap and cup on the
admissible false circle colour contribute `1/2` and the dotted versions contribute `1`.
For an entry between the resulting matching objects, the target minus source shift must
lie in `3 - c + 2ℕ`, where `c` is the relative matching permutation's cycle count
(`MatchingSpanning.lean`, F lines 1196–1211). A map also has homological degree zero and
cannot decrease MWW external degree. These are necessary linear conditions plus the
ordinary matrix chain equation. Neither a specific RIII reduction nor a homotopy
classification is needed.

| Front and back signs on `212` | `011 → 110` cylinder | `101 → 101`, low to high |
| --- | --- | --- |
| `+++` and `--+` | `+1`, `−1` | `−4`, `+4` |
| `++-` and `---` | `−1`, `+1` | `+4`, `−4` |

Run `python3 scripts/check-sweep-r3-signs.py` to verify the forced values by exact rational
row reduction. Every map in the check has coefficient `+1` at `000 → 000`. The circle
inclusion and projection use identical matrices for corresponding front and back webs.
Their quantum shifts differ, so equality of the unsplit raw matrices would imply equality
of the displayed low-to-high coefficients.

The same conditions are consistent on all twelve eligible pairs at this boundary colouring
after applying the endpoint phase `(-1)^(a₁ + b₂)` to the back entry, where `a₁` is the
first external bit of the `212` state and `b₂` is the first external bit of the `121` state.
This phase gives `+1` at the parallel state and `−1` at both discrepancies. The signed
oriented-to-shaded dictionary and its compatibility with the RII palindrome signs
(MWW lines 576–601 and 723–736) still need proof. The calculation concerns the unmodified
Lean coordinates. A discrepancy in MWW's oriented convention would require that dictionary.

F lines 1756–1762 compare a fixed-link normal-frame rotation using unframed movies with
boundary framing shifts. The meridional pole-track argument of MWW Definition 4.10 and
Lemma 4.11 uses the fixed spherical framing. The GM.4 handoff keeps the geometric
comparison of the actual collar reading to the signed sweep loop explicit, including the
framing normalization.
