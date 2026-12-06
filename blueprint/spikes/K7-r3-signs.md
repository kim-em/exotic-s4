# K.7 RIII signs in the raw smoothing coordinates

MWW Proposition 3.13 (lines 686–694) compares twelve eligible pairs of physical resolutions
in equations (3.3) and (3.4) (lines 624–667). The corresponding raw shaded matrices in
`R3EqualGrade.lean` require a signed dictionary. An exact specialization shows a discrepancy
for **every filtered representative** satisfying the paper's parallel normalization
(lines 612–621) in these raw coordinates.

A state is written in physical turnback bits in the order of the signed Lean cube.
Split the `101` circle into its shifts `+1` and `−1` using the actual cup, cap, dotted
cup and dotted cap in `ThreeSignedDelooping.lean`. A saddle in crossing `j` on an
admissible colouring has weight `(-1)^e r(colour)`, where `e` counts the preceding
turnbacks. The bare cap and cup have weight `1/r(colour)` on the circle and their
dotted versions have weight `r(colour)/2`.

The matching span from `MatchingSpanning.lean` and `MatchingFibre.lean`
(F lines 1196–1211) uses `Θ λ` times dot monomials. A coefficient has quantum
degree `3 - c + 2d`, where `c` is the relative matching permutation's cycle count
and `d` is the number of dots. Degree-zero chain maps match the original quantum
shifts, since these are the cohomological degrees before splitting. Only the
circle shifts alter the difference, so matching coefficients need at most one
dot. The calculation imposes external filtration support and the chain equation
on every boundary colouring. Neither a specific RIII reduction nor a homotopy
classification is needed.

| Front and back signs on `212` | `011 → 110` cylinder | `101 → 101`, low to high |
| --- | --- | --- |
| `+++` and `--+` | `+1`, `−1` | `−4`, `+4` |
| `++-` and `---` | `−1`, `+1` | `+4`, `−4` |

The displayed values use `r(false) = 2`, `r(true) = 2i` and the all-false boundary
colouring. Every map in the check has coefficient `+1` at `000 → 000`. The circle
inclusion and projection use identical matrices for corresponding front and back webs,
so equality of the unsplit raw matrices would imply equality of the displayed
low-to-high coefficients.

Run `python3 scripts/check-sweep-r3-signs.py` to verify the forced signed equality
on **all twelve pairs and all boundary colourings**. The endpoint phase on the back
entry is `(-1)^(a₁ + b₂)`, where `a₁` is the first external bit of the `212` state
and `b₂` is the first external bit of the `121` state. Each entry of quantum degree
`q` scales by `r(false)^q`, and both sides of each chain equation have the same
total shift. After dividing by this common unit, all coefficients are polynomials
in `i = r(true)/r(false)` with dyadic rational coefficients. The checker verifies
that every pivot inverse used lies in `ℤ[i,1/2]`, and that all twelve rephased
equations reduce to zero. The relative shifts and the splitting matrices agree on corresponding
equal-grade pairs, so the calculation gives the same equality before splitting.

This is an exact calculation from the cube and matching formulas. The connection
to the Lean chain-map entries has not been formalized. The signed global
orientation dictionary and its compatibility with the RII signs (MWW lines
576–601 and 723–736) still need proof. MWW Proposition 3.13 uses oriented webs.

F lines 1756–1762 compare a fixed-link normal-frame rotation using unframed movies with
boundary framing shifts. The meridional pole-track argument of MWW Definition 4.10 and
Lemma 4.11 uses the fixed spherical framing. The GM.4 handoff keeps the geometric
comparison of the actual collar reading to the signed sweep loop explicit, including the
framing normalization.
