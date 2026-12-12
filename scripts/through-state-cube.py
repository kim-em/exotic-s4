#!/usr/bin/env python3
"""The circles of the 256 states of the stack of gamma_(1,2) on gamma_(-1,2).

Prints the table transcribed in `ExoticS4/Paper/Heart/ThroughStateCube.lean` (Lemma X:11.4 on
an example, X 6969-7053). The vertex `v < 256` is the state that is switched at the crossing
`c` exactly when `v.testBit c`; the state `0` is the all-through state, four parallel copies
of `c_C`. A circle is coded by its type: 0 contractible; 1, 2, 3, 4 peripheral at `z, y, p, q`;
5, 6, 7, 8 essential of slope `(0,1) = c_C`, `(1,0) = c_B`, `(1,1)`, `(-1,1)`.

The second output is the annulus spanned by the surgery chord of each crossing: the chord of
`c` spans the annulus between the through circles `i` and `i + 1` (counted from the side of
the puncture `z`) when the switch at `c` alone merges them into a contractible circle, and
two such chords span the same annulus when switching both leaves two through circles.

Needs numpy: `uv run --no-project --with numpy python3 scripts/through-state-cube.py`.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from four_holed_surfaces import Cube  # noqa: E402

CODE = {("O",): 0, ("per", "z"): 1, ("per", "y"): 2, ("per", "p"): 3, ("per", "q"): 4,
        ("ess", (0, 1)): 5, ("ess", (1, 0)): 6, ("ess", (1, 1)): 7, ("ess", (-1, 1)): 8}

Q = Cube([((1, 2), 1), ((-1, 2), 1)])
assert Q.n == 8


def types(v):
    st = tuple((v >> c) & 1 for c in range(8))
    ess, con = Q.state(st)
    return sorted(CODE[c.typ] for c in ess + con)


def through(v):
    """The through circles (as sets of half edges of the state 0) that survive in v."""
    st = tuple((v >> c) & 1 for c in range(8))
    return [c.hes for c in Q.state(st)[0] if c.typ == ("ess", (0, 1))]


assert types(0) == [5, 5, 5, 5]
order = [c.hes for c in Q.state((0,) * 8)[0]]  # the standard order, from the side of z
annulus = []
for c in range(8):
    t = types(1 << c)
    if 0 not in t:
        annulus.append(None)
        continue
    left = [i for i, hes in enumerate(order) if hes not in through(1 << c)]
    assert len(left) == 2 and left[1] == left[0] + 1
    annulus.append(left[0])
for c in range(8):
    for e in range(c):
        if annulus[c] is not None and annulus[e] is not None:
            same = types((1 << c) | (1 << e)) == [0, 0, 5, 5]
            assert same == (annulus[c] == annulus[e])

rows = [types(v) for v in range(256)]
print("def table : Array (List ℕ) := #[")
for i in range(0, 256, 4):
    print("  " + ", ".join(str(r) for r in rows[i:i + 4]) + ("," if i < 252 else ""))
print("]")
print("def annulus : List (Option ℕ) := [" + ", ".join(
    "none" if a is None else f"some {a}" for a in annulus) + "]")
