# Exact Hom groups of the weight-one pass from the cut complex

Spike `fable-f1h-cut`, second part (informal run). Sources: X 3921–4046 (Proposition X:7.2
and the cut complex), X 5855–5860 and 5920–5932 (the trace and its coefficient), X
6741–6757 (Theorem X:11.1). Earlier notes:
[X-cut-complex-unit-class](X-cut-complex-unit-class.md) (the cut complex with two feet on
each edge), [X-page-first-extensions](X-page-first-extensions.md) (the first page of the
trace of `W_B`; its Section 4 is corrected here). Scripts: `scripts/cut_complex_arc.py`
(engine), `scripts/check-cut-complex-arc.py`
(`uv run --no-project --with numpy python3 scripts/check-cut-complex-arc.py`, one minute;
`--long` for the cases marked long).

## Verdict

The cut complex of X 4030–4046 is now implemented with the arc algebras `H^n` at the four
edges of the pillowcase and the normalized bar resolution. It computes the Hom complexes
of the page category `D` between a planar multicurve and a stack **exactly**: no planar
functor, no hypothesis (H6), no truncation to internal homological degree zero.

1. **Item 2 of the run (the first page at `μ = γ_(a,1)`) is decided at bar length zero for
   `a = 1, 2` (and for `a = 3` near `h = 0`), and the answer depends on the order of
   stacking.** With
   `L_μ = γ_(a,1) ⊠ P` and `Φ L_μ` the stack of `σL_μ = γ_(a+1,1) ⊠ σP` and
   `z = c_C ⊠ V_q ⊠ V_y`:

   | | `σL_μ` over `z` | `z` over `σL_μ` |
   | --- | --- | --- |
   | `Hom^{δ=0}(L_μ, ΦL_μ)` | `0` | `0` |
   | `Hom^{δ=1}(L_μ, ΦL_μ)` | `0` | one class, bidegree `(0, 1)` (two for `P = yp`) |

   The classes of bidegree `(0, 1)` that the earlier note found on the page of internal
   degree zero, for both orders, are classes of `D` for one order only. For the other
   order they do not survive: that page overcounts, as it did for the unit class `u`.
   The exact ranges computed are in Section 3.
2. **Consequence for `H¹_δ` of the trace.** If the coefficient of the trace is
   `σ(w) ⊗ z` with the first factor uppermost in the convention of the engine, then at the
   labels `μ = γ_(a,1) ⊠ P`, `a ≤ 3`, the first page has nothing of bar length zero in
   `δ ≤ 1` (in the ranges of Section 3). For `a = 1, 2` it also has no chain of bar length one with source `μ` and an
   arrow of bidegree `(0, 1)` (for `a = 2` by Section 4 of the earlier note, for `a = 1`
   because the top layer is then on `c_B` and no pants arrow leaves `γ_(1,1)` for `c_B`).
   If the order is the opposite one, each `(a, P)` contributes one generator
   of `H¹_δ` in bidegree `(0, 1)` (two for `yp`), the same number for `a = 1, 2, 3`. This
   is the shape "free over `k[c_B]` on the pants class of `z`" guessed in the earlier
   note. The action of `c_B` is not computed.
   **Which order X means is not decided here** (Section 5). It is now the first thing to
   settle: one answer makes the row `δ = 1` vanish at these labels.
3. **Proposition X:7.2(2) holds on every pair computed** (Section 2): `Hom^{0,0}` between
   labels with two parallel strands is spanned by the Temperley–Lieb diagrams, there is
   nothing else in `δ = 0`, between labels on different axes only the trivial summands
   map, and all of this is independent of the characteristic (`32003`, `2`, `3`). The
   only dependence on the characteristic found is in `δ = 2`, bidegree `(−2, 4)`.
4. **The forbidden socle classes of the earlier note die.** For `μ = γ_(1,1) ⊠ V_p` the
   peripheral simples `V_y` and `V_y ⊠ V_q ⊠ V_q` of the constant layer have no map of
   `δ ≤ 1` to `ΦL_μ`, in both orders. The top layer has its class of bidegree `(2, −2)`.
5. Nothing here depends on the bars. No statement of X is refuted.

## 1. The engine

`ArcStack(top, bottom)` is `hom_D(w, L)`: `w` the planar multicurve `bottom` on the lower
level of the two vertex balls, `L` the stack `top` (first curve uppermost) on the upper
level, with its cube of resolutions. At an edge `e` the feet are bent onto the cut disk:
the feet of `L` in their order along `e`, then the feet of `w` in the reverse order. For a
state `s` and a crossingless matching `a_e` at each edge, `M_f(s)(a)` is the space of the
unlink made of the strands of the front face and the arcs of the matchings, `M_b(s)(a)`
the same for the back face. A chain is

```
(s;  m_f ∈ M_f(s)(a_0);  at each edge a word a_0, x_1, a_1, …, x_r, a_r;  m_b ∈ M_b(s)(a_r)),
```

with `x_i` a basis vector of `a_{i−1} H a_i` other than an identity. The differential is
the cube differential plus the bar differentials (first letter acts on `m_f`, adjacent
letters multiply, last letter acts on `m_b`), with the signs `(−1)^{|s|}` and
`(−1)^{r_1 + … + r_{e−1}}`. Products and actions are computed by surgeries with
`k[X]/(X²)`. Degrees, for `n` crossings and `N` feet:

```
h = |s| − n/2 − Σ_e r_e,
q = Σ_{face circles} (∓1) + N/2 + Σ_letters (n_e + Σ_{its circles} (∓1)) − (|s| − n/2).
```

**Validation** (checks 1, 2).

- With two feet on every edge the bar resolution gives the groups of the periodic
  resolution of the earlier engine: `hom(1, c_B c_B) = End(c_B) = HH(W)`,
  `hom(γ_(2,1), c_C)`, the cube of `γ_(2,1) ⊗ c_C`; modulo `32003`, `3`, `2`.
- `d² = 0` is asserted on the chains of `hom(γ_(2,1), c_C)`.
- Bending with `H²`: `hom(γ_(3,1), γ_(1,1))` on two levels and the cube of
  `γ_(3,1) ⊗ γ_(1,1)` in both orders have the single class `(0, 2)` in `δ ≤ 2`.
- A stack on the upper level against a full cube, with nested peripheral circles on both
  levels: `hom(c_B ∪ z, (γ_(1,1) ⊗ c_C) ∪ z)` is `(1, −1)`, `3 × (0, 1)` in `δ ≤ 1` on two
  levels (for either nesting of the two circles at `z`) and in the cube of the three
  curves; for the other order of the stack all three are zero.

## 2. Proposition X:7.2(2) on labels with two strands

Cohomology in `δ ≤ 2`, `−2 ≤ h ≤ 0`, apart from the bidegree `(−2, 4)` (check 3; the same
modulo `32003`, `2`, `3`).

| Hom | classes |
| --- | --- |
| `End(c_B c_B)`, `End(z z)` | `2 × (0,0)`, `3 × (0,2)`, `3 × (−1,2)` |
| `hom(c_B c_B, c_C c_C)`, `hom(c_B c_B, γ_(1,1) γ_(1,1))` | `(0,0)`, `2 × (0,2)`, `2 × (−1,2)` |
| `End(c_B ∪ z)`, `End(γ_(1,1) ∪ z)` | `(0,0)`, `2 × (0,2)`, `2 × (−1,2)` |
| `hom(z z y y, c_B c_B)` | `(0,0)`, `4 × (0,2)`, `3 × (−1,2)` |
| `hom(z y, p q)` | `(0,2)` |
| `hom(c_B ∪ z, y)` | `(0,1)`, `2 × (−1,3)` |

Readings, with `c c = S₂(c) ⊕ 1`.

- `End^{0,0}(c c)` is two-dimensional, the Temperley–Lieb algebra `TL₂`:
  scalar endomorphisms of `S₂(c)` and of `1`, no map between them. The three classes of
  bidegree `(−1, 2)` are the jets `1 → S₂`, `S₂ → 1`, `S₂ → S₂` of Lemma X:7.4.
- Between `c_B c_B` and two parallels of a different curve the only class of `δ = 0` is
  the map of the trivial summands. `S₂(c_B)` and `S₂(c_C)` have no Hom of `δ = 0`: this
  is "also across different systems of axes" (X 3951–3952).
- `End(c_B ⊠ V_z)` is scalar in `δ = 0`, and its classes of `δ = 1` are the two jets, one
  on each axis: Proposition X:7.2(3) at this label.
- In bidegree `(−2, 4)` the dimension depends on the characteristic (for `End(c c)` it is
  `0` modulo `32003` and `3`, and `4` modulo `2`). This is in `δ = 2` and is not covered
  by any statement of Proposition X:7.2.

## 3. The diagonal groups of the weight-one pass

`μ = γ_(a,1) ⊠ P`, `ΦL_μ` the stack of `γ_(a+1,1)` and `c_C` with the peripheral circles
`σP`, `q`, `y` (`σ` exchanges `p` and `q`). The cube has `2(a+1)` crossings, the feet are
`4`–`10` on an edge. Cohomology of `hom_D(L_μ, ΦL_μ)` modulo `32003` (check 4; `a = 1`
with `P = p, q` in the short run, the rest with `--long` or by the commands of Section 6).

| `a` | `P` | bidegrees computed | `σL_μ` over `z` | `z` over `σL_μ` |
| --- | --- | --- | --- | --- |
| 1 | `p`, `q`, `zq` | all `(h, q)` with `δ ≤ 1`, `−2 ≤ h ≤ 2` | `0` | `(0,1)` |
| 1 | `yp` | the same | `0` | `2 × (0,1)` |
| 2 | `p`, `q` | all `(h, q)` with `δ ≤ 1`, `−3 ≤ h ≤ 3` | `0` | `(0,1)` |
| 2 | `zq` | `δ ≤ 1`, `−1 ≤ h ≤ 2` | `0` | `(0,1)` |
| 2 | `yp` | `δ ≤ 1`, `−1 ≤ h ≤ 2`, and `(−3, 3)` for the first order | `0` | `2 × (0,1)` |
| 3 | `p` | `δ ≤ 1`, `−1 ≤ h ≤ 2` | `0` | `(0,1)` |

For `a = 1`, and for `a = 2` with `P = p, q`, the range is the whole range of the cube, so
there `Hom^{δ ≤ 1}(L_μ, σL_μ ⊗ z) = 0` for the order "`σL_μ` over `z`". In the other rows
the bidegrees with `h ≤ −2` are missing (the complexes have up to `8 · 10⁵` chains in one
bidegree). In `δ = 0` they are covered by the upper bounds of the earlier note, which are
zero at every height.

**The bent form** agrees: `hom(σL_μ, L_μ ⊗ z)` with `L_μ` over `z` has the classes of the
right-hand column, and with `z` over `L_μ` it is zero (`a = 1, 2`, `P = p, yp`). So the
dimensions required by the adjunction (H3) of the earlier notes match exactly, and the
exception recorded in check 4 of `check-page-first-extensions.py` (a page twice as large
for `a = 2` in one order) was an artefact of the truncation.

**The neighbours at `a = 1`, `P = p`** (check 5). `ΦL_μ = (γ_(2,1) ⊗ c_C) ∪ q ∪ q ∪ y`.

| source | `σL_μ` over `z` | `z` over `σL_μ` |
| --- | --- | --- |
| `V_y`, and `V_y ∪ q ∪ q` | `0` in `δ ≤ 1` | `0` in `δ ≤ 1` |
| `γ_(1,1) γ_(1,1) ∪ y` | `0` in `δ ≤ 1` | `(2,−2)`, `4 × (1,0)`, `(−1,2)` |
| `c_B c_B ∪ y` | `(2,−2)`, `4 × (1,0)`, `(−1,2)` | `0` in `δ ≤ 1` |

So the top layer is `S₂(c_B) ⊠ V_y ⊠ …` for one order and `S₂(γ_(1,1)) ⊠ V_y ⊠ …` for the
other, as in Section 4 of the earlier note, and the peripheral simples of the constant
layer are not in the socle, as Proposition X:7.2(2) and bending require.

**Corrections to Section 4 of the earlier note.**

- "one class, bidegree `(0, 1)`" in the table of diagonal groups is correct for `z` over
  `σL_μ` and is an upper bound that is not attained for `σL_μ` over `z`.
- "I do not know whether the class survives the differential to internal bidegree
  `(−1, 3)`": it survives for `z` over `σL_μ` and dies for `σL_μ` over `z`.
- The chains of bar length one at `a = 1` through the top layer `S₂(γ_(1,1))` exist for
  `z` over `σL_μ` only, which is the order in which the diagonal class exists.

## 4. What this gives for the first page, and what it does not

For one order of stacking the labels `γ_(a,1) ⊠ P` (`a ≤ 3` computed) are absent from the
rows `δ = 0` and `δ = 1` of the first page at bar length zero. For the other order they
contribute one class each to `H¹_δ` at bar length zero, in the fixed bidegree `(0, 1)`.

Not covered:

- general `a` (the sizes grow like the Catalan numbers of `a + 2`; `a = 3` is the limit of
  this implementation);
- the faces of chains of bar length one and two, which need the composition
  `hom(L_μ, L_ν) ⊗ hom(L_ν, ΦL_μ) → hom(L_μ, ΦL_μ)` in the cut complex. The engine
  computes groups, not compositions;
- the simple labels `S_k` with `k ≥ 2` as sources (the engine takes planar sources; the
  projector has to be applied on the cohomology);
- the labels `γ_(a,b)` with `b ≠ 1`;
- the module structure over `k[c_B]` and `Tor₂^A(κ, H¹_δ V(z, g_C)_o)`.

So `Tor₂` for the weight-one pass is **not decided**. What has changed is that the inputs
are exact, and that the answer at bar length zero is "nothing" for one handedness.

## 5. The order of stacking in X

*Decided in [X-trace-handedness](X-trace-handedness.md): the coefficient of the trace of
`W_B` is the column "`σL_μ` over `z`" (the engine's list `[σL_μ, z]`, in which `z` is the
upper curve for the orientation of X). The paragraph below is the state before that.*

X 5920–5932 writes the coefficient of the trace as `z ↦ Φ(z) ⊙ W`, then `Φ(z) ⊗ W`, with
"`⊙` for placement along the cut suspension interval and `⊗` for placement in collar
depth", and "leave an outer depth interval empty beside `W`". So the label is placed on a
definite side of `Φ(z)` in collar depth. To match it with "first curve uppermost" in the
engine one needs: the direction of collar depth relative to the orientation of the page
used for the crossings, the sign convention of the cube (which resolution is in height
zero, here the convention of the Kauffman bracket with `q` reversed, saddles of degree
`+1`), and the handedness of the half twist `σ` of `W_B`. Reflecting the interval
exchanges the two orders and replaces `σ` by its inverse, so the two columns of Section 3
are the two handednesses of one statement. The earlier notes left this matching open; it
did not matter while both orders gave the same numbers.

## 6. Commands for the long cases

The table of Section 3 beyond the short run was produced with the engine by

```
ArcStack(top, bottom).homology(h, q)        top = [γ_(a+1,1), c_C] or reversed, plus σP, q, y
                                            bottom = [γ_(a,1)] plus P
```

`check-cut-complex-arc.py --long` asserts `a = 1` (all four labels, whole range) and
`a = 2`, `P = p, q`, `−1 ≤ h ≤ 2`. The other entries were computed once, with the same
calls: `a = 2` at `h = −2, −3` (up to `2.4 · 10⁵` chains in one bidegree for `P = p, q`,
one to two minutes each) and `a = 3` at `(0, 1)` (`1.4 · 10⁵` chains, two minutes, 2 GB).

## 7. Statements of X touched

| Statement | Outcome |
| --- | --- |
| Proposition X:7.2(2) (X 3947–3953) | Confirmed on all pairs of Section 2, in characteristics `32003`, `2`, `3`: scalar endomorphisms, no Hom of `δ = 0` between distinct labels, also across axes. |
| Proposition X:7.2(3) (X 3954–3956) | Confirmed at `c_B ⊠ V_z` and `γ_(1,1) ⊠ V_z` in `δ ≤ 1`. |
| Lemma X:7.4 (X 4399) | The jets `1 → S₂`, `S₂ → 1`, `S₂ → S₂` are the three classes of bidegree `(−1, 2)` of `End(c c)`. |
| X 5920–5932 (coefficient `Φ(z) ⊗ W` of the trace) | The side on which the label is placed changes the groups at bar length zero. The paper fixes it by words ("outer depth interval"); the matching with a crossing convention is not written. IMPLICIT, see the ledger. |
| Theorem X:11.1 (X 6741–6757) at `N = κ` | Still open at labels crossing a node. For one handedness the labels `γ_(a,1) ⊠ P`, `a ≤ 3`, contribute nothing in `δ ≤ 1` at bar length zero. |
| Bearing on `X_prod` | None: no bar enters. |

## 8. Formalization targets

In priority order.

1. The zig-zag for the unit class (target 1 of the earlier note): still the first Lean
   target, unchanged.
2. `ArcAlgebra`: the arc algebra `H^n` over a commutative ring by surgeries (matchings,
   circles, merge and split), associativity, and the right and left modules of a
   crossingless tangle. TauCeti has the Khovanov side; check what exists under
   `TauCeti/KnotTheory/Khovanov` before writing anything. Then `End(c c)`:
   `H^{0,0} = TL₂`, as a statement about `H² ⊗^L_{H² ⊗ H²} H²` in bar degree `≤ 1`.
3. The vanishing `Hom^{δ ≤ 1}(L_μ, σL_μ ⊗ z) = 0` at `a = 1`, `P = p` is a finite
   statement, but about complexes with thousands of chains. It is a target for a
   certificate (ranks modulo a prime, checked by `decide` on a sparse echelon form), not
   for a proof by hand. Do it only after the handedness of Section 5 is settled.

## 9. Next hardest step

*The handedness is fixed and composition with saddles is implemented in
[X-trace-handedness](X-trace-handedness.md). The step as posed:*

Fix the handedness: decide, from X 5843–5860, 5920–5932 and the construction of `W_B` in
X (11.2), which of the two orders of Section 3 is the coefficient of the trace of `W_B`,
with the sign of the half twist. A test that does not need the conventions: the vacuum
ring of the trace must contain the seam classes with `b² = ∏ t_e` (X 6313–6340); compute
with the engine the classes of `δ = 0` of `hom(w, σw ⊗ g)` for the labels `g` of the seam
in both orders and see which one reproduces Proposition X:9.3. After that, implement
composition in the cut complex (stack two two-level complexes and contract the middle
level) to get the faces of the chains of bar length one and two, and with them `ker d` on
`C⁰` and `H¹_δ` at `a = 1, 2`.
