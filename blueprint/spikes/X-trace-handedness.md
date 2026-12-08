# The handedness of the trace of `W_B`, and composition in the cut complex

Spike `fable-f1h-hand` (informal run). Sources: X 468–472 and 505–511 (the half twist and
the regular fiber of the rotating side), X 5843–5860 and 5920–5932 (the trace and its
coefficient), X 6782–6783 (the orientation of `W_B`), X 6959–6986 and 7136–7139 (later
smoothings), X 7200–7237 (the chart at the node and the four half twists), F 1272–1283 (the
crossing convention). Earlier notes: [X-cut-complex-weight-one](X-cut-complex-weight-one.md)
(the two columns that this note chooses between), [X-page-first-extensions](X-page-first-extensions.md).
Scripts: `scripts/cut_complex_arc.py` (engine, now with saddle sites and induced maps),
`scripts/check-cut-complex-faces.py`
(`uv run --no-project --with numpy python3 scripts/check-cut-complex-faces.py`, fifteen
seconds; `--long`, one minute, for the neighbours with three strands and `a = −2, −3`).

## Verdict

1. **The handedness is decided by X, and it is the column that vanishes.** Write `s` for
   the positive meridian of `W_B`, `σ` for the positive half twist of `p, q`
   (counterclockwise in the oriented page), and stack in the direction of `s`, in which
   `W_B` is oriented by `(s, page)` (X 6782). Then

   ```
   hom_{C(W_B)}(e, i g)  =  ∫^w hom_D(w, g ∘ σw),          g above σw,
   ```

   equivalently `∫^w hom_D(σw, w ∘ g)` with `w` above `g`. In words: the transported
   variable sits at the cut, the label `g` further along the suspension interval, which is
   the literal reading of "`Φ(z) ⊙ W` with `W` away from the cut" (X 5920–5923). In the
   convention of the engine ("first curve uppermost" with the earlier smoothing where X
   has the later one) the engine's first curve is the **lowest** one for X. So the
   coefficient of the trace is the engine's stack `[σL_μ, z]`, the column headed
   "`σL_μ` over `z`" in the earlier note, and for `μ = γ_(a,1) ⊠ P`, `a = 1, 2, 3`:

   ```
   Hom^{δ ≤ 1}(L_μ, ΦL_μ) = 0      in the ranges of Section 3 of the earlier note.
   ```

   The other column (one class of bidegree `(0, 1)` at every `a`) is the trace of the
   mapping torus of `σ⁻¹`, or of `W_B` with the opposite orientation.
2. The paper is not ambiguous, but the answer needs four passages that are far apart
   (Section 1), and one of them is in F. Reversing any one of them exchanges the columns.
   No statement of X is contradicted by either column on what is computed so far; the
   decided column is the one in which the labels `γ_(a,1)` contribute nothing to the rows
   `δ = 0, 1` of the cells at bar length zero.
3. **Composition.** The engine now computes the maps induced on cohomology by saddles
   (precomposition and postcomposition with the pants arrows of bidegree `(0, 1)` and their
   images under `Φ`) and by the inclusion of the top state of a cube. This gives the faces
   of the chains of bar length one, two and three whose arrows are pants arrows, jets, or
   the class `θ` of bidegree `(−1, 2)`. It is not a general composition of two classes of
   positive bar length. For `μ = γ_(1,1) ⊠ V_p` (Section 5): the socle of `ΦL_μ` in
   `δ = 0` is `S₂(c_B) ⊠ V_y ⊠ (1 ⊕ S₂(q))` at bidegree `(2, −2)`; the only chain of bar
   length at most two in `C⁰` that starts at `μ` and uses pants arrows, jets and the
   classes `1 → S₂` is `c = (f, θ; m)` (pants to `V_y`, then `θ : V_y → S₂(c_B) ⊠ V_y`),
   and `d c = ± (θ ∘ f; m) ≠ 0`. So there is no class of `δ = 0` there, in characteristics
   `32003`, `2`, `3`.
4. `Tor₂^A(κ, H¹_δ V(z, g_C)_o)` is **not decided**. With the handedness fixed, the labels
   `γ_(a,1)` are no longer where the row `δ = 1` could have a generator of bar length
   zero. In the decided order the classes of bar length zero in `δ = 1` are at the labels
   fixed by `σ` (peripheral powers and parallels of the node), where they are the classes
   `η_z ⊗ id_w` of the pants class `η_z` of the pass, and at `c_C`, `γ_(−1,1)`; the table
   is symmetric under `a ↔ −1 − a` (Section 6).

## 1. What X fixes

| Datum | Where | Content |
| --- | --- | --- |
| Monodromy | X 468–472 | Over `B` the positive half twist `σ₁` of `p, q`; rotations in the oriented disk are counterclockwise. |
| Transport, not its inverse | X 505–511, (2.1); X 7203–7210 | `x₆ = 2x₄ + w_B`: the orbit of the rotating side closes after two turns around `B` and one positive turn around the disk. At the node, `x′ = 2x + y` with `y` the positive angular coordinate. So a point carried once along `+s` comes back rotated by `+π`: `W_B = F × [0,1] / (x, 1) ∼ (σx, 0)`. |
| Orientation | X 6782–6783; X 7200–7202 | `W_B` is oriented by the positive cusp meridian followed by the page orientation. The chart `(x, y, s)` at the node is this orientation (`y` counterclockwise around the node puncture, `s` towards it). |
| Crossings | F 1272–1283; X 6972, 6986–6987, 7236–7237 | The movie functor is applied to the mirrored diagrams. At a positive braid crossing the oriented smoothing is in `h = 0` and the other in `h = −1`: the through smoothing is the later one, with centered shift `(1/2, −1/2)`. A positive half twist (counterclockwise in `(x, y)`, read in increasing `s`, X 7228–7233) consists of positive crossings: positive means right-handed for the orientation of `W_B`. |
| The label | X 5920–5923 | "`⊙` for placement along the cut suspension interval"; "with `W` away from the cut, the self-gluing Hom from the vacuum has coefficient `z ↦ Φ(z) ⊙ W`". |

X 5842–5843 says "reversing the suspension gives the other sign convention", which is the
statement that the two columns are exchanged by `s ↦ −s`.

## 2. The trace formula with its order

Cut `W_B × [0,1]_t` along `F × {0} × [0,1]_t`. The result is `F × Q`, `Q` the square with
coordinates `(s, t)`. A surface from `∅` to `g` meets the cut in a one-manifold. Seen from
the side `s = 1` call it `w`; by the gluing `(x, 1) ∼ (σx, 0)` it is `σw` seen from the
side `s = 0`. The boundary of `Q` carries nothing on the bottom, `w` on the right side,
`g` on the top, `σw` on the left side.

`hom_D(A, B)` is the value of `F × (disk)` with `A` on the lower arc and `B` on the upper
arc, both read from left to right, in the coordinate `u` for which `(F, u)` is the
orientation of the page category. Take the left side as the lower arc. An orientation
preserving map from `Q` to the disk then reads the upper arc from the top left corner
clockwise: first `g`, in the direction of increasing `s`, then the right side, downwards.
The lower arc is the left side read downwards as well, so `w` and `σw` are read in the same
coordinate. Hence

```
hom_{C(W_B)}(e, g) = ∫^w hom_D(σw, w ∘ g),       a ∘ b = a above b,       u = s on the page of g.
```

The convention by which a Hom lives in `M × [0,1]` (time first or last) is the same for
`W_B` and for `D`, so it does not enter. Rotating (`hom(A, B ∘ C) = hom(B* ∘ A, C) =
hom(B*, C ∘ A*)`, and `w ↦ w*` is a bijection on the variable of the coend):

```
∫^w hom(σw, w ∘ g)  =  ∫^w hom(w, σ⁻¹w ∘ g)  =  ∫^w hom(w, g ∘ σw).
```

**A test that does not use the square.** Let `k` be a link in the page above `g`. Pushing
`k` forward through the cut brings it back at the bottom as `σk`: `k ∘ g ≅ g ∘ σk` in
`W_B`. Of the four candidates

```
(a) hom(w, Y ∘ σw)     (b) hom(w, σw ∘ Y)     (c) hom(w, Y ∘ σ⁻¹w)     (d) hom(w, σ⁻¹w ∘ Y)
```

only (a) and (d) are compatible with it. For (a): absorb the lowest factor `k` of
`Y = g ∘ k` in the variable, `w = σ⁻¹k* ∘ w′`, and move `σ⁻¹k*` from the top of the source
to the top of the target: `hom(w′, σ⁻¹k ∘ g ∘ σw′)`, that is `g ∘ k ≅ σ⁻¹k ∘ g`. For (b)
the same step gives `k ∘ g ≅ g ∘ σ⁻¹k`, the mapping torus of `σ⁻¹`. And (a) = (d) by the
rotation above.

## 3. The dictionary with the engine

- `cut_complex.py` puts the punctures at `z = (0,0)`, `y = (1,0)`, `p = (0,1)`,
  `q = (1,1)` of the pillowcase `R² / (2Z² ⋊ ±1)`, a curve `γ_(a,b)` is the line of
  direction `(a, b)`, and `σ(a, b) = (a + b, b)`. For the orientation `(x, y)` this is the
  counterclockwise half turn of the disk around the segment `[p, q]`: a path that crosses
  the segment northwards is turned to the right, `(0, 1) ↦ (1, 1)`.
- At a crossing of the curve `i` over the curve `j` (`i` before `j` in the list), the state
  `0` joins the regions swept by turning the over strand counterclockwise, and it is the
  earlier state. With the grading `q = −(Bar-Natan's q)` this is Khovanov homology of the
  diagram drawn with the first curve towards the eye, which is X's theory of the mirror
  diagram (F 1272–1283). So for the orientation `(x, y)` of the page the first curve of the
  engine is the lowest for X.
- Check 1 of the script confirms it on the smallest case. `σc_C = γ_(1,1)`, and `σw` above
  `w` is a positive diagram (the over strand runs from south-west to north-east). The
  engine finds the sum slope `γ_(1,2)` as the top layer and a subobject, in bidegree
  `(1, −1)`, for the stack `[c_C, γ_(1,1)]` and not for `[γ_(1,1), c_C]`; for the second
  the top layer is the difference slope `c_B`. By X 7136–7138 the sum slope is the later
  smoothing at a positive crossing. So `[c_C, γ_(1,1)]` is the positive diagram and
  `γ_(1,1)` is above `c_C` there.

Together with Section 2: the coefficient `hom(w, g ∘ σw)` is `ArcStack([σw, g], [w])`.

**The naming in the earlier note.** There "`σL_μ` over `z`" means the engine's list
`[σL_μ, z]`. For X this stack has `z` above `σL_μ`. The tables of that note are correct
as tables of the engine; the column that is the trace of `W_B` is its first column.

**Consequence at `S₄(c_C)`** (earlier note, Section 5). For `μ = γ_(−1,2)` the summand of
bar length zero of `H⁰_δ hom(e, i S₄(c_C))` is `hom(S₄(c_C), w ∘ σw)` in the engine's order
`[γ_(−1,2), γ_(1,2)]`, where `S₄(c_C)` is the top layer and a subobject. So the class
exists, in bidegree `(4, −4)`, as predicted in `PI-fable-tres`. It is killed by the node
class.

## 4. Composition: what is implemented

- **Saddle sites.** `ArcStack(top, bottom, sites=[(i, t_i, j, t_j)], site_state=…)` adds a
  band between two points of one level that lie in one face (also two points of one
  curve). The engine checks that the band meets no other strand of that level and no
  other band, and decides from the directions at the two ends which half strands are
  joined. Two stacks that differ in the state of one site have the same feet, arc
  algebras and words, and `site_map` is the chain map of the saddle, of bidegree `(0, 1)`:
  the Frobenius map on the circles of the face. On the lower level it is precomposition
  with the cobordism, on the upper level postcomposition, also in a cube when the band
  avoids the other layers.
- **Top state.** `TopState(S)` is the subcomplex of a cube on its last state: the
  inclusion of the top layer.
- **Induced maps.** `induced_rank(S₀, S₁, F, h, q, dq)` is the rank of
  `H^{h,q}(S₀) → H^{h,q+dq}(S₁)`, computed as
  `rank (d₀ ⊕ F | d₁) − rank d₀ − rank d₁`; `F d = d F` is asserted on the chains used.
- **Projectors** are not implemented. A map into or out of `S₂(c) ⊕ 1 = c c` is block
  diagonal, and the block of `S₂` is obtained by subtracting the rank on the trivial
  summand, computed with the same sites.

What is not covered: the product of two classes neither of which is a saddle or a top
layer (for example `θ ∘ θ`), and the secondary products that enter the later pages.

## 5. The chains that start at `μ = γ_(1,1) ⊠ V_p`

`ΦL_μ = [γ_(2,1), c_C] ∪ q ∪ q ∪ y` (engine order), four crossings. Modulo `32003`:

(Check 4; the last four rows of the first two lines with `--long`, the rows
`c_B c_B ⊠ y q q`, `c_B ⊠ y q p`, `c_B³ ⊠ V_z` computed once with the same calls.)

| source `ν` | `Hom^{δ ≤ 1}(L_ν, ΦL_μ)` |
| --- | --- |
| `μ`; `V_y`; `V_y ⊠ q q`; `S₂(p) V_y`; `V_p V_z V_q` | `0` |
| `γ_(1,1)γ_(1,1) ⊠ V_y`, `⊠ p p y`, `⊠ p z q`; `γ_(1,1)³ ⊠ V_p`; `γ_(1,1) ⊠ p p p` | `0` |
| `c_B c_B ⊠ V_y` | `(2,−2)`, `4 × (1,0)`, `(−1,2)` |
| `c_B c_B ⊠ y q q` | `2 × (2,−2)`, `9 × (1,0)`, `2 × (−1,2)` |
| `c_B ⊠ V_z` | `(0,1)` |
| `c_B ⊠ y q p` | `2 × (0,1)` |
| `c_B³ ⊠ V_z` | `2 × (0,1)`, `(2,−1)` |

The first two rows are the neighbours of `μ` by a pants arrow (`k = 1 → 0` and
`k = 1 → 2`, on either side of `γ_(1,1)`) and by a jet or a class `1 → S₂` on its axes.
So every chain `(f; m)` of bar length one with source `μ`, `f` one of these arrows and
`m` of `δ ≤ 1`, is zero, and the classes of `δ = 0` into `ΦL_μ` come from `S₂(c_B)` only.

**First extensions out of `μ`.** `E¹(μ, S₂(c_B) ⊠ V_y) = 0` and
`E²(μ, S₂(c_B) ⊠ V_y)` is one class, in bidegree `(−1, 3)` (`hom(μ, c_B c_B y)` is
`(0,1)`, `3 × (−1,3)` and `hom(μ, y)` is `(0,1)`, `2 × (−1,3)` in `δ ≤ 2`, `h ≥ −3`). With
`S₂(q)` as well the group of `δ ≤ 2` is zero.

**The chain of bar length two.** Among the neighbours `κ` of `μ` listed above, the group
`E¹(κ, S₂(c_B) ⊠ V_y ⊠ (1 ⊕ S₂(q)))` is zero except for `κ = V_y`, where it is the class
`θ` (for `p p y`, `γ_(1,1)γ_(1,1) y` and `γ_(1,1)γ_(1,1) p p y` the only class is `θ` on
their summand `V_y`; checks 4 and one run of the same calls). So through these arrows
there is one path of length two from `μ` to the socle of `ΦL_μ`:

```
c = (f, θ; m),    f : γ_(1,1) ⊠ V_p → V_y  the pants (0, 1),
                  θ : V_y → S₂(c_B) ⊠ V_y   the class (−1, 2) of Hom(1, S₂(c_B)),
                  m : S₂(c_B) ⊠ V_y ⟨2, −2⟩ → ΦL_μ   the top layer,
```

in total bidegree `(−1, 1)`. Its faces:

- `m ∘ θ ∈ Hom^{(1,0)}(V_y, ΦL_μ) = 0`: the group is zero (this is the death of the
  forbidden socle class of the earlier notes);
- `Φ(f) ∘ m` would have `h = 2` in a Hom to a planar object: zero;
- `θ ∘ f ∈ E^{(−1,3)}(μ, S₂(c_B) ⊠ V_y)`. Precomposition with `f` (a saddle site on the
  lower level; the surgered curve has the Hom groups of `V_y`, check 2) has rank `2` from
  `H^{(−1,2)} hom(y, c_B c_B y)` (dimension `2`: `θ` and the jet of `V_y` into the trivial
  summand) to `H^{(−1,3)} hom(μ, c_B c_B y)`, and rank `1` on the trivial summand. So
  `θ ∘ f ≠ 0`, and it spans `E^{(−1,3)}(μ, S₂(c_B) ⊠ V_y)`. The same modulo `2` and `3`.

Hence `d c = ± (θ ∘ f; m) ≠ 0`: no class of `δ = 0`, and the only chain of bar length one
and `δ = 1` with source `μ` through `E²` is the boundary `d c`.

**Bar length three.** The pants path `μ → V_y → c_B ⊠ V_z → S₂(c_B) ⊠ V_y` gives a chain
`c′` in the same bidegree. `m ∘ f₃` and `Φ(f₁) ∘ m` vanish for degree reasons
(`Hom(c_B ⊠ V_z, ΦL_μ)` is `(0, 1)` only). The face `f₂ ∘ f₁` is not zero: it spans
`E^{(0,2)}(γ_(1,1) ⊠ V_p, c_B ⊠ V_z)` (two sites, the second on one curve; check 3). So
`c′` is not a cycle either. Chains of bar length three have their faces in bar length
two, so they do not interact with `c`.

## 6. Where the row `δ = 1` now has classes of bar length zero

`Hom^{δ ≤ 1}(L, ΦL)` in the decided order for planar labels `L`, `h ≥ −3`, modulo `32003`
(check 5). Every class found is in bidegree `(0, 1)`. The labels are planar multicurves,
so `z z`, `p p`, … contain the smaller simples.

| curve of `L` | peripheral word and number of classes |
| --- | --- |
| none | `∅` 1, `z` 1, `y` 2, `zz` 2, `zy` 2, `yy` 5, `pp` 2, `pq` 2, `qq` 2 |
| `c_B` | the same numbers |
| `c_C` (`a = 0`) | `p` 1, `q` 1, `zp` 1, `zq` 1, `yp` 2, `yq` 2 |
| `γ_(−1,1)` | `p` 1, `q` 1, `zp` 1, `zq` 1, `yp` 2, `yq` 2 |
| `γ_(1,1)` | `p`, `q`, `zp`, `zq`, `yp`, `yq`: 0 |
| `γ_(2,1)`, `γ_(3,1)` | 0 (earlier note) |
| `γ_(−2,1)`, `γ_(−3,1)` | `p`, `q`: 0 (`γ_(−3,1)` for `−1 ≤ h ≤ 2`) |

**The symmetry `a ↔ −1 − a`.** The reflection `x ↦ −x` of the pillowcase together with the
reversal of the stack is a symmetry of the engine. It fixes `c_B`, `c_C` and the punctures
and sends `γ_(a,1)` to `γ_(−a,1)`. Applied to `hom(L_a ⊠ P, [L_{a+1} ⊠ σP, z])` and followed
by two rotations it gives `hom(L_b ⊠ σP, [L_{b+1} ⊠ P, z])` with `b = −1 − a`. So the
diagonal group at `(a, P)` is the one at `(−1 − a, σP)`: the table is symmetric, and the
vanishing at `a = 1, 2, 3` is the vanishing at `a = −2, −3, −4`. The rows `γ_(−2,1)`,
`γ_(−3,1)` are computed independently and agree.

*Corrected in [X-page-node-relation](X-page-node-relation.md): the groups at `y`, `zy`, `pq`
have dimension two, so they are not spanned by `[w] · η_z`, and the classes at
`c_B ⊠ P` are reached by a chain of bar length two. The paragraphs below are the state
before that.*

**Reading.** Let `η_z ∈ Hom^{(0,1)}(e, z)` be the pants class of the pass
`z = c_C ⊠ V_q ⊠ V_y`. For a label `w` with `σw = w` (peripheral powers and parallels of
the node) the group `Hom(w, z ∘ w)` contains `η_z ⊗ id_w`, and in the trace this is the
class of `id_w` in `H^{0,0}` of the vacuum ring acting on `η_z`. So the first two rows of
the table are the cyclic module generated by `η_z` over the node and peripheral classes.
The classes at `c_C` and `γ_(−1,1)` are joined to them by chains of bar length one:
`(f; m)` with `f : P → c_C ⊠ P′` a pants arrow and `m` the inclusion of a summand of `ΦP`
has first face the class at `P` and second face in the group at `c_C ⊠ P′`; the same with
`f : γ_(−1,1) ⊠ P → P″` and `m : P″ → Φ(γ_(−1,1) ⊠ P) = c_C c_C ⊠ …` the trivial summand.

**No other chain of bar length one reaches the classes at `c_B`.** `Φ(c_B ⊠ P) =
[c_B, c_C] ∪ …` has its classes of `δ = 0` from `γ_(−1,1)` only (bidegree `(1, −1)`), no
class of `δ ≤ 1` from a peripheral label, and `E¹` vanishes between any two of `c_B`,
`c_C`, `γ_(±1,1)` with at most two peripheral circles each (`h ≥ −3`; check 6). So on the second
page of the filtration by bar length the classes `η_z ⊗ id_w`, `w = c_B^k ⊠ P`, are still
there. This is the shape "generated by the pants class of `z`" guessed in the earlier
notes, at the labels disjoint from the node instead of the labels `γ_(a,1)`. If the cyclic
module is free, it contributes nothing to `Tor₂`. Its annihilator is not computed: it
needs the secondary products of the later pages.

**A defect of the engine found on the way.** A line whose foot on an edge lies between a
puncture and a peripheral circle of its own level crosses that circle, and the engine
then computed with a diagram that is not planar (it stopped with a failed assertion in a
surgery for `γ_(−3,1)`). `ArcStack` now asserts that this does not happen, and
`check-cut-complex-arc.py --long` passes with the assertion, so the tables of the earlier
note are not affected.

## 7. Statements of X touched

| Statement | Outcome |
| --- | --- |
| X 5920–5932 (coefficient `Φ(z) ⊙ W`) | Correct when read literally: transported variable at the cut, label further along the positive meridian. The paper does not say this as a crossing convention; with X 468–472, 505–511, 6782, 7200–7237 and F 1272–1283 it is determined. `PI-fable-hand` is resolved as IMPLICIT with the matching written out. |
| X 5842–5843 ("reversing the suspension gives the other sign convention") | Confirmed numerically: the two orders give different groups, exchanged by the reflection. |
| Lemma X:11.4 and X 7136–7138 (later smoothing, sum slope) | Confirmed on `c_C, γ_(1,1)`: the sum slope `γ_(1,2)` is a subobject in bidegree `(1, −1)` exactly for the positive order. |
| Proposition X:7.2(2) with bending | Used again: `Hom^{(1,0)}(V_y, ΦL_μ) = 0` forces the face `m ∘ θ` to vanish. Consistent. |
| Theorem X:11.1 (X 6741–6757) at `N = κ` | Not refuted. At `μ = γ_(a,1) ⊠ P`, `a ≤ 3`, nothing in `δ ≤ 1` at bar length zero; at `μ = γ_(1,1) ⊠ V_p` no cycle of `δ = 0` of bar length at most two (three for the pants path). Still open: the full rows `δ = 0, 1`. |
| Bearing on `X_prod` | None: no bar enters. |

## 8. Formalization targets

In priority order.

1. `TwistedTrace.order`: for a monoidal category with duals acting on itself and a
   monoidal autoequivalence `σ`, the two coends `∫^w hom(σw, w ⊗ g)` and
   `∫^w hom(w, g ⊗ σw)` agree, and each is invariant under `k ⊗ g ↦ g ⊗ σk`; the coend
   `∫^w hom(w, σw ⊗ g)` is invariant under `k ⊗ g ↦ g ⊗ σ⁻¹k` instead. This is the
   algebraic content of Section 2 and needs no topology. It fits next to
   `PageEstimate/FirstPage.lean`.
2. The crossing dictionary as a lemma about the Kauffman states of two lines on the
   pillowcase: for directions `u, v` with `det(u, v) > 0`, the oriented smoothing of
   "`v` above `u`" is the state `1` of the list `[u, v]`. A statement about
   `scripts/cut_complex.py` made checkable.
3. The unit-class zig-zag of the earlier notes (unchanged first Lean target of the cut
   complex).
4. A certificate for `θ ∘ f ≠ 0` (Section 5): a rank statement about three sparse
   matrices with a few hundred rows modulo a prime.

## 9. Next hardest step

The rows `δ = 0, 1` of the first page as Hochschild homology. With the heart `H` of
Proposition X:7.3 and `Φ = σ(−) ⊗ z` exact on it, the row `δ = 0` of the first page is the
bar complex of the graded category of simples with coefficients in `Hom(L, ΦL′)`, and its
kernel is the degree zero twisted Hochschild homology of the heart: classes of maps
`X⟨j, −j⟩ → ΦX` modulo the trace relation. The chains `c`, `c′` above are the first
instances. The step is to compute this for the block of the weight-one pass, which
contains the labels `P`, `c_C ⊠ P`, `c_B ⊠ P`, `γ_(±1,1) ⊠ P`, `S₂(c_B) ⊠ P`,
`S₂(c_C) ⊠ P` and is closed under `Φ`-arrows of `δ = 0` only after adding
`γ_(a,1)`, `S_{a+1}(c_B)` for all `a`: find the finite quotient on which the node class
acts invertibly after localization, and compute `HH₀` and `HH₁` there with the
composition tools of Section 4 extended by the Jones–Wenzl projectors (a cap followed by
a cup is two saddles, a death and a birth).
