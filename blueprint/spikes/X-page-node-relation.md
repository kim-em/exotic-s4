# The node class on the pants class of the weight-one pass: a secondary product

Spike `fable-f1h-mas` (informal run). Sources: X 467–472 (the fibre, the orientation, the monodromy), X 5855–5860 and
5920–5932 (the trace and its coefficient), X 6741–6757 (Theorem X:11.1), X 6782–6783
(orientation of `W_B`), X 6890–6903 (lifts come from the exterior tori), X 7176–7180 (node
parallels are straight collar curves), X 7200–7237 (the chart at the node), F 1272–1283
(crossing convention). Earlier notes: [X-trace-handedness](X-trace-handedness.md) (the
decided order, the table of classes of bar length zero),
[X-page-first-extensions](X-page-first-extensions.md),
[X-page-trace-support](X-page-trace-support.md) (the test (T-res)).
Scripts: `scripts/cut_complex_arc.py` (engine, now with primitives on chains and
`massey_square`), `scripts/check-cut-complex-massey.py`
(`uv run --no-project --with numpy python3 scripts/check-cut-complex-massey.py`, twenty
seconds).

Throughout `z = c_C ⊠ V_q ⊠ V_y`, `Φ(w) = z ∘ σw` (`z` above `σw`; the engine's stack
`[σw, z]`), `η = η_z ∈ Hom^{(0,1)}(e, z)` the pants class, and the trace is computed by the
Hochschild complex of chains `(f_1 | … | f_n ; m)`, `f_i : w_{i−1} → w_i`,
`m : w_n → Φ(w_0)`, of total degree `Σ δ(f_i) + δ(m) − n`.

*Corrected in [X-page-pants-support](X-page-pants-support.md): `(R)` is now machine
checked with all four components, but the flat model of Section 5 is false. At the labels
`y` and `p q` the class `[w] · η` is a combination of the two exchange classes, and a second
square gives a relation for `Z · η`. Items 3 of the verdict and Section 5 are the state
before that.*

## Verdict

1. **`Tor₂^A(κ, H¹_δ V(z, g_C)_o)` is not decided.** What is decided is that the shape
   proposed at the end of the earlier note is wrong: the classes `η ⊗ id_w`,
   `w = c_B^k ⊠ P`, are **not** independent generators of the row `δ = 1`. Already for
   `k = 1` each of them is, in the Hochschild complex, the component at `c_B ⊠ P` of the
   differential of a chain of bar length two and total degree `δ = 0` (Section 2; machine
   checked for `P = 1, z, y, zy, pq`, modulo `32003`, `2`, `3`). So on the third page of
   the filtration by bar length the class of `x · η` (`x = [c_B]` the node class) is equal
   to a combination of classes of bar length zero at the three other labels of the square,
   `p q P`, `z y P` and `γ_(−1,1) q y P`.
2. **The other three components, by hand** (Section 3; not machine checked, the engine has
   no band that passes under a strand). In the Bar-Natan category of `F × I` they are the
   pants class with one or two legs exchanged with a parallel peripheral circle:

   ```
   x · η  =  ± η^×_{pq}  ±  η^×_{zy}  ±  Ω            (R)
   ```

   `η^×_{pq}` at `w = pq` (the leg at `q` of the pants ends on the circle of `σw`),
   `η^×_{zy}` at `w = zy` (the same for the leg at `y`), `Ω` at `w = γ_(−1,1) q y`, which a
   chain of bar length one moves to the label `p y q y` with both legs exchanged. None of
   the three is zero in the surface category, and the signs are not determined. So `x`
   does not annihilate `η`, and `(R)` is not a relation inside the cyclic module `A · η`:
   it expresses the node class through operators that move the legs of the pants around
   the exterior tori of `W_B`.
3. **Consequence for the question as posed.** "Free cyclic on `η`" and "quotient of `A` by
   a regular sequence" are both the wrong alternatives. The part of bar length zero of the
   row `δ = 1` in bidegree `(0, 1)` is generated over the peripheral classes by the
   classes at labels without `c_B` (their numbers are the numbers of embedded surfaces,
   Section 4), and `x` acts on it by the operator on the right of `(R)`. If that module is
   `k[Y, Z, E][τ_0^{±1}, τ_y^{±1}] · η` with `x = ± τ_0 ± Z τ_y ± Y τ_0 τ_y^{∓1}` (the model
   of Section 5, **not established**), it is flat over `A` and every `Tor_p^A(κ, −)`,
   `p ≥ 1`, vanishes. Nothing found contradicts Theorem X:11.1.
4. **Handedness, second derivation** (Section 6): the same conclusion as the earlier note,
   by a route that does not use the square of that note or the sum slope. Residual risk
   about one in ten, now concentrated in one sentence of F (F 1281–1282).
5. Nothing here depends on the bars. No bearing on `X_prod` beyond the value of `x` at the
   pin.

## 1. The pants class at `c_B`

`H^{(0,1)} hom(c_B ⊠ P, Φ(c_B ⊠ P))` is one-dimensional for `P = 1, z`. On the upper
level put two saddle sites joining `c_C` to `q` and to `y`: in the state where both are
applied `z` is a contractible circle, and the two saddles applied to its unit give
`η ⊗ id`. The induced map from `H^{(0,−1)}` of the surgered stack to `H^{(0,1)}` has
rank one (check 1). So the class of the table of the earlier note is `η ⊗ id_{c_B P}`,
as read there, and it is not zero on the first page.

## 2. The square and its secondary product

Take the lower level `γ_(−1,1) ∪ q ∪ y ∪ P` with two bands: `B` joins `γ_(−1,1)` to `y`,
`A` joins it to `q`. The four states are

```
w_2 = γ_(−1,1) q y P,     w_1 = p q P  (B),     w_1' = z y P  (A),     w_0 = c_B P  (both),
```

with pants arrows `f_1 : w_0 → w_1`, `f_2 : w_1 → w_2`, `f_1'`, `f_2'` of bidegree
`(0, 1)` and `f_2 f_1 = f_2' f_1'` on chains (asserted). The top layer of
`Φ(w_0) = (c_C ∘ c_B) ∪ q y σP` is `w_2⟨1, −1⟩` (with `σP` for `P`): let `m` be a class of
`H^{(1,−1)} hom(w_2, Φ w_0)`. Then

```
c  =  (f_1 | f_2 ; m)  −  (f_1' | f_2' ; m)
```

has total bidegree `(−1, 1)`, `δ = 0`. Its faces: the middle faces cancel;
`m f_2 ∈ H^{(1,0)} hom(w_1, Φ w_0) = 0` and the same with primes (asserted, together with
the vanishing of `H^{(0,0)}` there, which makes the primitive unique up to coboundaries);
`Φ(f_1) m` is in `h = 1` of a Hom into a planar object. So `c` is a cycle on the first
page. Write `m f_2 = d k`, `m f_2' = d k'`. The component at `w_0`, bar length zero, of
`d(c − (f_1 ; k) + (f_1' ; k'))` is

```
ρ(m)  =  k f_1 − k' f_1'   ∈   H^{(0,1)} hom(w_0, Φ w_0).
```

`massey_square` computes `k`, `k'` on chains and the class of `ρ(m)`:

| `P` | `dim H^{(1,−1)} hom(w_2, Φw_0)` | `dim H^{(0,1)} hom(w_0, Φw_0)` | rank of `ρ` |
| --- | --- | --- | --- |
| `1`, `z` | 1 | 1 | 1 |
| `y`, `zy`, `pq` | 2 | 2 | 2 |

modulo `32003`, `2`, `3` (check 2). The same at `w_0 = c_C ⊠ V_p` with the square
`c_C p → p q y, z → c_B y` (bands `p`–`q` and `q`–`y`): `(1, 1, 1)` (check 3).

**By hand, in the surface category.** In `h = 0` the Hom complexes between planar
multicurves are the dotted surfaces of `F × I` modulo the Bar-Natan relations, and
`Φ(c_B) = [γ_(1,1) q y ⟨−1,1⟩ → (y p ⊕ z q) q y → γ_(−1,1) q y ⟨1,−1⟩]`. Then `k` is the
identity of `p q` with an annulus between the two circles at `y`, into the state
`(y p)(q y)`, and `k'` the identity of `z y` with an annulus between the two circles at
`q`, into `(z q)(q y)`. So `ρ` has the components "pants `c_B → p q`, annulus at `y`" and
"pants `c_B → z y`, annulus at `q`" with opposite signs, and these are the two components
of `η ⊗ id_{c_B}` in the middle states. This agrees with checks 1 and 2.

**What the computation proves.** In the spectral sequence of the filtration by bar
length the class `c` of the second page has `d_2 c ≠ 0`, and the component of `d_2 c` at
the label `c_B ⊠ P` spans the group there. So the classes at `c_B ⊠ P` are zero in the
quotient of the bar-length-zero part of `H¹_δ` by the classes at `p q P`, `z y P`,
`γ_(−1,1) q y P`. The earlier note showed that no chain of bar length one reaches them;
a chain of bar length two does.

## 3. The other components, by hand

Not machine checked. The other components of `d c` after correction are

```
at w_1 :   Φ(f_1) k − k'' f_2,       d k'' = Φ(f_1) m,
at w_1':   the same with primes,
at w_2 :   Ξ ∘ m,   where   Φ(f_2')Φ(f_1') − Φ(f_2)Φ(f_1) = [d, Ξ]   on Φ(w_0).
```

`Φ(f)` is the saddle `σf` under `z`. For `f_1 : c_B → p q` the band is a chord of `c_B`
parallel to the arc of `c_C` between `p` and `q`; after it one circle forms a bigon with
`c_C`, and the second Reidemeister move gives the planar object `Φ(pq) = c_C q y ∪ q p`.

- **At `w_1 = pq`.** The component of `Φ(f_1)` out of the top state has `h = 1` and
  vanishes, so `Φ(f_1) m = 0`, `k'' = 0`. On the state `(y p)(q y)` it is the pants
  `y → c_C ∪ q_σ` with the identity of `p`. Composed with `k`:

  ```
  η^×_{pq} :   p → p_σ,   q → q_z,   pants  ∅ → c_C ∪ q_σ ∪ y_z.
  ```

  Here `q_z, y_z` are the circles of `z` and `q_σ, p_σ` those of `σw`. This is the pants
  class with the circle of `z` at `q` exchanged with the circle of `σw` at `q`. In the
  closed mapping torus its leg at `q` runs once around the torus of the exchanged pair
  before it reaches `z`.
- **At `w_1' = zy`.** The same with the pants `q → c_C ∪ y_σ`:
  `η^×_{zy} : z → z_σ, y → y_z, ∅ → c_C ∪ q_z ∪ y_σ`.
- **At `w_2`.** The two composites end in two different planar positions of
  `Φ(w_2) = c_C c_C' q y p y` (`c_C' = σγ_(−1,1)`): for `f_2 f_1` the band of `σf_2` stays
  on the side of `q, y`, so `c_C'` is inside the circle of `z`; for `f_2' f_1'` it is
  outside. The comparison is the map `τ` that passes one parallel through the other. From
  the cube of two curves meeting twice (states: one contractible circle, the two
  parallels, two contractible circles, one contractible circle) and the two ways of
  removing a bigon, `τ = id − U`, `U` the cap followed by the cup (`U² = 2U`, so `τ` is an
  involution in every characteristic; `id + U` is not invertible modulo `3`). On the
  state `(z q)(q y)` both composites are the two halves of `F` cut along `c_C`, so their
  difference is `− U` of it: the surface `F` from `z ∪ q` to `p ∪ y` with a separate cup
  annulus on `c_C, c_C'`. On the state `(y p)(q y)` both are spheres with four holes that
  compress, and after neck cutting the difference is `−(•_p + •_y)` on the two vertical
  annuli with the same cup. Both are the composites of the cube differential with

  ```
  Ω :   q → q_z,   y → y_z,   pants  γ_(−1,1) → p_σ ∪ y_σ,   cup  ∅ → c_C ∪ c_C',
  ```

  so `Ξ` on the top state is `± Ω`. That the two states give the same answer is the
  check of this computation. The chain `(g ; Ω_0)` of bar length one, `g` the pants
  `γ_(−1,1) → p ∪ y` and `Ω_0` the identities with the cup, has faces `Ω` and the class at
  `p y q y` in which the pants of `z` has its legs on `q_σ` and on one circle of `σw` at
  `y`.

This gives `(R)`. The signs depend on the signs of the cube and of the Hochschild
differential, which I did not track.

## 4. The classes of bar length zero are embedded surfaces

The table of the earlier note (Section 6 there) is reproduced by counting embedded
surfaces of Euler characteristic `−1` without closed components from `w` to the planar
object `Φ(w)`, for peripheral `w`. A leg of the pants cannot leave a solid torus cut off
by a vertical annulus or by a cup, which excludes one configuration in each case.

| `w` | surfaces | count | engine |
| --- | --- | --- | --- |
| `1`, `z` | `η` (with the identity) | 1 | 1 |
| `y` | `η` with `y → y_σ`; pants `y → c_C ∪ q_z` with the cup on `y_z, y_σ` | 2 | 2 |
| `zy` | the same with `z → z_σ` | 2 | 2 |
| `zz` | `η` with the two elements of `TL₂` | 2 | 2 |
| `yy` | pants on one of three circles at `y`, identity or cup on the others, the cup not around the leg | 3 + 2 = 5 | 5 |
| `pq` | `η` with identities; pants `q → c_C ∪ y_z` with the cup on `q_z, q_σ` | 2 | 2 |
| `pp` | cap on `p p`, pants on one of three circles at `q`, cup on the others, not around the leg | 2 | 2 |
| `qq` | cap, `η`, cup on `p p`; or `q → q_z`, pants `q → c_C ∪ y_z`, cup on `p p` | 2 | 2 |
| `γ_(−1,1) q y` | `Ω`; pants `γ_(−1,1) ∪ y → p_σ` with the cup on `y_z, y_σ` | 2 | 2 |

So for peripheral `w` the group at `V_y` already has a class that is not `[y] · η`. The
chain `(f ; m)` with `f : y → c_C ∪ q` and `m` the identities with the cup on `y_z, y_σ`
joins it to the class at `c_C ⊠ V_q`. The sentence of the earlier note "the first two
rows of the table are the cyclic module generated by `η_z`" is not correct as it stands:
the dimensions `2` at `y`, `zy`, `pq` exceed the one class `[w] · η`.

## 5. A model for the module, and what it would give

Not established. Write `Y, Z, E` for the classes of `V_y`, `V_z`, `V_p ⊠ V_q` in the
vacuum ring and `τ_y`, `τ_0` for "exchange the leg of the pants at `y` (at `q`) with the
parallel circle of `σw`", which in `W_B` moves that leg once around the exterior torus.
X 6890–6903 says that all changes of lift on `W_B` come from the exterior tori; the
operators `τ` are the same tori acting on a surface with boundary instead of a closed
one. In the unoriented theory of the engine all lifts are added.

If the classes of bar length zero in bidegree `(0, 1)` are the free module on the
monomials `τ_0^a τ_y^b η` over `k[Y, Z, E]`, and `x` acts by `(R)`, then the module is
`B = k[Y, Z, E][τ_0^{±1}, τ_y^{±1}]` over `A = k[x, Y, Z, E]` through
`x ↦ ± τ_0 ± Z τ_y ± Y τ_0 τ_y^{∓1}`. Both rings are regular, `dim B = dim A + 1`, and
every nonempty fibre is a curve in the torus (the coefficient of `τ_0` is a unit, so the
equation never degenerates). By the fibre criterion `B` is flat over `A`, and
`Tor_p^A(κ, B) = 0` for `p ≥ 1` at every pin.

What would refute the theorem instead: a second relation, independent of `(R)`, among
the same monomials with coefficients in `A` (two equations in the torus cut out points,
and a module finite over a quotient of `A` by a regular sequence of length two has
`Tor₂ ≠ 0`). The relation found is one equation on a module with two more operators than the
cyclic one. Whether further squares (through `γ_(−1,1)` and `c_C`, or with `S₂(c_B)`)
give a second independent equation is the open point.

## 6. Handedness: an independent derivation

The earlier note derived the order from the cut square and matched the engine with X by
the sum slope (X 7136–7138). Here is a derivation that uses neither.

1. *Direction and orientation are tied.* The bundle is oriented by base followed by
   fibre (X 469–470) and `W_B` lies over the boundary circle of the base at `B`, in
   `−Y′`, oriented by the positive meridian followed by the page (X 6782–6783). The
   positive loop `B` is opposite to the boundary orientation of the base, which accounts
   for the sign of `−Y′`. The monodromy is the return map along the same positive loop,
   and it is the half twist counterclockwise in the oriented page (X 470–472); (2.1)
   confirms the direction: the orbit closes after two turns around `B` and one *positive*
   turn of the disk. Reversing `B` reverses both the orientation and the twist, and gives
   the same oriented manifold with the same foliation. So the only data are: return map
   along `+m` is `σ`, counterclockwise for the page orientation `o_F`, and `W_B` is
   oriented by `(m, o_F)`, which is `(o_F, m)`.
2. *The chart at the node agrees.* In X 7200–7202 `x` is the base circle, `y` the
   counterclockwise angle around the node puncture and `s` the radial coordinate of the
   page towards the puncture. `(y, s)` is `(θ, −r)`, a positive frame of the page, so
   `(x, y, s)` is `(m, o_F)`. (In that chart `s` is a page coordinate; the direction of
   stacking is `x`. The earlier note used the letter `s` for the meridian in its
   Section 2.)
3. *Order in the trace.* Cut at a fibre. Going up from the cut one meets `σw`, then the
   label `g`, then `w` below the next passage of the cut. Bending `w` gives
   `hom(w, g ∘ σw)` with `g` above `σw` in the direction `+m`.
4. *Smoothings.* F 1272–1283: the movie functor is applied to mirrored diagrams, and at a
   positive crossing the oriented smoothing is the later one. Without orientations: in
   Bar-Natan's convention the earlier smoothing joins the regions swept by turning the
   upper strand counterclockwise, seen from above for the ambient orientation; for the
   mirrored theory the earlier smoothing is the one swept by turning the *lower* strand
   counterclockwise. The engine's earlier state turns the first curve of the list
   counterclockwise for `(x, y)`. So the first curve is the lower one in the direction
   `u` with `((x, y), u)` the ambient orientation, that is `u = +m`.
5. *The half twist in the engine.* A counterclockwise half turn of a disk around the
   segment `[p, q]`, fixed outside: a path that enters from the south is carried around
   the east side, so it is deflected to its right, `(0, 1) ↦ (1, 1)`, which is the
   engine's `σ(a, b) = (a + b, b)`. The reflection `x ↦ −x` of the pillowcase fixes the
   four punctures, `c_B` and `c_C`, so the labelled model has an orientation preserving
   identification with the disk of X 467–468; the model cannot be a mirror image by
   accident.

Together: the coefficient is the engine's `ArcStack([σw, g], [w])`, as in the earlier
note. What remains is the reading of F 1281–1282 ("for an upward positive braid crossing
the oriented smoothing is the term at `h = 0` and the other term is at `h = −1`") as a
statement about the diagram itself and not about its mirror; X 7236–7237 ("at each
positive crossing the through smoothing is the later term") reads the same way, and the
two would have to be wrong together.

## 7. Statements of X touched

| Statement | Outcome |
| --- | --- |
| Theorem X:11.1 (X 6741–6757) at `N = κ` | Not refuted, not confirmed. The candidate obstruction "a cyclic module with a regular sequence of length two" is not what the row `δ = 1` looks like at the weight-one pass: the node class acts through the exterior tori by `(R)`. |
| X 7176–7180 (generators disjoint from the node are node parallels and page peripherals, straight collar curves) | Consistent: next to a pass a node parallel is not a new generator of the row `δ = 1`; it is expressed by peripheral operators. |
| X 6890–6903 (changes of lift come from the exterior boundary tori) | The same tori act on the pants class by exchanging a leg with a parallel peripheral circle; these classes are in the same relative homology class as `[y] · η`, `[pq] · η` and are different classes (counts of Section 4). The paper's cells fix a lift; the engine adds all lifts. |
| X 5920–5932, X 467–472, X 6782–6783, X 7200–7202, F 1272–1283 | Second derivation of the order of stacking, same result. |
| Bearing on `X_prod` | None: no bar enters. |

## 8. Formalization targets

In priority order.

1. `TwistedHochschild.d2_square`: for a dg category, a dg endofunctor `Φ`, a commuting
   square of closed arrows `f_2 f_1 = f_2' f_1'` and a closed `m : w_2 → Φ w_0` with
   `m f_2 = d k`, `m f_2' = d k'`, `Φ(f_1) m = Φ(f_1') m = 0`: the element
   `k f_1 − k' f_1'` is closed, and it is a boundary in the twisted Hochschild complex
   modulo the terms `Φ(f_1) k`, `Φ(f_1') k'`. Pure algebra, next to
   `PageEstimate/FirstPage.lean`.
2. The swap of two parallel circles is `id − U` in `TL₂` at `δ = 2`: a statement about
   the cube of two curves meeting twice and its two Gaussian eliminations. It is the one
   place where `(R)` uses more than surfaces.
3. Flatness of `k[Y, Z, E][τ_0^{±1}, τ_y^{±1}]` over `k[x, Y, Z, E]` for
   `x ↦ ε_1 τ_0 + ε_2 Z τ_y + ε_3 Y τ_0 τ_y^{∓1}` (Section 5). Only worth doing once the
   model is established.
4. `TwistedTrace.order` (target 1 of the earlier note), unchanged.

## 9. Next hardest step

Make `(R)` a computation and look for a second relation. This needs saddles whose band
passes under a strand of another layer (the second Reidemeister move followed by a
saddle at the tip of the finger), so that `Φ(f)` is a chain map of the engine for the
pants arrows that cross `c_C`; equivalently curves that are not straight. With it:
the components of `d c` at `w_1`, `w_1'`, `w_2`; the same square based at `γ_(−1,1)` and
at `S₂(c_B)`; and the rank of the span of all relations among the classes at the labels
with at most three peripheral circles, as a module over `k[Y, Z, E]`. Rank one means the
model of Section 5 and `Tor₂ = 0` for the part of bar length zero. Rank two at a pin
would be a counterexample to Theorem X:11.1 at the residue field, for every choice of
bars, unless the rows `δ ≥ 2` cancel it.
