# The twisted unknot family and the product-bar sphere

Spike `fable-twist` (informal run). Sources: X 448–907 (construction, Tables 1 and 2,
Theorem 2.2, Proposition 2.3), X 1118–1123 (external trace), X 2032–2252 (Theorem 5.A),
X 3100–3774 (Section 6), X 6083–6180 (Lemma 10.1), X 7954–8183 (Section 13 and the proof of
Theorem 1.2), M 342–353, M 919–1057 (Lemma 6.1). Earlier notes:
[X-product-bar](X-product-bar.md), [X-seed-differential](X-seed-differential.md).
Lean: `ExoticS4/Spikes/TwistedUnknotBar.lean`.

## Verdict

The question was whether the product-bar sphere `X_prod` is (a) a new exotic candidate,
(b) excluded by a step of the proof that needs the knots, or (c) a counterexample to the
method. It is not decided. What is established narrows it to (a) or (c) and removes the
reason for expecting (c):

1. `X_prod` is the member `(±1, ±1, ±1)` of a family `X(w₀₃, w₁₂, w₄₅)` of closed
   four-manifolds indexed by three integers, one twist number per handle bar. The seed
   sphere `X_*` of M Lemma 6.1 is `(0, 0, ±1)`. The members with `w₄₅ = ±1`, and those with
   a twist number zero, are homotopy spheres.
2. If one of the three integers is zero, the sphere is diffeomorphic to the all-split
   sphere `X(0, 0, 0)`, for every choice of the four cap slopes, and all four polygon core
   tori bound solid tori (Sections 3 and 4 below). In particular `X(w, 0, ±1) ≅ X_*` for
   every `w`: twisting one knot bar of `X_*` does nothing. The expectation "`X_prod` is two
   multiplicity-one torus surgeries away from `X_*`, so it should be standard" is
   therefore half right: either surgery alone is trivial. The two together are not
   covered.
3. The three trivializing isotopies obstruct each other cyclically, and this cannot be
   avoided: the triple of surgery tori is linked, of Brunnian type (Section 9,
   `ExoticS4.TorusTriple.not_surjective`). In detail: the isotopy that
   removes the twist of bar 03 sweeps across the separating disk of bar 12, the one for
   bar 12 across the disk of bar 45, and the one for bar 45 across the disk of bar 03. With
   all three twists nonzero no bar has a separating disk and no polygon torus is seen to
   bound a solid torus. `X_prod` is the result of multiplicity-one surgery on a triple of
   tori in `X(0, 0, 0)` every two of which give back `X(0, 0, 0)`.
4. The hypotheses of the detection argument fail in exactly the cases covered by 2. An
   external circle of a handle bar is trivial if and only if its twist number is zero
   (`twistedExternal_eq_one_iff`), and then the trace of the polygon through that circle
   is identically `2`: the pin is not regular semisimple there and the first jet inverted
   in the final localization (X 6052) is zero. With twist number `w ≠ 0` the bar has
   longitude parameter `h = S_{w-1}(c)²` with the meridian trace `c` free
   (`trace_twisted`), which is generically nonzero.
5. No step of X Sections 5, 6, 10 and 13 that was read uses the knot exteriors beyond what
   a product bar supplies (Section 6 below). Sections 7–9, 11 and 12 were not re-read in
   this run. Update (spike `fable-x111`): they have been, and no such step was found; see
   [X-product-bar-sections-7-12](X-product-bar-sections-7-12.md), which also shows that
   `X(-1, -1, w)` is surgery on a single torus in `X(-1, -1, 0)` with infinite cyclic knot
   group.

So the cheap route to a contradiction is closed, and the cases where the conclusion of
Theorem 1.2 is false for a visible geometric reason are exactly the cases the hypotheses
exclude. That is evidence for the internal coherence of the argument, not for its
correctness. If the argument is correct it shows that `X(w, w′, ±1)` is exotic for nonzero
`w`, `w′`, granting rigidity on the affine line (proved in Lean for `|w| = |w′| = 1`
only), and the satellite knots are needed only for the family of [M] and for the `P¹` form
of rigidity.

## 1. The family

Let `H_w` be the exterior in a ball of two parallel unknotted strands with `w` full twists,
with self circles the meridians `a`, `b` of the strands and external circle the curve on
the boundary of the ball separating the ends of one strand from the ends of the other.
Equivalently `H_w` is the bar `H(U)` of X 857–884 with the spanning arc of the external
circle wound `w` more times (X 872–873), so that the longitude `λ = 1` is replaced by
`μ^w`, `μ = ab`. The external word is `[a, (ab)^w]`.

- `w = 0`: the split bar. The external circle bounds a disk separating two solid tori
  (M 342–345, M 922).
- `w = ±1`: the product bar `Σ₁,₁ × I` of X 624–632. Proof: in `Σ₁,₁ × I` the disks
  `α₁ × I`, `α₂ × I` over arcs dual to the two cutting curves are disjoint, cut the
  handlebody into a ball, and each meets one self circle once and misses the other. The
  same holds in `P × I` for the disks over arcs from an inner cuff to the outer cuff, so
  the two handlebodies with their self annuli are diffeomorphic. Under this diffeomorphism
  `∂Σ₁,₁ × {½}` goes to a curve on the four-holed sphere `S` (the boundary minus the self
  annuli) which separates the `a`-holes from the `b`-holes and meets each of the two disk
  arcs twice. In slope coordinates on `S` with the split external circle `d₀` at `0/1`
  and the outer cuff `c` at `1/0` these are the curves `±2/q`, `q` odd. They are the
  images of `±2/1` under the twist along the separating disk bounded by `d₀`, which
  extends over the handlebody and fixes the self annuli. So the product bar is `H_{±1}`.
  (`twistedExternal_one` is the corresponding identity of words.)

Twisting changes the marked bar by the Dehn twist `τ_c` of `S` along the outer cuff:
`d_w = τ_c^w(d₀)`. So for integers `w₀₃, w₁₂, w₄₅`

```
X(w₀₃, w₁₂, w₄₅)  =  X(0,0,0) reglued along S¹ × ∂H_j by (id × τ_c)^{w_j},  j = 03, 12, 45,
```

which is surgery on the three tori `T_j = x_j × c_j ⊂ S¹ × H_j`, where `c_j` is the outer
cuff pushed into `H_j` (a circle around both strands), with new meridian
`μ + w_j c_j`. The same torus carries the knot surgery of M 346–351: `E(U)` is a
neighbourhood of `c_j`, and replacing `S¹ × E(U)` by `S¹ × E(K)` gives the knot bar.
Theorem X:2.2 applies when bar 45 is the product bar, `w₄₅ = ±1` (the self circles of
`H_w` are a free basis), so those members are homotopy spheres. The members with a twist
number zero are homotopy spheres by Section 4. The others are not needed here.

Character data (`trace_twisted`): for `A`, `B` in `SL₂` with traces `x`, `y`, `c = tr AB`,

```
tr [A, (AB)^w] = 2 + S_{w-1}(c)² (x² + y² + c² − cxy − 4).
```

So `H_w` has the matching equation X (3.6) with `h = S_{w-1}(c)²`, `c` free. The general
statement is `trace_commutator_comb`: if `M = sN − s'` in `SL₂` then
`tr [A, M] − 2 = s² (tr [A, N] − 2)`.

## 2. Two lemmas on tori

**Lemma A (twists along a compressible torus).** Let `M ⊂ X` be a hypersurface, `T ⊂ M`
a torus with collar `T × I ⊂ M`, and suppose `T` bounds a solid torus `Ω ⊂ X` with interior
disjoint from `T`. Then for every class `α` on `T`, cutting `X` along `T × I` and regluing
by the torus twist `(t, s) ↦ (t + ρ(s) α, s)` gives a manifold diffeomorphic to `X`.

Proof. The regluing is surgery on `T` with new meridian `μ + α'`, `α'` the push-off of `α`
in `M`. A neighbourhood of `Ω` is `Ω × I`, meeting the boundary of a neighbourhood of `T`
in a collar. The torus acts on the solid torus, so the rotation of `∂Ω` in the direction
`α` extends to a loop `R_θ` of diffeomorphisms of `Ω`, and `(ω, s) ↦ (R_{ρ(s)} ω, s)` is a
diffeomorphism of `Ω × I`, the identity on `Ω × ∂I`, restricting to the twist. Hence the
gluing map extends over the complement. The framings agree whenever `Ω` leaves `T` along a
third sheet of a triple junction of product type. ∎

**Lemma B (sliding across a fibered solid torus).** In `S¹ × ∂H` let `c = a⁺ # b⁺` be a
band sum of two disjoint curves, and suppose the torus `x × b⁺` bounds, on the outside, a
solid torus in which the circle `x` is a longitude. Then the twist along `x × c` in the
direction `c` is isotopic, in the boundary of `S¹ × H ∪ N(Ω)`, to a twist along `x × a⁺` in
a direction `a⁺ + n x`.

Proof. The boundary of `S¹ × H ∪ N(Ω)` is again a circle bundle with fiber `x`, in which
the foot of `Ω` is a fibered solid torus, and `c` is isotopic to `a⁺` across the foot. The
vertical tori over isotopic curves are isotopic, and the product section over `c` goes to
the product section over `a⁺` plus a multiple of the fiber. ∎

Sources of solid tori:

- A split bar: the external cuff torus `x × d` bounds `x × E`, `E` the separating disk.
- A cap: `γ × m_j` bounds `γ × D²` for every `γ ⊂ T_j²`.
- A cable seam is a cable space (annular base, one cone point of order two, X 521–522).
  Filling one end by a solid torus whose meridian meets the fiber once makes the other
  end bound a solid torus.

## 3. The slot table

Strands are named by the seam of their self-match. From X Table 2 and X (2.3):

| slot | one side | other side | polygon |
| --- | --- | --- | --- |
| `0\|3` | strand 0 | external 03 | 0 |
| `0\|5` | external 03 | strand 5 | 0 |
| `0\|6`, `5\|7` | strands 0, 5 | cable | 0 |
| `1\|3`, `2\|3` | external 12 | strand 3 | 1 |
| `1\|4` | strand 1 | strand 4 | 2 |
| `1\|7`, `4\|6` | strands 1, 4 | cable | 2 |
| `2\|4`, `2\|5` | strand 2 | external 45 | 3 |

At a slot where an external cuff of bar `j` faces a strand of bar `j'`, and bar `j` is
split, the slot torus bounds `x_j × E_j`. The external cuff is the product section, equal
to the marked section minus `(e − k)` times the fiber, `e` the relative Euler number and
`k` the self twist of the seam (M 968–974). The circle factor of the facing bar is a
longitude of this solid torus at `0|5`, `1|3`, `2|3`, `2|4`, `2|5` and its meridian at `0|3`
(`cuffPairing_values`: the pairings are `0, 1, −1, 1, 1, −1`). At the midpoint slots the
count uses `x₃ = 2x₈ − x₁ = 2x₉ − x₂`.

Consequences, by Lemma B, each valid when the named bar is split:

- bar 12 split: `T₀₃` is isotopic to the strand-0 torus (parallel to the core of
  polygon 0), across the solid torus at `1|3` or `2|3`;
- bar 45 split: `T₁₂` is isotopic to the strand-1 torus (core of polygon 2), across
  `2|4` or `2|5`;
- bar 03 split: `T₄₅` is isotopic to the strand-4 torus (core of polygon 2), across `0|5`.

Each isotopy sweeps a region of the split bar which the surgery torus of that bar crosses
in two circles. The dependence is cyclic: `03 → 12 → 45 → 03`.

Solid tori bounded by polygon tori:

- polygon 0, if bar 03 is split: slot `0|3`, solid torus `x₃ × E₀₃`;
- polygon 1, if bar 12 is split: slots `1|3`, `2|3`;
- polygon 3, if bar 45 is split: slots `2|4`, `2|5`;
- polygon 2, if bar 03 is split: a parallel copy of seam 6 in the cable bar, closed at its
  leg 0 by a torus times an arc inside cap 0 followed by `x₃ × E₀₃`. The meridian reads `x₀`
  at slot `0|6` (the self-match `0:3 → 0:6` fixes `x₀`), which is the section of seam 6
  there, so the union is a solid torus. Seam 7 and slot `0|5` give a second one.

## 4. One twist number zero

**Proposition.** If `w₀₃ w₁₂ w₄₅ = 0` then `X(w₀₃, w₁₂, w₄₅) ≅ X(0,0,0)`, for every choice of
the four cap slopes `m_j + ℓ_j`, and all four polygon core tori bound solid tori.

Proof, in `X(0,0,0)` with its three surgery tori and four cap cores.

- `w₀₃ = 0`. Slide `T₄₅` to the strand-4 torus across `0|5` (disjoint from `T₁₂`). Slide
  `T₁₂` to the strand-1 torus across `2|4` (bar 45 is still split in this picture, and the
  strand-4 torus lies near a strand cuff, away from the disk). Both now are parallel to
  the core of polygon 2, which bounds a solid torus because bar 03 is split. Lemma A
  removes both surgeries, one after the other.
- `w₁₂ = 0`. Slide `T₀₃` to the strand-0 torus across `1|3`. It bounds `x₃ × E₀₃` through
  slot `0|3`; Lemma A removes it. This is disjoint from bar 45, so we are in the previous
  case.
- `w₄₅ = 0`. Slide `T₁₂` to the strand-1 torus, then `T₀₃` to the strand-0 torus (the
  strand-1 torus misses the disk of bar 12), remove `T₀₃`, then remove the strand-1 torus
  as in the first case.

Cap slopes: the four cores of `X(0,0,0)` bound solid tori by Section 3; remove the
refillings of polygons 0, 1, 3 first and polygon 2 last, each by Lemma A with support
away from the remaining tori. For the last assertion follow a core through the isotopies:
they are supported near the bar boundaries and the solid tori of Section 3, away from the
cap interiors, and each core bounds a solid torus of Section 3 which misses the final
position of the surgery tori. ∎

Corollaries.

- `X_* ≅ X(0,0,0)`, and `X(U^w, U) ≅ X_*` for all `w` (the case `(w, 0, ±1)`).
- In `X_*` all four polygon cores bound solid tori, so by neck cutting every family of
  parallel core tori is a scalar multiple of the vacuum. This gives the conclusion of
  PI-fable-seed (varying traces on polygons 2 and 3 of `X_*` do not give independent
  classes) without M Lemma 6.1 and Theorem F:6.9, and it holds for every cap slope.
- The sphere `X(w, 0, ±1)` has matched characters with `y ≡ 2` and `x` moving on the curve
  `x − 2 = S_{w-1}(c)² (x − c)²`, while its polygon-0 torus bounds a solid torus. So the
  trace of the polygon carrying the tori varies, the pin can be taken regular semisimple
  at the four slots of polygon 0, and the classes are still scalar. Only the two slots of
  polygon 1 fail. This is the same pattern as PI-fable-seed with the roles of the polygons
  exchanged, and it shows that the first jets at slots off the detecting polygon carry
  the weight in Theorem 8.5 and Section 13.
- Expected, not checked in detail: for a knot `K₀`, `X(K₀, U) ≅ X_*`. The surgery torus
  slides to the strand-0 torus, which bounds a solid torus with the circle factor as
  meridian, and knot surgery there replaces `S¹ × B³` by the complement of a circle in the
  boundary of `E(K₀) × D²` with a two-handle, a Gluck twist of a spun knot at worst. So
  both knots must be nontrivial, as both `h ≠ 0` and `H′ ≠ 0` are required.

## 5. All twist numbers nonzero

No bar has a separating disk. Each polygon torus 0, 1, 3 bounds `S¹ × Σ₁,₁`-like pieces
(for `|w| = 1` the product bar itself) and no solid torus was found. The cable seams only
transfer solid tori between polygons 0 and 2. The caps bound only tori of the form
`γ × m_j`. In `O` the only solid torus is the corner filling, around the exceptional fiber
of seam 7.

The triple `T₀₃, T₁₂, T₄₅ ⊂ X(0,0,0)` is not split (Section 9): the group of its
complement is not generated by three elements, while the complement of every two of the
tori has free group of rank two. So no one of the three tori bounds a solid torus in the
complement of the other two, and the cyclic obstruction of Section 3 is essential. Whether
`X(1,1,1)` is standard is still open, and now needs either an explicit Kirby diagram of
`X(0,0,0)` with the three tori or an invariant. There are precedents for both outcomes
being hard to see: surgery on Brunnian links in dimension three is nontrivial, and the
homotopy spheres obtained from torus surgery in dimension four that have been analysed
(Cappell–Shaneson, Nash) are standard.

## 6. Where the proof could use the knots

Checked against product bars in positions 03 and 12 (treated as the paper treats bar 45):

| Lines | Step | Product bars |
| --- | --- | --- |
| X 2032–2252 | Theorem 5.A | Uses rigidity on the affine line only (PI-fable-prodbar). The realization at X 2130–2138 needs no gluing when a bar has one vertex group. |
| X 3464–3530 | Lemma 6.6, adjoint Gram minors on the free pair (X 3488) and on the link group (X 3500) | The free pair of a product bar has dense image; the second minor is not needed, as for bar 45 (X 3441: no words at the parallel copy of bar 45). |
| X 3549–3774 | Lemma 6.7, Theorem 6.8 | Evaluation at the fixed knot local system is applied only at the knot exteriors. Bar 45 keeps its product handlebody cap `L₄₅`; bars 03, 12 would do the same. |
| X 5388–5400 | Corollary 8.4 | The classical term for bar 45 is a free pair modulo conjugacy; the same description applies. |
| X 6083–6180 | Lemma 10.1 | Ambient dimension `3 + 3 + 3 + 4 = 13`, nine equations, a smooth fourfold. With three product bars the count is the same and the fourfold is the variety `V₄` of X-product-bar Section 1, smooth where the three discriminants are nonzero, with `x, y, X, Y` free coordinates. |
| X 6052, 7954–8026 | Final localization; Section 13, strictness at the three cuffs of each pants | Needs first jets inverted at every slot. Fails when a twist number is zero, since that polygon trace is identically `2`. On `V₄` all four traces are free coordinates. |
| X 8156–8183 | Proof of Theorem 1.2 | No dependence. |

Not re-read: Sections 7–9 beyond the passages above, 11 and 12. These concern the annular
category, the pants pages and the piece `O`, which do not see the bars.

## 7. A remark on the cap slopes

X 702–706 defines the trivialization of each boundary component by isotoping each end
identification to its linear map "in the end collar, independently at the distinct ends".
An isotopy from a torus diffeomorphism to its linear map is unique only up to a loop of
translations, and the shears realizing the twists (X 643–645) are chosen up to homotopy.
So `m_j` is determined modulo `H₁(T_j²)`, and `X(K₀, K₁)` is determined up to the
refillings `m_j + ℓ_j` of Proposition X:2.3. For `X_*` this is harmless by Section 4. For
the knot spheres it means Theorem 1.2 and Theorem M:1.1 must hold for every choice; the
arguments do not appear to use a particular one.

## 8. Formalization targets

1. Done: `trace_twisted`, `trace_commutator_comb`, `twistedExternal_eq_one_iff`,
   `cuffPairing_values`.
2. A `MatchedPinData` on the bars `(H_w, H_{w'}, Σ₁,₁ × I)` and the statement that its
   matched variety is `x − 2 = S_{w-1}(c)²(…)`, `y − 2 = S_{w'-1}(C)²(…)`, with the Fricke
   equation on bar 45; the degenerate member `w' = 0` forces `y = 2`.
3. The realization lemma of X 2130–2138 for a bar with a single vertex group
   (target 1 of X-product-bar Section 8), so that `external_integral_series` runs with no
   `KnotBarPresentation`.
4. Lemma 10.1 for three free pairs: the Jacobian of the nine matching equations has rank
   nine where the three quantities `2zᵢ − (product of the two generator traces)` are
   nonzero.
5. Done at the level of the graph quotient (Section 9): `ExoticS4.TorusTriple`. Open: the
   presentation of Section 9 as a theorem about the spaces of
   `ExoticS4/Paper/Manifold/BarVanKampen.lean`.

## 9. The triple of surgery tori is linked

Lean: `ExoticS4/Spikes/TorusTripleGroup.lean`. Scripts:
`scripts/torus-triple-complement.g` (GAP), `scripts/check-torus-triple-bundle.py`,
`scripts/check-torus-triple.py`.

**The drilled bar.** `H ∖ c_j` is `P × I` with a torus times an interval glued along the
outer cuff, so its group is `⟨a, e, l | [ae, l]⟩`, with `l` the meridian of `c_j` and
`ae` the class of `c_j`. The path between the two cuffs of a strand through the attaching
pants differs from the path along the strand annulus by `l` (X 872–881 with `λ = l`). So
the cuffs of the first pants are `a`, `l a⁻¹ l⁻¹`, `[a, l]⁻¹` and those of the second are
`e`, `l e⁻¹ l⁻¹`, `[e, l]⁻¹ = a⁻¹ [a, l] a`. Filling with twist number `w` imposes
`l = (ae)^w`.

**The graph of groups.** Vertices: `O` with the presentation (2.4)–(2.5), the cable bar,
and the three drilled handle bars `⟨a, e, l | [ae, l]⟩ × ℤ`. Each bar has one seam in the
maximal tree and a stable letter `t` for the other (X 837–843). The edge relations
identify the fibre and the three leg sections of each seam with the circle factor and
the three cuffs above, shifted by fibre powers according to X (2.2) and Tables 1 and 2.
The leg sections are, with `α = (x₅ b)⁻¹` the loop `A` and `x₃ = α² z`:

| seam | fibre | sections (legs) | Euler |
| --- | --- | --- | --- |
| 0 | `p` | `x₆ = b² p q` (6), `x₃` (3), `x₅` (5) | 3 |
| 1 | `y` | `b` (4), `x₇` (7), `(b x₇)⁻¹ y` (8) | 1 |
| 2 | `z` | `b` (4), `x₅` (5), `(b x₅)⁻¹ z` (9) | 1 |
| 3 | `x₃` | `p⁻¹ α` (8), `α z` (9), `p` (0) | 1 |
| 4 | `b` | `x₆` (6), `y` (1), `z` (2) | 2 |
| 5 | `x₅` | `p` (0), `x₇` (7), `z` (2) | 1 |

In each row the sections commute with the fibre and their product is the Euler power of
the fibre; `x₃` is central in `⟨p, q, y, α⟩`, `(p⁻¹ α)² = y x₃` and `(α z)² = z x₃`
(`check-torus-triple-bundle.py`; seam 0 uses the corner relation).

**The caps.** A circuit of X (2.3) is read as in X 844–855, with three additions. A
passage along a self strip reads `l^{∓1}` (conjugated by `t` at the second seam), because
that is the element carrying one cuff of the strand to the inverse of the other. An
external passage reads `a t`. Changing basis at a slot reads `b⁻¹` at `0|6`, `x₅` at `2|3`,
`y⁻¹ b` at `1|3`, `q⁻¹` at `1|7`, and `1` at the other seven. Each cap word is defined up
to the image of `H₁(T_j²)`, which is the cap slope ambiguity of Section 7.

**Checks on the presentation** (GAP, for four choices of cap slopes): the exterior of the
tori in `W` has `H₁ = ℤ⁷` and the complement has `H₁ = ℤ³`; with one twist number zero
the closed manifold has trivial group after Tietze reduction; killing one meridian leaves
a free group of rank two and killing two leaves `ℤ`. These agree with Section 4.

**The quotient.** Killing the image of `π₁ O` and the circle factor and strand meridians
of the three bars leaves seven generators `l₀₃, l₁₂, l₄₅, t₆₇, t₀₃, t₁₂, t₄₅` and the four
cap words

```
l₀₃ t₆₇⁻¹ t₄₅⁻¹ l₄₅ t₄₅ t₀₃,    t₀₃⁻¹ l₀₃⁻¹ t₀₃ t₁₂⁻¹,    l₁₂⁻¹ t₆₇ l₄₅⁻¹,    t₁₂⁻¹ l₁₂⁻¹ t₁₂ t₄₅⁻¹.
```

This group `Γ` does not depend on the cap slopes or on the basing choices above, since
all of those lie in the vertex groups. With `A, B, C` the three meridians and `τ = t₀₃` it
is the one-relator group

```
Γ = ⟨A, B, C, τ | τ = t₄₅⁻¹ C⁻¹ t₄₅ · B C A⁻¹⟩,   t₁₂ = τ⁻¹ A⁻¹ τ,   t₄₅ = t₁₂⁻¹ B⁻¹ t₁₂.
```

**Theorem** (`not_surjective`, `killEquiv03`, `killEquiv12`, `killEquiv45`). `Γ` is not
generated by three elements. Killing any one of `A, B, C` leaves the free group on the
other two.

Proof of the first part. Send `A, B, C` to reflections `x ↦ v − x` of `ℤ/3` and `τ` to a
translation. The relator holds for all `3⁴` choices of the four parameters, because its
Fox derivatives at the character `A, B, C ↦ −1`, `τ ↦ 1` are divisible by three. These
`81` homomorphisms to the dihedral group of order six have the same sign character, and a
group with three generators has at most `27` homomorphisms with a given sign character. ∎

In all `Γ` has `270` homomorphisms to `S₃`, against `216` for a free group of rank three,
and the same count holds for each of the `64` choices of the signs of the six letters `l`
in the cap words (`check-torus-triple.py`), so the conclusion does not depend on
orientation conventions.

**Corollary.** For every choice of cap slopes, the group of the complement of
`T₀₃ ∪ T₁₂ ∪ T₄₅` in `X(0,0,0)` is not generated by three elements. No one of the three
tori bounds a solid torus in the complement of the other two.

The first statement is `ExoticS4.TorusTriple.Complement.not_surjective` in
`ExoticS4/Spikes/TorusTripleComplement.lean`, for the presentation above transcribed from
the GAP script with the cap slopes as parameters: the map killing the vertex generators is
checked on every relator (`toΓ`, `toΓ_surjective`). The presentation itself is a
definition in Lean, not derived from the spaces.

Proof. If `T` bounds a solid torus `V` disjoint from the other two tori, then the group of
the complement of the three is `⟨G, m | [m, κ]⟩`, with `G` the group of the complement of
the other two, `κ ∈ G` the core of `V` and `m` the meridian of `T`. `G` is free of rank
two, so this group is generated by three elements. ∎

**What is not decided.** In every homomorphism of the complement group to `S₃` or `A₄`,
and every epimorphism to `S₄`, `A₅` or `SL₂(𝔽₃)` that was enumerated, the vertex groups
die; in particular the classes of the curves `c_j` and of the circle factors are trivial
there. So the group of the complement may be `Γ` itself, and the linking is carried by the
meridians alone: each `c_j` is, as far as finite quotients see, null-homotopic in the
complement of the three tori, but not through a solid torus. This is the pattern of the
Borromean rings, where each component is null-homotopic in the complement of the other
two after one crossing change of the remaining pair. It gives no information on whether
`X(1,1,1)` is standard: the fundamental group of `X(w)` is trivial whenever `w₄₅ = ±1`
(Theorem X:2.2), and a homotopy sphere has no further classical invariant.
