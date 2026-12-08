# The product-bar sphere against Sections 7 to 13, and as surgery on one torus

Spike `fable-x111` (informal run). Sources: X 448–907 (construction), X 3423–3857
(Sections 6.4–6.6), X 3858–8183 (Sections 7–13 and the proof of Theorem 1.2). Earlier notes:
[X-product-bar](X-product-bar.md), [X-twisted-unknot-family](X-twisted-unknot-family.md).
Lean: `ExoticS4/Spikes/ProductBarPages.lean`, `ExoticS4/Spikes/TorusSingleComplement.lean`. Script: `scripts/torus-single-complement.g`.

## Verdict

The question: is the sphere `X_prod = X(±1, ±1, ±1)` with three product bars standard, is it
excluded by a step of the proof of Theorem X:1.2 that needs the knots, or does the method
apply to it with nothing failing?

**The method applies to it with nothing failing, as far as the text can be read.** After
Section 6 the bars enter the proof in five passages only (Section 1 below). Each was read
with product bars in positions `03` and `12`. One sentence becomes false (X 5520–5521, "three
independent polygon coordinates"), and what it is used for still holds (`pinCharts`).
Sections 7, 9, 11, 12 and 13 do not mention the bars, the knots, or Section 3 at all.
Together with the earlier runs (Sections 5, 6, 10, the algebraic hypotheses in Lean) this
covers every section the proof of Theorem 1.2 passes through.

So if the proof of Theorem X:1.2 is correct, then `X_prod` is exotic: a closed four-manifold
made of a four-holed sphere bundle over a pair of pants, three copies of
`S¹ × Σ₁,₁ × I`, one cable bar and four copies of `T² × D²`, with no knot anywhere,
in which the parallel pairs of the core torus of cap `0` are linearly independent in the
skein lasagna module. The satellite knots `K(p)` are then needed only for the infinite
family of [M] and for the `P¹` form of rigidity. This is recorded as a finding about the
method, not as a result: nothing in this run checks that the bar-independent sections are
correct, and a knot-free exotic sphere obtained this cheaply is a reason for suspicion.

**Whether `X_prod` is standard is still not decided.** What is new on that side
(Section 3): `X(-1, -1, w)` is the result of surgery on a single torus `T ⊂ X(-1, -1, 0)`
whose complement has infinite cyclic group (coset enumeration), and `X(-1, -1, 0) ≅ S⁴` by
the proposition of the earlier note. So the paper's method, if correct, says that
multiplicity-one surgery on a torus in `S⁴` with knot group `ℤ` gives an exotic sphere, and
in particular that this torus is smoothly knotted. Conversely `X_prod` is standard as soon
as this one torus bounds a solid torus in which `c₄₅` is a longitude.

**Correction (PI-fable-zstd).** `X(-1, -1, 0) ≅ S⁴` is not proved: the earlier note proves only
that members with a zero twist number are diffeomorphic to `X(0, 0, 0)`, and nothing shows that
`X(0, 0, 0)` is standard. Read "torus in `S⁴`" below as "torus in `X(0, 0, 0)`". The knot group `ℤ`
is a coset enumeration and covers only the sign pattern `(-1, -1, ·)`.

The exact chain of evidence for "nothing fails" is in Section 2. The bar-independent claim
that carries the weight is isolated in Section 4, with a concrete consequence that can be
tested without the bars.

## 1. Where the bars enter after Section 6

Method: every line of X 3858–8183 matching `knot`, `E(K`, `K0`, `K1`, `satellite`,
`companion`, `holonom`, `local system`, `prime`, `bar 03`, `bar 12`, `bar 45`, `framed bar`,
`handle bar`, `product`, `punctured torus`, `free pair`, `Proposition 3.x`, `Lemma 3.1`,
`Lemma 6.6`–`Theorem 6.8` was read in context.

| Lines | Passage | With product bars at `03`, `12` |
| --- | --- | --- |
| X 3423–3447, 3464–3530 | Section 6.4, Lemma 6.6. `Q = V(Σ_{K03}) ⊗ V(Σ_{K12}) ⊗ V(∂H⁴⁵)`; words on each `Σ_K` in the link or companion group; "No words are required at the parallel copy in `Q` of the surface of bar 45"; "At 45 they are the collar identities". | Use a parallel copy of `∂H` for all three bars. The nine-word Gram minor in the free pair (X 3484–3497) needs a dense image, which a free pair has. The second minor, in the link group (X 3498–3500), is not needed. |
| X 3540–3546, 3735–3774 | Sections 6.5–6.6, Theorem 6.8. `L_j` for `j = 03, 12` is the cap of the added boundary handle paired with the evaluation `ε_{T,ρ}` at the fixed knot representation; "`L₄₅` [is] the original product handlebody cap"; "On bar 45 the parallel `Q`-cut carries its ordinary collar module ... Contract the collar by co-Yoneda". | `L₀₃`, `L₁₂` are product handlebody caps. Lemma 6.7 (evaluation at a fixed local system) is not used. `Q_knot` is empty. |
| X 4931–4934, 5388–5400 | Section 8 preamble, Corollary 8.4. Bars `03`, `12`: "one freely varying arc holonomy per color". Bar `45`: "The graph of the product handlebody 45 has rank two, so its classical term uses two holonomies modulo simultaneous conjugacy. On the prescribed chart this is a free quotient." | Three free quotients. The estimate (8.2) is the graph estimate, the same for every graph. |
| X 5426, 5470–5476, 5505–5545 | Theorem 8.5(2) for the punctured torus page, and its chart: `d² = w`, `z² − xyz + xy(x + y − 2 − d) = 0`, discriminant `xy((x−4)(y−4) + 4(d−2))`, norm `((x−4)(y−4) − 8)² − 16w`. "For the punctured torus the two self traces and the external trace use three independent polygon coordinates. The generic polygon trace assignments avoid these divisors." | **The quoted sentence is false for a product bar at `03`.** By X (2.3) polygon `0` carries the self strip `0_s` and the external strip `0` of bar `03`, so `w = x` there (the commutator trace is the trace of `a`). For bar `12` the coordinates are `(X², Y²; y²)` and for bar `45` `(X², x²; Y²)`, independent. The conclusion survives: on the diagonal `w = x` the norm is `((x−4)(y−4) − 8)² − 16x`, not identically zero, and at the matched rational pin of `ProductBar.fuchsianRep` every chart condition holds for all three bars and both signs of each external trace (`pinCharts`). The statement of 8.5(2) over the ring of three squared-trace jets is then used after base change along the diagonal, exactly as the paper does for pants ("still nonzero on any of the prescribed coordinate diagonals", X 5518–5520). |
| X 6037–6039, 6049–6050, 6083–6143 | Section 10.1, Lemma 10.1. "one [framed element] in each of bars 03 and 12, and a free pair up to conjugacy in bar 45"; the chart is "the product of an open of the surface (3.6)–(3.7) with `G_m²`". | The chart is the fourfold `V₄` of [X-product-bar](X-product-bar.md), Section 1, with `x, y, X, Y` free coordinates. Rank nine of the Jacobian: `ProductBar.Jacobian.rankNine`. |

No other passage. In particular:

- Section 7 (X 3858–4929, annular heart, arc group) and Section 9 (X 5723–6011, cable
  space) contain no reference to a bar.
- Sections 11 and 12 (X 6731–7953) concern `O` and the four-holed page only.
- Section 13 (X 7954–8155) and the proof of Theorem 1.2 (X 8156–8183) use Theorem 10.6,
  Theorem 11.1, Theorem 8.5 for pants, and Lemma 10.1. The last sentence of the proof needs
  `t = x²` transcendental over the constants on the chart, true on `V₄`.
- The pants pages of the six product seams see the polygons `(0,0,0)`, `(1,2,2)`, `(1,3,3)`,
  `(0,1,1)`, `(2,3,2)`, `(0,3,0)` at their cuffs (Table 1 with (2.3)). These diagonals are
  the same for every choice of bars. `pinCharts` checks the reducibility polynomial
  `(x + y + w − 4)² − xyw` on each at the product-bar pin.

## 2. The chain of evidence

For the statement "the one-colour proof of Theorem X:1.2 goes through for `X_prod`":

1. `X_prod` is a homotopy sphere: Theorem X:2.2 needs only that the self circles normally
   generate each bar group. `π₁ X(-1,-1,-1) = 1` also by coset enumeration (Section 3).
2. Matched pin: `ProductBar.fuchsianRep_matched`, with `Nondegenerate`.
3. Rigidity in the form used (affine line, X 2206–2207):
   `ProductBar.externalAffineRigid`, `rigidity_forms_differ`. The `P¹` form fails
   (`not_externalRigid`), and is not used in one colour.
4. Theorem 5.A and Section 6 read with product bars: [X-product-bar](X-product-bar.md),
   Section 5; [X-twisted-unknot-family](X-twisted-unknot-family.md), Section 6; this note,
   Section 1 rows 1–2.
5. Sections 7 and 9: independent of the bars.
6. Section 8: Corollary 8.4 and Theorem 8.5 with three free pairs; chart conditions
   `pinCharts`; identities `torus_relation`, `torus_discriminant`, `torus_norm`.
7. Lemma 10.1: `ProductBar.Jacobian.rankNine`; `x, y, X, Y` free on `V₄`.
8. Theorem 10.6, Sections 11–13: independent of the bars.

Not covered by any of this: whether items 5 and 8, and Sections 5 and 6, are correct. They
are the same text for the knot spheres.

Two remarks on the family.

- *Signs.* The product bar is `H₁` and also `H₋₁` (the marked handlebody
  `(Σ₁,₁ × I; a × 0, a′ × 1, ∂Σ₁,₁ × I)` has the orientation-reversing symmetry
  `r × id`, `r` a reflection of the torus preserving `a` and `a′`). The closed manifolds
  `X(ε₀₃, ε₁₂, ε₄₅)`, `ε = ±1`, need not be diffeomorphic for different sign patterns:
  reflecting one bar changes its attaching map by `−1` on the two seams, which does not
  extend over `O` one seam pair at a time. Reflecting the base and the fibre of the bundle
  simultaneously conjugates both monodromies to their inverses along the inverse loops, so
  `X(w) ≅ X(−w)` is expected for the simultaneous change of all three signs (not checked
  through the corner filling and the cap trivializations). The hypotheses of the method
  depend on `|w_j|` only (`h = S_{w−1}(c)²`).
- *Handles.* `O` has handles of index `0, 1, 2, 3` in numbers `1, 5, 7, 1`. Relative to
  its attaching region a handle bar has `1, 3, 2` handles of index `1, 2, 3`, the cable bar
  `1, 2, 1`, and a cap `1, 2, 1` of index `2, 3, 4`. So `X_prod` has a decomposition with
  `1, 9, 22, 16, 4` handles of index `0, …, 4`. This is small enough for a machine
  triangulation (Section 5).

## 3. `X_prod` as surgery on one torus with infinite cyclic group

`scripts/torus-single-complement.g` uses the presentation of
[X-twisted-unknot-family](X-twisted-unknot-family.md), Section 9. For twist numbers `w` let
`G_i(w)` be the group of the complement of the surgery torus `T_i` after the other two bars
have been filled with twist numbers `w_j`. Cap slopes zero.

| `w` | `π₁ X(w)` | `G₁` | `G₂` | `G₃` |
| --- | --- | --- | --- | --- |
| `(−1, −1, −1)`, `(−1, −1, 2)` | trivial (enumeration) | open | open | **generated by the meridian** (index 1), so `≅ ℤ` |
| `(1, 1, 1)`, `(1, −1, 1)` | enumeration does not close | open | open | open |

In every case `H₁(G_i) = ℤ`, and `G_i` has no epimorphism onto `S₃`, `A₄`, `S₄`, `A₅`,
`PSL(2, 7)`. "Open" means the enumeration over the meridian subgroup did not close in two
million cosets; the groups may still be cyclic. The asymmetry between the signs is one of
presentation: with `l = (ae)^w` the cuff word `l a⁻¹ l⁻¹` is a conjugate of `a⁻¹` by `e⁻¹`
for `w = −1` and by `ae` for `w = 1`.

**In Lean.** `ExoticS4/Spikes/TorusSingleComplement.lean` defines `G = G₃(−1, −1, ·)` and
the groups `Filled w` of `X(−1, −1, w)` as presented groups. Proved without hypothesis: the
degree `toInt : G → ℤ` sending `l₄₅` and `t₆₇` to `1` and the other sixteen generators to
`0` is a surjective homomorphism, so the meridian has infinite order
(`meridian_zpow_injective`). Proved from the hypothesis `MeridianGenerates` (index one):
`toInt` is an isomorphism, `a₄₅ = e₄₅ = 1`, and `Filled w` is trivial for **every** `w`
(`subsingleton_filled`), not only for the two values enumerated above. The hypothesis is
equivalent to seventeen word equations (`meridianGenerates_iff`): the sixteen generators of
degree zero are trivial and `t₆₇ = l₄₅`.

The hypothesis itself is not certified in Lean. GAP closes the enumeration over `⟨l₄₅⟩`
only with a table of about 1.1 million cosets, a proof-logging enumeration written for
this run did not close (Felsch strategy to 50 000 cosets, HLT to 400 000), and Tietze
reduction stops at the three generators
`q`, `t₆₇`, `t₀₃` with thirteen relators of length up to 136, after which GAP no longer
closes within four million cosets. So the collapse `G ≅ ℤ` is not a short consequence of
the relators in the way the linking statement for the triple was, and a certificate needs
a derivation found by other means.

**Consequence.** Write `T = T₄₅ ⊂ X(−1, −1, 0)`. By the proposition of
[X-twisted-unknot-family](X-twisted-unknot-family.md), Section 4, `X(−1, −1, 0) ≅ X(0,0,0)`,
which is `S⁴`. The torus `T` has knot group `ℤ`, generated by its meridian, both circles of
`T` are null-homotopic in the complement, and

```
X(−1, −1, w)  =  surgery on T with new meridian  μ + w c₄₅,     w ∈ ℤ.
```

- If `T` bounds a solid torus with interior disjoint from `T`, then every `X(−1, −1, w)` is
  `S⁴` (Lemma A of the earlier note, with its proviso on framings). So `X_prod` is standard
  as soon as this one torus is smoothly unknotted.
- If Theorem X:1.2 holds for `X_prod`, then `T` is a torus in `S⁴` with infinite cyclic knot
  group which is not smoothly unknotted, and already multiplicity-one surgery on it is
  exotic. To my knowledge no smoothly knotted torus in `S⁴` with group `ℤ` is known.

Why `T` is not visibly unknotted. In `X(−1, −1, 0)` bar `45` is split, with separating disk
`E`, and `c₄₅ = a⁺ # e⁺` crosses `E` twice with opposite signs. The trivialization
`X(−1,−1,0) → X(0,0,0)` slides `T₁₂` across the solid torus `x₄₅ × E′` (slot `2|4`), which `T`
crosses in two core circles `K₁`, `K₂` with opposite orientations. An ambient isotopy drags
two annuli of `T` along. Tubing the solid torus along the annulus of `T` between `K₁` and
`K₂` gives `x₄₅ × Σ₁,₁`, the product bar: the genus is exactly what the twist creates. The
linking result of the earlier note (`TorusTriple.not_surjective`) says the tubes cannot be
removed before the other two surgeries; it says nothing after them, and the group `ℤ` is
what one would see if they can.

A second description, for orientation. With product bars every strip curve of a bar lies
on a polygon (three strips per bar, nine in all, on the four polygons), and a properly
embedded disk in a bar with boundary in a strip or pants is parallel to a strip curve. So
a compressing disk for a polygon torus inside a bar forces that polygon trace to be `2`,
which the hypotheses exclude. Each strip curve `d_j`, `a_j`, `b_j` bounds a once-punctured
torus instead (`Σ_a ⊂ ∂H` for `d`), whose two generators are again strip curves or circle
factors, without end. In terms of the bundle the cores are
`C₀ ∼ p × C ∼ {p,q} × A ∼ {p,q} × B`, `C₁ ∼ y × A ∼ z × A`, `C₂ ∼ y × B ∼ y × C`,
`C₃ ∼ z × B ∼ z × C` (boundary curve of the fibre times boundary curve of the base).

## 4. The bar-independent claim that carries the weight

Theorem X:11.1 (X 6741–6752): over `R′_o`, the vacuum algebra of `Y′ = Y ∖ seam 3` with the
ordinary localization, the cofiber of `R′_o → K_O(e)_o` has relative bound zero. "Throughout
this section `N` may be any right `R′_o`-module. For `N` with `H_{δ<0}(N) = 0`, the cofiber
estimate gives an injection `H⁰_δ(N) → H⁰_δ(N ⊗ K_O(e)_o)`." Section 13 then passes from `R′`
to `R` by strict maps in the positive sector.

Nothing here depends on the bars, and the statement is strong. Applied to the regular
module it says, provided `R′_o` itself has no cohomology in negative `δ` (the seam vacuum
algebras are nonnegative by Theorem 8.5; for the sewn algebra `R′_o = (R^{b3})_o` of X 6787
this is not stated separately, and the proof of Theorem 13.1 at X 8139–8145 tests the
regular module of the smaller algebra `F′` in this way):

> (∗) The degree-zero part of the vacuum algebra of `Y′`, localized at the pin, acts freely
> on the empty filling of `O`.

By Theorem 8.5(2) the degree-zero part of the vacuum algebra of a product seam `S¹ × P` is
the arc algebra of the character variety of the free group `π₁ P`, which contains the class
`t_γ = tr² ρ(γ)` of the pair of tori `S¹ × γ` for every loop `γ` in `P × I`. These map to the
degree-zero part of `R′_o` (that the map is injective for a single seam is expected from
flatness over the slot rings and is not checked here).

**The seam groups do not inject into `π₁ O`.** Seam `5` is `S¹_C × F_stat`, with `F_stat` the
stationary pants over `C`, cuffs `p`, `u = qy` (the node) and `z = (pu)⁻¹`; `p` and `u` are
free generators. In `π₁ O`, by X (2.4)–(2.5):

```
u p u⁻¹ = q⁻² p q²,   [u, q²] = 1,   q⁶ central in ⟨p, q, y⟩   ⟹   [u³, p] = 1.
```

Lean: `seamFive_commute` (from the relations alone, in any group), `free_not_commute`. The
centrality of `q⁶` uses conjugation by `b`, the monodromy around the other boundary circle.
Similarly in seam `1 = S¹_y × (base)` the loops `x₇³` and `b⁻¹ x₇ b` commute in `π₁ O`, and the
image of seam `7` is virtually abelian (X 783–785).

So `γ₀ = [u³, p] ⊂ F_stat × I` is essential in the seam and bounds a disk in `O`. The function
`t_{γ₀} − 4` is a nonzero element of the classical algebra of seam `5` (it is not `0` at an
irreducible pair in general position). Hence:

> (∗) implies that the pair of tori `S¹_C × γ₀` in `O` is not `4` times the empty filling
> (after the localization at the pin), although `γ₀` is null-homotopic in `O`.

This is not a contradiction: a null-homotopy of `γ₀` in a four-manifold gives an embedded
disk, but it need not be disjoint from the torus nor invariant in the `S¹_C` direction, and
skein classes of tori are not homotopy invariants. It is, however, a statement about `O`
alone, of exactly the kind that fails when a boundary acts through a Lagrangian (for
`S¹ × handlebody` the meridian tori of the boundary give `t − 4 ↦ 0`), and it can be attacked
by a direct computation in `O`: `O` is `(M_B ⊔ M_C) × I` with one one-handle, three
two-handles along the fibre loops `p`, `q`, `y` transported across the band, and the corner
filling. The paper's own route is Sections 11 and 12, about 1200 lines.

The same remark shows where the control of the knot-free examples sits. For `X(w, 0, ±1)`
(polygon `0` torus bounds a solid torus although its trace varies) the polygon `1` slots
`1|3`, `2|3` both lie on seam `3`, the seam omitted in `Y′`. So Theorem 11.1 can hold there,
and the collapse has to come from the passage `R′ → R` of Section 13, which is where
regular semisimplicity and the first jets at the three cuffs of seam `3` are used. That is
consistent with the pattern recorded in PI-fable-twist.

## 5. What would decide it

1. *Standardness by machine.* A triangulation of `X_prod` from the pieces (bundle over
   pants, three `S¹ × Σ₁,₁ × I`, cable bar, caps) and simplification in Regina, or a Kirby
   diagram with the `9` one-handles and `22` two-handles fed to a handle-diagram
   triangulator. A positive answer refutes the method for the knot spheres too, since no
   step separates them. A failure to simplify proves nothing.
2. *The single torus.* Show that `T ⊂ X(−1,−1,0)` bounds a solid torus. The group is `ℤ`,
   so there is no classical obstruction. The first thing to try is the ribbon-type
   description: `T` is `T₄₅` with two tubes following `T₁₂`.
3. *The claim (∗).* Compute the class of the torus pair `S¹_C × [u³, p]` in the lasagna
   module of `O`, or of a smaller piece of `O` in which `[u³, p]` already bounds.

## 6. Formalization targets

1. Done: `pinCharts`, `torus_relation`, `torus_discriminant`, `torus_norm`,
   `seamFive_commute`, `relations_O`, `free_not_commute`.
2. A `MatchedPinData` on `ProductBar.barGroups` at `fuchsianRep` and the statement of
   Theorem 8.5(2) for the three product bars on it, with the diagonal `w = x` for bar `03`
   made explicit in the statement (`ChartConditions` is the hypothesis).
3. `seamFive_commute` as a statement about the actual group of `O`
   (`ExoticS4/Paper/Manifold`): the image of `π₁(seam 5)` in `π₁ O` is a proper quotient.
4. The presentation of `G₃(−1, −1, ·)` and the equality `G₃ = ⟨meridian⟩` as a Lean theorem
   about a presented group (a Todd–Coxeter certificate, index one), as was done for the
   triple in `TorusTripleGroup.lean`. Partly done in `TorusSingleComplement.lean`: the
   presentation, the degree, and the reduction of `π₁ X(−1, −1, w) = 1` for all `w` to
   `MeridianGenerates`. The certificate is open (Section 3).
5. Theorem X:11.1 stated in Lean for an arbitrary right module, with (∗) as a corollary, so
   that the bar-independent content is a single named statement.

## 7. The test of (∗) as a Lean statement (formalization run `fable-f1h`)

`ExoticS4/Lib/Homological/DGCat/RegularModule.lean`,
`ExoticS4/Paper/PageEstimate/RegularModule.lean`, `ExoticS4/Spikes/SeamFiveTrace.lean`.

- `LeftModule.regular_injective_of_cofiber_bound`: for any dg category `C`, object `a`, left
  module `L` and closed `x ∈ L a` of bidegree `(0,0)`: if the cofiber of `Hom(a,-) → L`,
  `f ↦ f • x`, has relative bound zero and `Hom(c, a)` has no cohomology in negative `δ` for
  every `c`, then a class of `H⁰_δ(End a)` that kills `x` on cohomology is zero. This is
  X 6753–6757 with `N` the regular module, after the co-Yoneda contraction.
- `PageEstimate.RegularFreeness P` is (∗) as a `Prop`; `PageEstimate.regularFreeness` derives it
  from `thm_11_1` and `(P.R3o.coyoneda P.pt3o).CohGE 0`. `PageEstimate.kills_empty`: under (∗) a
  `(0,0)`-cocycle `τ` of `R′_o` with `τ • k_O` a coboundary is a coboundary.
- `trace_cubeCommutator`: `tr [B³, A] − 2 = (y² − 1)² (tr [A, B] − 2)` in `SL₂`. So on the
  characters of seam 5, with `x = tr p`, `y = tr u`, `z = tr pu` and
  `κ − 2 = x² + y² + z² − xyz − 4`,

  ```
  tr² ρ([u³, p]) − 4  =  (y² − 1)² (κ − 2) · ((y² − 1)² (κ − 2) + 4)      (seamFiveDefect).
  ```

  It is nonzero at the product-bar pin for every placement of polygon `3` on the three cuffs
  and all signs (`seamFiveDefect_pin`), so it is a unit of the localized classical algebra. It
  vanishes on every representation of a group with the relations (2.4)–(2.5)
  (`seamFiveDefect_O`).

**The test does not need Theorem 11.1.** The ordinary localization inverts every polynomial
in the order-zero squared traces of the slots that is nonzero at the pin (X 6043–6045), and
the classical algebra of the pants is finite étale over that ring (Theorem 8.5(2)). The
function `seamFiveDefect` is nonzero at every point over the pin (all signs in
`seamFiveDefect_pin`), so its image `τ ∈ R′_o` is a unit on cohomology. A unit cannot kill a
nonzero class (`LeftModule.exists_primitive_of_unit_act`,
`PageEstimate.emptyFilling_primitive_of_unit`). Hence, with no estimate used:

> In `H(K_O(e)_o)` the pair of tori `S¹_C × [u³, p]` equals `4` times the empty filling of `O`
> if and only if the empty filling of `O` is zero there.

The paper needs the empty filling of `O` to be nonzero after the ordinary localization: it is
the image of `1` under the injection of X 6753–6757 for `N = R′_o`
(`PageEstimate.emptyFilling_ne_zero`), and the detection passes through it. So the paper is
committed to the following statement about `O` alone (`unit_act_emptyFilling_ne_zero`):

> (∗∗) After the ordinary localization at the pin, the skein class in `O` of the pair of tori
> `S¹_C × γ₀` is not `4` times the empty filling, where `γ₀ = [u³, p]` is null-homotopic in
> `O`. Equivalently, the localized module of `O` is nonzero at a character of seam 5 that does
> not extend to a representation of `π₁ O` (`seamFiveDefect_O` against `seamFiveDefect_pin`).

Two things are assumed in reading the class of `S¹_C × γ` as `tr² ρ(γ)` for the non-simple
loop `γ₀`: that the identification of Theorem 8.5(2) of the degree-zero seam algebra with the
classical algebra sends the torus pair over any loop of `F_stat × I` to its squared trace (as
in Section 4), and that the map from the seam algebra to `R′_o` is unital. Neither is in Lean.

The dichotomy for the next informal run is therefore sharper than "is the class torsion":
either (i) the localized empty filling of `O` is zero, and then Theorem 11.1 and the detection
both fail, for every choice of bars; or (ii) skein classes of tori `S¹ × γ` in `O` are not
determined by the free homotopy class of `γ` in `O` even after localization, at a loop that
bounds a disk. Statement (ii) is what a correct proof must contain somewhere, and it is a
statement in which the bars do not occur.

**Follow-up (run `fable-empty-filling`).** The test is examined in
[X-empty-filling-of-O](X-empty-filling-of-O.md). Outcome: (i) does not happen inside the
paper's framework, because the regular-module case of Theorem X:11.1 needs only the absolute
lower bounds of Sections 7 and 9; (ii) is the expected behaviour, and the null-homotopy of
`[u³, p]` gives no lasagna relation. The test does not probe the relative page estimate.
