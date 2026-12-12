# Degree one in the page category and the first page of the trace of `W_B`

Spike `fable-f1h-ext1` (informal run). Sources: X 3921–4046 (Proposition X:7.2 and the cut
complex), X 4202–4290 (Proposition X:7.3), X 4399 (Lemma X:7.4), X 5796–5935 (Propositions
X:9.2, X:9.3), X 6741–6903 (Theorem X:11.1, Lemma X:11.2), X 7153–7310 (Section 11.5).
Earlier note: [X-page-trace-support](X-page-trace-support.md), whose Sections 1(c), 3 and 5
are corrected here. Scripts: `scripts/four_holed_surfaces.py`,
`scripts/check-page-first-extensions.py` (needs numpy:
`uv run --no-project --with numpy python3 scripts/check-page-first-extensions.py`).

## Verdict

**Item 1 (`Tor₂^A(κ, H¹_δ V(z, g_C)_o)` for the weight-one pass) is not decided.** The run
found that the question was posed on a first page that is incomplete, repaired the first
page, built an engine for its entries, and computed them at `μ = γ_(1,1)` and
`μ = γ_(2,1)`. Nothing computed contradicts Theorem X:11.1. Five results.

1. *The earlier note's formula (1.1) is only the part of bar length zero.* In the trace
   `∫^w hom(w, σw ⊗ g)` computed on the simples, a chain `(f₁, …, f_n; m)` with every `f_i`
   of `δ = 1` and `m` of `δ = 0` has total degree `δ = 0`. So `H⁰_δ` of the trace is the
   kernel of the bar differential on all these chains, and (1.1) is its summand `n = 0`. The
   map whose cokernel the earlier note called `H¹_δ` is the same differential at `n = 1`,
   and its kernel was overlooked. The statement "`H⁰_δ` of the coend is the coend of
   `H⁰_δ`" (Section 1(c) there) is false in general: for `σ = 1`, `g = 1` on an annulus the
   chains `(θ; 1)` with `θ` the class of bidegree `(−1, 2)` of Lemma X:7.4 are the jets of
   X 5903, which are in `H⁰_δ` and not in `H^{0,0}`. Consequently "`H⁰_δ V(g_B, g_C)_o = 0`
   at labels crossing the node" was proved only for the summand of bar length zero
   (Section 1).
2. *Homological degree zero of the page category is the surface category.* For planar
   generators `w, w'` the part `h = 0` of `H hom_D(w, w')` is `BN(F)(w, w')`, the dotted
   surfaces in `F × [0,1]` modulo the Bar-Natan relations. Hence the classes of bidegree
   `(0, 1)` between irreducibly labelled multicurves are spanned by pairs of pants: a simple
   `S_k(γ) ⊠ P` has an arrow of bidegree `(0, 1)` exactly to the simples
   `S_{k±1}(γ) ⊠ P'` where `P'` differs from `P` by `±1` at the two punctures on one side
   of `γ` (and from a peripheral simple to `γ ⊠ P'` for every `γ`). There is no arrow of
   this bidegree between labels on two different essential curves. Each such arrow is
   nonzero (Section 2). This answers the question about `μ = γ_(1,1)` with label `yp` or
   `zq`: `L_μ` is not a subobject of `σL_μ ⊗ z`, it sits directly under the layer of
   `S₂(γ_(1,1))` when that layer is the socle, with a nonsplit extension by a pants class,
   and it has arrows of bidegree `(0, 1)` to the peripheral simples of the constant layer.
3. *Degree `h = 0` alone is not enough, and the framework says where the rest is.* The
   cube of `γ_(2,1) ⊗ c_C` has, in the surface category, a class of bidegree `(0, 0)` from
   the unit: `1 ⊗ X − X ⊗ 1` on the two contractible circles of one state. Bending and
   Proposition X:7.2(2) exclude it (`Hom^{δ=0}(γ_(2,1), c_C) = 0`). So the framework needs
   a nonzero secondary differential from this class to the class of bidegree `(−1, 2)` in
   `Hom(1, S₂(c_B))`. Geometrically it is the transport of the dot once around `c_B`, and
   it is nonzero if that loop represents the generator `dX` of
   `HH₁(k[X]/X²)` (Section 3). This is a finite test of Section 7 of X that does not
   depend on the bars. It is not computed here. (Computed in the run `fable-f1h-cut`:
   the differential is `± dX`, see [X-cut-complex-unit-class](X-cut-complex-unit-class.md).)
4. *First page at `μ = γ_(a,1)`, `a = 1, 2`* (Section 4). `Hom^{δ=0}(L_μ, σL_μ ⊗ z) = 0`
   (Theorem B of the earlier note, now at the level of morphisms, for both orders of
   stacking). The part of `Hom^{δ=1}(L_μ, σL_μ ⊗ z)` in internal homological degree zero
   is one class in bidegree `(0, 1)` for the peripheral labels `p`, `q`, `zq` and two for
   `yp`. For `a = 1` and `z` stacked over `σL_μ` there are chains of bar length one and
   total degree `δ = 0`, through the top layer `S₂(γ_(1,1))`. Their first face is zero and
   their second face is injective, so they give no class of `H⁰_δ`. For `a = 2` there is no
   chain of bar length one at `μ` at all.
5. *`S_4(c_C)`* (Section 5). The class of `δ = 0` predicted by the earlier note exists for
   one of the two orders of stacking only, in bidegree `(4, −4)`. For the other order the
   earlier note left open whether the bottom layer splits off. It does not: there is no
   class.

**Item 2 (the trace formula (H4)).** X does display the formula, for the cable space:
`R_cab ≃ Tr_D(T)` with `Tr_A(P) = ∫^z hom_A(z, Pz)` (X 5855–5860) and, with a label,
"the self-gluing Hom from the vacuum has coefficient `z ↦ Φ(z) ⊙ W`" (X 5927–5929). (H4)
is this formula for the four-holed page instead of the pair of pants, so it is an input the
paper itself uses, not an extra assumption of these notes. Three consistency checks pass
(Section 5): bending between the two forms of the Hom groups, on 16 diagonal groups and
on the chains of Section 4; the vacuum ring
(the classes `x_n x_{pq}` and `x_n x_y x_z` with squares the products of slot classes); and
the handedness at `S_4(c_C)`. A check against the two seams of `W_B` on a label crossing the
node is not available: Proposition X:9.3 treats the vacuum of the cable space only, and the
paper reaches labels crossing the node only through Sections 11.2 to 11.6.

**Item 3 (statements of X).** Nothing in X is refuted. Proposition X:7.2(2) and Theorem
F:1.1 are shown to require the secondary differential of result 3. Theorem X:11.1 at
`N = κ` is open at labels crossing a node: the row `δ = 0` is not known to vanish
(result 1), only its part of bar length zero. Nothing here depends on the bars, so nothing
separates `X_prod` from the knot spheres.

## 0. Conventions

As in the earlier note: the pillowcase with punctures `z, y, p, q`, the curves `γ_(a,b)`,
`c_B = γ_(1,0)`, `c_C = γ_(0,1)`, the half twist `σ(a, b) = (a + b, b)`. `D = C(F × I)`,
simples `L_μ`, shifts `⟨j, −j⟩`, `Hom(L, G⟨b⟩)^x = Hom(L, G)^{x − b}`. A cube of a stack with
`n` crossings has heights `j ∈ [−n/2, n/2]`, a state of height `j` is a sum of shifts
`⟨j, −j⟩` of planar generators, a contractible circle is `1⟨0, 1⟩ ⊕ 1⟨0, −1⟩`. The weight-one
pass is `z = c_C ⊠ V_q ⊠ V_y`, and `Φ = σ(−) ⊗ z`. A simple `μ = γ_(a,1) ⊠ P` has
`Hom(L_μ, ΦL_μ) ≠ 0` only if `P` has an odd number of strands at `p` and `q` together (the
class of the boundary must vanish mod 2). `E^{(h,q)}(μ, ν)` is the part of bidegree `(h, q)`
of `H hom_D(L_μ, L_ν)`.

## 1. The first page of the trace, corrected

Compute `∫^w hom_D(w, Φw)` by the normalized bar complex over the simples. A chain of bar
length `n` is `(f₁, …, f_n; m)` with `f_i : L_{μ_{i−1}} → L_{μ_i}` reduced and
`m : L_{μ_n} → ΦL_{μ_0}`. Bar length `n` lowers `h`, hence `δ`, by `n`, and by (H2) every
reduced `f_i` has `δ ≥ 1`. So the complex is in `δ ≥ 0`, and

```
C⁰ = ⊕_n ⊕ E¹(μ_0, μ_1) ⊗ … ⊗ E¹(μ_{n−1}, μ_n) ⊗ Hom^{δ=0}(L_{μ_n}, ΦL_{μ_0}),
H⁰_δ ⊆ ker(d : C⁰ → C¹),
```

where `E¹` is all of `δ = 1`: bidegrees `(0, 1)`, `(−1, 2)`, `(−2, 3)`, … The differential
on bar length one is

```
d(f; m) = m ∘ f − (−1)^{…} Φ(f) ∘ m   ∈   Hom^{δ=1}(L_μ, ΦL_μ) ⊕ Hom^{δ=1}(L_ν, ΦL_ν),
```

(the first face and the second face). On the first page there is no differential into
`C⁰`, so `H⁰_δ` of the first page is the whole kernel. Bar length zero has zero
differential and contributes (1.1). The other lengths contribute the cycles. Higher pages
only shrink the kernel.

*What a cycle of bar length one is.* Let `f ∈ Ext¹(L_μ, L_ν⟨1⟩)` and
`m : L_ν⟨j⟩ ⊂ soc ΦL_μ`. The first face vanishes when the extension `X_f` of `L_μ` by `L_ν`
embeds in `ΦL_μ` over `m`, the second when `m` lifts along `ΦX_f → ΦL_μ`. If both hold
there is a map `X_f⟨j−1⟩ → ΦX_f` of `δ = 0` that does not preserve the socle filtration, and
its trace is a class of `H⁰_δ` in bidegree `(j − 1, 1 − j)` not seen by (1.1).

*Where this was already visible.* For `Φ = 1` and an annulus, `(θ; 1)` with
`θ ∈ E^{(−1,2)}(L, L)` is a cycle of bidegree `(−2, 2)`. These are the jets: X states
`J_legs = H⁰_δ E_legs` (X 5903) with jets of even `q` in `δ = 0` (X 5952). So
`A_B = ⊕ k[L_μ]` of the earlier note is `H^{0,0} End(e)`, not `H⁰_δ End(e)`.

*Consequences for the earlier note.*

- Theorem B (support of the summand of bar length zero) and Theorem C (the node class
  kills it) stand as stated for that summand.
- The corollary "`H⁰_δ V(g_B, g_C)_o = 0` if `t(pin) ≠ 0`" is not proved. What is proved:
  the summand of bar length zero vanishes after localization.
- In Section 5 there, the second page is `Tor^{H(R)}(κ, H(V))` over the bigraded ring
  `H(R)`, whose part of `δ = 0` contains the jets, not only `A = H^{0,0}(R)`. The statement
  "the first place where (T-res) can fail is `Tor₂^A(κ, H¹_δ V_o)`" presupposed that the
  row `δ = 0` vanishes.

So the order of business for (T-res) at the weight-one pass is: first `ker d` on `C⁰` (is
there a class of `δ = 0` of positive bar length that survives localization), then `H¹_δ`.

## 2. Homological degree zero is the surface category

**Proposition.** For planar generators `w, w'` of `D` and every `q`,
`H^{0,q} hom_D(w, w') = BN(F)(w, w')_q`: dotted surfaces in `F × [0,1]` from `w` to `w'` of
degree `q = −χ + 2 · dots`, modulo isotopy, the sphere relations and neck cutting.

*Proof from X.* In the cut complex of X 4030–4046 a word of bar length `r` has `h = −r`.
The words with `r = 0` are: a crossingless matching at each cut disk and a dotted-circle
basis vector at each vertex, that is a dotted surface in normal form with respect to the
spine. The complex is in `h ≤ 0`, so `H^{0,*}` is the cokernel of the words with `r = 1`
in those with `r = 0`, and a word with one arc letter `a` at an edge has the two faces "act with `a` on
the vertex at one end" and "at the other end". Their difference is the relation that slides
`a` across the cut. Together with the local relations inside the vertex balls these are the
relations of the surface skein module, which glues by the underived tensor product over the
arc algebras. ∎

In weight zero this is the Temperley–Lieb calculus at loop value `2` on each family of
parallel curves, which is the symmetric tensor calculus of Proposition X:7.2: on `n`
parallels, `TL_n(2) ≅ End_{SL₂}(V^{⊗ n})`, and `S_n` is the image of the Jones–Wenzl
projector.

**Classification of the arrows of bidegree `(0, 1)`.** `BN(F)(w, w')` is spanned by
incompressible surfaces with dots, and an incompressible surface in `F × I` with boundary
on `F × ∂I` is a union of horizontal copies of subsurfaces. With `χ = −1` and no dot: one
pair of pants and annuli. A pair of pants in the four-holed sphere has cuffs `(γ; a, b)`,
`γ` essential and `a, b` the two punctures on one side of `γ`. Between Jones–Wenzl
projectors a cup or a cap dies, so the annuli are vertical, and the cuff of the pants on
`γ` is the parallel nearest to `{a, b}`, the peripheral cuffs are the outermost parallels.
Each cuff is at the bottom or at the top. Hence:

```
E^{(0,1)}(S_k(γ) ⊠ P, S_{k'}(γ') ⊠ P')  is at most one-dimensional, and nonzero only if
γ = γ' (or k = 0, or k' = 0), k' = k ± 1, and P' = P ± 1 at a and ± 1 at b for one of the
two pairs {a, b} cut off by γ, unchanged at the other pair.
```

*Evidence.* (a) Nonvanishing is proved by the planar functor `Ψ : BN(F) → Vect` (embed `F`
in the sphere): a circle goes to `W = k[X]/(X²)`, the pants to `m`, `Δ` and their
composites, and `Ψ(e' G e) ≠ 0` for all 352 patterns out of `S_k(γ_(1,1)) ⊠ P` with
`k ≤ 2` and small `P` (check 0). (b) Completeness is tested by the
engine: for every cube, source and height computed in this run, the image of the cube
differential on maps of degree zero lies in the span of the maps
"arrows above, then a cup diagram" (assertion `d K_0 not in the span of pants maps`, which
fired when a slope was left out of the list and never otherwise).

*Hypothesis (H6).* The dimensions below are computed on images under `Ψ`. They use that
`Ψ` is injective on the Hom spaces of degree at most two between essential multicurves met
in the computation. Nonvanishing statements do not need it.

**Relations in degree two.** `γ → a b → γ` is `2 · dot_γ` for either pair, and
`a b → γ → a b` is `dot_a + dot_b`. So the two loops at `γ` through its two sides agree in
`E^{(0,2)}`. This is why `Hom¹(γ_(−1,1), c_B ⊗ c_C)` has a class in bidegree `(0, 1)`
(check 1 of the script).

## 3. Why `h = 0` is not enough: the unit in `γ_(2,1) ⊗ c_C`

Filter `hom_D(L, cube)` by the internal homological degree of the Hom complexes. The
engine computes the page on which only internal degree zero is kept:

```
K_{−1}(j − 1) → K_0(j) → K_1(j + 1) → K_2(j + 2),      K_d(i) = BN_d(L, states of height i),
```

at total quantum degree `−j`. `H⁰` at `K_0(j)` is an upper bound for
`dim Hom^{δ=0}(L, stack)` in bidegree `(j, −j)`, exact at the top height. A class of
`K_0(j)` can still support a differential to internal bidegree `(−1, 2)` at height `j + 2`.

**Example.** `γ_(2,1) ⊗ c_C` has four crossings and one state `s₀` of height `0` with two
contractible circles `O₁, O₂` and nothing else. `u = 1 ⊗ X − X ⊗ 1` on `s₀` is killed by
both merges, and it is not in the image of the two units from height `−1`. So
`H⁰ = k` at `j = 0` for the unit (check 2). On the other hand
`Hom(1, γ_(2,1) ⊗ c_C) = Hom(γ_(2,1), c_C)` by bending, and Proposition X:7.2(2) gives no
Hom of `δ = 0` between different curves. The only possible target of a differential from
`u` is `H^{−1,2} hom(1, c_B ⊔ c_B)` at the top state (two parallels of `c_B`, height `2`):

```
⟨ D, D, u ⟩  ∈  H^{−1,2} hom_D(1, c_B c_B)  =  E^{(−1,2)}(1, S₂(c_B)) .
```

*Why it should be nonzero.* The two disks of `O₁, O₂` and the two bands of the crossings
that merge them form an annulus with core `c_B`, and the top state is its boundary. The
four terms of `D D u` are this annulus with a dot at four places, and the homotopies that
cancel them in pairs move the dot from `O₁` to `O₂` through one band and back through the
other: once around the core. Under `H^{−1,2} hom(c, c) = HH₁(k[X]/X²) = k · dX` this loop
is `± dX`. In the language of X it is the first jet of the wire (Lemma X:7.4): an extension
of `1` by `S₂(c_B)⟨2, −2⟩ = Ad`.

**Consequences.**

- The heart of Proposition X:7.3 has extensions of degree one of bidegree `(−1, 2)` inside
  stacks of two curves. They are part of `E¹`, they enter the first page of Section 1, and
  the surface category does not see them.
- The peripheral simples that the engine finds in the socle of the constant layer of
  `σL_μ ⊗ z` (for `μ = γ_(1,1) ⊠ V_p`: `V_y` and `V_y ⊠ S₂(q)`, height `0`) are classes of
  this kind. Bending excludes them (`Hom^{δ=0}(γ_(2,1) ⊠ P, c_C ⊠ P') = 0`), so they must be
  joined to the layer `S₂(c_B)` by `(−1, 2)` classes.
- **A test of X that does not depend on the bars**: compute `⟨D, D, u⟩` in the cut complex
  of X 4030–4046 with bar length at most one. If it vanished, `Hom^{0,0}(γ_(2,1), c_C)`
  would be nonzero in the stacked form, contradicting Proposition X:7.2(2) or the bending
  of Theorem F:1.1.

## 4. The first page at `μ = γ_(a,1)`

*Corrected in [X-cut-complex-weight-one](X-cut-complex-weight-one.md), Section 3: the
groups below are upper bounds from the page of internal degree zero. In the cut complex
the diagonal class of bidegree `(0, 1)` exists for `z` stacked over `σL_μ` and not for
`σL_μ` stacked over `z`.*

Engine: `Cube(families, spectators)` is the cube of a stack of straight curves with extra
peripheral circles, `analyse` gives the groups of Section 3, `first_face` the face
`(f, m) ↦ m ∘ f`. The second face is computed in the bent form: by (H3) and reflection,

```
Hom(L_ν, z ⊗ σL_μ) = Hom(σL_μ, L_ν ⊗ z),      Φ(f) ∘ m  ↦  m'' ∘ σ(f)^*,
```

and on the right the second face is again a composite of a class with an arrow between
simples. A composite that is not a coboundary in the image of `Ψ` is not zero, so the
nonvanishing of a face is not affected by Section 3.

**Diagonal groups** (checks 3 and 4; `a = 1, 2`; labels `P ∈ {p, q, yp, zq}`; both orders of
stacking):

| | `Hom^{δ=0}(L_μ, ΦL_μ)` | `Hom^{δ=1}(L_μ, ΦL_μ)`, internal `h = 0` |
| --- | --- | --- |
| `P = p, q, zq` | `0` at every height | one class, bidegree `(0, 1)` |
| `P = yp` | `0` at every height | two classes, bidegree `(0, 1)` |

The bent form `Hom(σL_μ, L_μ ⊗ z)` gives the same numbers, except for `a = 2` in one order
where its page is twice as large, so there the smaller number is the bound. The class of
bidegree `(0, 1)` is a pants class: it is `m ∘ f` for `f : L_μ → L_ν` a pants arrow to a
peripheral simple of the constant layer and `m` the class of Section 3 at height `0`
(`first_face`: rank one). Since `m` is not a class of `D` (Section 3), this does not
express the class as a face of a chain of the trace. I do not know whether the class
survives the differential to internal bidegree `(−1, 3)`.

**Chains of bar length one at `a = 1`** (check 5). Stack `z` over `σL_μ`, so that
`S₂(γ_(1,1)) ⊠ P'` is the top layer, height `2`, and is a subobject. For
`μ = γ_(1,1) ⊠ V_p`, `ν = S₂(γ_(1,1)) ⊠ V_y`, `f` the pants `(γ_(1,1); y, p)` with `p` at
the bottom, `m` the inclusion of the top layer:

- total bidegree of `(f; m)` is `(1, −1)`, `δ = 0`;
- the first face `m ∘ f` is zero in `Hom¹(L_μ, ΦL_μ)` (the extension of `L_μ⟨1⟩` by the
  top layer is realized inside the stack);
- the second face is not zero in `Hom¹(L_ν, ΦL_ν)`, which is two-dimensional in bidegree
  `(2, −1)`, and the two chains with target `ν` (from `γ_(1,1) ⊠ V_p` and from
  `γ_(1,1) ⊠ S₂(y) ⊠ V_p`) have independent second faces. No chain has source `ν` (no
  neighbour of `ν` has a class of `δ = 0` in `ΦL_ν`, eight crossings).

The same holds for `ν = S₂(γ_(1,1))` (one chain, from the label `yp`) and
`ν = S₂(γ_(1,1)) ⊠ S₂(y)` (three chains, rank three). So `d` is injective on these chains
and they give no class of `H⁰_δ`. For the other order of stacking the layer
`S₂(γ_(1,1))` is the head and there is no such chain.

**`a = 2`.** No neighbour of `μ = γ_(2,1) ⊠ P` in the pants quiver has a class of `δ = 0`
in `σL_μ ⊗ z` (six crossings, extreme layers `γ_(3,2)` and `S₃(c_B)`). So there is no
chain of bar length one at `μ` with arrows of bidegree `(0, 1)`. The case `a = 1` is
special because `γ_(2,1) + c_C` is twice a primitive vector.

**What this does and does not give.** At `μ = γ_(1,1)` and `γ_(2,1)` no class of `δ = 0`
appears on the first page beyond bar length zero, as far as arrows of bidegree `(0, 1)` are
concerned. Not covered: chains through arrows of bidegree `(−1, 2)`; chains of length two
and more; general `a` (the system is infinite, the node class moves `a`); the module
structure of `H¹_δ`. The diagonal classes of bidegree `(0, 1)` at `μ = γ_(a,1)`, `a ≥ 2`,
are not faces of any chain of length one with arrows of bidegree `(0, 1)`, so if they are
classes of `D` they are independent generators of `H¹_δ` of the trace on the first page:
one for each `a`, moved by the node class. This is the shape of a module free over
`k[c_B]` generated by the pants class of `z`, for which `Tor₂` vanishes. It is a guess.

## 5. Checks of the inputs (H3) and (H4)

- *(H4) in X.* X 5855–5860 defines `Tr_A(P) = ∫^{z ∈ A^c} hom_A(z, P z)` and states "the
  self-gluing formula gives `R_cab ≃ Tr_D(T)`", citing Theorem F:1.1 implicitly. X 5927–5929:
  with a label `W` away from the cut, "the self-gluing Hom from the vacuum has coefficient
  `z ↦ Φ(z) ⊙ W`". For `W_B`, the mapping torus of the half twist on the four-holed page,
  this is (H4). The paper does not write it for `W_B` because it cuts `−Y'` along the page
  once, into `W_B` and `W_C` (X (11.2)).
- *Vacuum* (by inspection, not by the script). With `σ`-invariant simples `S_k(c_B) ⊠ S_i(y) ⊠ S_j(z) ⊠ S_n(p) ⊠ S_n(q)` the
  ring `H^{0,0} End(e)` of the trace contains `x_n = [c_B]`, `x_y`, `x_z`, `x_{pq} = [V_p ⊠ V_q]`
  with `x_{pq}² = [S₂ ⊠ S₂] + 1` (the summands `S₂ ⊠ 1`, `1 ⊠ S₂` are exchanged and have trace
  zero). Liftability keeps the even part, generated over the squares by `x_n x_y x_z` and
  `x_n x_{pq}`. These are the seam classes `b` of the pants seam and of the cable seam of
  `W_B`, with `b² = ∏ t_e` (X 6313–6340).
- *(H3).* For every pair `(μ, ν)` used in Section 4 the groups
  `Hom^{δ=0}(L_ν, z ⊗ σL_μ)` and `Hom^{δ=0}(σL_μ, L_ν ⊗ z)` at the top height have the same
  dimension, at the same height, and the diagonal groups of `δ = 1` agree (checks 4, 5).
- *`S_4(c_C)`* (check 6). In `γ_(−1,2) ⊗ γ_(1,2)` (first factor on top) `S_4(c_C)` is the
  top layer and a subobject. In `γ_(1,2) ⊗ γ_(−1,2)` it is the bottom layer and
  `Hom^{δ=0}(S_4(c_C), ·) = 0` at height `−4` (upper bound `0`, so exact): the bottom layer
  does not split off. By (H3), the summand of bar length zero of
  `H⁰_δ hom(e, i S_4(c_C))` at `μ = γ_(−1,2)` is `k` in bidegree `(4, −4)` for one
  handedness of the half twist relative to the stacking order, and `0` for the other. It is
  never in bidegree `(−4, 4)`. The matching of the engine's handedness with the orientation
  of `W_B` in X is still not done.

## 6. Statements of X touched

| Statement | Outcome |
| --- | --- |
| Proposition X:7.2(1) (X 3945–3946) | Used in the form `H^{0,*} = BN(F)`. Consistent on all cubes computed. |
| Proposition X:7.2(2) (X 3947–3953) with Theorem F:1.1 | Requires the secondary differential `⟨D, D, u⟩ ≠ 0` of Section 3. Not verified, not refuted. |
| Proposition X:7.3 (X 4202–4205) | The heart has extensions of bidegree `(−1, 2)` inside stacks of two curves. Consistent with Lemma X:7.4. |
| Lemma X:11.4 (X 6970–6986) | Confirmed at the level of morphisms on `γ_(±1,2)`: the bottom layer `S_4(c_C)` is in the head and is not a subobject. |
| Proposition X:9.3 (X 5850–5860, 5927–5929) | Displays the trace formula used as (H4). |
| Theorem X:11.1 (X 6741–6757) at `N = κ` | Open at labels crossing a node. The earlier claim that the row `δ = 0` vanishes there covers bar length zero only. |

## 7. Formalization targets

1. `PageTrace.FirstPage`: for a category enriched in graded modules with `Hom` in `δ ≥ 0`
   and scalar `δ = 0` part on a set of simples, the normalized cyclic bar complex with
   coefficients in a bimodule is in `δ ≥ 0`, its part of `δ = 0` is
   `⊕_n (E¹)^{⊗ n} ⊗ B⁰`, and `H⁰` is the kernel of the differential there. Corollary: the
   part of bar length zero is a direct summand of `H⁰` (this is what `TraceSupport.lean` and
   `TraceClasses` describe) and need not be all of it. Add this as the precise scope of
   `DGCat.residueTorOneAt_of_slot_class`.
2. The pants quiver: the type of simples `(k, P)` on a fixed essential curve with the
   arrows of Section 2, and the two relations of degree two, as a presented graded algebra.
   The statement "no arrow of bidegree `(0, 1)` between different essential curves".
3. The Frobenius algebra side of the engine: `W = k[X]/(X²)`, the pairing, the space
   `Harm_k` of tensors killed by adjacent caps, `dim Harm_k = k + 1`, and the pants maps
   `e' G e`. Check 1 of the script (`c_B ⊗ c_C`) is a finite statement about four states.
4. The class `u` of Section 3 as a statement about the cube of `γ_(2,1) ⊗ c_C` in the
   image of `Ψ` (16 states): a cocycle that is not a coboundary.

**Status (formalization run `fable-f1h`).** All four targets are in Lean, without `sorry`.

1. `ExoticS4/Paper/PageEstimate/FirstPage.lean`: `FirstPageData`, `FirstPage`,
   `FirstPageData.chainsZeroEquiv`, `FirstPage.HZeroEquivCocycles`,
   `FirstPage.cocycles_zero_eq_sup`, `jetPage_positive_cocycle`. The differential is a field
   of `FirstPage` (only its bidegree is used). The docstrings of `TraceSupport.lean` and of
   `DGCat.residueTorOneAt_of_slot_class` now say that they cover bar length zero.
2. `PantsQuiver.lean`: `PantsArrow`, `PantsArrow.slope_eq`, `PantsAlgebra` with
   `PantsAlgebra.loop_eq`, `PantsAlgebra.grading`, `PantsAlgebra.rep`. The classification of
   Section 2 is the definition of `PantsArrow`, not a theorem.
3. `SurfaceFrobenius.lean`: `Frob.mul_comul`, `Frob.comul_mul`, `Frob.Harm`,
   `Frob.finrank_harm` (all `k`). `UnitClassCube.lean`: `cBcC_d_pants`,
   `cBcC_pants_cocycle_iff`.
4. `UnitClassCube.lean`: `unitCube_isComplex`, `unitClass_cocycle`,
   `unitClass_notMem_range` (needs `2 ≠ 0`).

Two remarks that came out of target 4. The proof for `u` uses only the state `s₀`: the two
saddles into it split a contractible circle and the two saddles out of it merge `O₁` and
`O₂`. On contractible circles `Ψ` is faithful, so the class exists in `BN(F)` without (H6).
And read through `Ψ`, the cube of `γ_(2,1) ⊗ c_C` is a diagram of a two-component unlink
(both curves bound disks in the sphere), whose Khovanov homology is `W ⊗ W` in height zero:
`u` is one of its two classes of bidegree `(0, 0)`. So `⟨D, D, u⟩` is zero after filling
the punctures, where its target `H^{−1,2} hom(1, c_B c_B)` is zero as well. Any proof that
it is nonzero in `F` must use that `c_B` is essential.

## 8. Next hardest step

*Done in [X-cut-complex-unit-class](X-cut-complex-unit-class.md): `⟨D, D, u⟩ = ± dX ≠ 0`
in every characteristic. The step as posed:*

Compute the secondary differential `⟨D, D, u⟩ ∈ H^{−1,2} hom_D(1, c_B c_B)` of Section 3 in
the cut complex of Proposition X:7.2 (arc algebras `H¹, H²` at the four edges of the
pillowcase, bar length at most one, quantum degree at most two). It decides whether
Proposition X:7.2(2) and bending are consistent on the smallest stack where they can
fail, it is independent of the bars, and the same computation gives the `(−1, 2)` part of
`E¹`, without which neither `ker d` on `C⁰` nor `H¹_δ` of the trace of `W_B` can be
finished. After that: the first page at total bidegree `(1, −1)` and `(0, 1)` for all `a`,
as a module over `k[c_B]`.
