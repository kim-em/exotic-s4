# The secondary differential on the unit class of `γ_(2,1) ⊗ c_C`

Spike `fable-f1h-cut` (informal run). Sources: X 3921–3953 (Proposition X:7.2), X 3994–4046
(the spine and the cut complex), X 4399 (Lemma X:7.4), Theorem F:1.1 (bending). Earlier
note: [X-page-first-extensions](X-page-first-extensions.md), whose Section 3 and Section 8
posed the question. Scripts: `scripts/cut_complex.py` (engine),
`scripts/check-cut-complex-unit-class.py`
(`uv run --no-project python3 scripts/check-cut-complex-unit-class.py`, a few seconds, no
dependencies).

## Verdict

**`⟨D, D, u⟩ = ± θ ≠ 0`**, where `θ` is the generator of
`H^{−1,2} hom_D(1, c_B c_B) = HH₁(k[X]/X²) = k · dX`. The coefficient is `± 1` for the
integral classes, so the differential is an isomorphism over `Q` and over every prime field
(checked over `Q`, `F₂`, `F₃`, `F₅`), for both orders of stacking. The total complex of
`hom_D(1, γ_(2,1) ⊗ c_C)` has no cohomology in bidegrees `(0, 0)` and `(1, 0)`.

Consequences.

- Proposition X:7.2(2) and the bending of Theorem F:1.1 are **consistent** on the smallest
  stack where the surface category alone contradicts them. No error of X is found here.
- The computation is independent of the bars, so it says nothing that separates `X_prod`
  from the knot spheres. It removes Section 7 at this stack from the list of candidates
  for a bar-independent error.
- The cut complex at this size is a complex of finite-dimensional spaces with an explicit
  basis, and the nonvanishing has a proof by hand with four states (Section 2). It is a
  Lean target of the same size as `UnitClassCube.lean`.
- The engine computes the Hom complexes of `D` exactly (not through the planar functor and
  not truncated to internal degree zero) whenever every edge of the pillowcase carries at
  most two feet. Section 4 lists the groups found. In all of them bending holds: the cube
  of a stack and the two-level complex have the same cohomology.

## 1. The cut complex with two feet on every edge

The pillowcase is two unit squares, front and back, glued along their four edges
`V0, V1` (vertical) and `H0, H1` (horizontal), with the punctures at the corners. The
dual spine has two vertices (the faces) and four edges, none a loop (X 3996–3999).

**Feet.** `γ_(a,b)` meets each horizontal edge `|b|` times and each vertical edge `|a|`
times (an arc between adjacent punctures has slope `(1,0)` or `(0,1)`, and a curve of
slope `(a,b)` meets an arc of slope `(c,d)` in `|ad − bc|` points). So `c_B = γ_(1,0)`
has one foot on each of `V0, V1`, `c_C = γ_(0,1)` one on each of `H0, H1`, and
`γ_(2,1) ∪ c_C` has exactly two feet on every edge. A peripheral circle has one foot on
each of the two edges at its corner.

**The complex.** With two feet on an edge the arc algebra there is `H¹ = W = k[X]/(X²)`
(one matching, `X` of degree `2`), with zero feet it is `k`. Let `E` be the set of edges
with feet. For a crossingless picture `s` let `M_f(s)` be the space `W^{⊗ circles}` of the
unlink in the front face made of the arcs of `s` there and one closing arc at each edge of
`E`, and `M_b(s)` the same for the back face. `X_e ∈ W` acts by the dot on the closing arc
at `e`. The cut complex of X 4030–4046 for the source `1` is

```
hom_D(1, s) = M_f(s) ⊗^L_{W^{⊗E}} M_b(s),
```

the normalized bars at the edges being a resolution of the diagonal bimodule. For a stack
`L` with crossings, `hom_D(1, L)` is the total complex over the cube of resolutions; a
saddle acts on the face that contains the crossing, and commutes with the `X_e`.

The engine uses the periodic resolution of `W` as a bimodule instead of the bar
resolution,

```
… → W ⊗ W {4} → W ⊗ W {2} → W ⊗ W → W,      the maps alternately X⊗1 − 1⊗X and X⊗1 + 1⊗X,
```

so a chain is `(s, r, a, b)`: a state, a degree `r_e ≥ 0` for each edge of `E`, and basis
vectors `1` or `X` on the front and on the back circles. The differential is the cube
differential plus `(−1)^{|s|} Σ_e (−1)^{r_1 + … + r_{e−1}} ∂_e`, where `∂_e` lowers `r_e` by
one and is `X_e^f − X_e^b` for `r_e` odd and `X_e^f + X_e^b` for `r_e` even. Degrees, from
X 4036–4046 with `q = δ − h`, for `n` crossings (heights `j = |s| − n/2`) and `N = 2|E|`
feet:

```
h = j − |r|,      q = Σ_{circles} (−1 for 1, +1 for X) + N/2 + 2|r| − j.
```

**Two levels.** For planar multicurves `w, w'` the cut complex of `hom_D(w, w')` puts the
two curves on two levels of each vertex ball and bends both lists of feet onto the cut
disks (X 4030–4033). With at most two feet in total on each edge this is the same recipe
without resolving anything: `M_f`, `M_b` are the unlinks made of the arcs of both curves
and the closing arcs. Bending says that this complex and the cube of `w ⊗ w'` have the
same cohomology. In this model it is Khovanov's invariance of the tangle complex of a
vertex ball under isotopy, as a complex of modules over the arc algebras at its ports.

**Signs.** The engine uses Khovanov's unsigned Frobenius algebra: all dots on one circle
are equal. In the signed theory of F the dot changes sign along a circle according to the
colouring. A consistent sign convention is an automorphism `X_e ↦ ± X_e` of `W^{⊗E}`
applied to `M_f` and `M_b` simultaneously, which does not change `Tor`. (An inconsistent
one would give `HH₀(W; W_σ) = k` instead of the two-dimensional `BN(annulus)(∅, c c)`.)

**Check of the model** (check 1). `hom_D(1, c_B c_B)` is `W ⊗^L_{W ⊗ W} W`, the Hochschild
homology of `W`: classes in bidegrees `(0, 0)`, `(0, 2)` (the annulus and its dot),
`(−1, 2)` (the class `dX`), `(−2, 6)`, `(−3, 6)`, and over `F₂` also `(−1, 4)`, `(−2, 4)`.

## 2. The differential on `u`

Filter the total complex of `hom_D(1, γ_(2,1) ⊗ c_C)` by resolution degree. Then
`E₁^{j,R} = ⊕_{|s| = j + 2} Tor_R(M_f(s), M_b(s))`, the row `R = 0` is the complex of the
cube in the surface category `BN(F)` (Section 2 of the earlier note), `d₁` is the cube
differential, and `d₂ : E₂^{j,R} → E₂^{j+2,R+1}`. At total quantum degree `0` (checks 4, 5):

| | `j = −1` | `j = 0` | `j = 1` | `j = 2` |
| --- | --- | --- | --- | --- |
| `dim E₁`, `R = 0` | 2 | 6 | 4 | 1 |
| `dim E₁`, `R = 1` | 0 | 0 | 0 | 1 |
| `dim E₂`, `R = 0` | 0 | 1 | 0 | 0 |
| `dim E₂`, `R = 1` | 0 | 0 | 0 | 1 |

and zero for `R ≥ 2`, over `Q`, `F₂`, `F₃`, `F₅`. `E₂^{0,0}` is spanned by the unit class
`u` of `unitClass_cocycle`, and `E₂^{2,1}` by the class `θ` on the top state `c_B c_B`.
`d₂(u) = ± θ`, so `E₃ = 0` in total bidegrees `(0, 0)` and `(1, 0)`.

**The zig-zag, by hand.** Take `γ_(2,1)` on top. Crossings `0, 3` are in the front face,
crossings `1, 2` in the back face. Four states matter (circles are listed with the edges
whose closing arcs they contain):

| state | front circles | back circles | in the surface |
| --- | --- | --- | --- |
| `s₀ = 1100` | `F₀ ∋ V1`, `F₁ ∋ V0, H1`, `F₂ ∋ H0` | `B₀ ∋ V1`, `B₁ ∋ V0, H0`, `B₂ ∋ H1` | `O₁ ⊔ O₂`, contractible |
| `1101` | `F₀₁ ∋ V0, V1, H1`, `F₂` | `B₀`, `B₁`, `B₂` | one contractible circle |
| `1110` | `F₀`, `F₁`, `F₂` | `B₀₁ ∋ V0, V1, H0`, `B₂` | one contractible circle |
| `1111` | `F₀₁`, `F₂` | `B₀₁`, `B₂` | two parallels of `c_B` |

`F₀ ⊂ O₁` and `B₁ ⊂ O₂`. The saddle at crossing `3` merges `F₀` with `F₁`, the saddle at
crossing `2` merges `B₀` with `B₁`. Write `[s; e]` for the chain on the state `s` with
`r = e` and every circle labelled `1`. Then with

```
u = X_{F₀} − X_{B₁}            on s₀, r = 0      (a dot on O₁ minus a dot on O₂)
v = [1101; V0] + [1110; V1]
```

one has

```
D u         =  (X_{F₀₁} − X_{B₁}) on 1101  +  (X_{F₀} − X_{B₀₁}) on 1110,
∂ [1101; V0] = −(X^f_{V0} − X^b_{V0}) = −(X_{F₀₁} − X_{B₁}),
∂ [1110; V1] = −(X^f_{V1} − X^b_{V1}) = −(X_{F₀} − X_{B₀₁}),
D v         =  [1111; V0] − [1111; V1]  =  −θ,          θ = [1111; V1] − [1111; V0].
```

So `(D + ∂)(u + v) = −θ`. On the top state `X^f_{V0} = X^f_{V1} = X_{F₀₁}` and
`X^b_{V0} = X^b_{V1} = X_{B₀₁}`, so `θ` is a cycle of `∂`: it is the class
`dX_{V1} − dX_{V0}` of `Tor₁^{W ⊗ W}(W, W) = HH₁(W)`, the dot carried once around the core
`c_B`. It is not zero in `E₂`:

- it is not a boundary of `∂`: a chain with `|r| = 2` on the top state has
  `q ≥ −4 + 4 + 4 − 2 = 2 > 0`;
- nothing maps to it under `d₁`: `E₁^{1,1} = 0` at `q = 0`. Indeed a chain with `|r| = 1`
  at height `1` and `q = 0` has five circles, all labelled `1`, so it lives on `1101` or
  on `1110`, and `∂ Σ_e c_e [1101; e] = −(c_{V0} + c_{V1} + c_{H1}) X_{F₀₁} − c_{H0} X_{F₂}
  + c_{V1} X_{B₀} + (c_{V0} + c_{H0}) X_{B₁} + c_{H1} X_{B₂}` vanishes only for `c = 0`,
  and the same on `1110`.

All coefficients are `± 1`, so the statement holds over `Z`. The heuristic of the earlier
note is confirmed literally: the homotopies that cancel `D u` move the dot through the edge
`V0` in one band and through `V1` in the other.

**Where essentiality enters.** The proof uses that `X^f_{V0}` and `X^f_{V1}` are the
actions of two different tensor factors of `W^{⊗E}`. If the punctures are filled, the
algebra at the cut is the arc algebra of the whole boundary circle of the face and the two
closing arcs at `V0`, `V1` of the top state bound a disk, so `Tor₁` is zero. This is the
constraint recorded at the end of Section 7 of the earlier note.

## 3. The second way: two levels

`hom_D(γ_(2,1), c_C)` computed directly, with no cube (check 3). In each face the three
arcs of `γ_(2,1)`, the arc of `c_C` and the four closing arcs form **one** circle. So in
the formula `δ = (N/2 − c) + 2d + Σ (deg a_i − 1)` of X 4036 one has `N/2 = 4`, `c = 2`
and every chain has `δ ≥ 2`. The cohomology is

```
(0, 2), (0, 4), 3 × (−1, 4), 3 × (−2, 6), …        (over F₂ also 3 × (−1, 6), 3 more in (−2, 6))
```

and the cube of `γ_(2,1) ⊗ c_C`, in both orders, has the same groups in the whole window
`−2 ≤ h ≤ 2`, `−4 ≤ q ≤ 6` (check 2). So the two computations agree:
`Hom^{δ<2}(γ_(2,1), c_C) = 0`, which is stronger than Proposition X:7.2(2) at this pair,
and the class `u` of the surface category must die, by `d₂`.

The class in bidegree `(0, 2)` is the surface of Euler characteristic `−2` from `γ_(2,1)`
to `c_C` and `(0, 4)` is its dotted version.

## 4. Exact groups between small labels

Cohomology of the cut complex in the window `−3 ≤ h ≤ 2`, `−4 ≤ q ≤ 6`, over `Q` (checks 2
and 6). "cube" means that the cube of the stack was computed as well, in both orders, with
the same result.

| Hom | classes `(h, q)` |
| --- | --- |
| `hom(1, c_B c_B)`, `hom(1, γ_(1,1) γ_(1,1))` | `(0,0)`, `(0,2)`, `(−1,2)`, `(−2,6)`, `(−3,6)` |
| `hom(γ_(2,1), c_C)`, `hom(γ_(1,2), c_B)`, `hom(γ_(1,1), γ_(−1,1))` (cube) | `(0,2)`, `(0,4)`, `3 × (−1,4)`, `3 × (−2,6)` |
| `hom(1, z y p q)` | the same |
| `hom(c_B, z y)`, `hom(c_B, p q)`, `hom(c_C, z p)`, `hom(c_C, y q)`, `hom(γ_(1,1), y p)`, `hom(γ_(1,1), z q)` | `(0,1)`, `(0,3)`, `2 × (−1,3)`, `(−2,5)` |

Readings.

- The pants classes of Section 2 of the earlier note are confirmed in `D` itself, without
  hypothesis (H6): one class in bidegree `(0, 1)`, one in `(0, 3)` (the dotted pants).
- Between a curve and a pair of peripheral circles there is **no** class with `δ = 1` and
  `h < 0`: the classes with `h = −1` are in `δ = 2`. So at these pairs `E¹` is the pants
  class alone.
- The only classes of `δ = 1` with `h < 0` in the table are the jets `(−1, 2)` on two
  parallels (Lemma X:7.4).
- Between two curves meeting four times the first class is in `δ = 2`.

**Limits.** The engine requires at most two feet on each edge, counting both levels. Labels
`γ_(a,1)` with `a ≥ 2` against anything on `c_B`, the stacks `σL_μ ⊗ z` of the weight-one
pass and the endomorphisms of `c_B c_B` need the arc algebras `H²`, `H³` at the vertical
edges, with the bar resolution in place of the periodic one.

## 5. Statements of X touched

| Statement | Outcome |
| --- | --- |
| Proposition X:7.2(1) (X 3945–3946) | Confirmed at chain level by the degree formula on all complexes computed. |
| Proposition X:7.2(2) (X 3947–3953) with Theorem F:1.1 | **Confirmed** at `(γ_(2,1), c_C)`, `(γ_(1,2), c_B)`, `(γ_(1,1), γ_(−1,1))`: no Hom of `δ < 2`, in the cube form and in the two-level form. The secondary differential required by the earlier note exists and is `± θ`. |
| Degrees in the cut complex (X 4030–4046) | Used as the definition of the engine. The formula for `δ` gives the vanishing of Section 3 in one line. |
| Lemma X:7.4 (X 4399) | The class of bidegree `(−1, 2)` is `dX ∈ HH₁(W)`, realized as `dX_{V1} − dX_{V0}`. |
| Bearing on `X_prod` | None. Everything here is independent of the bars. |

## 6. Formalization targets

In priority order.

1. `UnitClassCube`: the zig-zag of Section 2 over a commutative ring `R`. Data: the four
   states `1100, 1101, 1110, 1111` with front and back spaces
   `W^{⊗3} ⊗ W^{⊗3}`, `W^{⊗2} ⊗ W^{⊗3}`, `W^{⊗3} ⊗ W^{⊗2}`, `W^{⊗2} ⊗ W^{⊗2}`, the actions
   `X^f_e`, `X^b_e` from the table, the two merges. Statements: `D u + ∂ v = 0`,
   `D v = −θ`, `∂ θ = 0`, and `θ ∉ im ∂ + D(ker ∂)` in the truncation `|r| ≤ 2`. The last
   needs only the two degree counts of Section 2. Suggested names `unitClass_zigzag`,
   `theta_cycle`, `theta_notMem`. Together with `unitClass_cocycle` this is the statement
   "the unit class is killed on the third page".
2. `CutComplex.twoFeet`: the general definition of Section 1 for a finite set `E` of edges
   and two complexes of `W^{⊗E}`-modules, with the periodic resolution, and the lemma
   that the total complex is a complex (the three sign checks). Corollary:
   `hom(1, c c) = HH(W)` in degrees `≤ 1`.
3. The degree bound of Section 3 as a lemma about the chain groups: if both faces are a
   single circle then every chain has `δ ≥ N/2 − 2`.
4. The pants row of Section 4 in bidegrees `(0, 1)` and `(−1, 2)`: one class and none.

## 7. Next hardest step

*Done in [X-cut-complex-weight-one](X-cut-complex-weight-one.md) for `a ≤ 3`. The step as
posed:*

Extend the engine to arbitrary numbers of feet: the arc algebras `H^n` at the four edges
with the normalized bar resolution relative to the matching idempotents, the two-level
form with a cube on the top level. This gives the exact groups `Hom^{δ ≤ 1}(L_ν, σL_μ ⊗ z)`
at `μ = γ_(a,1)`, including the classes of bidegree `(−1, 2)`, and so the first page of
the trace of `W_B` in total degrees `δ = 0, 1` without hypothesis (H6) and without the
truncation to internal degree zero. The open questions of Section 4 of the earlier note
(does the diagonal class of bidegree `(0, 1)` survive, are there chains through arrows of
bidegree `(−1, 2)`) are then finite computations for `a = 1, 2`.
