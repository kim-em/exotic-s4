# GM.4 pole transport through a labelled ball

VERDICT: SIGNED COMPARISON HOLDS FOR THE FRAME-ONLY CLIP.
DESIGN B STILL NEEDS THE FRAMED SHELL COMPARISON.

The complete placed input sphere returns with the same ordered normal germ,
orientation, and raw label. The path winds the normal frame once, and its
extension into a protected collar can leave a relative twist. The paper's
placement rule can retain this path and its cylinder. Endpoint identification
alone is insufficient for the Lean comparison of readings.

## One labelled ball

Use `B⁴ ⊂ ℂ_z × ℂ_w` and the oriented unknot
`K = {(z,0) : |z| = 1}` on its boundary. Use the ordered real and imaginary
coordinates of `w` as normals to the radial product collar, with the link
orientation induced by the sphere orientation and this normal order. Put a
label `v ∈ H(K)` in the ball and use the pole `p = (0,1)`. Consider the
actual chart path

```text
R_t(z,w) = (z, exp(2πit) w),        p_t = R_t(p),         0 ≤ t ≤ 1.
```

Each chart is oriented, `p_t` misses the link, and the link is fixed
pointwise. The pole goes once around a meridian of the unknot complement.
Indeed, that complement has `w ≠ 0` and retracts onto `z = 0` by decreasing
`|z|` to zero and retaining `w/|w|`. The rotation is also the nontrivial
loop in `SO(4)`. In quaternion coordinates with the rotating plane
`span(1,i)`, its lift under the spin cover is the pair
`(exp(iπt), exp(−iπt))` acting by left multiplication and inverse right
multiplication. It goes from `(1,1)` to `(−1,−1)`.

Transport the collar by pullback along the inverse rotation. At the level of
normal jets the ambient defining map is `w ↦ exp(−2πit) w`, while the
ordered normal **vectors** rotate by `+2πt`. In the moving chart the
defining germ is unchanged for every `t`. At `t = 1` it is also unchanged
in the original chart, since `R₁ = id` on the whole ball. The winding here
is in the placement parameter, with spatial degree zero on the link component.
It adds no framing curl to the endpoint and moves or creates no dots. A dot
marked on the radial sheet is fixed even in ambient coordinates. The dependent
label in the transported chart stays `v`. Equality of raw labels by itself
makes no assertion about the linear map of the comparison cylinder.

## Fixed exterior

In a slightly larger concentric ball take a smooth radial cutoff `χ` equal
to one through an input collar and zero near the outer boundary. The maps

```text
(z,w) ↦ (z, exp(2πit χ(|(z,w)|)) w)
```

are a supported ambient isotopy, with inverse given by negating the angle.
The underlying radial annulus is fixed pointwise. At `t = 1` its ordered
normal vectors still rotate by `2πχ(r)` across the intervening shell, giving
one turn relative to the two ends (degree `−1` from inner to outer). This
difference from the stationary collar cannot be removed by a homotopy of
ordered normal frames on the fixed annulus relative to its ends. Restricting
such a homotopy to a radial arc would contract a degree-one loop up to sign
in `SO(2)`. This computation concerns that relative framing problem on the
fixed sheet. It leaves open comparisons that move the sheet or retain the
actual shell as an additional cylinder.

## Which paths the argument uses

| F lines | Path used | Information to retain |
| --- | --- | --- |
| 582–586 | Time slices, placing marked Morse/label arrows in their local exterior, and moving the given chart by an isotopy | The chart path and the corresponding cylinder (580–581). |
| 587–590 | Shrink a given labelled ball, adjust centre heights and move in a larger chart with a continued product collar | Positive rescaling or a small translation in a fixed unobstructed coordinate neighbourhood has a straight contraction there. The continued collar and the larger chart's fixed exterior still matter. |
| 590–598 | Move the sphere link off a chosen pole, direct the strands, and align frames with time locally. Compare changes by isotopies in the larger chart | Each frame alignment can be made in a small rotation neighbourhood, with explicit overlaps. No global restriction on the concatenation of alignments is supplied. Pole avoidance even throughout a closed path permits the loop above. |
| 599–605, 698–701 | Compare local movies, move the exterior, exchange disjoint events, or shrink for substitution and cut clearance | Local steps and actual collar comparisons suffice for these specified operations. The argument supplies no rule for turning every closed framed placement into a constant path. |

F 578–581 explicitly requires geometric placement and comparisons by their
cylinders. F 596–598 uses that requirement for transport of the sphere link.
There is no endpoint framing discrepancy in this example and no contradiction
to those hypotheses. The path-independent shortcut would fail at 596–598
if it identified the two relative collar germs by looking only at the ends.
For Design B, keep the prescribed placement, the full normal equation, and
relative exterior data in the geometric comparisons. A change to another
reading belongs in the finite closure of actual global templates. Ordinary
local chart transitions only give equality of coordinates on overlaps.

## Signed comparison

Use one stereographic chart `σ` at `p` and read in
`(t,x) ↦ (t,σ(R_t⁻¹ x))`. MWW Definition 4.10 inserts the **fixed**
spherical framed link and the oriented product carrier. The carried
convention pushes the normal equation forward by `R_t`. On the common
chart domain, writing `y = σ⁻¹(u)`, the two ordered equations are
`f(R_t y)` (fixed) and `f(y)` (carried). In the round example these
are `exp(2πit)w` and `w`, in complex coordinates on the unit sphere.
At the half-turn they have opposite differentials on the normal plane,
and they agree as full equations at both ends. The ordered normal plane
keeps its orientation at every time. The trace itself in either reading
is exactly `(t,x) ↦ (t,σ(x))` on the link, pointwise with its
orientation. The statement extends to any chart motion fixing the link
pointwise. The same argument applies to a pure rotation of one component's
normal frame in a fixed chart, as at F 1759–1762.

Choose the same mirrored endpoint diagram, crossing order and normalization
for both readings. For the round test take axes making the projected unknot
a planar circle and use its single product interval. The identity movie is
a common signed reference, with an identical boundary framing offset at its
two ends. F 1272–1282 and 1759–1762 apply that common quantum shift to the
unframed identity map. As a functor the shift sends this map to the actual
identity, so the scalar is `+1`. The result acts identically on every label,
including the dotted generator. If one changes the cuts or endpoint charts,
signed homotopies from each reading to this reference are sufficient.
`Movie.SignedEvaluatorComparison` gives the comparison without exchanging
any tensor factors. No MM7 or MM13 event occurs in the common product reading.
Those signed certificates apply to actual MM7 or MM13 changes in a recut,
with their geometric chart hypotheses.

MWW Definition 2.3 uses oriented link cobordisms as morphisms between framed
boundary links. Definition 4.10 applies this convention to the punctured
product, and Lemma 4.11 identifies the small meridional loop with
sweep-around and invokes Theorem 1.1. For a general based loop, use based
meridians with joining paths, as in the Wirtinger generators. This also
compares the label maps of a closed chart path that moves the carrier,
provided the chart returns at both ends and its pole avoids the fixed link
throughout. The fixed reading evaluates to identity by Lemma 4.11. The
carried link and the carried pole have constant relative coordinates, so
the carried reading evaluates to identity by the product rule. For the
frame-only clip the direct proof uses a single common oriented movie.
[Morrison, Walker and Wedrich, §§2, 4.1–4.2](https://arxiv.org/abs/1907.12194).

At F 596–598, the half-turn and the degree-one shell show where an
identification by the full normal germ fails. The end framings and equality
of evaluated maps do not give the required comparison in the framed syntax.
F allows comparisons by actual isotopies and their transport cylinders
(578–581, 596–598). The frame-only loop at F 1756–1762 checks out in its
stated evaluation convention. Its argument does not yield a framed
product comparison on the fixed protected annulus.

## Lean comparison input

For a supplied moving pole, the fixed-frame reading is the projection of the
whole product cylinder in the complement of the pole graph. A change of
axes along the same pole path preserves the carrier and ordered defining
equation under a time-preserving diffeomorphism. At any common endpoint
frame that diffeomorphism fixes the whole still.

There is a small positive meridian disk through each point of the actual
framed link. For its based contraction, move the pole in disk coordinates
along `(1-s)(1,0) + s(cos(2πt), sin(2πt))`. The link is met exactly at
`(s,t) = (1/2,1/2)`. The differential of the disk coordinates there is
diagonal with entries `-2` and `-π`, so the normal determinant is positive
with the contraction coordinate first. This supplies the local geometry
of the passage through infinity in MWW Lemma 4.11. For the round model
above, an explicit disk is
`v ↦ ((1 - |v|²)/(1 + |v|²), 2v/(1 + |v|²))` in the `(z,w)`
coordinates. On its unit boundary the pole is `(0,v)`, exactly the path
`R_t(0,1)` when `v = exp(2πit)`. At the center the `w`-differential is
`2 id`, in the positive normal orientation.

`PoleFramingComparison` proves the fixed point projection and the complete
carried equation in the reference chart, equality of the full equations
on returning chart slices, and the identity of the commonly shifted signed
product map. Its independent-readings corollary uses mmA's signed comparison
record. The exact geometric identification with the signed front transfer
and reversed back transfer remains the `realizes_sweep` input of
`collarTurn_eval_eq_id`. MWW Lemma 4.11 cites the punctured cylinder's
identification with (1.1) in one sentence. The orientation of the pole
crossing is available in `PoleMeridian`. To instantiate the Lean input,
identify the projected local branches and closures with the specified
front and reversed-back clips, retaining normalized endpoint comparisons
in the same event evaluator. The reverse orientation uses cancellation for
the actual reversed movie. K.7 owns the transfer algebra and its almost-braid
conjugacy.

The finite Design B comparison uses an open overlap condition on pairs of
times along the chosen path. Monotone subdivision then supplies one
supported framed transport on every band. Each band still needs a
comparison in the independently defined decorated syntax, with the full
exterior and the actual endpoint readings. This is the local input shared
with T4c; the global chain is their finite concatenation.

## Placement with an arbitrary exterior collar

In the straightened finite chart, take the meridian radius $r<\rho/4$ and
a core of half-length at most $\rho/4$. Under the same translated
inversion, the exterior $\lVert x\rVert\ge\rho$ of any shape reads inside
the ball of radius $2/\rho$, and the active core reads outside that ball.
When their planar coordinates coincide, the core therefore has strictly
larger absolute depth. Its depth is positive in the first half and negative
in the reversed second half, which gives the relative signs in MWW (3.1).
The core also has no coincident projection with the exterior at the three
cuts. The punctured coordinate map has positive Jacobian.

On a specified compact exterior thickening the spatial extension from GM.2
freezes every point of the lower-cut exterior on an open time neighbourhood
of $[0,1]$. Its pullback agrees there with the stationary product,
including normal values away from the carrier. The same correction fixes
the whole short core. The two independently placed extensions paste by
the physical seam of #581 when they read that common padded continuation.
The coordinate change acts on the actual supplied exterior.

The straightened chart still has to be identified with the actual spherical
pole cylinder. These estimates control the short straight core and the
compact exterior collar. They leave the connecting strands, their movie
events and the signed comparison with the K.7 references open. Padded
agreement of fully decorated readings and the common signed endpoint
identifications remain independent obligations. In particular the ambient
correction need only return the specified exterior and core, so the
returning identification of a complete decorated reading must be checked
separately. The statement in F 596–598 needs these realizations for general
changes of chart. The fixed versus carried full-germ distinction above
still applies.
