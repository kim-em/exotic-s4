# GM.4 pole transport through a labelled ball

VERDICT: REPAIR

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

F 1756–1762 explicitly assigns identity to the normal-frame loop on a fixed
underlying link, using the unframed maps with boundary-framing grading shifts.
For the example, in the co-rotating sphere coordinates one can read the
constant oriented unknot. The underlying cylinder is a product and both
boundary shifts agree. In that reading the ordinary signed map is identity,
including on the dotted unknot generator. There is neither a permutation of
label factors nor the endpoint writhe shift of a positive framing curl from
F 1275–1282. This uses the signed functor's identity-cylinder rule. It leaves
the comparison to independently normalized mirrored readings as an explicit
signed obligation. F 1294–1302 invokes the ball evaluation of [Morrison,
Walker and Wedrich, §5.2](https://arxiv.org/abs/1907.12194) for independence of
input-ball presentations. Their sweep-around theorem concerns passage through
infinity in a comparison of movies. A single compact pole-free track like
the one above need not contain such a passage.

MWW Definition 4.10 trivializes the complement of the moving pole in
spacetime and reads the product cylinder there. Lemma 4.11 compares a
meridional pole loop for the **fixed** spherical framed link with a
sweep-around and obtains identity through Theorem 1.1. This is the signed
descent statement needed to discard the choice of pole path. The supported
shell still carries its relative winding on the fixed annulus.
[Morrison, Walker and Wedrich, §4.2](https://arxiv.org/abs/1907.12194).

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
`R_t(0,1)` when `v = exp(2πit)`. At the center the `w)-differential is
`2 id`, in the positive normal orientation.

When the chart fixes the spherical link pointwise, pulling the fixed
spherical frame into the moving chart gives the original normal equation
composed with the chart motion. The carried frame gives the time-independent
equation in those coordinates. The two carriers coincide and the normal
equations agree at both ends of a closed chart path. F 1756–1762 uses the
unframed movie and the boundary framing shifts for the signed comparison.
The exact identification with the signed front transfer and reversed back
transfer remains a geometric movie-reading input to `collarTurn_eval_eq_id`.
Its only K.7 algebra input is `TransferPair.IdentityLaw` for that pair and
the same event evaluator. The reverse-oriented comparison uses cancellation
for the actual reversed movie.

The finite Design B comparison uses an open overlap condition on pairs of
times along the chosen path. Monotone subdivision then supplies one
supported framed transport on every band. Each band still needs a
comparison in the independently defined decorated syntax, with the full
exterior and the actual endpoint readings. This is the local input shared
with T4c; the global chain is their finite concatenation.
