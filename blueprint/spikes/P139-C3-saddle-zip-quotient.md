# C3 saddle with fixed product collars

Worker `p139-c3-saddle-zip-quotient`; [PR #2230](https://github.com/kim-em/exotic-s4/pull/2230).
This continues the cup/cap construction in merged
[PR #2219](https://github.com/kim-em/exotic-s4/pull/2219). The target is main.
The scope is the disk-web comparison in steps 1–3 of the route audit
[#2122](https://github.com/kim-em/exotic-s4/pull/2122), for #2033.

## Actual surface and its critical point

The eight `Lib/Movie/FoamSaddle*.lean` modules define the subset

```
S = {(p,t) in closedDisk × [0,1] : p₀ p₁ = a(t) b(||p||²)},
b(s) = 1 - smoothTransition(4s - 1),
a(t) = (4t - 2) * FoamCupModel.radialScale((4t - 2)²).
```

The cutoff satisfies `0 ≤ b ≤ 1`, is decreasing, is one for `s ≤ 1/4`
and zero for `s ≥ 1/2`. The time coefficient is smooth, equals `-1/2`
for `t ≤ 1/4`, equals `1/2` for `t ≥ 3/4`, and equals `4t-2` on
`[3/8,5/8]`. Its only zero is `t=1/2`, where its derivative is four.
It is not necessary to assume that this coefficient is monotone.

`FoamSaddleModel` proves compactness of the whole subset, its exact
chronological sections and product collars of width `1/4`, its fixed
radial side annulus of width `1/8`, and preservation under all specified
`DiskPlacement`s. Disjoint placed input disks give disjoint whole
saddles. The radial side is the product of the coordinate axes in the
outer annulus, at every height. Thus the four side endpoints do not
move, unlike the older `MorseModel` saddle traces.

`FoamSaddleRegularity` proves that zero is a regular value of the full
ambient defining function. The actual zero-level subtype has the
regular-level smooth atlas of dimension two, a smooth embedded
inclusion, and the tangent-range/kernel equation. On the level, if the
spatial differential vanishes, evaluating it on the swapped coordinate
vector gives

```
x² + y² = 4 a(t)² b'(x²+y²) b(x²+y²) ≤ 0.
```

Hence `p=0`, and the defining equation forces `t=1/2`. Conversely this
point has zero spatial differential and belongs to the compact saddle.
The height functional vanishes on the entire tangent kernel exactly at
this point. Near it the actual equation is
`t = 1/2 + p₀ p₁ / 4`, the ordinary nondegenerate saddle. No unspecified
critical-point or embedding hypothesis is introduced.

## Entire marked disk-web ends

`FoamSaddleBoundaryFunction` constructs the smooth inverse of the
strictly increasing surjective function `r ↦ r-b(r)`, whose derivative
is at least one. Put

```
R(u) = inverse(radiusChange)(u²),
v(u) = sqrt(2R(u)-u²).
```

The square-root argument is everywhere positive. For the upper
positive branch the end arc is `((v(u)+u)/2, (v(u)-u)/2)`, with
`u=2s-1`, `s in [0,1]`. Negation gives the other branch, and reflection
of the second coordinate gives the lower end. An explicit ambient
smooth diffeomorphism takes the straight interval to each arc. The
squared spatial radius is exactly `R(u)`; interior parameters lie in
the open disk, and the endpoints lie on its boundary. The positive
sum coordinate separates the two entire branches.

`FoamSaddleBoundary` constructs `endTangle upper : EmbeddedBlueTangle 2 0`.
`FoamSaddleMarking.endTangle_carrier` proves that its whole carrier is
exactly the corresponding end section, without omitted components.
The chronological product collars therefore have actual disk-web
markings. `FoamSaddleRadialCollar` proves the exact radial interval
parametrizations near each endpoint, equality of the incoming and
outgoing endpoint sets, and a common positive radial width at which
both markings satisfy `HasRadialSide saddle`. Endpoint coordinates are
explicit; the four fixed endpoints are the signed coordinate axes.

`FoamSaddleReflection` proves chronological reversal on the whole
surface and its collars. It is the same subset as planar reflection
of the second coordinate, with exchanged end markings. Reflection
commutes with every specified planar placement. These are geometric
identities, before imposing local relations.

## Precise remaining construction

This is partial progress on the first requested generator. The compact
saddle is a subset of an actual smoothly embedded regular-level surface,
with complete disk-web end markings and product side collars. A global
identification of its **entire rounded facet and boundary cycle** with
the elementary disk prefoam has not been constructed. No disk genus,
Euler characteristic, degree or `PresentedFoam` is assigned to this
surface by an independent assumption. The regular-level atlas is an
ambient boundaryless atlas; no separate manifold-with-corners atlas on
the compact restriction is claimed. These are the next tasks before
turning this geometric saddle into a fully identified elementary
prefoam and sewing it to the other generators.

Ordered collared zip/unzip, their marked prefoam identifications, the
full movie quotient by BHPW (2.6)–(2.10), the cylinder expansion
(Lemma 3.8, l.1007–1038), cup-basis spanning (Prop 2.9, l.584–591;
Thm 2.10, l.1040–1067), independence by the closed pairing, kernel equals
radical, `roundHomEquiv` with the same `FoamCat0` coefficient Homs and
`MatchingModel.homEquiv_comp`, and the transported composition,
placement, reflection, associativity, unit and interchange laws all
remain. The geometric reflection theorem above is not `round_reflect`.
No local-relation quotient is replaced by a radical quotient here.

## Validation and paper check

Full local `lake build` passed (36,049 jobs), and full local `lake lint`
passed. `python3 scripts/generate-lint-imports.py` was run immediately
before each command, after the final Lean changes. All 107 new public
named declarations were checked with `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound` occur; there is no `sorryAx`.
No `sorry`, `axiom`, `native_decide`,
new admission, cited statement, structure field or existence hypothesis
is added. `Main.lean`, `PLAN.md` and dependency pins remain unchanged.
The existing C3, C9 and Detection sorries and standard topology
admissions remain. The Lean skill mentioned in the shared brief was
absent from the available catalog and local skill directories.

No discrepancy was found in BHPW l.458–487 or 597–627. The remaining
rounded-facet, binding-generator and quotient identifications are
formalization obligations, not evidence of a paper error. The cylinder
and spanning arguments at l.1007–1067 are not newly verified by this PR.
Existing PI-013/PI-015 qualifications are unchanged, and no new
paper-issue row is warranted. No GitHub comments were posted.
