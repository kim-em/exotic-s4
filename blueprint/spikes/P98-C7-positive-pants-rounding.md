# C7 local rounding and positive pants coordinates

Worker `p98-c7-positive-pants-rounding`. Draft
[#2144](https://github.com/kim-em/exotic-s4/pull/2144) follows
[#2141](https://github.com/kim-em/exotic-s4/pull/2141) at `0517c4351`.
The target is main; #2141 and its prerequisites must merge first. Keep
draft with auto-merge disabled. The C7 stack is landed by hand. No GitHub
comments. The boundary-handle construction of
[#2140](https://github.com/kim-em/exotic-s4/pull/2140), following #2138,
is excluded.

This is **partial progress on audit step 2**. Standard positive pants
parameters, compatible smooth rounding of the entire exterior, the smooth
exterior-to-planar comparison, the source data consumed by #2134, and
unconditional assembly in steps 5–7 remain open. No missing conclusion is
introduced as a hypothesis.

## Local regular-level rounding

[KnotBarHexagonRounding.lean](../../ExoticS4/Paper/Manifold/KnotBarHexagonRounding.lean)
uses the exact fixed hexagon and peripheral labels from #2141. Put
`a=q.1`, `b=q.2`, and `c=1-a-b`, and define

```
f(q) = (3/4-a)(3/4-b)(3/4-c),
F(q,t) = expNegInvGlue(t²-1) - f(q).
```

The three factors are nonnegative on the entire closed hexagon, and
`0 ≤ f < 1/2`. Its zeros are exactly the three face-disk sides, where one
coordinate is `3/4`. Those three sides are disjoint in the hexagon, so the
product has nonzero differential at every such point. The smooth equation
`F` is regular at every zero over the closed hexagon: on `t²≤1`, the
horizontal differential is nonzero; on `t²>1`, the height derivative is
nonzero. These are statements about the original affine ambient
coordinates, rather than an atlas transported from the sharp model.

Compactness and the intermediate value theorem construct a unique
continuous upper height `h(q)≥1`, with
`expNegInvGlue(h(q)²-1)=f(q)`. Its value is exactly one on the three
face-disk sides. The entire regular zero set over the hexagon is

```
|t| = h(q), or f(q)=0 and |t|≤1.
```

The map `(q,u) ↦ (q,(2u-1)h(q))` therefore restricts to
`centralHexagonRoundingHomeomorph` from the **whole** sharp doubled
hexagon onto this zero set. Surjectivity uses the explicit normalized
interval parameter `(t/h(q)+1)/2`. All planar coordinates are fixed.
Composing with #2141's original central-region homeomorphism gives
`roundedCentralRegionHomeomorph`; its peripheral membership equivalence
preserves all three original whole embedded legs and all four of their
original rectangular corners.

This does not assert that the height-rescaling homeomorphism is smooth,
or that the original rectangular loop parameter becomes a smooth
parameter. The regularity statements concern the resulting level sets.

## Peripheral equations and native annular parameters

[KnotBarHexagonPeripheralRounding.lean](../../ExoticS4/Paper/Manifold/KnotBarHexagonPeripheralRounding.lean)
uses the three peripheral planes in the original leg order `2,0,1`:

```
(s,15/16-s), (1/16,s), (s,1/16).
```

Restriction of `F` to any one is exactly

```
expNegInvGlue(t²-1) - (11/16)(3/4-s)(s-3/16).
```

Zero is a regular value of this equation on the whole real plane. In the
flat-height region its longitudinal derivative is nonzero at the two
distinct planar roots; elsewhere its height derivative is nonzero. Thus
the peripheral restriction has no singularity at the former rectangular
corners. No standard positive boundary parametrization is inferred from
this derivative calculation.

The same file proves that the planar factor is the symmetric product
over the three **original vertex coordinates**. For every actual edge
annulus, either incident triangle, and the original closed longitudinal
parameter `u∈[0,1]`, its endpoint gives exactly

```
f = (11/16)(9/16)² u(1-u).
```

The two incident central regions consequently prescribe the same
continuous height `centralHexagonAnnulusHeight u` pointwise, with no
reparametrization and with the longitudinal endpoints included.
`centralHexagonHeight_annulus_ends_eq` is this equality on the original
finite-geometric points, not merely on unrelated copies of the fixed
hexagon.

## Exact remaining construction

Equality of heights on the peripheral cuts does **not** identify their
normal derivatives. A smooth collar interpolation on neighborhoods of
those cuts is still needed before these local equations can be joined to
rounded annuli. No global smooth exterior is asserted by this PR.

The inherited `sphereHomeomorph` remains an arbitrary chosen
homeomorphism with no retained piecewise smooth or ambient smooth
extension clause. A controlled sphere realization and compatible ambient
rounding are still required. Pulling back a smooth atlas along that
homeomorphism would not supply them. The new local equations do not prove
smoothness of the original image seams.

The resulting rounded exterior must then be compared smoothly, up to its
boundary, with `PlanarHandlebody.Solid`, retaining the pants, annuli,
labels, positive leg parameters and actual based cuff classes. Neither
the local homeomorphisms nor the existing free-basis comparison supplies
that map. Standard positive pants coordinates are also still missing.
Consequently #2134's `SurfacePantsComplement` and planar cuff-class inputs
are uninstantiated. Its conditional constructors through
`ReducedDetectionPin` cannot yet be applied unconditionally. Detection's
assembly is unchanged, and no surgery ribbons are constructed.

The complete plain `External/DiffTopKnotBar.lean` file, including the
approved decision-12 `exists_planarPositiveDiffeomorph` and its docstring,
is byte-for-byte unchanged from #2141 and hence #2134. The three approved
standard topology admissions and Detection's existing joint-existence
admission remain. This PR adds no cited statement, sorry, axiom,
native_decide, structure field or unproved source-data assumption.
Main.lean, PLAN.md, dependencies and upstream Lean/Lake are unchanged.

## Paper check and validation

X 1489–1496 agrees with the exterior-side convention, the three peripheral
components and the ordered difference words. X 1512–1522 prescribes the
positive-inclusion surjection, trivial new stabilization images and
Nielsen moves realized by handle slides. No false statement or new paper
gap was found. The source construction remains a formalization gap under
PI-040; that row records the new local reductions and the exact remaining
smooth comparisons. PI-042 is unchanged.

After the final Lean edit, the full local `nice -n 10 lake build` passed
without warnings (35,473 jobs), and the full local `nice -n 10 lake lint`
passed for `ExoticS4.CILint`. CILint was regenerated immediately before
each command and includes both new modules. The kernel axiom audit of all
45 new public declarations reports only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`. The two Lean files have 469 and 194 lines.
`git diff --check`, unique paper-issue IDs and note-link checks pass. The
external file has the same SHA-256 as #2134. Both new filenames were
checked against main and the open C7 branches. The Lean skill is
`/home/kim/.claude/skills/lean/SKILL.md`. Shared packages only, one Lake
process at a time within disk, available-memory and load limits. Worktree
build output is removed after the final push.
