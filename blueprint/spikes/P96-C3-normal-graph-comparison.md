# C3 smooth comparison in normal coordinates

Worker `p96-c3-arc-movies-smoothing`, continuing merged
[#2136](https://github.com/kim-em/exotic-s4/pull/2136), main base `6eddd4002`.
[This PR](https://github.com/kim-em/exotic-s4/pull/2142) proves part of the next
smooth framed comparison in literal C3 step 1 of
[the route audit](https://github.com/kim-em/exotic-s4/pull/2122).
Main through `dd3cd8e82`, including p93’s independent merged
[#2139](https://github.com/kim-em/exotic-s4/pull/2139), is integrated unchanged.
Its rounded-Hom and foam-quotient work is excluded from this construction.

## Proved constructions

[SphericalLinkTubes.lean](../../ExoticS4/Lib/Movie/SphericalLinkTubes.lean)
now retains actual partial diffeomorphisms from open subsets of
`Circle × E2` to ambient three-space. Their inverses are smooth on the open
ambient targets. The zero section is exactly the original positively
parametrized circle, and the full original pole equation satisfies
`p.equation (τ (z,v)) = v` on the entire coordinate domain. The targets can
be chosen disjoint for all components, including linked components. The old
`exists_componentTube` is derived from the stronger result; its statement and
all existing polygon consumers are preserved.

[NormalTubeTranslation.lean](../../ExoticS4/Lib/Movie/NormalTubeTranslation.lean)
constructs the literal translation `(z,v) ↦ (z,v + t • s z)` for a smooth
normal section `s`, first as a product diffeomorphism and then as a smooth
isotopy of a smaller open tube into actual ambient three-space. Every time
slice is a smooth embedding. No small derivative or chord estimate is needed:
translation preserves the base coordinate and is a diffeomorphism of the
normal product. A uniform norm bound keeps the moving tube inside its
coordinate domain. It also proves that a smooth section contained in that
domain is an actual smoothly embedded parametrized circle.

Isotopy extension is applied to an entire **closed normal disc** inside the
smaller open tube. It yields a compactly supported ambient diffeotopy fixing
the complement of the original tube. Its agreement on that whole disc is
retained as an explicit equation at every time. Agreement only on the zero
section would be insufficient for this framing statement. The ambient time
parameter uses the standard stationary smooth change of time
`σ t = unitInterval.smoothTransition t`, with endpoints zero and one.

[DisjointTubeMotions.lean](../../ExoticS4/Lib/Movie/DisjointTubeMotions.lean)
combines the finitely many supported diffeotopies into one smooth ambient
diffeotopy. It agrees with each individual motion on its whole supporting set
at every time, fixes the complement of their union, and is compactly supported.
An injective time slice fixing the complement preserves its supporting set;
this prevents interference between the components. The empty family gives
the identity motion.

[SphericalNormalGraphs.lean](../../ExoticS4/Lib/Movie/SphericalNormalGraphs.lean)
constructs the component coordinate maps and positive radii `R i` from the
original spherical link, with the full closed normal disc of radius `R i`
in the coordinate domain. `exists_framedNormalTranslations` proves that
**every** family of smooth sections with `‖s i z‖ ≤ R i / 4` has one
simultaneous smooth ambient comparison `Φ`, satisfying, for all
`‖v‖ ≤ R i / 4`,

```text
Φ(t, τ i (z,v)) = τ i (z, v + σ(t) • s i z),
p.equation (Φ.symm(t, τ i (z, v + σ(t) • s i z))) = v.
```

Thus the original circle parameter and the entire ordered normal defining
germ are retained. At `v = 0` the equation compares the original circle
pointwise with its smooth normal graph. This is a whole-link comparison,
with no nonemptiness assumption. The function `transportedEquation` pulls
back the full original defining map by the inverse motion. It is jointly
smooth in time and space near every moving original component, vanishes
there, and is a spatial submersion there. No smooth structure is transported
through a merely topological map.

The choices are disjoint original component neighbourhoods, smooth tubular
coordinates, a positive uniform normal radius on each compact circle,
isotopy extension on the closed quarter-radius discs inside the open
half-radius tubes, and the finite order of the supported component motions.
No comparison, framing extension, isotopy existence or normal-graph
conclusion is assumed. Smooth sections and their explicit norm bounds are
consumed inputs of the comparison theorem; they are **not** asserted to be
roundings of the selected polygons.

## First remaining construction

No smoothing of the selected polygons has been constructed. The first
remaining step is to construct a localized rounding and prove that its
projection to the original circle in the chosen tube is an orientation
preserving diffeomorphism. Reparametrizing by that projection must produce
a smooth normal section within the stated radius. Its oriented parameter
must be compared with the polygon's cyclic edge parameter. Neither polygon
containment in the tube nor the inherited topological ambient isotopy proves
these assertions. The constructed normal-translation theorem applies once
that actual section and parameter comparison have been proved.

In particular, no `SphericalLinkRealization`, `LocalTemplates`,
`SphericalMovieGeometry`, `SignedSphericalMovies` or
`ArcSphericalPresentationLaws` is instantiated. The actual diagram's
crossing-sheet incidence, blue orientation, mirrored crossing signs,
integral framing correction and realized framed diagram remain. Movie
coverage/completeness, signed presentation laws, composition up to chain
homotopy and filling-isotopy comparison, including inner-collar twists,
remain. Steps 2–4 (matching rounding, coherent multisplit and assembly via
`nonempty_derivedGluingTheory_of_exists_laurentArcInputs`) were not reached.
The literal `exists_derivedGluingTheory` sorry, C9 and Detection's
joint-existence sorry remain. Main.lean and PLAN.md are unchanged.

## Paper check

F 1189–1195 invokes framed web movie functoriality and extends planar
operations to perfect closures. It does not supply this implementation's
polygon-rounding construction. F 1272–1275 cites ETW Theorem 4.5 and
Remark 4.21; local ETW lines 1830–1835 and 2399–2403 give the canopolis
functor in the homotopy category and the integral normalization of the
movie maps. These statements were rechecked against the local texts.

The translation to the project's mirrored, shifted, framed geometric
endpoints remains necessary. The exact normal-germ comparison above does
not compute a blackboard writhe or its integral correction; F 1276–1282's
normal-push-off grading comparison remains. F 1283's Koszul sign is already
encoded algebraically, but no new geometric sign comparison is proved here.

F 1294–1302's compatible bending, snake identities, ordinary ball evaluation
and substitution, and F 1303–1306's Lee comparison and motion of the whole
labelled filling including its input balls, remain the existing PI-015
qualification/gap. PI-013 is updated with the exact scope of the new normal
comparison. No new false paper assertion or admission was found. The
unconstructed polygon rounding is a formalization gap, not a counterexample
to the paper.

## Validation

Final full local `nice -n 10 lake build` passed (35,697 jobs), and final
full local `nice -n 10 lake lint` passed for `ExoticS4.CILint`, after
integrating main through `dd3cd8e82`. CILint was regenerated immediately
before each command and imports all three new modules. Earlier full builds
also passed. All 28 public declarations across the four changed Lean modules
were individually audited with `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound`; none depends on `sorryAx`.

`git diff --check` passes; new note links resolve and paper-issue IDs are
unique after the main merge. The four changed Lean files have 84, 183, 159
and 151 lines. Main.lean, PLAN.md, ExoticS4.lean and dependency pins are
unchanged. No new sorry, axiom, native_decide, cited statement or assumed geometric
existence. The inherited external standard-topology admissions elsewhere in
the project remain. The explicit smooth-section and norm hypotheses in the
comparison theorem are consumed, and no polygon-rounding conclusion is assumed.

Shared packages only; one Lake process at a time within disk, available
memory and load limits. The Lean skill was read from
`/home/kim/.claude/skills/lean/SKILL.md`. Worktree build output is removed
after the final push. No GitHub comments.
