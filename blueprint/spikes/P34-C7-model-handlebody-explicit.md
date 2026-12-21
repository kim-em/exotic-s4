# C7 explicit model: the oriented cuff obstruction

Follow-up: [P36](P36-C7-explicit-handlebody.md),
[#2077](https://github.com/kim-em/exotic-s4/pull/2077), edits the model convention
globally. The obstruction below concerns the preceding angular choices.
The algebraic obstruction for three unmodified positive words remains valid.

Worker: p34-c7-model-handlebody-explicit. Base: draft
[#2073](https://github.com/kim-em/exotic-s4/pull/2073), commit
`1b9580ab5`. Continuation:
[#2074](https://github.com/kim-em/exotic-s4/pull/2074).
The continuation stays draft, stacked on #2073, with auto-merge disabled.

## Result and stopping point

The proposed explicit model cannot have both #2072's unmodified angular
coordinates and all the ordered `Pants.cuffWord` classes in a free basis.
The first pants already gives a local obstruction. This occurs before
constructing a filling, and is independent of PL regular-neighborhood theory,
rounding corners, or decision 11. No model handlebody is constructed here.

`ExoticS4/Paper/Manifold/KnotBarModelCuffOrientation.lean` proves the following
facts for every refinement `n`, hence every genus `27+n`:

* `firstPants_cuffSide`: all three sides of face `.inl 0` are false.
* `firstPants_leg_eq_cuff`: the actual three marked leg loops, included in
  the glued surface, equal the positive cuff loops at transverse height
  `-1`, pointwise in the loop parameter. Thus the angular convention really
  has no inversion on any of these legs.
* `firstPants_cuff_totalExponent`: the three prescribed edge words have
  total exponents `0,-1,-1`, when every nonreference generator has exponent
  one and the reference crossing has exponent zero.
* `firstPants_cuff_no_relation`: no independently conjugated copies of these
  words have product one.
* `firstPants_no_peripheral_images`: no homomorphism from the path-order
  fundamental group of the standard thrice-punctured sphere sends its
  positive peripheral classes to these three conjugacy classes.
* `firstPants_no_peripheral_images_after_automorphism`: this remains false
  after any free-group automorphism of the target.
* `firstPants_relation_with_third_inverted`: inverting the third word and
  conjugating the second by the face-19 word restores the local pants
  relation. This is an algebraic correction, not a global placement theorem.

The formal negative theorem is about homomorphisms from the standard pants
fundamental group. It is not a theorem quantifying over every smooth filling
of `Pants.ModelSurface n`. The pointwise model-leg comparison and the
peripheral-image obstruction are separate proved statements. No identification
of the model surface with a three-dimensional boundary is assumed or supplied.

## Calculation and the source of the mismatch

The first original face is `(19,1,0)`. Its three edges, in leg order, are
`7,0,2`, with ordered endpoints `(1,19)`, `(0,1)`, `(0,19)`.
Write `x_0=1`. The three desired words are therefore

```text
w_0 = x_1 x_19^{-1},   w_1 = x_1^{-1},   w_2 = x_19^{-1}.
```

The positive loops of the planar pants go counterclockwise about 0 and 1
and clockwise about infinity. They have a product-one relation after basing.
The library statement is
`TauCeti.ThricePuncturedSphere.periphInf_mul_periph1_mul_periph0`;
in `PathGroup` the order is reversed. Its geometric convention is documented
in `ThricePuncturedSphere/PeripheralLoops.lean`, and the geometric infinity
loop is proved in `ThricePuncturedSphere/LoopAtInfinity.lean`.

The homomorphism to the integers sending each nonreference free generator
to one sends the displayed words to `0,-1,-1`. Conjugation changes none of
these integers. Their sum is `-2`, so the relation is impossible. Reversing
the overall pants orientation only negates all three integers and does not
remove the obstruction. A free-basis automorphism also cannot remove it,
since its inverse pulls any proposed realization back to this contradiction.

The Boolean `cuffSide` in #2072 uses the arbitrary order of the two incident
faces to choose the angular reversal as well as the transverse side.
For the first face every incident pair lists this face first, so every leg
has the same angular convention. The ordered endpoint words require a
compatible choice of inversions, which is additional information beyond
unoriented edge incidence. For example the local relation is

```text
w_0 (x_19 w_1 x_19^{-1}) w_2^{-1} = 1.
```

A global repair must use the oriented triangle incidence to choose cuff
angles consistently on both adjacent pants. Inverting just one circle in
isolation does not establish such a global repair. This PR preserves the
existing model and the decision-11 interface, and records the failed
compatibility before a filling is presented as satisfying it.

## Both explicit routes

The ball-with-one-handles route can use #2064's proved
`ClosedHandles.exists_freeGroup_mulEquiv` after the compact core, actual
handle maps and their attaching-disk equations are constructed. The van
Kampen theorem gives a based free basis dual to those handles. It does not
supply the required smooth boundary pants coordinates. With the unmodified
coordinates their first pants would still require the impossible local
peripheral images above.

For the planar-product route, the repository already contains an explicit
flat-height regular-level rounding in
`Satellite.MarkedSatellite.PantsRounding`. It proves smoothness, regularity,
compactness and a boundary homeomorphism for a single pants product. This
makes a rounded planar product the preferred explicit route for further
work, rather than declaring corner rounding to be another missing standard
fact. A disk with the required number of holes, its handle decomposition,
and its exact boundary pants identification are not constructed here.
Even if that rounded product were supplied, the same local angular
incompatibility would prevent the requested unchanged boundary identification.

Thus the stopping reason is a false compatibility requirement for the
present model parameters, not an assertion that another standard theorem
is unavoidable on both explicit routes. No new standard fact is assumed or
admitted, and no PL neighborhood theorem is used. After the global angular
repair both routes remain available; neither is ruled out mathematically.

## Remaining work and paper check

X 1493–1496 explicitly allows inversion. There is no contradiction to the
paper: the missing orientation comparison in PI-040 is now partly diagnosed
as a concrete mismatch in the formal model. Its smooth surface, compactness,
connectedness, Euler characteristic and annuli remain valid. What fails is
the proposed simultaneous identification with all of the oriented endpoint
words while retaining those angular parameters.

The complete smooth model handlebody, its based face-0 free basis and
boundary pants identification remain unconstructed. Decision 11 stays open
with precisely #2072's equation
`Cη ∘ F_* ∘ β_V = β_T ∘ A`; no automorphism realization is proved or admitted.
The actual braid-axis and small-meridian surgery ribbons, including their
initial splitting-surface placements and prescribed framings, also remain
unconstructed (X 976–978, 1445–1455). Equality of the full parametrized
ambient annular maps on the closed transverse interval is still required.

The two authorized external admissions in the prerequisite stack and the
existing joint-construction admission in `Detection.lean` are unchanged.
No new admission, axiom, hypothesis record or unused obligation is added.
`Main.lean`, `PLAN.md`, the model-surface definitions, the realization
interface and all dependency files are unchanged. Knot bars only.

## Validation

Final full local `nice -n 10 lake build` passed (35,101 jobs), and final full
local `nice -n 10 lake lint` passed. `ExoticS4/CILint.lean` was regenerated
immediately before each command and imports the new module. Kernel axiom
audits of the pointwise leg comparison, the relation obstruction, both
peripheral-image obstructions and the locally corrected relation report only
`propext`, `Classical.choice` and `Quot.sound`. The new Lean file has 109
lines. `git diff --check` passed and the paper-issue IDs have no duplicates.
