# P88: based smooth positive-handlebody identification

Worker: `p88-c7-handlebody-realization-step5`. The explicit stacked base is
[#2126](https://github.com/kim-em/exotic-s4/pull/2126),
`codex-p83-c7-meridian-pants-construction` at `67e1592c4`.
[#2134](https://github.com/kim-em/exotic-s4/pull/2134) remains draft with
auto-merge disabled; #2126 must merge first. No GitHub comments.

## The one classical input

Kim's decision 12 (14 December), supplied with this task, approves:

> For compact oriented smooth genus-g handlebodies V, W with basepoints v, w and any group isomorphism
> a : pi_1(V, v) -> pi_1(W, w), there are an orientation-preserving diffeomorphism F : V -> W and a path eta from w to
> F(v) with C_eta o F_* = a.

`External/DiffTopKnotBar.lean` adds exactly one cited statement,
`exists_planarPositiveDiffeomorph`, next to the two existing statements.
It is the narrow specialization from `PlanarHandlebody.Solid g` to the
actual positive side of a supplied `BarHeegaardSplitting H g`, with
arbitrary actual basepoints and a based group isomorphism. It admits no
pants, meridian words, smooth rounding or surgery placement. Its docstring
cites equal-genus classification by handle decompositions, Hensel's
*Primer*, Theorem 6.3, Griffiths, Zieschang and Luft, Suzuki (1977) for
explicit handle slides, and agreement of the smooth and topological
categories in dimension three. The admission table records it as
**standard, to be discharged**. The two inherited admissions are unchanged.

`PlanarPositiveDiffeomorph` is a map between these existing handlebodies,
not a new definition of handlebody. Its homeomorphism maps the whole
solids. Its boundary diffeomorphism restricts that exact map pointwise.
At each source point, including boundary points, there is a smooth local
ambient diffeomorphism agreeing with the map on the solid and preserving
the given ambient orientations. This specifies smoothness in both
directions without inventing an unrelated atlas on `S.positive`.
The independently chosen orientation field on the Heegaard surface is
not asserted to be the positive handlebody's induced boundary orientation.

The External module uses ordinary imports because the smooth planar
model's dependency chain uses ordinary imports. This is an import-system
change; both old theorem statements and docstrings are retained.

## Proved comparison and transfer

`exists_smooth_marked_positive_identification` is the first consumer.
Given any supplied positive splitting `T`, basepoint, free basis `β_T`
and automorphism `A`, it applies the classical input to
`β_T ∘ A ∘ β_M⁻¹`. It returns the actual smooth identification with

```
Cη ∘ F_* ∘ β_M = β_T ∘ A,
η : v_T → F(v_M),
Cη(γ) = η · γ · η⁻¹.
```

The equality is of entire homomorphisms. `basedAmbientMap_basis` composes
it with the actual positive inclusion and the actual bar-basepoint path.
The target is any supplied splitting; neither its initial existence nor
its stabilization is selected by this theorem. Thus p87's exterior-first
construction and boundary-handle attachment can supply the target without
changing this comparison or discarding their retained decomposition.

`SurfacePantsComplement` extracts exactly the existing annulus, pants,
incidence and leg fields from `BarPantsComplement`, allowing the source
surface to have its intrinsic real two-dimensional model. The bar version
is its specialization; no geometric field or condition is weakened.
`SurfacePantsComplement.transfer` carries every annulus, complementary
pants chart, side label, reversal, leg equation and two-face incidence
along a supplied diffeomorphism. The complement equation is transported
by its inverse image. Nothing is reconstructed from Euler characteristic.

`PlanarPositivePantsTransport.lean` uses the actual boundary restriction
of `F`. Its based tails are the ambient basepoint path, the image of `η`,
and the image of each original model tail, in that order. The endpoint
casts use the boundary-restriction equation of this same map.
`transferPants_cuffClass` proves exact commutation with the whole based
ambient map. No extension over the negative compression body is used,
and the embedded splitting surface is fixed.

## Items 6–7 and the remaining source geometry

`exists_transferredPants_conjugateCuffs` transfers a supplied complete
smooth model decomposition whose solid cuff classes are conjugate to
`β_M(cuffWord e)`. It proves the conjugate equations in the actual marked
bar group after the prescribed basis automorphism.
`KnotBarPantsRealization.ofSmoothModelPants` applies the existing
`ofConjugateCuffs`, adjusting only tails and retaining all geometric
charts. Its word assignment is definitionally the supplied `w`.
`exists_knotPantsRealization_of_modelPants` additionally applies the
already proved Nielsen prescription from the old-generator surjection
and seven trivial reserved images. These are exactly the algebraic
outputs that the stabilized-basis allocation is intended to supply.

`DetectionModelPants.lean` proves
`ReducedDetectionPin.nonempty_of_smoothModelPants`. It applies the preceding
constructor on the two supplied bars, taking
`w = Characters.independentKnotPantsWords … (n i) i`, and then uses
`ReducedDetectionPin.ofKnotPantsRealizations`. No new independence,
narrowness or representation-theoretic hypothesis is added. This module
imports Detection's existing adapter, while the model-realization and
smooth-comparison modules do not import Detection; it is not used to
alter Detection's unconditional assembly.

This is **not a completed identification of the explicit exterior V_n**.
On the inherited tip, `closedFacePrismUnion n` has its face-zero free
basis and all disjoint topological meridian annuli. It does not yet have
a smooth rounding, full complementary pants with positive leg
parametrizations, or the actual cuff-to-two-face homotopies. Its core is
proved contractible, but no smooth ball parametrization or compatible
smooth atlas follows from that. Nor is there a supplied diffeomorphism
`V_n → ModelHandlebody n`. The basis-defined group isomorphism with the
smooth planar solid is not substituted for such a point map.

Consequently the model pants and their solid cuff conjugacy remain real
explicit inputs to the new conditional constructors. One must construct
them on the exterior and prove the smooth exterior-to-planar comparison,
or adapt the one approved classical theorem to the actual smooth
exterior after its handlebody construction is completed. No additional
smoothing, regular-neighbourhood or surface-classification statement is
admitted. In particular the knots' realizations and reduced C7 are not
asserted unconditionally, and Detection's assembly is unchanged.
The exterior-first initial splitting and actual framed surgery annuli
also remain separate work; no ribbon is placed by this PR.

## Paper check

X 1489–1496 correctly uses the exterior of the dual graph, not its regular
neighbourhood, and its meridians have the ordered two-face difference
words. X 1512–1522 uses geometric handle slides for the Nielsen moves;
Hensel's Theorem 6.3 gives the standard outer-automorphism realization,
and a basepoint path handles the inner ambiguity. X 1445–1455 keeps the
surface and surgery framings while changing the pants marking, consistent
with transfer along the positive boundary map. No new false statement or
new gap in X is found. Existing PI-040 is updated to distinguish the
proved conditional smooth comparison from the unfinished exterior
geometry; PI-042 is unchanged.

Final full local `nice -n 10 lake build` passed (35,447 jobs), and full
local `nice -n 10 lake lint` passed. CILint was regenerated immediately
before each command, after the last source change. The 19-declaration
kernel audit finds only `propext`, `Classical.choice` and `Quot.sound`
for the transfer maps and their exact cuff equations, the ambient basis
composition lemma, and the marked inclusion (12 declarations). The
classical theorem, smooth-existence consumer and realization constructors,
including the definitional word equality, also depend on `sorryAx`
(seven declarations), as expected from the one new classical input.
There is no additional source sorry. The two original External theorem
statements and docstrings are unchanged. All changed Lean files are under
1,000 lines; `git diff --check` and unique paper-issue-ID checks pass.
Main.lean, PLAN.md and Detection.lean are unchanged. Prepared shared
packages only, one Lake process at a time within the prescribed resource
limits. The worktree build output is removed after the final push.
