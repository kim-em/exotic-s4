# Audit of F Section 2 and of the spaces-of-exteriors step (PI-004)

This note reads F 378–438 and F 1001–1575 line by line, with the aim of finding a false step.
It follows the reduction in [the PI-005x note](PI-005x-locality.md)
(https://github.com/kim-em/exotic-s4/pull/1163, doc: reconcile the two readings of the return
torus in PI-005x), which left two places where excision could fail: the spaces-of-exteriors
step (PI-004) and the existence of the coherent disk algebra of Section 2.

**Verdict.** No false step was found, and every attempt to break a step failed for a reason
that the text already contains.

* Sections 2.2 to 2.4 (the Khovanov-specific part: generators, the slide (2.1), pasting, the
  tangle assignment, marked automorphisms) are **sound**. Each discreteness or uniqueness
  claim was rederived, and the finite algebra behind them is checked by script. Three steps
  that the ledger lists as gaps (PI-017, PI-018, PI-019) are definitional gaps only. Complete
  arguments are written out below.
* PI-004 is **sound at the level of homotopy types**. The open-resolution lemma of F 405–420
  is correct as stated, its reduction to the cited result is correct, and with infinitesimal
  inputs the hypotheses hold on the nose. What remains is two collar comparisons and
  isotopy extension, which involve no Khovanov data.
* Lemma 2.1 is **not verified**. It is an additivity statement for a coloured operad, of the
  same type as a known theorem, proved in the text by a sketch. I found no counterexample
  and no inconsistency, and I could not reduce it to a finite check. This is where the
  remaining risk lies. The unit extension of F 326–352 reduces to the cited theorem on
  quasi-unital semi-Segal spaces (see "Units" below).

The audit is therefore negative as a search for a hole, and inconclusive as a proof of
Lemma 2.1.

**Context.** Section 2 amounts to a chain-level, homotopy-coherent four-categorical structure
on gl₂ Khovanov theory with duals: coherent actions of families of isotopies and rotations
of balls on tangle complexes. Given such a structure, a gluing formula of the shape of
Theorem F 1.1 is the kind of statement proved for the blob complex by Morrison and Walker
(the gluing theorem of *Blob homology*, Section 7.2, cited from memory). The hard and new
part of F Sections 1 and 2 is the structure itself, and within it the two places where
knottedness could obstruct coherence: the slides (2.1) on composites, and the assignment on
the space of tangles. Both are handled by confining every choice to a Hom complex with
cohomology in one degree. The audit below finds that this confinement is done correctly.

Status words: **checked** means the script
[`check-f-section2.py`](../../scripts/check-f-section2.py); **argued** means a proof is
written in this note; **external** names a cited theorem that was compared with its source;
**sketched** means the text gives an outline that I could not complete or refute.

## What Section 2 has to deliver

Theorem F 1.1 is proved in Section 1 "conditional on the disk data constructed next"
(F 997). The data are (F 288–290, 354–357, 532–539, 578–581):

1. an algebra `D` over the operad of balls with exterior tangles (F 313–324), valued in perfect
   categories, coherent in families of operations;
2. the nullary operations generate each disk category, and reflection gives the opposite;
3. normalized ambidexterity on unions of surface disks;
4. a marking by ordinary cylinder fillings.

Section 2 builds these in the order: planar data on a disk (2.2, 2.3), spatial operations
from planar data (Lemma 2.1), removal of the tangent framing and reflection (2.4).

## Inputs taken from the literature

| input | used at | compared with source |
| --- | --- | --- |
| Ehrig, Tubbenhauer, Wedrich, Theorem 4.5 and Remark 4.21: the signed equivariant foam functor on tangle cobordisms is well defined on movies up to homotopy, with integral scalars | F 1272–1275, 1346, 1552 | **external**, agrees (`ETW-functoriality.txt` 1830–1833, 2399–2402). The statement is for the equivariant canopolis and all its specializations, so it applies over `A = k[T]`. |
| Morrison, Walker, Wedrich: the ball evaluation identifies fillings of a ball with the link homology of the boundary | F 1294–1302 | **external**, not re-read here. Sign matching is PI-006 and PI-015. |
| Ren, Willis, Section 2: the same for the Lee deformation | F 1302–1303, 1352, 1362–1369 | **external**, not re-read here (PI-015). See "Lee detection" below for how much of it is needed. |
| Beliakova, Hogancamp, Putyra, Wehrli: shading webs and cup foams | F 1213–1218 | **external**, not re-read here. Only the count of circles and the unit pairing are used, and those are rederived in F 1219–1232. |
| Galatius, Randal-Williams, Proposition 2.8, and the lemma of Weiss | F 405–420 | **external** from memory: for a semisimplicial *set* `Y`, a Hausdorff `Z` and a degreewise open `X ⊂ Y × Z` closed under faces, `‖X‖ → Z` is a Serre microfibration; a Serre microfibration with weakly contractible fibres is a weak equivalence. F states the lemma for a semisimplicial *space* and supplies the reduction. See PI-004 below. |
| Harpaz: quasi-unital semi-Segal spaces | F 343–348 | **external**, not re-read. |

F does not cite the construction of a braided monoidal (∞,2)-category of Soergel bimodules
by Liu, Mazel-Gee, Reutter, Stroppel and Wedrich (arXiv:2401.02956, cited from memory and not
consulted for this audit). To my recollection that paper obtains higher coherence of the
braiding from the same mechanism as F 1328–1383: the relevant Hom complexes are concentrated
in one degree after sliding a braid complex to one side. If so, F 2.3 is a second instance of a
published method, with matchings in place of Soergel bimodules.

## Step by step

| F lines | assertion | status |
| --- | --- | --- |
| 1014–1025 | cylinders with ends on the end disks model all colours | sketched; shrinking and isotopy extension |
| 1045–1180 | Lemma 2.1 | **sketched**, see below |
| 1201–1247 | Lemma 2.2 | proved in the text; consequences **checked** (block 1) |
| 1248–1255 | adjoints of webs and the shift `q^{(|Q|−|P|)/2}` | proved; agrees with Theorem 1.1(2); recomputed here for a cup, where `End(cup) = 1 + q^2` on both sides of each adjunction |
| 1257–1262 | actual tangle generators at an alternating boundary | **checked** (block 2): alternation is necessary and sufficient |
| 1263–1270 | the Lee fibre is semisimple | **argued**; ranks **checked** (block 3) |
| 1287–1306 | the marking is locally fully faithful | external |
| 1328–1340 | the end on generators is discrete | **argued** below (PI-016) |
| 1341–1345 | detection at `T = 1` | **argued**: a homogeneous element has coordinates `c_i T^{n_i}` in a homogeneous basis, and these evaluate to `c_i` |
| 1346–1354 | the slide (2.1) | **argued**; the Lee fibre is not needed here |
| 1355–1371 | pasting of slides | **argued** |
| 1372–1383 | higher coherence from one equation | **argued** below (PI-017) |
| 1384–1394 | the slide is the movie on every tangle at `T = 0` | **argued** |
| 1395–1411 | the operad of pairs | **argued** below (PI-018) |
| 1413–1419 | lift of the configuration space | **argued** |
| 1420–1447 | the tangle assignment | **argued** below (PI-019); necessity of the hypothesis **checked** (block 5) |
| 1460–1497 | marked automorphisms are trivial | **argued** below (PI-020); dot commutant **checked** (block 4) |
| 1499–1513 | rotation descent | **argued**: homotopy fixed points of a connected group on a contractible component are contractible |
| 1515–1546 | reflection, both adjunctions, disk turns | sketched; same uniqueness argument, not rederived in full |
| 1547–1575 | integral form | **argued**: every equation is in a free module and holds rationally |

## The arguments that the ledger lists as gaps

### The discrete end (F 1328–1340, PI-016)

Let `𝒢 ⊂ 𝒞` be a full subcategory of split generators whose Hom complexes have free
cohomology in `h = 0`. Then `τ_{≤0}𝒢 → 𝒢` and `τ_{≤0}𝒢 → H^0𝒢` are quasi-equivalences, so
`𝒢` may be replaced by the ordinary graded category `H^0𝒢`, and freeness makes tensor
products of these Homs underived. For exact `U, V : 𝒞 → 𝒞'`, the transformations are a
totalization with terms the mapping spaces from `H^0𝒢(a_{s−1},a_s) ⊗ ⋯ ⊗ H^0𝒢(a_0,a_1)` to
`𝒞'(Ua_0, Va_s)`. If the latter has cohomology in `h = 0` only, each term has
`π_i = \operatorname{Hom}(\text{free}, H^{-i}) = 0` for `i > 0`. A totalization of discrete
spaces is the equalizer of the first two coface maps. So the space of transformations is the
set of ordinary natural transformations of `H^0𝒢`-modules, and has no negative Ext. This is
what F asserts. The crossing-cube Homs having chains in other degrees is harmless.

For (2.1) the targets are `Hom(F(g)β_Q, β_P G(g'))`. They are in `h = 0` because the motion
movie identifies `β_P G(g')` with `F(g')β_Q` and `β_Q` is invertible, which leaves
`Hom(F(g), F(g'))`, a tensor product of Homs between generators.

### Lee detection (F 1346–1371, PI-015)

At stage one, naturality of the motion movie is needed for degree-zero maps between tuples of
actual tangle generators. By Lemma 2.2 every such map is a combination of dotted foams
composed on both sides with the fixed endpoint braid, so it is itself a tangle cobordism with dots.
Naturality is then the equality of two movies of one isotopy class of dotted cobordisms, which
is the ETW theorem over `A`. **The Lee fibre and the Ren, Willis comparison are not needed for
the existence of the slide (2.1).**

They are used at stage two. The two pastings are compared on stacks of web generators, where
one of the two transformations is defined only by extension from tangle generators. At
`T = 1` every web is a retract of sums of shifted tangle generators, the slide equals the
movie on all actual tangles, and the movies paste by isotopy. This needs naturality of the
motion movie for classes of all homological degrees between actual tangles in the Lee fibre,
that is, the Lee ball evaluation with labels transported by the motion. So PI-015 remains an
input, but only to the single equation at stage two and to F 1384–1394.

### One equation at stage two (F 1372–1383, PI-017)

For bicategorical functors `F, G` the transformations are the totalization over strings of
words `P_0, …, P_s` of the cores of the exact functor categories
`\operatorname{Fun}(ℬ(P_0,P_1) ⊗ ⋯ ⊗ ℬ(P_{s−1},P_s),\ ℬ(FP_0, GP_s))`. At the functor
`Φ = F(−)⋯F(−)β`, the component of the core has `π_1 = \operatorname{Aut}(Φ)` and
`π_k = \operatorname{Ext}^{1−k}(Φ,Φ)` for `k ≥ 2`. By the previous paragraph, applied with web
generators in every input, `\operatorname{Aut}(Φ)` is a set and the higher groups vanish. So
every component that occurs is 1-truncated.

A point of the totalization is a point at `s = 0` (the braid complexes `β_P`), a path at
`s = 1` (the slide), a filling of a triangle at `s = 2`, and fillings of
`∂Δ^s → (\text{1-truncated space})` for `s ≥ 3`. The triangle fills exactly when its boundary
loop is trivial in `π_1`, which is the equality of the two pastings, and the filling is then
unique up to contractible choice. For `s ≥ 3` fillings exist and are unique. This is the
statement of F 1376–1382, and it is correct.

### The operad of pairs (F 1395–1411, PI-018)

The object is well defined as an endomorphism operad. Let `X` be the cospan
`L(D) → Hℬ_b ← ℬ_b`, where the second map is the passage to the cohomology bicategory. In the
category of cospans with pointwise tensor product, `\operatorname{End}(X)(n)` is the space of
triples of `n`-ary operations with two compatibility squares. The operation on `Hℬ_b` is
determined by the one on `ℬ_b`, because `ℬ_b → Hℬ_b` is the identity on objects and
surjective on classes of morphisms. So `\operatorname{End}(X)(n)` is the space of pairs
`(U, V)` with an equivalence `i ∘ U ≃ H(V) ∘ i^{⊗ n}`, as in F 1396–1397, and the two
projections are maps of operads.

The geometric action on `L(D)` is a map from the parenthesized ribbon braid operad to
`\operatorname{End}(L(D))`. Its coherence data are equalities of classes of isotopic
cylinders, since configuration spaces of framed points in a disk are aspherical. Pull
`\operatorname{End}(X)` back along it. Over a ribbon braid `γ` between two standard
placements, a point of the path space is a transformation as in the previous paragraph whose
components and slides have prescribed image under `i`. The components are determined up to
`\operatorname{Aut}(β_P)`, which is the group of degree-zero units of the identity web, that
is the nonzero scalars, and the marking fixes the scalar. The set of slides injects into
its values on tangle generators, which the marking prescribes. So the path space over `γ` is
a point, the projection to the ribbon braid operad is an equivalence on the chosen objects,
and its inverse is the action. Composition of braids and operadic substitution are respected
because both sides of each such equation lie in one of these one-point sets.

### The tangle assignment for knotted tangles (F 1420–1447, PI-019)

The worry recorded in the ledger is correct as far as it goes: a knotted tangle has
endomorphism classes in negative degrees, so rigidity of elementary rows does not on its own
define the map on the whole tangle space. The script confirms that this is a real
constraint (block 5): the closure of a strand with a linked circle against its reflection
has homology in degrees −2, 0, 2, and that of a long trefoil with one maximum and one minimum
in degrees −3 to 3, while a crossing or a braid row gives degree 0 only. The second example
shows that a row can be a composite of two elementary subrows and still fail. This is why F
requires every subrow with regular ends to be elementary.

Here is the assembly, which the text compresses into F 1439–1447.

*Local objects.* Call a row *strongly elementary* if it lies in disjoint spatial disks, in
each of which every strand is a graph over time or has a spatial coordinate strictly monotone
along it (F 1427–1433). This is an open condition on a tangle and a pair of regular heights,
it passes to subrows, and it implies that the row and each subrow is a crossingless matching
up to endpoint braids and framing shifts: in each disk the projection to the monotone
coordinate and time has no crossings and no closed components. Let `𝔼_k` be the space of
strings of `k` rows whose composite is strongly elementary. Inner faces compose adjacent rows
and outer faces drop a row, so `𝔼_•` is a semisimplicial subspace of the nerve of the
geometric band algebroid.

*Local target.* Let `N^{el}_k` be the space of strings of `k` composable objects of `ℬ_b`
all of whose consecutive composites have no endomorphism cohomology in negative `h`. It is a semisimplicial subspace of the nerve of `ℬ_b`, and each `N^{el}_k`
is 1-truncated.

*Local map.* A map of semisimplicial spaces into a degreewise 1-truncated target is the same
as a pseudonatural map of the fundamental groupoids. Its data are: an object for each row;
a class of isomorphisms for each path of rows; a class of isomorphisms
`τ(R_1) ∘ τ(R_2) ≅ τ(R_1R_2)` for each composable pair. Its conditions are equalities in
`H^0` Homs: functoriality along paths, naturality of the composition isomorphism, and
associativity. The data are the movie complex and movie classes. The conditions are the ETW
theorem. Nothing in homological degree other than zero enters.

*Globalization.* Let `X_j` be the space of tangles with a flag `S_0 ⊂ ⋯ ⊂ S_j` of cut sets
into strongly elementary rows. For a point of `X_j`, each row of `S_0` with its induced flag
is a simplex of `𝔼_•` together with a flag of partial compositions. Apply the local map and
compose in `ℬ_b`. A simplex of the nerve of an ∞-category identifies all its partial
composites with its long edge, coherently, so each row of `S_0` contributes a `j`-simplex in
a contractible component of a mapping space, and horizontal composition across the rows of
`S_0` gives a `j`-simplex in the core of `ℬ_b(P,Q)`. These are compatible with all faces
because the local map is semisimplicial. This is the meaning of "lift comparisons within each
elementary parent before composing across parents".

*Resolution.* `‖X_•‖ → \operatorname{Tang}(P,Q)` is a weak equivalence by the open-resolution
lemma (see PI-004 below), given three facts. Tangles whose height function has finite order
of contact with every level form a weakly equivalent subspace, by jet transversality. For such
a tangle the cut sets into strongly elementary rows are nonempty, by compactness of the time
interval, and closed under union. The condition is open.

*Openness, attempted counterexample.* If "elementary" is read intrinsically, as an isotopy
type, openness is not obvious: a tangency of odd order can break into a maximum and a
minimum under perturbation, and a row with one maximum and one minimum can be knotted (block
5). I tried to obtain such a row by perturbing a tangle all of whose subrows are elementary.
It does not occur. The new critical points are born inside a small ball about the degenerate
point, where the strand is a single arc with a monotone coordinate, so the segment between
the new maximum and minimum is short and cannot wind around another strand. With the local
definition above openness is immediate. **The definition at F 1420–1424 should be read as
the local condition of F 1427–1433.** This is a qualification, recorded as PI-fable-f2a.

*Equivariance.* F 1445–1446 treats placement in disjoint disks at fixed embeddings.
Compatibility of the assignment with paths of embeddings, that is, the statement that the
slide of `τ(T)` is `τ` of the moved tangle, is not written. It holds by the same argument,
since a moved strongly elementary row stays strongly elementary and the comparison lies in a
discrete set, where it is the equality of F 1384–1394.

### Marked automorphisms (F 1460–1497, PI-020)

*Unipotence.* For an actual tangle `x`, the ratio `u_x` of the two identifications satisfies
`(u_x − 1) ∘ φ = 0` for every map `φ` of any degree from a generator. If `x` is built from
generators in `n` steps then `(u_x − 1)^n = 0`. Proof by induction: take a triangle
`a → x → b` with `a` built in `n − 1` steps and `b` a retract of a sum of shifted generators.
The composite of `n − 1` maps of this kind starting at `x`, restricted to `a`, is a composite
of `n − 1` such maps starting at `a`, hence zero, so it factors through `b`; one further map
kills everything from `b`. This is the standard ghost lemma and the text applies it in the
right direction.

*The scalar.* For circle-free matchings in every input the output is `w ≅ z_a ⊗ V^{⊗ j}`
with one factor `V` for each circle. The ratio is a degree-zero automorphism of `w` that
commutes with the dot on every circle. Endomorphisms commuting with these dots are
`\operatorname{End}(z_a) ⊗ R` with `R = k[X_1,…,X_j]/(X_i^2)`, both factors are in
nonnegative degrees with scalars in degree zero, so the ratio is a scalar, and a unipotent
scalar is 1. **Checked** for `m ≤ 3` arcs and `j ≤ 3` circles (block 4): the commutant in
degree zero has dimension one. The same block shows that the hypothesis is needed: without
commutation with the dots the degree-zero endomorphisms have dimension up to 84 in this
range and contain unipotents such as `1 + x ⊗ E_{-+}`. Naturality in the input dots is what
excludes them, and F 1486 invokes it.

*Contractibility.* The component of the marked algebra is the classifying space of its
automorphisms. The automorphism space is discrete by the end computation and is a point by
the two paragraphs above. The rotation group is connected, so it preserves the component,
and homotopy fixed points of a contractible space are contractible.

### Units (F 326–352)

A proper operation `c` that inserts a product collar is a quasi-unit: for an operation `f`
whose inputs are interior, `f ∘ c` is joined to `f` by growing the inner ball of `c` to the
slot of `f`, and this path stays in proper operations, ending at `f` itself. Likewise on the
other side. So the semi-Segal space of leveled forests of proper operations over finite
pointed sets is quasi-unital, and the cited theorem (Segal spaces are equivalent to
quasi-unital semi-Segal spaces with maps preserving quasi-units) gives the unital object and
identifies maps out of it with maps of the semi-Segal space that send collar compressions to
equivalences. The condition on inert projections (F 349–352) is the only operadic addition.
I did not check the cited theorem against its source, and the slice over finite pointed sets
is used without comment. With that caveat this step is **argued**.

### Lemma 2.1 (F 1045–1180, PI-012)

Restricted to stacking and placement of cylinders with no strands, the lemma says that an
algebra with compatible `E_1` and `E_2` structures is an `E_3` algebra, which is Dunn
additivity. With strands it says in addition that an exterior tangle with slots acts through
its rows. The proof strategy is the natural one: cut time into rows (F 1070–1085), resolve
each input by the bar construction for stacking (F 1116–1122), define the action row by row
using the Kan extension of the planar data to the complement of the footprints (F 1053–1069),
and compare different grids on common refinements (F 1141–1155).

I checked the following.

* Short rows exist: two disjoint closed cylinders with overlapping footprints have disjoint
  time intervals, so a regular cut separates them (F 1085).
* The row action is a composite of honest operations once the row is cut finely enough for
  the exterior strands to lie in disjoint disks of the complement, which is the statement of
  disk descent for the geometric algebroid with no slots (F 1064–1066).
* Extension after restriction is forced: by associativity of the spatial operad, the action
  on a stack of letters is the action of one placement, and the two groupings differ by a
  reparametrization of time (F 1169–1179).

I did not verify that the bar resolution, the Kan extension and the flag comparison assemble
into a map of operads in families, and I see no finite test for it. The statement is of the
same type as the additivity theorem of Lurie's *Higher Algebra* 5.1.2, whose proof (as I
recall it, not consulted here) also goes through categories of subdivided rectangles. No
special case contradicts it: the values of (1.1) for the ball and the solid torus recorded
in PR 1163, and the value for the three-sphere below, agree with what is known
independently (see "Consistency").

## PI-004: forgetting levels

### The open-resolution lemma (F 405–420)

**Statement.** `B` Hausdorff, `Y_•` a semisimplicial space, `X_r ⊂ B × Y_r` open and closed
under faces. If `‖X_•(b)‖` is weakly contractible for every `b`, then `‖X_•‖ → B` is a weak
equivalence.

**Why the cited result does not apply directly.** For a semisimplicial space `Y`, the
subspace `‖X_•‖ ⊂ B × ‖Y_•‖` is not open: a simplex of `Y` can have a face in `X(b)`
without lying in `X(b)`. With levels this happens for a pair of levels of which only one is
allowed. The cited proposition assumes `Y` is a set in each degree, and then the projection
is a microfibration.

**The reduction (F 409–420) is correct.** Put
`Z_{r,q} = \{(b,σ) : σ : Δ^q → Y_r,\ \{b\} × \operatorname{im}σ ⊂ X_r\}`, open in
`B × \operatorname{Sing}_q(Y_r)^δ` by the tube lemma.

* `|Z_{r,•}| → X_r` is a weak equivalence. The sentence "open cover descent" needs one
  comment: the realizations over rectangles `U × V ⊂ X_r` are *not* open in `|Z_{r,•}|`,
  for the same reason as above. The argument works degreewise before realization. For a
  fixed `σ`, the set of `b` is covered by the `U` of rectangles with `V ⊃ \operatorname{im}σ`,
  and for each `b` the rectangles containing `\{b\} × \operatorname{im}σ` are closed under
  intersection, hence form a contractible poset. So `Z_{r,q}` is the homotopy colimit over
  rectangles of `U × \operatorname{Sing}_q(V)^δ`, and likewise `X_r` is the homotopy colimit
  of `U × V`. Realizing in `q` gives the claim. The same holds on each fibre.
* After adjoining degeneracies in `r` and taking the diagonal, one has a semisimplicial
  space, open in `B ×` a set in each degree, with the same realization and the same fibres up
  to weak equivalence. The cited proposition and the lemma of Weiss finish the proof.

### Application to levels

With infinitesimal inputs, take `B` the space of exteriors with framed centres and `Y_r` the
strictly increasing lists of `r + 1` levels.

* `X_r` is open: a level is allowed when it misses the centres and the tangle is transverse
  to it, and an allowed level stays a definite distance from each centre.
* The allowed levels `A(b)` are open and dense in the interval (Sard).
* `‖X_•(b)‖` is weakly contractible. For a relatively compact open subinterval `J`, pick an
  allowed level `a` above `J`. Appending `a` is a semisimplicial cone on the lists in `J`, so
  the inclusion of their realization is null. The realization is the union over `J`
  (F 399–404). This is correct.

So `‖E^{•,\mathrm{inf}}(b)‖ → E^{\mathrm{inf}}(b)` is a weak equivalence. This part of PI-004
is complete given the two cited results.

### What remains of PI-004

The radial extension of the tangle into each input ball is a strict map of semisimplicial
spaces `E^•(b) → E^{•,\mathrm{inf}}(b)` over `E(b) → E^{\mathrm{inf}}(b)`, because the balls
miss the levels. Excision needs:

1. `E(b) → E^{\mathrm{inf}}(b)` is a weak equivalence;
2. `E^r(b) → E^{r,\mathrm{inf}}(b)` is a weak equivalence for each `r`.

Both are statements about a neat one-dimensional submanifold of the real blowup at the
centres: the space of such tangles that are radial in some chart ball, together with the
ball, is weakly equivalent to the space of all of them. This follows from contractibility of
collars, shrinking of ball embeddings to their derivatives, and isotopy extension. In (2) all
deformations are supported in the input balls or in a ball about a centre that is small
enough to miss the levels, which is an open condition with a contractible set of radii.
These are embedding-space statements of the kind the admission policy allows, with no
Khovanov content, and the difficulties recorded in the PI-004 row (strict product germs are
not an open condition, exact widths do not lift along paths) concern a model with strict
product structure. They are avoided by defining `E^{\mathrm{inf}}` with neat tangles in the
blowup and no chosen radius.

The remaining lines F 427–438 are formal: at fixed levels and cut configurations the
exterior module is the Day convolution of the chamber modules, the coend takes Day
convolution to the tensor product, and the semisimplicial object is the bar construction.

## Attempts to break a step

| attempt | outcome |
| --- | --- |
| A positive-radius ball blocks all levels, so the fibre of `‖E^•‖ → E` is empty. | True, and F 386 says so. The fibrewise argument is run with infinitesimal inputs only. |
| `‖X_•‖` is not open in `B × ‖Y_•‖`, so the microfibration lemma fails. | True for the lemma as cited, repaired by F 409–420. |
| A nontrivial degree-zero unipotent automorphism of a web with circles. | Exists, of the form `1 + x ⊗ E_{-+}`, and is excluded by naturality in the dots (block 4). |
| A matching of a non-alternating boundary by an oriented crossingless tangle. | Fails for every balanced non-alternating sign word (block 2), which is why F 1259 inserts a braid. |
| A composite of elementary rows with negative self-Ext. | Exists (block 5), excluded by the subrow condition. |
| A perturbation of a strongly elementary row that is not elementary. | None, see "Openness" above. |
| A homogeneous nonzero element of a graded-free `A`-module vanishing at `T = 1`. | None. Homogeneity is necessary: `(T − 1)e` vanishes at `T = 1`. Every use in F is on a homogeneous element. |
| The stage-one end taken on stacks of tangle generators. | Not discrete, and F 1356 says so and switches to web generators. |
| Inconsistent shifts for the two adjoints. | F 1250–1252 agrees with Theorem 1.1(2) on cups and caps. |

## Consistency

These values follow from F's formulas and agree with independent expectations.

* Solid torus, empty link: `\operatorname{End} = HH(k) = k` (PR 1163). By the one-handle
  formula of Manolescu, Walker and Wedrich (cited from memory) the ordinary lasagna module
  of `S^1 × B^3` at the empty link is the space of coinvariants of the graded category with
  objects the links in a ball and Homs `\operatorname{Hom}_k(Kh(L), Kh(L'))`. That category
  is Morita equivalent to `k`, so its trace is `k`. The two agree.
* Solid torus, core circle: `HH(k[x]/(x^2))` (PR 1163). Its degree-zero part has rank two,
  the rank of the annular homology of the core circle.
* Three-sphere, empty link: (1.1) for two balls gives `k ⊗_R k` with `R` the endomorphisms
  of the empty link in `S^2 × I`, provided the empty link generates. The undotted sphere is
  a class of `R` of bidegree `(0,−2)` and it vanishes in each ball, so it contributes a bar
  class of bidegree `(−1,−2)`. This matches the bidegree of the class `b` of F 104. So the
  derived endomorphisms of the empty link in the three-sphere are larger than `k`, and the
  evaluation of the four-sphere, a further bar construction over them, is infinite
  dimensional, consistently with the operation of degree `(2,2)` in F 105–107.

* Surgery on the loop `d` times the generator of `S^1 × S^3` (Theorem F 6.1 with `r = 1`):
  F gives cohomology of dimension `d` spanned by powers of the dotted meridian sphere `t`
  with `t^d = 1`. The relation can be checked in the ordinary module by hand. The `d`
  parallel meridian spheres bound a copy of `S^3` with `d` balls removed. Tube all but one
  of them together inside that region. The result cobounds `S^2 × I` with the last sphere,
  and a tube across `S^2 × I` gives a sphere bounding a ball, whose one-dot value is 1. Neck
  cutting expresses a dotted tube as a sum of two terms, and every term with two dots on one
  sphere vanishes, so the product of the `d` dotted spheres is the vacuum. This is outside
  Section 2 and is recorded as a test of the theory that Sections 1 and 2 feed.

## Residual risk

1. Lemma 2.1 is a sketch of a theorem of a known type. A failure here would be a failure of
   the homotopy theory of the operad of balls with exterior tangles and would not be visible
   in any Khovanov computation.
2. Disk descent for algebroids (F 447–530, PI-005) was read and not rederived. It is the
   many-object form of the statement that factorization homology of `S × ℝ` as an `E_1`
   algebra is the colimit over disks in `S` computed in `E_1` algebras.
3. The external sign comparisons PI-006, PI-013 and PI-015 are unchanged by this audit,
   except that PI-015 is no longer needed for the existence of (2.1).

A reader who wants to refute Section 2 should aim at item 1. A reader who wants to formalize
it should note that everything between Lemma 2.2 and the tangle assignment reduces to
statements about ordinary graded categories and sets, listed under PI-017 to PI-019 above.
