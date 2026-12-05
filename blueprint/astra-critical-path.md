**The gl₂ foundation is a major shared bottleneck, but “finish functoriality, then assemble” understates the remaining work.** My provisional longest path is **gl₂ → geometric descent/Route S → the filling map**, with the annular/Tannakian construction close behind. The actual smooth manifold is another independent, potentially comparable bottleneck.

There is also a meaningful scope reduction: **`Main` needs only two independent classes, and its geometric endpoint can be replaced by a ball-containment obstruction.** That could avoid constructing a full lasagna algebra, although it does not automatically eliminate the local movie identities needed inside Route S.

I reviewed commit `51c8960`. This is a source-level dependency analysis, not a fresh build. Paper references below use the supplied [X text](/home/kim/spc4-work/Exotic-four-spheres-detected-by-Khovanov-homology.txt) and [F text](/home/kim/spc4-work/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt).

**1. The five longest remaining chains**

First, an important interface correction: [`FunctorialGl2Theory`, lines 74–85](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Interfaces/Gl2Disk.lean:74) contains a disk category, matching objects, Hom bounds/ranks and generation. **It contains no movie functor.** Its existing inhabitant therefore does not discharge any cobordism-functoriality obligation.

Conversely, layer 2 has more than nothing: finite complexes, tensor differentials, homotopies and planar operations exist. The missing pieces include crossings, R1–R3, signs, planar associativity, specialization and the arc-category comparison—see [`Tangle/STATUS.md:30`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gl2/Tangle/STATUS.md:30).

Here is my scheduling ranking. Sizes are rough counts of substantial remaining packages using the ledger’s convention: **L = 1–5k lines; XL = more than 5k or a new theory**. They are not additive forecasts: the chains share prerequisites and meet at detection.

| Rank | Remaining dependency chain | Rough size and principal uncertainty |
|---|---|---|
| **1** | Planar tangle complexes and their dg realization → sign-correct local movies → slides/spherical transport → hierarchy categories and specified comparisons → geometric filling map → torus comparison | **4–6 XL plus several L packages.** Smooth movie presentation/completeness and descent across cuts may exceed the algebraic movie-move verification itself. |
| **2** | Actual annular Hochschild model → annular/planar Hom bounds → pure objects and reconstructed group → rational arc-group cohomology and the actual comparison defect → handle/seam estimates → polygon scalar survival | **4–6 XL plus several L packages.** This has substantial independent algebraic infrastructure and is a credible challenger for first place. |
| **3** | Seam charts and smooth knot-bar pieces → attaching maps and caps → compact closed manifold with marked cut → geometric π₁ presentation and Euler characteristic → `KnotBarSphere` → recognition | **3–5 XL plus several L packages.** Recognition is done; its geometric input is not. Knot exteriors and peripheral identifications are particularly substantial. |
| **4** | Character-curve/matching-surface rigidity and the actual pin, joining curved two-colour passages/sweeps → pinned localization → positive-width elimination → torus-band charge decomposition → vacuum and vertical sewing → torus preservation | **4–6 XL plus several L packages**, with two parallel prerequisite branches. There is considerable work hidden in the actual definitions of the localized categories and coefficients. |
| **5** | Bar/Yoneda/change-of-rings infrastructure → actual page test modules and framing calculations → ordinary page estimate → first-jet localization → sector models and comparison square → degree-zero injection | **2–3 XL plus roughly 5–8 M/L packages.** The abstract homological portion is relatively well specified; the geometric page inputs and sector constructions are less so. |

The evidence behind this ranking matters more than the order:

- **Chain 1:** the blueprint itself says K.12 requires smooth movie theory and identifies K.4 as likely the largest single Layer F item **after K.12**—[`blueprint-F.md:198`](/home/kim/spc4-work/review-snap/blueprint/blueprint-F.md:198). F:587–601 compresses the geometric argument into general position, local movie changes, exterior isotopies and exchanges of disjoint events.
- **Chain 2:** the missing annular input is not merely another estimate. [`AnnularClosure.lean:22`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/AnnularClosure.lean:22) explicitly records the missing full Hochschild comparison and the missing identification of the defect with `R(1)`. X:3890–3896 requires a derived realization and `RL(X) ≃ D ⊗ X`. The Brundan–Stroppel input is also still external: [`AnnularBound.lean:39`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/PlanarHom/AnnularBound.lean:39), X:3982–4007.
- **Chain 3:** [`Manifold/STATUS.md:192`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Manifold/STATUS.md:192) lists bars, caps, the closed manifold, geometric π₁ and χ as unfinished; it estimates the comparable geometric construction at several tens of thousands of lines. [`Construction.lean:125`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Construction.lean:125) still receives those conclusions as fields.
- **Chain 4:** [`Sewing.lean:40`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Sewing.lean:40) receives the sweep theory, `Wini`, width-zero comparison and Theorem 5.A as data/fields. The character branch still includes admitted [rational-curve rigidity](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Characters/DoubleTwistCurve.lean:41) and [matching-surface non-uniruledness](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Characters/External.lean:81).
- **Chain 5:** [`Page.lean:111`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Page.lean:111) assumes the first-jet transfer; lines 129–165 assume sector categories, strict comparisons, the natural quasi-isomorphism and the vacuum’s sign. X:7962–7964 gives the localization step in one sentence.

**Do not schedule everything behind the gl₂ owner.** Chains 2–5 have large portions that can advance now. Also, the second review is historical: its claims that lasagna is disconnected from the quotient and that torus caps lack invertible derivatives are superseded by current code. Its broader warning about unconstructed interfaces remains applicable.

**2. Exactly what the end-game consumes**

The terminal proof is especially small. [`Detection.lean:110`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Detection.lean:110) restricts the infinite family to `Fin 2`. [`Module.lean:126`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Module.lean:126) then uses only a linear equivalence under diffeomorphism and the sphere rank bound.

| Consumer | Exact requirement | What it does **not** require |
|---|---|---|
| Definition of the skein quotient | Modules of labels and a ball-evaluation function determining substitution relations | A proof that evaluation is functorial is unnecessary merely to form a quotient. |
| Diffeomorphism invariance | Pushforward of fillings preserves the generating relations | A Khovanov map assigned to an arbitrary four-manifold diffeomorphism |
| `rank S(S⁴) ≤ 1` | Every filling fits in a ball; every empty-boundary evaluation is a scalar multiple of the empty evaluation | An isomorphism `S(B⁴;L) ≃ Kh(L)`, or a proof that the sphere module is nonzero |
| Map into the fixed gluing calculation | Evaluation of **all generators of the chosen source quotient**, respecting every defining relation | Injectivity of the whole map, decomposition independence, or functoriality for all four-dimensional cobordisms |
| Torus classes | Geometric representatives and their evaluation as the prescribed vacuum bar classes | Functoriality merely to define their classes |
| Detection | Compatibility for `j = 0,1` and injectivity on the span of `1,t` | Infinite-dimensionality or independence of every power, if the sole target is `Main` |

There is a concrete, somewhat surprising fact here: **the evaluation-law fields of `LasagnaAlgebra` are not used by the current quotient-invariance and sphere-rank proofs.**

The laws are declared at [`Skein.lean:69`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Skein.lean:69). They are used in [`Ball.lean:264`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Ball.lean:264) to construct ball evaluation and its identification with link homology. But:

- diffeomorphism invariance transports the relations directly: [`Map.lean:269`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Map.lean:269);
- ball compression uses substitution and scalar multiplication: [`Compress.lean:372`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Compress.lean:372);
- the sphere proof applies that compression: [`Sphere.lean:213`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Sphere.lean:213).

This matches X:62–64: the configuration “lies in a four-ball” and evaluation leaves a “scalar multiple of the empty surface.”

The substantial obligation is **the detector descending through the quotient**. [`Skein.lift`, line 178](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Skein.lean:178) gives the exact interface: isotopy, substitution, additivity and scalar multiplication. F:692–713 explains how the length-zero pairing is supposed to satisfy it.

For torus identification, the required calculation is:

\[
[\Sigma_j]\longmapsto
[\operatorname{torusPos}(j)\otimes\operatorname{emptyNeg}]
\longmapsto \operatorname{scalFin}(t^j).
\]

The first equality is [`ClosedEvaluation.fromLasagna_torus`, line 97](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Theory.lean:97). The subsequent geometric equalities remain fields in [`Sewing.lean:173`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Sewing.lean:173) and [`Polygon.lean:267`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/Polygon.lean:267). X:8164–8172 explains the intended argument: the tori lie inside the cap, the cuts see the vacuum, and comparisons preserve the insertion.

**3. Scope reductions I would take—and their risks**

**A. Restrict the gluing interface to one manifold and the required cuts. Low mathematical risk; worthwhile immediately.**

Replace the universal construction target with data for the particular `KnotBarSphere`, its chosen decomposition, and the explicitly enumerated comparisons used in X.

Currently [`DerivedGluingTheory`, lines 144–156](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Theory.lean:144) still demands evaluation for **every** closed four-manifold/cut and decomposition invariance. The latter is unused downstream, but remains a constructor obligation.

F explicitly distinguishes these: F:284–286 says the fixed-decomposition filling map “requires no comparison between decompositions.” The blueprint’s D1/D2 reductions therefore need to be reflected in the Lean constructor, not just in scheduling.

Keep characteristic zero, the undeformed primary theory, and the auxiliary weighted colour required by sweeps. Do not accidentally discard the latter with the Lee fibre.

**B. Separate raw evaluation data from the full lasagna-algebra laws. Low implementation risk; uncertain mathematical savings.**

A sufficient weaker interface for the existing quotient argument is:

```text
H : FramedLink → k-module
ev : BallFilling H L → H L
span_empty : every v ∈ H(empty) is a scalar multiple of ev(empty)
```

Define the same relations and prove invariance/rank exactly as now. Then require a detector satisfying `Skein.lift`’s four conditions.

This removes the obligation to construct the full MWW algebra as a separate package. **It does not prove consistency for free.** Bad evaluations can collapse the quotient; a nonzero detector respecting the relations is what rules that out where needed.

In particular, moving isotopy identities from `ev_isotopic` into the quotient can simply move the difficult proof into `h_subst` and `h_iso` for the detector.

**C. Replace the lasagna endpoint by a ball-containment obstruction. This is the strongest genuine reduction.**

Let `Σ` be the distinguished single oppositely oriented torus pair. Construct two vectors in a fixed detection space:

\[
v_0=\text{empty class},\qquad v_1=\text{class of }\Sigma.
\]

It suffices to prove:

1. `v₀` and `v₁` are linearly independent.
2. **Torus ball compression:** for every smooth ball chart \(\beta\) containing \(\Sigma\),
   \[
   v_1\in k\,v_0.
   \]

If `X ≅ S⁴`, its image torus pair misses a point and fits in a stereographic ball; pulling that ball back contradicts these two statements. The geometric ingredient already underlies [`Sphere.lean:129`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Lasagna/Sphere.lean:129).

This formulation needs:

- no labels on arbitrary links;
- no full lasagna algebra;
- no invariant attached to every four-manifold;
- no independence of all torus powers;
- potentially no globally defined evaluation of every closed surface.

**Risk:** the ball chart is arbitrary and may cross every chosen cut. Proving compression only for a ball inside one hierarchy cell is insufficient. The hard remaining theorem is that the fixed detector treats this particular torus pair as a scalar whenever it is contained in **any** embedded ball.

This is a concrete alternative research target, not a consequence already proved by the strict model. It is worth attempting before committing to the full MWW construction.

**D. Use restricted functoriality for the Route S kernel. Promising, but distinguish it from geometric descent.**

For K.5–K.8, replace general geometric functoriality as an input by the following explicit algebraic contract:

- For each required slide/turn motion \(\mu\), supply degree-\((0,0)\) equivalences \(c_\mu(a)\) on tuples of matching generators.
- For every homogeneous dotted-basis arrow \(f:a\to b\), prove
  \[
  c_\mu(b)F(f)\simeq G(f)c_\mu(a).
  \]
- Prove the actual pasting, unit, braid/twist and turn relations used by the chosen hierarchies.
- Prove the required negative-Hom vanishing for **all pairs** of generator inputs.
- Extend through the perfect hull, including cones and retracts.

The existing [`qRigidity_exists`, line 120](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Strict/QGraded.lean:120) has almost exactly the naturality interface needed. This allows direct matrix/foam verification of the restricted identities without first establishing a functor on every geometric tangle cobordism.

Two limitations are essential:

- [`Generators.Split`, line 58](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Strict/Generators.lean:58) covers retracts of finite sums; it does **not** supply perfect-hull Morita invariance through cones.
- The undeformed K.6 argument currently proposed in the blueprint uses equality on **all actual tangle tuples**, then unipotence and the dot algebra—[`blueprint-F.md:224`](/home/kim/spc4-work/review-snap/blueprint/blueprint-F.md:224). Replacing that input requires a direct proof of the generator relations and their scalar normalization.

**This can unblock the algebraic kernel ahead of full K.4. It does not establish K.12 or arbitrary-ball compression.**

**E. Use Bar-Natan’s local method to shorten the proof, not to assume away its conclusion.**

The useful strategy is:

1. establish local planar composition and R1–R3;
2. reduce movie comparisons by bending and cancellation to simple local Hom spaces;
3. use one-dimensionality to reduce equality to a scalar;
4. compute one nonzero coefficient to determine that scalar;
5. extend into arbitrary exteriors by planar composition.

Bar-Natan’s §8.3 treats MM1–5 through inverse equivalences, MM6–10 through simplicity, and the remaining moves by small local calculations. His original result retains a sign ambiguity; the scalar/sign check is therefore a separate obligation. [Bar-Natan, §8.3](https://www.math.toronto.edu/~drorbn/papers/Cobordism/Cobordism.pdf)

Your matching `end_web` theorem is useful for this approach, once the matching model is connected to the tangle complexes. The existing shaded matrix formulas do not yet prove that connection or the ETW normalization.

For the full linear lasagna interface, identifying a map with its negative can impose `v = -v`, killing classes in characteristic zero. For the **ball-containment formulation**, proportionality is insensitive to nonzero rescaling, so the terminal statement might tolerate projective maps. However, the internal slide, sweep and trace calculations still need a consistent normalization. That is a possible further reduction, not permission to omit signs globally. [ETW’s functoriality theorem](https://arxiv.org/abs/1703.06691)

**F. Restricting to braids, ribbon cobordisms, or only the displayed torus movie is insufficient by itself.**

A fixed displayed movie defines a representative. Independence from geometric choices requires a presentation theorem for the chosen restricted class and its allowed isotopies.

The obstacle is not just births or saddles in the representative: arbitrary ball charts, changing projections and moving cuts produce new movies. Fixed genus does not bound their diagrammatic complexity.

Likewise, an \(\mathbb R^3\)-based construction needs an argument for changing the point at infinity. Sweep-around supplies precisely this additional spherical compatibility in the standard approach. [Morrison–Walker–Wedrich](https://arxiv.org/abs/1907.12194)

**G. A quotient with fewer relations can work, but has two explicit proof obligations.**

For proposed relations \(R_{\min}\), prove:

\[
R_{\min}\subseteq\ker(\Phi),
\]

and prove that those relations suffice for the sphere compression argument—or for the particular ball-compression statement above.

The relations must also be stable under the diffeomorphisms being used. Fewer relations make descent easier but the sphere rank bound harder; more relations reverse that tradeoff. Defining a diagrammatic quotient by fiat does not connect it to smooth diffeomorphisms.

**4. The Route S design issue to resolve first**

The most urgent architectural test is **nonempty torus-band configurations**, not the empty solid-torus example.

[`blueprint-F.md:259`](/home/kim/spc4-work/review-snap/blueprint/blueprint-F.md:259) identifies the problem: two face actions at different depths commute through a slide, rather than strictly. Lines 262–267 leave open whether iterated traces avoid rectification.

You cannot restrict to vacuum configurations before proving width reduction. X:1988–1990 explicitly uses positive-width objects, and X:2711–2713 inserts band indices at the junctions in the Hom excision calculation.

The first concrete acceptance test should be:

> Construct the nonempty torus-band model needed at a seam, define both actions, and prove their interchange and compatibility with stacking—or exhibit a precise trace model that replaces these actions.

Without that test, proving more abstract rigidity lemmas risks leaving the actual gluing model unchanged.

**5. Parallel work with fixed interfaces**

I would split work into the following units. “Independent now” means the unit can construct its own objects or prove a precisely stated parameterized theorem; it does not mean the eventual instance is already available.

| Unit | Fixed deliverable | Dependency / acceptance condition |
|---|---|---|
| **Tangle model** | `FoamCat₀`; comparison with `Arc₀`; bounded dg enhancement; planar substitution, reflection and bending with explicit grading conventions | Existing layer 1 and `Cx`. Deliver an adapter to `DGCat`/`GComplex`, not merely another category of complexes. |
| **Local movie algebra** | Explicit crossing complexes, R1–R3 maps and homotopies; signed local move certificates | Work against a frozen planar API. Split by local move families once elementary maps and conventions are fixed. |
| **Geometric movie theory** | Presentation of smooth framed surfaces by movies; completeness under isotopy; versions with cuts and moving charts | Independent of Khovanov calculations. Consumes a syntactic event/move vocabulary, produces the geometric comparison theorem. |
| **Bar and trace infrastructure** | Bimodules, right-variable maps, associativity, normalized Hochschild chains, ordinary/twisted traces and Fubini | Existing `DGCat`. Freeze the length-zero map and signs; transformation totalizations use products, bar tensors use sums. |
| **Route S kernel** | Generator slides, basis-arrow naturality, perfect-hull extension, required relations; nonempty torus-band prototype | Start with abstract planar input. Concrete instances join tangle/movie work later. |
| **Annular/planar realization** | Actual `AnnularCutModel` and `CutComplexTensorModel` instances, with quasi-isomorphisms from the constructed Hom complexes | Arc category plus trace infrastructure. The missing deliverable is model realization, not more consequences of an assumed model. |
| **Arc-group and defect theory** | Rational group-cohomology comparison and the actual annular comparison defect | Lie-algebra work proceeds independently; the group/Lie bridge and coefficient theory need separate ownership. |
| **Smooth geometry** | Marked seam/bar/cap assembly, `Cut`, torus caps, peripheral identifications, geometric π₁ and χ | Independent of gl₂. Split seam coordinates, knot-bar pieces and topology after freezing the marked attaching data. |
| **Characters and pin** | Genuine `MatchedPin ℂ` for the specified bar groups; external rigidity and compatible markings | Independent algebraic work now; must eventually use the geometry unit’s marked group identification. |
| **Homological survival** | Existing relative-bound, Yoneda, cone, restriction and sector-splitting theorems | Independent now. Preserve object-surjectivity hypotheses and bidegrees. |
| **Sewing/page construction** | Formula-defined localizations, filtrations, page tests and sector maps, together with torus-preservation equations | Build against the frozen preceding interfaces. Every filtration must identify its stages/layers with the actual complex. |
| **Minimal geometric endpoint** | Either `Skein.lift` for the specified detector, or `TorusBallCompression` | State the arbitrary-ball theorem now; develop its geometric proof alongside movie theory rather than waiting for all of C3. |

Two interface rules would prevent a great deal of wasted work:

- **Require named constructions and comparison maps.** For example, “construct the Hom complex and its `CutComplexTensorModel`” is progress; another theorem conditional on that model may not remove the bottleneck. The distinction is explicit in [`Recovery.lean:21`](/home/kim/spc4-work/review-snap/ExoticS4/Paper/PlanarHom/Recovery.lean:21).
- **Attach geometric compatibility to each map when it is built.** In particular, prove preservation of the empty class and the single torus insertion locally. Do not postpone all of X:8169–8172 to a final assembly task.

My immediate priorities would be **the nonempty torus-band test, the tangle-to-dg/arc comparison, and the arbitrary-ball compression statement**. These determine whether the proposed reductions remove work or merely relocate it. Meanwhile, the manifold, character, annular and homological units should continue independently; none should wait for the full 15-movie-move theorem.
tokens used
