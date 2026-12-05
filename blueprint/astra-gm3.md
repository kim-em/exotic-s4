codex
**I would keep the smooth route, but specialize it aggressively: one fixed ball, one projection–height flag, compactly supported perturbations, and actual isotopy paths between events.** Organize the proof by Morse levels, but do not treat “Cerf + Reidemeister” as a completed reduction. The missing coherence between projected link movies is much of GM.3.

I would not budget any unconditional route from this checkout below **10k new lines**. The existing **12–30k estimate for GM.3 remains reasonable, possibly optimistic**, assuming GM.0–GM.2 supply their promised interfaces. That is a planning judgment, not a lower-bound theorem.

The scalar work is useful, but another isolated improvement to value-path genericity is unlikely to shorten the critical path.

**What the paper actually needs**

[F:578–605](/home/kim/spc4-work/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt:578) starts with a marking already defined on ordinary geometric cylinder fillings and respecting their relations. At 599–601, ball comparisons are respected **by that marking**. The passage does not derive a geometric marking from the fifteen algebraic movie identities.

Consequently, there are two legitimate targets:

- Construct the geometric ball marking from the diagrammatic theory. Some completeness or direct evaluation-independence theorem is unavoidable.
- Prove the gluing theorem conditional on a genuine geometric ball marking. This can leave GM.3 outside the gluing proof, but the construction of the Khovanov marking still owes it.

The distinction matters here: [`FunctorialGl2Theory`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Interfaces/Gl2Disk.lean:71) supplies disk categories, matching objects, Hom calculations and generation. It does **not** supply that geometric marking.

The later [F:692–713](/home/kim/spc4-work/Gluing-sweep-operators-and-skein-width-in-dimension-four.txt:692) needs relative cut descent, overlapping cylinder arrows, boundary bands and compatible pasting. It does not require a universal classification of corner movies. Use local parallel cuts and serial refinements if possible. But an overlap cylinder is an ordinary surface cobordism in a product; it need not be a link-isotopy trace.

The current quotient still quantifies over all fillings. Restricting attention to the displayed torus, fixed genus or convenient ribbon representatives does not discharge [`evalFilling_isotopic`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Gluing/Theory.lean:124).

**How I rank the routes**

| Route | Assessment |
|---|---|
| General smooth singularity theory | Excessive scope. Do not build a general classification framework before proving the particular low-dimensional models needed here. |
| Specialized smooth projection–height theory | **Best fit for this repository.** Reuses the existing calculus, perturbation machinery and K.4 language without a new category comparison. |
| PL surfaces followed by smooth–PL comparison | No demonstrated saving. The comparison must concern embedded, framed, relative surfaces **and isotopies**, not merely intrinsic triangulations. |
| Morse height, then projected level links | Good proof organization. Not a shortcut unless the projected-link **path coherence** and mixed handle interactions are explicitly included. |
| Spatial banded-link calculus | The strongest genuine alternative. Potentially reduces the surface singularity work, but requires a new relative presentation and evaluation interface. I would not switch the main effort without first resolving that interface. |
| Assume a geometric ball marking | Shortest rigorous route to a **conditional gluing theorem**. It relocates the construction obligation rather than solving it. |

Two source checks sharpen this assessment.

First, *Grid Movies* is not an independent combinatorial escape from smooth completeness: its proof of Theorem 1.10 explicitly invokes the smooth movie theorem. Porting that proof would inherit the current missing theorem. [Graham, proof of Theorem 1.10](https://arxiv.org/pdf/1303.1831).

Second, spatial banded-link calculus really is a different approach: cup/cap, band slides, band swims and spatial isotopy can classify surface presentations. However, the closed-surface theorem does not automatically provide the framed, fixed-collar, labelled-hole and ordinary-boundary-arrow version needed here. Nor does it identify its evaluation with the existing movie maps. Those are substantive adapters. [Hughes–Kim–Miller, Theorem 4.1 and §4](https://arxiv.org/pdf/1804.09169).

**Why the proposed handle split does not finish GM.3**

Let \(s\) denote isotopy parameter and \(t\) movie height. Away from critical heights, a surface isotopy gives a **two-parameter family of links** \(L_{s,t}\).

Ordinary Reidemeister completeness tells you that two diagrams of an isotopic link admit a Reidemeister path. Here you need to compare **two such paths**. The exceptional points in the \((s,t)\)-plane include interactions between Reidemeister events, between Reidemeister and Morse events, and between critical levels. These cannot be recovered from independent scalar critical-value branches.

There is also a concrete data-loss trap: keeping only the still diagrams and forgetting the intervening planar-isotopy paths can change the realized surface. Carter–Rieger–Saito discuss precisely this issue using rotating diagrams. Your `AdditionalKind.planarIsotopy` interface is therefore valuable: retain actual paths instead of introducing another fixed height on every still and its larger comparison calculus. [Carter–Rieger–Saito, §§3.3–3.4](https://www2.mathematik.uni-halle.de/rieger/advances.pdf).

Thus I recommend the Morse-first organization **with projection coherence explicitly present**, rather than two separately chosen genericizations.

**What is already available—and what is not**

The newer files improve the starting point substantially:

- [`Continuation.lean`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Movie/Continuation.lean:33) provides a boundaryless regular sheet extending through the input boundaries. Use compact portions of this sheet for local analysis. You need not make every projection lemma wait for a global half-space atlas on the punctured carrier.
- [`MorseRealization.lean`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Movie/MorseRealization.lean:41) constructs actual ambient Morse perturbations for compact boundaryless sources. This is stronger than the earlier supplied-lift result, but does not give a family theorem or projected elementary events.
- [`FramedPerturbation.lean`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Movie/FramedPerturbation.lean:32) and [`Motion.lean`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Movie/Motion.lean:31) preserve full defining germs and dependent labels. Build on these rather than reconstructing framing transport from integer ledgers.
- TauCeti already has **compactly supported finite-jet realization**, smooth dependence of Taylor polynomials on coefficients, and **relative transverse translations with derivative bounds**. These are useful ingredients beyond the scalar Cerf leaves: [jet realization](/home/kim/spc4-work/shared-lake/.lake/packages/TauCeti/TauCeti/Analysis/Calculus/Jet/Realization.lean:321), [relative translations](/home/kim/spc4-work/shared-lake/.lake/packages/TauCeti/TauCeti/Analysis/Calculus/Incidence/RelativeTranslate.lean:17).
- TauCeti’s Morse deformation machinery supplies flows and a product homeomorphism for a compact band containing **no critical points**. The smooth relative embedded-trace adapter remains work; [`RegularLevels.lean`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Movie/RegularLevels.lean:28) does not supply it.
- The polygon library is less complete than its filenames might suggest. [`InscribedPolygon.lean`](/home/kim/spc4-work/shared-lake/.lake/packages/TauCeti/TauCeti/KnotTheory/InscribedPolygon.lean:98) gives combinatorial equivalence of fine polygons for smoothly isotopic knots. But [`GaussCode/Polygon/Reidemeister.lean`](/home/kim/spc4-work/shared-lake/.lake/packages/TauCeti/TauCeti/KnotTheory/GaussCode/Polygon/Reidemeister.lean:61) proves the cyclic-relabelling comparison, not a complete framed relative Reidemeister theorem. Moreover, the polygon approximation’s ambient isotopy is topological, not a smooth diffeotopy onto a nonsmooth polygon.

The remaining framing comparison is also real: equality of carriers, tangent planes or framing integers is weaker than the full germ equality required by `RealizesMotion`.

**The dependency order I would implement**

The following are proposed API statements, not existing declarations or build-checked snippets. Here `B` records the specified ball, protected open collars, exterior and coupon data, and

```lean
R := S.relativeRestriction admissible adapted representsRel localStep
```

uses the existing contract. `localStep` must be defined from explicit templates, independently of isotopy.

1. **Supported perturbations of actual families, controlling several sheets.**

   For an embedded family \(e_s\), fix
   \[
   P_s=\pi\circ e_s:\Sigma\to\mathbb R^3,\qquad
   H_s=h\circ P_s,
   \]
   where \(\pi:\mathbb R^4\to\mathbb R^3\) and \(h:\mathbb R^3\to\mathbb R\).

   Prove that compactly supported ambient perturbations provide independent finite jets on finitely many separated sheet patches, while fixing parameter-end collars and spatial protected regions.

   ```lean
   theorem exists_supportedJetPerturbation
       (A : RelEmbeddedFamily B)
       (boxes : SeparatedSheetBoxes A)
       (r : ℕ) :
       Nonempty (SupportedJetFamily A boxes r)
   ```

   `SupportedJetFamily` must contain an actual jointly smooth ambient displacement family, quantitative smallness ensuring diffeomorphisms, and surjectivity of the parameter-to-jet derivative. It must not take that surjectivity as an unconstructed hypothesis.

   **Reuse:** TauCeti finite jets, bump functions, derivative bounds, `idAddDiffeomorph`; project perturbation and germ transport.  
   **Missing:** the simultaneous, parameter-relative embedded-family construction.

2. **Generic projection strata and their behaviour near coincident source points.**

   On configurations of distinct points define
   \[
   D_k(s,x_0,\ldots,x_{k-1})
     =(P_s(x_i)-P_s(x_0))_{i=1}^{k-1}.
   \]

   Transversality to zero predicts dimensions \(3-k+1=4-k\): double loci are two-dimensional, triple loci one-dimensional, quadruple loci zero-dimensional; quintuple loci are absent.

   ```lean
   theorem exists_relativeFlagGeneric
       (A : RelEmbeddedFamily B)
       (hend : EndpointFlagGeneric A) :
       ∃ A', RelPerturbation A A' ∧ FlagGeneric A'
   ```

   `FlagGeneric` must additionally control rank-drop jets, height on the multiple-point strata, mixed incidences and simultaneous exceptional values. **Transversality of the \(D_k\) alone is insufficient.**

   **Reuse:** `ContMDiff.dense_setOf_forall_transverse`, localized incidence transversality, Morse/Cerf and persistence.  
   **Missing:** the actual stratum equations, derivative calculations, avoidance conditions and diagonal analysis. Configurations of distinct points are noncompact; isolated quadruple configurations do not by themselves imply finitely many events.

3. **Explicit local models and the finite comparison catalogue.**

   Freeze one convention for the Carter–Saito models and match it to the existing mirrored crossing/framing conventions. Separate finite model types from their placements, exterior contexts and orientation variants.

   ```lean
   theorem exceptional_germ_has_model
       (hA : FlagGeneric A) (q : ExceptionalPoint A) :
       ∃ v : CSVariant, RelativeModelEquiv (germ A q) (csModel v)
   ```

   This is the central classification theorem. `RelativeModelEquiv` must preserve the projection–height structure and give the required oriented/framed geometric comparison.

   **Reuse:** inverse/implicit function tools, Morse charts, scalar birth–death charts.  
   **Missing:** the projection models and their exhaustiveness. Also, the current TauCeti birth–death theorem produces finite-regularity charts for each chosen regularity; it does not automatically supply one \(C^\infty\) chart. Resolve that before using its coordinate changes as smooth ambient motions.

4. **Read generic slices and regular parameter strips as actual movies.**

   ```lean
   theorem readMovie_represents
       (g : GenericSlice B) :
       R.represents (readMovie g) g.filling

   theorem regular_strip_comparison
       (A : RegularFlagStrip B) :
       Relation.EqvGen R.step
         (readMovie A.left) (readMovie A.right)
   ```

   The second theorem tracks event charts and actual planar-isotopy paths through the strip. Regularity of the scalar height alone cannot prove it.

   **Reuse:** continuation sheets, regular-level atlases, Morse flow, isotopy extension and `FramedMovie`.  
   **Missing:** projected-event realization, smooth relative product strips and chart-choice comparisons.

5. **Prove each exceptional comparison and its soundness.**

   ```lean
   theorem model_movie_comparison (v : CSVariant) :
       Relation.EqvGen R.step
         (readMovie (csModel v).left)
         (readMovie (csModel v).right)

   theorem localStep_sound :
       ∀ m n F G,
         R.represents m F → R.represents n G →
         R.step m n →
         RelativeBallIsotopic β.val collars F.val G.val
   ```

   Give explicit supported local motions. Extend them only after proving their support and collar conditions. Distant exchanges need disjoint **geometric supports**, not distinct scalar branch names.

   **Reuse:** protected-set isotopy extension, full germ transport, framing bookkeeping.  
   **Missing:** geometric instances of the templates. K.4’s algebraic equations are separate.

6. **Finite assembly, including arbitrary endpoint presentations.**

   ```lean
   theorem exists_finite_model_cover
       (hA : FlagGeneric A) :
       Nonempty (FiniteModelCover A)

   theorem presentation_comparison
       (hm : R.represents m F) :
       ∃ g : GenericSlice B,
         g.filling = F ∧
         Relation.EqvGen R.step m (readMovie g)

   theorem ball_complete :
       ∀ m n F G,
         R.represents m F → R.represents n G →
         RelativeBallIsotopic β.val collars F.val G.val →
         Relation.EqvGen R.step m n
   ```

   `FiniteModelCover` should record analytic regular strips and explicit exceptional charts—not assume move equivalence. Compactness yields finiteness only after local finiteness has been proved, including near configuration diagonals.

   The endpoint comparison is essential: a theorem connecting two specially chosen readings does not yet prove completeness for arbitrary supplied presentations.

7. **Finish the contract and consume it once.**

   Establish `presents`, `realizes` and `coherent`, then assemble `BallMovieTargets`. In particular, coherence requires relative uniqueness of realizations with their full germs.

   Finally use the existing [`Syntax.eval_eq_of_isotopic`](/home/kim/spc4-work/review-snap/ExoticS4/Lib/Movie/Contracts.lean:83). Do not duplicate its logical descent argument.

   Label-motion normalization and the GM.5 cut/band comparisons remain separate adapters. Proving a fixed-coupon case is a useful milestone, but is not silently the full labelled theorem.

**A legitimate weakening of the contract**

For evaluation descent alone, finite syntactic generation is stronger than necessary. One could instead prove:

```lean
def EvaluationComplete (eval : R.Presentation → V) : Prop :=
  ∀ m n F G,
    R.represents m F → R.represents n G →
    RelativeBallIsotopic β.val collars F.val G.val →
    eval m = eval n
```

Together with `R.Presents`, this yields an evaluation on geometry agreeing with every represented movie and respecting relative isotopy. It does not need a realizability theorem for unused syntax or soundness of every syntactic generator.

This is worth using **if a direct geometric evaluation argument actually eliminates cases**—for example through proved naturality or algebraic uniqueness. Merely renaming the goal does not save the classification work. Defining `step` by geometric isotopy would only conceal it.

**The first PR I would assign**

Title: **“GM.3: supported double-sheet projection transversality for an embedded family.”**

Add `Movie/ProjectionDoublePoints.lean`. Work in one Euclidean ball with two supplied surface-coordinate patches whose compact tracks lie in disjoint ambient neighbourhoods, away from protected collars. Let \(J\Subset(0,1)\) be the active parameter interval.

Construct an actual smooth ambient displacement \(u(s,y)\), compactly supported in those neighbourhoods and in the parameter interior, such that:

- \(y\mapsto y+u(s,y)\) is a diffeomorphism for every \(s\), with a proved uniform Lipschitz bound below one;
- it fixes the protected exterior and parameter ends;
- for \(e'_s=(\mathrm{id}+u_s)\circ e_s\), the equation
  \[
  \pi(e'_s(x))-\pi(e'_s(y))=0
  \]
  has surjective derivative in \((s,x,y)\) throughout the chosen product of sheet patches.

The proof should construct independent ambient bump translations on the two sheets, compute their parameter derivative explicitly, apply TauCeti’s localized transversality theorem, and choose coefficients small enough to retain ambient diffeomorphisms. Record transport of the full framed germ using the existing adapter.

**Acceptance criterion:** a genuine relative perturbation theorem for the projection of an embedded family—not a theorem about an independently supplied difference map with surjectivity assumed.

This deliberately leaves diagonal collisions and exceptional-model classification for later PRs. It nevertheless crosses the boundary the last scalar rounds have not crossed. I would budget roughly **1–2k lines**, with substantial uncertainty from the family API.

For the whole effort, I would retain **12–30k for specialized GM.3**, excluding unfinished GM.0–GM.2 and K.4. A banded-presentation rewrite might eventually beat it, but there is presently no demonstrated complete relative route below 10k. A few hundred lines can package a conditional theorem assuming a geometric marking; that is the only genuinely small option here.

Reviewed main `5c6d1b7fe` and TauCeti `1b626015c`. No builds or file changes.
