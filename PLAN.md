# PLAN: work ledger for the Lean skeleton

Target: `ExoticS4.smooth_poincare_dimension_four_false` in `ExoticS4/Main.lean`, the negation of
Mathlib's `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4` over all `M`.

Sources: X = "Exotic four-spheres detected by Khovanov homology", F = "Gluing, sweep operators
and skein width in dimension four". "X l.N" and "F l.N" are lines of the `pdftotext` files.
Node ids are those of `blueprint/` (110-node critical-path DAG); ids `H.*`, `T.*`, `A.*`, `C*`
are added here.

## 0. How the skeleton is organized

- **Real definitions.** `Lib/Homological` (bigraded complexes, dg categories, modules, two-sided
  bar construction, relative bounds, strict maps), `Lib/Algebra` (trace identities, toolkit),
  `Lib/Topology/Manifold4`, `Lib/Interfaces/HomotopySphere` (homology, Euler characteristic).
- **Structure parameters.** Objects whose construction is a large task are fields of explicit
  structures. Downstream statements take the structure as a parameter. Each has a "construct"
  node (Section 2). No definition is `sorry`; `sorry` occurs only in `Prop` positions.
- **Three kinds of node.**
  - *theorem*: a Lean theorem, possibly `sorry`. Can be handed out now.
  - *field*: a `Prop` field of a structure parameter, with the paper label in its docstring.
    It becomes a theorem to prove once the data of that structure are defined (the matching
    construct node). It cannot be proved in isolation.
  - *def/data*: a definition or data field.
- **Final composition.** `Main.lean` is proved, not `sorry`, from
  `exists_detectionSetup` (C3 together with C6-C8, C10, C11), the recognition
  chain (T.*) and the assembled theorems G.1, G.2, G.3a, G.3b.
- **End-game route.** The headline uses the ordinary lasagna module (invariance, `S⁴` has rank
  at most one), blueprint route "G.3b alternative". It does not use F:1.1(4) second paragraph
  (F.11), F:6.1 or F:6.9. The paper's derived puncture route (X l.281-293) is not formalized.

### Interface caveats (read before proving a theorem that takes a structure parameter)

1. Structures are interfaces in progress. A theorem `∀ D : S, P D` is intended to follow from
   the fields of `S`. If a proof needs a property of the construction that is not a field, add
   the field and record it here.
2. `exists_detectionSetup` asserts one gluing theory over `ℂ` together with a detection setup
   on it: `∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionSetup G)`. It must not be quantified
   over all `G`: `G.lasagna.algebra` is a parameter, non-zero by
   `LasagnaTheory.empty_ne_zero` but not required to be Khovanov homology (it may be
   `LasagnaAlgebra.scalar`). Local data alone do not supply a compatible fixed evaluation or
   the nonvanishing comparison chain required by `DetectionSetup`. A chosen evaluation with
   zero face categories and caps has vanishing torus classes, contradicting `torus_detection`
   (review item 4). It is over `ℂ`, not over every algebraically closed
   field: Proposition 3.4(2) needs transcendental eigenvalue ratios (review item 9). When C3 is
   constructed it should be a definition `theGluingTheory`, and the statement should become
   `Nonempty (DetectionSetup theGluingTheory)`.
3. `KnotBarSphere p₁ p₂` does not characterize `X(K(p₁), K(p₂))`: `O`, the seams, slots and
   bars are not formalized as manifolds. For that reason the sphere is existentially bundled
   with everything built on it in `DetectionSetup`.

4. Every dg functor along which a relative bound is transported carries a field saying it is
   surjective on objects (`omit3f_surj`, `lower_surj`, `toF1_surj`, `f12_surj`,
   `SectorSplitting.proj_surj`). Without it the bounds say nothing about objects outside the
   image and Theorem 13.1 fails (review item 2).
5. Strictness in diagram (13.1) is required only after projection to a sign sector
   (`f12_strict`, `f2R_strict`, `toF1_equiv`); `F' → F₁` itself is the diagonal into two
   factors and is not strict (review item 3).

## 1. Owners

| Directory | Owner | Connects to |
|---|---|---|
| `ExoticS4/Certificate/` | certificate agent | `MatchedPin.rigid` (I.22) |
| `ExoticS4/Topology/` | topology agent (Lemma 2.1-Prop 2.3 group theory) | `KnotBarSphere.exterior_free`, `.simplyConnected` (I.6-I.11) |
| `ExoticS4/Lib/Gl2/` | gl2 agent | `Lib/Interfaces/Gl2Disk.lean` (C1, F.1-F.3) |
| `ExoticS4/Lib/ArcGroup/` | arc-group agent | `Paper/Annular.lean` (`lemma_7_9`, `nu_surjective`, `thm_7_1_*`; III.4-III.11) |
| `ExoticS4/Lib/Lasagna/` | lasagna agent (status in `Lib/Lasagna/STATUS.md`) | `Lib/Gluing/Theory.lean` (field `lasagna`), `Paper/Detection.lean` (G.3a, G.3b), `Lib/Gl2` (a `LasagnaAlgebra` from Khovanov homology) |
| `ExoticS4/Lib/HomotopySphere/` | recognition agent | `Lib/Interfaces/HomotopySphere.lean` (T.1-T.5) |
| `ExoticS4/Paper/PlanarHom/` | planar-hom agent | `AnnularTheory.hom_h`, `.hom_delta`, `.end_rank` (III.2; X l.3980-4199) |
| `ExoticS4/Paper/Characters/` | characters agent | `Paper/MatchedPin.lean` (I.14-I.24) |
| `blueprint/blueprint-F.md` | F-blueprint agent | `Lib/Gluing/*` (F.4-F.25) |
| `ExoticS4/Lib/Gluing/SweepAlgebra/` | sweep | done (sweep algebra, PR #96): independent F.14-F.24 algebra; geometric inputs remain explicit; see `Lib/Gluing/SweepAlgebra/README.md`; interface repair #91 owns `Sweep.lean` |
| `ExoticS4/Lib/Strict/` | Route S agent | `blueprint/blueprint-F.md` Section 5 (kernel nodes K.0-K.12); targets `exists_derivedGluingTheory` (C3) |
| `ExoticS4/Paper/Handles/` | sec8 | relative graph, page and sewing bounds; audit `blueprint/sec8-9.md` |
| everything else under `Lib/`, `Paper/`, `Main.lean` | skeleton | |

## CI infrastructure

| Task | Owner | Status | Scope |
|---|---|---|---|
| Environment lint and dependency cache | ci-lint | done (ci-lint) | [PR #103](https://github.com/kim-em/exotic-s4/pull/103): `lake lint`, explicit lint baseline, exact toolchain/manifest package cache; CI validation and step timings in the PR body |

## 2. Structure parameters still to be constructed

- done (endgame, PR #109): Astra Section 3 A/C — C3 scope reduction and a proved arbitrary-ball torus compression endpoint. No endpoint instance is asserted; `Main` retains the lasagna route.

| Id | Structure | File | Construct node | Covers | Size |
|---|---|---|---|---|---|
| C1 | `FunctorialGl2Theory k` | `Lib/Interfaces/Gl2Disk.lean` | `exists_functorialGl2Theory`, proved in `Lib/Gl2/Disk.lean` (matching objects only) | F.1-F.3 | L-XL |
| C2 | `CoherentDiskAlgebra k T` | `Lib/Gluing/Theory.lean` | field `disks` of C3 | F.4-F.6 | XL |
| C3 | `DerivedGluingTheory k` (local inputs only) | `Lib/Gluing/Theory.lean` | `exists_derivedGluingTheory` (sorry); chosen evaluation is `VacuumSewing.eval` (C8) | F.1-F.6, includes C1, C2, C5; F.7-F.9 restricted to C8 | XL |
| C4 | `SweepTheory k F` | `Lib/Gluing/Sweep.lean` | field `sweeps` of C8 (no existence statement of its own: the interface has a formal instance, and sweeps need the face to be a circle times a page) | F.13-F.25 | XL |
| C5 | `LasagnaTheory k`: a `LasagnaAlgebra k` with `span_empty`; `S`, `invariance`, `sphere_rank`, `torusPairs` are constructed from `Skein A X o ∅` (done, no sorry) | `Lib/Lasagna/Module.lean`; `Lib/Lasagna/{Surface,Filling,Skein,Map,Compress,Sphere,Torus}.lean` | field `lasagna` of C3 | Morrison-Walker-Wedrich module, invariance, `S⁴`, torus pairs; open: the algebra is a parameter (C5a) | XL |
| C5a | `LasagnaAlgebra k` of Khovanov homology, then `khovanovLasagnaTheory : LasagnaTheory k` and the requirement `DerivedGluingTheory.lasagna = khovanovLasagnaTheory` | `Lib/Lasagna/Skein.lean`, `Lib/Lasagna/Module.lean` | none. BLOCKED on `Lib/Gl2`: `FunctorialGl2Theory` has only the disk categories on matching objects, with no crossings, link diagrams or cobordism maps, so no link homology can be extracted from it. Needs blueprint-F K.4 (sign-correct functoriality for tangle diagrams and movies), K.7 (sweep-around, MWW Theorem 1.1) and K.12's smooth movie theory (a framed link given as a subset of `S³` has a diagram; a surface in `S³ × I` has a movie). Consistency witness only: `LasagnaAlgebra.scalar` in `Lib/Lasagna/Scalar.lean`, which is not Khovanov homology | MWW Theorems 1.1, 4.4, 5.2: functorial link homology in `S³` with sweep-around, lasagna operations | XL |
| C6 | `KnotBarSphere p₁ p₂` | `Paper/Construction.lean` | field `sphere` of `DetectionSetup` | I.1-I.12 | L |
| C7 | `MatchedPin k B` | `Paper/MatchedPin.lean` | field `pin` | I.14-I.24 | L-XL |
| C8 | `VacuumSewing G K pin` | `Paper/Sewing.lean` | field `sewing` | II.5-II.21 | XL |
| C9 | `AnnularTheory k` | `Paper/Annular.lean` | `exists_annularTheory` (sorry); also field `annular` of C10 | II.1-II.4, III.2-III.11 | XL |
| C10 | `PolygonModule S` (extends `PolygonData S`) | `Paper/Polygon.lean` | field `polygon` | III.12-III.22 | XL |
| C11 | `PageEstimate M` | `Paper/Page.lean` | field `page` | IV.1-IV.11 | XL |
| C3, C6-C8, C10, C11 | `DetectionSetup G` | `Paper/Detection.lean` | `exists_detectionSetup` (sorry): one theory `G` over `ℂ` with a setup on it | the gluing theory and the five dependent components | XL |

### Endgame scope reduction (Astra Section 3 A/C)

The local `DerivedGluingTheory` package retains `gl2` at `T = 0`, `disks`, and `lasagna`.
Its existence node still requires characteristic zero. The closed evaluation is now
`VacuumSewing.eval : ClosedEvaluation k G.lasagna K.X K.o K.cutY`, for the single chosen
knot-bar manifold and cut. The removed universal `eval` and decomposition `invariance`
fields had no other consumers (`rg` audit of `ExoticS4/`). The required comparisons remain
explicitly enumerated by `toIni`, `zeroIncl`/`thm_5A`, `zeroToW`, `incl0`/`proj0`,
`prop_6_5`, `locMid`, `vertA`, and `PolygonModule.fin`; the marked-cap locality fields and
derived torus compatibility theorems from PR #92 are retained. `SweepTheory` still supplies
its auxiliary weighted-colour sweep interface.
This follows F l.284-286: fixed-decomposition evaluation needs no decomposition comparison.
C3 alone now constructs only the local package; the chosen evaluation is a C8 obligation
inside the existing joint `exists_detectionSetup` node.

`Lib/Topology/TorusBallCompression.lean` adds an alternative endpoint, leaving `Main` on
the ordinary lasagna route. `detect none` is the empty class; `detect (some c)` evaluates
the opposite torus pair of **every** embedded torus cap `c` in the same fixed space `V`.
The compression law for the distinguished pair quantifies over every containing smooth ball
in `X`, regardless of cuts. The endpoint uses the existing missed-point theorem and stereographic ball construction;
it does not assume diffeomorphism invariance of `V` or a detector on every manifold.

Existing fields would supply an instance as follows:

- Take `V = S.eval.V.H` for `S = D.sewing`, `v0` the image of the empty filling, `v1` the
  image of `G.lasagna.torusPairs K.X K.o (K.cap 0) 1`, and `detect (some c)` the image under
  `S.eval.fromLasagna` of `G.lasagna.torusPairs K.X K.o c 1`. This is defined for every cap.
- `LasagnaTheory.torusPairs_zero` identifies the empty class, and `D.torus_detection`
  restricted to indices `0,1` supplies independence. Alternatively apply `D.toFin` and use
  `D.toFin_torusClass`, `D.page.scalFin_injective`, and `D.polygon.t_pow_linearIndependent`.
- `S.eval.evalFilling_subst` (descended by `Skein.lift`), together with
  `G.lasagna.span_empty`, supplies compression through the existing
  `Skein.exists_mk_eq_smul_mk_empty` for a pair inside a ball. Compactness permits a radius
  strictly below `1` in any containing open unit ball; multilinearity is already built into
  the quotient. No new geometric assertion is hidden in this route.
- A detector built directly on torus pairs could avoid C5/C5a, but must separately prove
  the same **arbitrary-ball** compression law. Current `torus_sweep`, `capToPos_marked`,
  `cap_initial`, `cap_neutral`, `cap_vertical`, and `fin_pair` only follow the displayed cap
  through the specified comparisons (X l.8164-8172); they do not prove arbitrary-ball compression.

No instance of this new endpoint is asserted. The C3/C8 construction and
`exists_detectionSetup` remain admitted. No new discrepancy in the papers is claimed;
the unit/torus compatibility obligation at X l.8168-8172 remains as documented in Section 4.

Smaller carriers inside these: `FaceTheory`, `ClosedEvaluation`, `Excision`, `Cut`
(`Lib/Gluing/Theory.lean`), `TorusCap` (`Lib/Lasagna/Module.lean`), `BarGroups`
(`Paper/Construction.lean`), `NarrowMarking` (`Paper/MatchedPin.lean`).

The final theorem is free of structure parameters once C3 and `DetectionSetup` are constructed.
C1, C9 are not used by `Main.lean` directly; they are inputs to the constructions of C3,
C8 and C10.

## 3. Ledger

Size: S under 200 lines, M 200-1000, L 1000-5000, XL more or a new theory.
Status: todo / in-progress / done. Kind: T theorem, F field, D definition or data.

### Homological algebra and toolkit (added nodes)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| H.0 | conventions X l.211-217, F l.205-217 | `GComplex`, `Hom`, `H`, `Hdeg`, `Hδ`, `CohGE`, `QuasiIso` | `Lib/Homological/GComplex.lean` | D | S | | done | |
| H.1 | | `Prop` fields of `GComplex.shift`, `unshift`, `qshift`, `tensor`, `sum`, `cone`, `coneIncl`, `unit`, `ofModule` | same | T | M | H.0 | done | via `isInternal_of_proj`; also `proj`, `hom_ext`, `sgn_d`, `tensorDeg`, `sumDeg` |
| H.2 | bar construction F l.214-216, X l.253-258 | `DGCat`, `LeftModule`, `RightModule`, `barTensor`, `barPairWith`, `barClass`, `yoneda`, `ofAlgebra`, cones | `Lib/Homological/DGCat.lean`, `DGCat/Basic.lean`, `DGCat/BarFaces.lean` | D+T | M | H.1 | done | `barTotal_sq`, `barTotal_deg`: the bar signs are consistent. All `Prop` fields proved. Compute with `compL`, `actL`, `actR`, `barGen`, `layerGen`, not with raw `⊗ₜ` |
| H.3 | | `barTensor_mapLeft_exists`, `barTensor_mapRight_exists` | `Lib/Homological/DGCat/BarMap.lean`, `Lib/Homological/DGCat/BarMapRight.lean` | T | M | H.2 | done | left variable: `barMap`, and `barMapV` for even and odd module maps with `barMapV_d`; right variable: `barMapRight`, with `barMapRight_comp`, `barMapRight_id`, and `barMapRight_barMapV` (the two variables commute) |
| III.1 | Def relative bound, strict; bar-shift lemma X l.3800-3812 | `LeftModule.HasRelativeBound`, `DGFunctor.IsStrict`, `LeftModule.hasRelativeBound_of_strict` | `Lib/Homological/RelativeBound.lean` | D+T | XL | H.2, H.3, H.4 | partial (bar; normalized relative bar awaits K.0 reassociation) | definitions and natural functor-bimodule augmentation done (`DGCat/ChangeOfRings.lean`); theorem open. Restricted to `Field k`, with `Function.Surjective F.obj` (Astra review items 12 and 2). H.3 (both variables) and H.4 are proved. Strict dg bimodules and objectwise composites exist in `Lib/Strict/Bimodule.lean`; residual actions and composites are constructed (#156, #169), while reassociation remains under K.0 (routeS). `tensorRightAug` identifies `M ⊗_D D(F -, -)` with restriction naturally, objectwise over any commutative ring; `changeOfRingsAug` gives the induced comparison after testing over C, without yet claiming it a quasi-isomorphism. Still needs iterated-bar associativity, the complete `M ⊗_D (D ⊗_C X) ≃ M|_C ⊗_C X`, the relative resolution `D ⊗_C D̄^{⊗_C s} ⊗_C L`, and its normalized-filtration comparison/convergence. H.4 supplies acyclic-layer convergence; III.1f constructs the actual bar-length filtration with exhaustivity and separation, not the normalized relative resolution |
| III.1f | Actual finite-support bar-length filtration and convergence X l.253-258, 8147-8151 | `GComplex.Subcomplex.filtration`, `barFiltration` | `Lib/Homological/Subcomplex.lean`, `DGCat/BarFiltration.lean` | D+T | M | H.2, H.15 | done (bar; ordinary bar convergence) | exhaustivity and separation derived from finite chain support, reusing k5c BarLength; normalized relative resolution and its layer identification remain III.1 |
| H.4 | | `LeftModule.HasRelativeBound.of_quasiIso`, `yoneda_hasRelativeBound`, `barTensor_yoneda_quasiIso` | `Lib/Homological/RelativeBound.lean`, `DGCat/Yoneda.lean`, `DGCat/BarAcyclic.lean` | T | M | H.2 | done (bar) | Yoneda results over any `CommRing` (contracting homotopy `yonedaK`). `of_quasiIso` proved over a field via `barMap_quasiIso`: an objectwise acyclic cone has a linear contraction, and its error on the direct-sum bar lowers actual finite bar support. No internal boundedness or module-linearity of contractions assumed. False over `ℤ` (Astra skeleton review, item 12) |
| H.5 | X l.6753-6757 | `LeftModule.pair_injective_of_cofiber_bound` | `Lib/Homological/RelativeBound.lean`, `DGCat/BarCone.lean`, `DGCat/Yoneda.lean` | T | M | H.4 | done | over any `CommRing`; via `barCone_exact` and the augmentation `yonedaAug` |
| H.14 | | `Prop` fields of `DGFunctor.restrictLeft`, `.restrictRight`, `.yonedaMap`, `.coyonedaMap` | `Lib/Homological/RelativeBound.lean` | T | S | H.1 | done | via `GComplex.Hom.tensorMap` |
| H.6 | X l.8147-8151 | `barTensor_restrict_injective_of_strict` | `Lib/Homological/Survival.lean` | T | M-L | H.2, III.1 | todo | relative bar filtration; length zero injects on `H_δ^0` |
| H.7 | X l.8138-8141 | `LeftModule.HasRelativeBound.restrict_of_strict`, `LeftModule.cone_ofElement_restrict_of_strict` | same | T | M | H.4 | todo | restriction along a strict functor |
| H.8 | X l.8017-8018 | `DGFunctor.IsStrict.comp`, `DGFunctor.IsStrict.of_isQuasiFullyFaithful` | same | T | M | H.7 | todo | |
| H.9 | X l.8153 | `SectorSplitting.barTensor_split` | same | T | L | H.2 | todo | bar construction over a product of two categories; Morita invariance |
| H.10 | X l.8145 | `SectorSplitting.right_cohGE` | same | T | S | H.12 | done | |
| H.11 | X l.8141-8144 | `SectorSplitting.restrict_hasRelativeBound`, `SectorSplitting.cone_ofElement_restrict` | same | T | M | H.4 | todo | |
| H.12 | | `GComplex.CohGE.of_quasiIsomorphic` | same | T | S | H.1 | done | via `GComplex.HProj`, `Hom.exists_mem_Hδ_of_mapH_mem`, `CohGE.of_surjective` |
| H.13 | X l.8137-8155 | `survival_of_strict`, `SectorSplitting`, `sector_survival` | same | D+T | S | H.5-H.12, III.1 | done | the abstract survival lemma; proved from H.5-H.12 and III.1 |
| H.14 | X l.8000-8001 | `DGFunctor.NatQuasiIso`, `DGFunctor.IsStrict.of_natQuasiIso` | `Lib/Homological/Filtration.lean` | D+T | M | H.4 | todo | strictness transported along a natural quasi-isomorphism; for the homological agent |
| H.15 | | `GComplex.cohGE_of_cone`, `GComplex.injective_of_cone_cohGE` | same | T | S-M | H.1 | done | long exact sequence of a cone, proved directly from the cone differential |
| H.16 | X l.5155-5160, 6445-6447 | `GComplex.Filtration`, `.cohGE`, `.incl_zero_injective`, `GComplex.Filtered`, `GComplex.DoubleFiltered` | same | D+T | S | H.15, H.12 | done | proved from H.15 and H.12 |
| A.1 | X l.8156-8180 | `linearIndependent_of_detection` | `Lib/Algebra/Toolkit.lean` | T | S | | done | |
| A.2 | X l.8177-8180 | `linearIndependent_pow_of_transcendental` | same | T | S | | done | |
| A.3 | X l.8177-8178 | `algebraMap_surjective_of_isAlgebraic` | same | T | S | | done | |
| A.4 | F l.2770-2787, X l.6955-6957 | `subsingleton_of_bijective_of_locallyNilpotent`, `locallyNilpotent_add` | same | T | S | | done | |
| A.5 | X l.8073-8094 | `central_of_sq_eq_one_of_ad_locallyNilpotent`, `isIdempotentElem_half_one_add` | same | T | S | | done | part of IV.11 |
| A.6 | | `LinearIndependent.restrictScalars_field` | same | T | S | | done | not used by Main |
| A.7 | X l.2064-2068, 2105-2109, 2186-2196, 2236-2243, 3480-3481 | `mem_of_mem_support_of_locallyNilpotent`, `locallyNilpotent_iff_forall_mem_support`, `support_subset_of_exact`, `locallyNilpotent_of_exact`, `locallyNilpotent_of_filtration`, `exists_mem_of_subsingleton_localizedModule`, `subsingleton_of_forall_exists_comap_le`, `quasiIso_of_stages`, `two_mul_sq_eq_zero_of_belt`, `exists_scale`, `eq_or_eq_inv_of_add_inv_eq` | `Lib/Algebra/Support.lean` | T | S | | done | algebraic steps of Theorem 5.A and Lemma 6.6; see `blueprint/sec5-6.md` |

### Route S kernel (`blueprint/blueprint-F.md`, Section 5)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| K.2a | column filtration of a product totalization | `Strict.Tower`, `Tower.D`, `Tower.exists_extension`, `exists_primitive_of_neg`, `exists_primitive_of_zeroth`, `exists_cocycle_extending` | `Lib/Strict/Totalization.lean` | D+T | S | | done | Mathlib only, no `sorry` |
| K.2b | Hochschild cochain tower of a complex of bimodules | `Strict.Fam.cofree`, `Fam.next`, `Strict.Coeff`, `Coeff.tower`, `Coeff.exists_primitive_of_neg`, `exists_primitive_of_zeroth`, `exists_cocycle_of_natural`, `natural_of_cocycle` | `Lib/Strict/Cofree.lean`, `Lib/Strict/Hochschild.lean` | D+T | M | K.2a | done | arrows of the source treated as closed of degree 0; projective arrow modules |
| K.2 | rigidity lemma, F l.1330-1340 | `DGCat.IsLinear`, `Strict.natCoeff`, `Strict.NoNegHom`, `Strict.rigidity_neg`, `rigidity_unique`, `rigidity_exists` | `Lib/Strict/NatTrans.lean` | D+T | S | K.2b | done | linear source, homological grading only; no `sorryAx` since H.1; the totalization is a `Tower`, not a `GComplex` (a product is not the direct sum of its graded parts) |
| K.2q | quantum-graded rigidity, F l.1336-1340 | `LinCat`, `DGCat.toLin`, `DGCat.grLin`, `Strict.HomData`, `qCoeff`, `NoNegHomQ`, `qRigidity_neg`, `qRigidity_unique`, `qRigidity_exists` | `Lib/Strict/QGraded.lean`, `Lib/Strict/NatTrans.lean` | D+T | S | K.2 | done | source replaced by objects with formal quantum shifts; bigraded hypothesis; no `sorry`, no `sorryAx` |
| K.0 | Bim: bimodules, dg functors as bimodules, 2-morphisms as `H^0` of the transformation tower, `barTensor` associativity | `Strict.Bimodule`, `Bimodule.ofFunctor`, `tensorObj`, `tensorMap`, `leftUnit_quasiIso`, `tensorRight`, `Bimodule.tensor`, `Hom.tensor`, `leftUnitHom`, `leftUnitHom_natural`, `rightUnitHom`, `rightUnitHom_natural`, `coyonedaK_spec`, `barAssocLinear`, `Tower.H0` | `Lib/Strict/Bimodule.lean`, `BarEndpoint.lean`, `BarRightAction.lean`, `BarFirst.lean`, `BarCompose.lean`, `BarComposeMap.lean`, `BarUnit.lean`, `BarRightUnit.lean`, `BarReassociateLinear.lean`, `TowerCohomology.lean` | D+T | L | H.2, H.3, K.2 | in-progress (routeS: bar reassociation, coherence, dg towers) | Strict dg bimodules, functor bimodules, the composite with both residual dg actions, strict interchange, packaged horizontal composition of bimodule maps with identity/composition/whiskering laws, natural left- and right-unit bimodule maps with objectwise quasi-isomorphisms and completed-tower cohomology done without sorry. Underlying linear Fubini reassociation proved in #209, with an explicit inverse and string formulas. Open: its differential/bidegree/exterior-action compatibility, pentagon/triangle coherence, and the transformation tower for arbitrary dg functors/bimodules. Right unit: #193 constructs evaluation, an explicit contraction, all-degree exterior naturality, and naturality on strict bimodule maps over any commutative ring. RouteS delivery: #169, #185 and #193; codex-routeS-bar-reassociate claims the remaining K.0 work. K.9 belongs to codex-k9-* and is outside this claim. K.9 is still blocked; no gluing theory is constructed |
| K.3 | generator reduction, F l.1328-1330, for split generators under the rigidity hypothesis | `LinCat.Units`, `Strict.Split`, `Coeff.Unital`, `Coeff.exists_primitive_of_generators`, `Coeff.exists_cocycle_of_generators` | `Lib/Strict/Generators.lean` | D+T | M | K.2b | done | retracts of finite sums only, `H^0` and below; no `sorry` |
| K.3m | Morita invariance of the transformation complex for perfect hulls (cones, all degrees) | | `Lib/Strict/` | T | M | K.0 | todo | waits on H.2 |
| F.6a | unipotence and dot-algebra lemmas, F l.1466-1491 | `Strict.natTrans_pow_eq_zero_of_distinguished`, `natTrans_pow_eq_zero_of_retract`; `Gl2.Arc.dotEnd`, `Gl2.Arc₀.dot₀`, `dotted₀_comp_dot₀`, `eq_smul_of_comm_dot`, `homDeg_lowest`, `eq_one_of_comm_dot_of_nilpotent` | `Lib/Strict/Unipotent.lean`, `Lib/Strict/DotAlgebra.lean` | T | S+S | Gl2 layer 1 | done | both halves, no `sorry`; the dot-algebra half is for `Hom₀(a, b)` of `Gl2.Arc₀`; assembling them into "two comparisons that agree on tangle tuples agree on web tuples" needs K.1 and K.5 |
| K.9 | glued categories: relative tensor product and (twisted) trace of dg bicategories | `Bimodule.restrictSource`, `.restrictTarget`, `.twist`, `Trace.Chains`, `.TwistedChains`, `.internalD_sq`, `.degree_isInternal`, `.prepend_mem`, `GComplex.koszulHom`, `.sumFubini`, `.normalizationOrder` | `Lib/Strict/BimoduleTwist.lean`, `TraceModules.lean`, `TraceInternal.lean`, `TraceGrading.lean`, `TraceFubini.lean`; `Lib/Homological/{Quotient,Koszul}.lean` | D+T | L | K.0 | in-progress (k9: total grading proved; cyclic boundary next) | #192 constructs scalar-identity normalization in all dg degrees, coefficient functoriality, the covariant twist `P(a,T b)` matching X l.5859, and square-zero internal differentials. #217 constructs the total bigrading on those same normalized modules: a letter of degree (h,q) contributes (h-1,q), internalD has degree (1,0), and the grading is an internal direct sum over any commutative ring. It also proves Koszul symmetry is a bigraded chain map. Fubini is still at module level only. Open: cyclic boundary and its descent/square-zero, glued dg categories with shuffle composition, and dg Fubini. Strict bimodule tensor is the existing K.0 API; no geometric trace or cable-space comparison is constructed. Active k9 claim: cyclic boundary/descent/square-zero next; then glued dg categories, shuffle composition and dg Fubini |
| K.9b | excision of a disk along an arc for the planar algebra | | `Lib/Strict/` | T | M-L | K.1, K.9 | todo (blocked on K.1, K.9) | blocked: needs planar composition (K.1, Gl2 layer 2, https://github.com/kim-em/exotic-s4/pull/74 is its first part) and K.9; blueprint-F 5.9; abstract planar input until K.1 lands; routeS released this unstarted claim: K.0 reassociation and derived transformation tower remain open |
| K.10a | `D(Sigma)`: link category of a thickened surface as a strict module over its collar categories | | `Lib/Strict/` | D+T | M | K.1, K.9 | todo (blocked on K.1, K.9) | blueprint-F 5.9 item 2; this is what X l.5733-5739 uses; abstract planar input until K.1 lands; routeS released this unstarted claim: K.0 reassociation and derived transformation tower remain open |
| K.10b | `C(x × U; e)` for the pair of pants and the four-holed sphere: two annular pieces glued over three or four strictly commuting actions (inner, outer, front, back) | | `Lib/Strict/` | D+T | M | K.1, K.9 | in-progress (k9; blocked on K.1 and K.9 category stage) | blueprint-F 5.9 item 6 (ii); replaces the factorization homology of Lemma X:6.2; abstract planar input until K.1 lands; k9 audit #192: no surface category constructed; needs K.9 glued dg categories and the actual commuting annular face actions from K.1; front-face overlay identification and reversed-disk orientation/framing remain unchecked in blueprint-F 5.9 item 6(ii) |
| K.5b | interchange slide of a front band and a back band at a torus face, natural in both variables, with its pasting relation | `TorusBand.not_capAndTwoWires`, `no_ordered_slide`, `badSlide_not_front_pasting` (obstruction tests only) | `Lib/Strict/TorusBandObstruction.lean` | D+T | L | K.2q, K.4, K.5 | partial: finite obstruction tests proved; geometric interchange and pasting open | planar composition alone does not imply a slide; invertible natural slides plus negative-Hom vanishing do not imply pasting. No geometric model or trace replacement constructed. X l.1988-1990, 2026-2030, 2711-2713; blueprint-F 5.9 item 7 |
| K.5r | conditional rectification of the geometrically marked two-face action, preserving nonempty band Homs, derived traces and the smaller-width filtration | proposed theorem in blueprint-F 5.9 item 7 | `Lib/Strict/` | T | L | K.5b, K.9 | todo (conditional; not assumed in Lean) | needed only if a strict face-module replacement is used; F l.1372-1383 supplies coherent transformations, not this rectification theorem |
| K.5c.1 | F l.2729-2756; restricted coherent bars, Astra option (c) | `end_difference_locallyNilpotent` | `Lib/Homological/DGCat/BarLength.lean` | D+T | M | H.2 | done (k5c; PR #135) | actual direct-sum bar-length filtration and its cohomology image; top chain maps, primitive removal and sharp (n+1) end-difference nilpotence; no geometric instance; separate from worker bar's H.4/III.1 |
| K.5c.2 | Astra option (c); coherent length-lowering differentials and maps | `CoherentBar.Data.complex`, `CoherentBar.Map.chainMap` | `Lib/Homological/DGCat/BarMapCoherent.lean` | D+T | M | H.2, H.3 | done (k5c; PR #152, algebraic construction) | finite coherent differentials/maps from lower-triangular component equations, strict-bar/module-map embeddings, composition and homotopy invariance; normalized geometric band kernels remain open; separate from bar H.4/III.1 |
| K.5c.3 | marked balanced cap/two-wire acceptance against abstract planar crossing input | `TorusBand` marked slides, cap compatibility and both stacking laws | `Lib/Strict/TorusBandAcceptance.lean` | D+T | M | K.5b | done (k5c; PR #170, conditional abstract test) | specified braided planar crossings yield an invertible cap/two-wire slide, all-input naturality, both stacking/unit laws and the named cap equation; transfer through actual coherent bar maps on H; gl₂ crossing/realization and trace/lower-width obligations remain open |
| K.5c.4 | F l.2591-2595; auxiliary-disk Hochschild insertion | `Hochschild.Evaluation.chainMap`, `Evaluation.mapH_identityClass`, `BalancedInsertion.chainMap`, `BalancedInsertion.mapH_identityClass` | `Lib/Homological/Hochschild/{Evaluation,BalancedInsertion}.lean` | D+T | M-L | K.5c.2, III.2c | partial (k5c; PR #187, algebraic degree-zero source) | actual maps from existing positive cyclic tensor chains, including higher word values, identity-class calculation and exterior chain-map transport; strict cyclic balance supplies all equations; full enhanced dg disk coend, geometric balanced components and triangle additivity remain open; K.9 traces remain separate |
| K.5c.5 | F l.2491-2496; lower-width thick subcategories with bounds at other cuts retained | `LowerWidth.thick`, `map_subcategory`, `restrictEquivalence`, `quotientEquivalence` | `Lib/Strict/LowerWidth.lean` | D+T | M | K.5c.2 | partial (k5c; PR #200, categorical transport) | genuine thick closure includes zero, shifts, cones and retracts; exact generator-compatible functors restrict, preserve Verdier denominators, and exact equivalences identify subcategories and quotients; widths at other cuts retained in generators; geometric factorization objects and coherent-kernel exactness/compatibility remain open; independent of K.9 traces |
| K.5c.6 | Astra option (c); normalized higher endpoint components and substitution | `BarHigher.entry_subst`, `subst_assoc`, `unit_subst`, `subst_unit`, `normalizedRealize`, `coherentMap`, `comp_realizes_subst` | `Lib/Homological/DGCat/BarHigher.lean` | D+T | M | K.5c.2 | partial (k5c; PR #215, normalized endpoint algebra) | actual many-object shifted tensor operations canonically extend by untouched exterior arrows; finite substitution is associative/unital, preserves identity-slot normalization and bidegree, descends to reduced chain modules, and agrees with coherent-map composition; geometric band kernels, residual actions, their dg equations and normalized differentials remain open; independent of K.9 traces |
| K.1, K.4-K.8, K.10-K.12 | see blueprint-F 5.3 | | | | L-XL | | todo | S3 settled in blueprint-F 5.9 item 6: width zero is strict, positive width needs K.5b; rectification stays conditional on the restatement of F.20 |
| K.1a | cobordism category of flat tangles, planar operations, signed tensor product of complexes, F l.1181-1200, 1283 | `Web`, `IsFoam`, `FoamCat`, `FoamCat.reindex`, `reglue`, `tensor`, `Cx`, `Cx.HEquiv`, `Pairing.tensor`, `tensorHEquiv`, `FoamCat.compose`, `composeHEquiv` | `Lib/Gl2/Tangle/{Web,Foam,Planar,Cx,CxTensor,Crossing}.lean` | D+T | L | | done | generic fibre lattice over `k[T]`; status in `Lib/Gl2/Tangle/STATUS.md` |
| K.1b | crossing complexes, F l.1281-1282 | `FoamCat.posCrossing`, `negCrossing` | `Lib/Gl2/Tangle/Crossing.lean` | D | S | K.1a | done | shifts forced by the curl normalization; shift `n` is F's `q⁻ⁿ` |
| K.1c | fibre `T = 0` of `FoamCat` and comparison with `Arc₀` | `FoamCat₀`, `MatchingModel.arcToFoam`, `arcDegree_le_decodedFoamSub` | `Lib/Gl2/Tangle/{Fibre,MatchingLattice,MatchingGenerators,CircleFactor}.lean` | D+T | M-L | K.1a | partial (k1d; #191; upper inclusion open) | homogeneous reduction and homotopy specialization implemented; #191 proves graded arc-to-foam injection, actual monomial representatives, normalized T relation and circle Hom/composition decompositions; matching-only foam-to-arc integrality, the reduced equivalence and dg comparison remain unproved; no general-web normal form assumed |
| K.1d | adapter from tangle complexes to `DGCat`/`GComplex`: the dg category of `Cx (FoamCat₀)` (Hom complexes of matrices with the commutator differential) and the comparison with `Arc₀.dgCat` on matching webs | `Cx.homComplex₀`, `homComp₀`, `homotopic_iff_boundary`, `homComplexMap₀`, `FoamCat.dgCatOn`, `finDGCat`, `Reduced.dgCatOn`, `Reduced.finDGCat` | `Lib/Gl2/Tangle/{CxDG,Shift,Small,Quantum,QuantumFibre}.lean` | D+T | L | K.1a, K.1c | partial (k1d; #165, #191) | reduction #119 and generic adapter #137 merged; full bigraded Hom complex/reduction #145; all-quantum generic/reduced DGCat composition #165; #191 supplies actual graded arc-to-foam injection and circle elimination; reduced matching category equivalence and induced dg comparison remain open |
| K.4.loc | neck cutting, delooping, Gaussian elimination in `Cx` | new | `Lib/Gl2/Tangle/Relations.lean` and new files | T | M | K.1a | partial (k4r1: neck cutting, delooping, split cancellation) | sphere relations and neck cutting done in `Tangle/Local.lean`; neck cutting merged in #120; split two-term cancellation merged in #136; delooping merged in #148; both R1 equivalences and named maps/homotopies proved; general Gaussian elimination remains |
| K.4.R1+ | Reidemeister I, positive curl, F l.1282 | `FoamCat.reidemeisterOne_pos` | `Lib/Gl2/Tangle/Reidemeister/One.lean` | T | M | K.4.loc | done (k4r1) | explicit equivalence uses the named maps from #155 and a negative cap/cup contracting homotopy; no sorry; framed shifts and h = 0 verified |
| K.4.R1- | Reidemeister I, negative curl | `FoamCat.reidemeisterOne_neg` | same | T | M | K.4.loc | done (k4r1) | explicit equivalence uses the named maps from #155 and a negative cap/cup contracting homotopy; no sorry; framed shifts and h = 0 verified |
| K.4.R2a | Reidemeister II, antiparallel | `FoamCat.reidemeisterTwo_antiparallel` | `Lib/Gl2/Tangle/Reidemeister/Two.lean` | T | M-L | K.4.loc | proved (k4r2) | Explicit `antiparallelEquiv` from concrete cap/cup foams and the signed middle identity; no `sorry` |
| K.4.R2p | Reidemeister II, parallel | `FoamCat.reidemeisterTwo_parallel` | same | T | M-L | K.4.loc | proved (k4r2) | Explicit `parallelEquiv` from reversed cap/cup foams and signed transpose identities; no `sorry` |
| K.4.D | diagram datatype: a web with a list of signed crossing sites, its cube complex, and elementary movies (Reidemeister and Morse moves at a site) with their chain maps as data | new | new files under `Lib/Gl2/Tangle/` | D | L | K.1a, K.1b | todo (partial: syntax/Morse done; R-matrices remain) | Partially delivered: diagram evaluator, contexts, Morse maps and locality are defined; R1/R2/R3 map formulas and concrete movie comparisons remain |
| K.4.D.syntax | presented diagram expressions and their recursively evaluated signed complexes | `Diagram`, `Diagram.complex`, `Diagram.compose`, `DiagramContext`, `DiagramContext.map`, `map_homotopic` | `Lib/Gl2/Tangle/Diagram.lean` | D+T | M | K.1a, K.1b | done | k4d; arbitrary cut-permutation expressions, with planarity/geometric realization still separate; no sorry |
| K.4.D.Morse | explicit birth, death and saddle chain maps, extended through diagram contexts | `FoamCat.birthMap`, `deathMap`, `saddleMap`, `Morse.map` | `Lib/Gl2/Tangle/Morse.lean` | D+T | S | K.4.D.syntax | done | k4d; shifted degree-zero maps; no sorry; small cube checks in `DiagramChecks.lean` |
| K.4.D.Rmaps | explicit normalized R1/R2/R3 matrices and inverse matrices as chain maps; no extraction from admitted existence theorems | `positiveCurlProjection`, `positiveCurlInclusion`, negative variants; `ReidemeisterEvent.map` | `Lib/Gl2/Tangle/Reidemeister/CurlMaps.lean`, `Movie/Reidemeister.lean` | D+T | L-XL | K.4.D.syntax, K.4.loc | in-progress (rmaps: R1 chain maps delivered) | four explicit R1 chain maps, exact strand-side round trips and actual movie events; R1 curl-side homotopies and contextual round trips proved by k4r1; antiparallel R2 maps/events now in `TwoMaps.lean`; parallel R2/R3 matrices, ETW normalization comparison and full MM clips remain |
| K.4.D.Rmaps.RIIa | explicit antiparallel RII projection and inclusion before the full contraction | new | `Lib/Gl2/Tangle/Reidemeister/TwoMaps.lean`, `Movie/Reidemeister.lean` | D+T | M | K.4.D.syntax, K.4.R2a | done | explicit signed chain maps, actual movie events and exact matching-side round trip; no admitted dependencies; full bigon-side homotopy, parallel case and ETW comparison separate |
| K.4.R3 | Reidemeister III, both uniform-sign braid forms | `ReidemeisterThree.reidemeisterThree` | `Lib/Gl2/Tangle/Reidemeister/Three.lean` | T | L | K.4.D.Rmaps, K.4.loc | in-progress (k4r3: R3 braid equivalence) | scaffold theorem with sorry; k4r3 verified nine-arc cube resolutions and explicit circle-vertex delooping in `ThreeResolution.lean`; normalized R3 chain maps and homotopies still open; mixed-sign variants and geometric realization also remain |
| K.4.R3.syntax | concrete three-strand stacking and the two braid-word complexes | `ReidemeisterThree.strands`, `firstTurnback`, `secondTurnback`, `stackingBoundary`, `stack`, `left`, `right` | `Lib/Gl2/Tangle/Reidemeister/Three.lean` | D+T | M | K.4.D.syntax | done | k4d; no sorry data; oriented smoothings and cube sizes by decide, oriented degrees by rfl |
| K.4.R3.circle | cube resolution geometry and the concrete circle-vertex delooping | `ReidemeisterThree.resolution_next`, `resolution_obj`, `circleCylinder`, `circleVertexDelooping` | `Lib/Gl2/Tangle/Reidemeister/ThreeResolution.lean` | D+T | M | K.4.R3.syntax, K.4.loc | done | k4r3; explicit degree-zero subdivision cylinders and delooping for both endpoints and uniform signs; no R3 chain equivalence claimed |
| K.4.R3.deloop | whole-cube delooping with the actual differential and signs | `Cx.expandIso`, `ReidemeisterThree.deloopIso`, `delooped_d_apply`, `delooped_card` | `Lib/Gl2/Tangle/CxExpand.lean`, `Reidemeister/ThreeDelooping.lean` | D+T | M | K.4.R3.circle | done | k4r3; nine summands for both words and uniform signs; explicit chain isomorphisms with exact round trips and support preservation; no Gaussian cancellation or R3 equivalence claimed |
| K.4.R3.pivots | concrete invertible entries of the delooped R3 differential | new | `Lib/Gl2/Tangle/Reidemeister/ThreePivots.lean` | T | M | K.4.R3.deloop | partial (k4r3: first positive pivot proved) | `positiveFirstPivotIso` proves the actual signed `000` to `010[true]` pivot on both positive braid words, with explicit reflected inverse; other pivots and cancellation remain; API tracked in #201; no R3 equivalence claimed |
| K.4.MM1 | Carter-Saito MM1: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM1.lean` (planned) | T | M | K.4.D.Rmaps | todo | claimable; instantiate both clips, bending/cancellation, Hom bound and a nonzero coefficient check; equality up to homotopy, with scalar +1 |
| K.4.MM2 | Carter-Saito MM2: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM2.lean` (planned) | T | M | K.4.D.Rmaps | todo | claimable; instantiate both clips, bending/cancellation, Hom bound and a nonzero coefficient check; equality up to homotopy, with scalar +1 |
| K.4.MM3 | Carter-Saito MM3: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM3.lean` (planned) | T | M | K.4.D.Rmaps | todo | claimable; instantiate both clips, bending/cancellation, Hom bound and a nonzero coefficient check; equality up to homotopy, with scalar +1 |
| K.4.MM4 | Carter-Saito MM4: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM4.lean` (planned) | T | M | K.4.D.Rmaps | todo | claimable; instantiate both clips, bending/cancellation, Hom bound and a nonzero coefficient check; equality up to homotopy, with scalar +1 |
| K.4.MM5 | Carter-Saito MM5: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM5.lean` (planned) | T | M | K.4.D.Rmaps | todo | claimable; instantiate both clips, bending/cancellation, Hom bound and a nonzero coefficient check; equality up to homotopy, with scalar +1 |
| K.4.MM6 | Carter-Saito MM6: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM6.lean` (planned) | T | L | K.4.D.Rmaps | blocked (mmB) | blocked on R3 maps/placements (#184), local Hom bound and ETW normalization; see Tangle/STATUS.md MM6–MM10 audit |
| K.4.MM7 | Carter-Saito MM7: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM7.lean` (planned) | T | L | K.4.D.Rmaps | blocked (mmB) | blocked on bent R1/R2 endpoint presentations and placed maps, local Hom bound and ETW normalization; see Tangle/STATUS.md MM6–MM10 audit |
| K.4.MM8 | Carter-Saito MM8: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM8.lean` (planned) | T | L | K.4.D.Rmaps | blocked (mmB) | blocked on R3 (#184), both R2 alignments (#207), placements, Hom bound and normalization; see Tangle/STATUS.md MM6–MM10 audit |
| K.4.MM9 | Carter-Saito MM9: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM9.lean` (planned) | T | L | K.4.D.Rmaps | blocked (mmB) | blocked on overlapping R2 placements and both alignments (#207), local Hom bound and ETW normalization; see Tangle/STATUS.md MM6–MM10 audit |
| K.4.MM10 | Carter-Saito MM10: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM10.lean` (planned) | T | L | K.4.D.Rmaps | blocked (mmB) | blocked on eight placed R3 maps (#184), local Hom bound and ETW normalization; see Tangle/STATUS.md MM6–MM10 audit |
| K.4.MM11 | Carter-Saito MM11: sign-normalized local comparison | `left`, `right`, `reverseLeft`, `reverseRight`, `homotopic`, `reverseHomotopic`, coefficient-one tests | `Lib/Gl2/Tangle/Movie/MM11.lean` | T | M | K.4.D.Rmaps | in-progress (mmC: exact shaded clips proved) | mmC; both directions are actual movies with exact equality, explicit cylinder cancellation through LocalHomReduction, coefficient +1 and locality; no sorry; rank-one Hom package and full oriented geometric templates remain |
| K.4.MM12 | Carter-Saito MM12: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM12.lean` (planned) | T | M | K.4.D.Rmaps | in-progress (mmC: R1 placements/signs open) | mmC; birth then R1 insertion at either position on a circle; upward removal/death clips; existing raw maps need concrete common endpoints, framing shifts, placed variants and ETW coefficient checks; Bar-Natan up-to-sign proof is insufficient |
| K.4.MM13 | Carter-Saito MM13: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM13.lean` (planned) | T | M | K.4.D.Rmaps | in-progress (mmC: R1 placements/signs open) | mmC; R1 insertion on either arc then saddle, and upward variants; bent/placed R1 events and sign-normalized coefficient checks remain |
| K.4.MM14 | Carter-Saito MM14: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM14.lean` (planned) | T | M | K.4.D.Rmaps | waiting (mmC: parallel R2 maps) | mmC; birth on either side of a strand then R2 insertion; antiparallel maps exist; wait for rmaps parallel maps in #207, then instantiate common endpoints and both time directions |
| K.4.MM15 | Carter-Saito MM15: sign-normalized local comparison | not stated | `Lib/Gl2/Tangle/Movie/MM15.lean` (planned) | T | M | K.4.D.Rmaps | waiting (mmC: placed R2/cone comparison) | mmC; R2 insertion then saddle versus saddle then R2 insertion in bent positions; requires placed R2 maps and the R3-cone comparison of Bar-Natan Figure 7; #184 only deloops individual cubes |
| K.7 | sweep-around | `SweepAround.TransferPair.IdentityLaw` (algebraic target only) | `Lib/Gl2/Tangle/SweepAround/` | T | L | K.4.D, K.4.D.Rmaps, GM.1–GM.3 | partial (k7: reduction and signs; full theorem open) | honest front-then-inverse-back homotopy target; actual geometric sweep clips, RIII filtration/support and almost-braid conjugacy remain unconstructed |
| K.7.reduction | MWW Corollary 3.4 and Proposition 3.2 algebraic implications | `identityLaw_of_front_back`, `identity_of_conjugacy` | `Lib/Gl2/Tangle/SweepAround/Basic.lean` | T | S | K.4.cert.core | done | k7; conditional on explicit front/back comparison, inverse homotopy and geometric conjugacy; no sorry |
| K.7.signs | cancellation of paired RII signs along supported RIII paths | `riiSign_sq`, `paired_signs_entry`, `paired_signs_cancel` | `Lib/Gl2/Tangle/SweepAround/Signs.lean` | T | S | K.4.D.syntax | done | k7; exact finite-matrix identity conditional on middle support preserving half-state count; no claim that missing RIII maps satisfy it; no sorry |
| K.7.zero | empty-braid gl₂ decorated cup/cap coefficient +1 | `Web.cup_decoratedCap`, `decoratedCup_cap`, `FoamCat.birth_sweepDecoratedCap`, `sweepDecoratedCup_death` | `Lib/Gl2/Tangle/SweepAround/ZeroCrossing.lean` | D+T | S | K.4.D.Morse | done | k7; actual lattice matrices and shifted foam arrows, before specialization; not the full R1 chain maps; exact Q(i) computation in `scripts/check-sweep-around.py`; no sorry |
| K.7.dot | shaded saddle dot transport and sign-sensitive R1 component check | actual saddle and dot matrices | `Lib/Gl2/Tangle/SweepAround/DotTransport.lean` | D+T | S | K.4.D.syntax | done | k7; boundary transport for all foams; shaded difference kills saddle and normalizes to +identity; shaded sum fails the decorated-cup chain condition over any nontrivial ring; no sorry; geometric oriented-to-shaded dictionary remains open |
| K.7.dot.movies | boundary dots as quantum-degree-two chain maps, natural for all movie maps | new | `Lib/Gl2/Tangle/SweepAround/BoundaryDots.lean` | D+T | M | K.7.dot, K.4.D.syntax | done (k7: quantum-degree-two natural chain maps) | boundary dots and homogeneous linear decorations commute with every movie map, closure image and homogeneous reduction; geometric marked-strand dictionary remains explicit; no duplicate Reidemeister-map construction |
| K.7.filtered | external-filtration composition and spectator-state support in sweep comparisons | new | `Lib/Gl2/Tangle/SweepAround/` | T | M | K.7.signs, K.4.D.syntax | done (k7: algebraic composition and contextual support) | `FilteredComparison.comp` proves Cor. 3.14 from local filtration/comparison inputs; `DiagramContext.map_preserves_spectator` fixes all exterior cube indices for every local chain map; actual mixed-sign RIII and geometric identification remain open |
| K.4.cert | movie moves as local certificates (Bar-Natan arXiv:math/0410495 Section 8.3): for each move, after bending, the local Hom space of degree `(0, 0)` chain maps modulo homotopy is of rank one, and one named coefficient of each side equals `1` | not stated | one file per move family under `Lib/Gl2/Tangle/Movie/` | T | XL | K.4.D, K.4.R1-R3 | todo | needs the Reidemeister maps as data first; the sign is the coefficient check, not the rank statement |
| C1.movie | movie-functor fields of `FunctorialGl2Theory` needed by the lasagna construction (C5a): link homology of a framed link from the disk category, cobordism maps, invariance under isotopy, sweep-around | not stated | `Lib/Interfaces/Gl2Disk.lean` | field | M | K.4.D, K.7 | todo | the interface currently has no movie functor; adding fields changes a shared structure and its instance in `Lib/Gl2/Disk.lean`, so coordinate with the `Lib/Gl2/` owner |
| K.4.tools.coefficient.entry | homotopy-invariant coefficient-one tests | `Cx.homotopic_entry`, `FoamCat.movieCoefficient` (planned) | `Lib/Gl2/Tangle/Movie/Coefficient.lean` | D+T | M | K.4.cert.core | partial (mmtools, #230) | proved entry invariance and coefficient-one scalar/comparison tests in a faithful generic fibre; actual R1/R2 inverse-cancellation coefficients +1; full MM clips/Hom bounds remain open |
| K.4.tools.hom.base | single-term Hom certificates after cancellation | `Cx.singleSimpleLocalHom` (planned) | `Lib/Gl2/Tangle/Movie/SingleHom.lean` | D+T | M | K.4.cert.core | partial (mmtools, #227) | proved single-term certificate constructor, unique scalar, cancellation comparison and free rank-one example with finrank one; actual foam lattice bound remains open |
| K.4.tools.normalization.audit | ETW normalization comparison and sign ambiguity | `Cx.negatedHEquiv` (planned) | `Lib/Gl2/Tangle/Movie/NormalizationAudit.lean`, `blueprint/notes-mmtools-normalization.md` | D+T | M | K.4.D.Rmaps | partial (mmtools, #235) | proved inverse-test sign ambiguity with rfl/decide examples; exact ETW orientation/evaluation comparison remains open |
| K.4.cert.core | formal movie evaluation and the algebraic local-certificate implication | `Movie.map`, `inContext_homotopic`, `Cx.SimpleLocalHom`, `Cx.LocalHomReduction.ofHEquivs`, `compare_one`, `movie_comparison_in_context` | `Lib/Gl2/Tangle/Movie/{Basic,Certificate}.lean` | D+T | M | K.4.D.syntax, K.4.D.Morse | done | k4d; no sorry; `Event` and its matrices are explicit parameters, no concrete Reidemeister instance or MM claim |

### Shared movie tools (owner mmtools)

| Id | Tool | File | Status | Scope |
|---|---|---|---|---|
| K.4.tools.placement | composed, bent and overlapping presented placements | `Lib/Gl2/Tangle/Movie/Placement.lean` | partial (mmtools, #222) | proved context functor laws, closure exteriors, endpoint transport, disjoint naturality and placed antiparallel R2 example; common bent/overlap MM endpoints and geometric isotopy remain open |
| K.4.tools.hom | concrete local Hom simplicity | `Lib/Gl2/Tangle/Movie/` | partial (mmtools, #227) | single-term reduction constructor and free rank-one example proved; actual generated foam lattice bound remains open |
| K.4.tools.coefficient | coefficient-one computations | `Lib/Gl2/Tangle/Movie/` | partial (mmtools, #230) | raw generic-fibre coefficient-one detection and R1/R2 cancellation examples proved; full MM clips remain open |
| K.4.tools.normalization | ETW comparison audit | `Lib/Gl2/Tangle/STATUS.md` | blocked (mmtools, #235 audit) | orientation/mirror/evaluation dictionary to ETW is missing; inverse identities do not fix event signs |

### Geometric movies (owner geomovies)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| K.12geo | F l.578-605, 692-713 | sizing and statement of geometric movies | `Lib/Movie/`, `blueprint/blueprint-movies.md` | D+T | XL | GM.0-GM.6 | done (sizing only, geomovies) | estimate 40-100k+ new lines; K.12 itself remains open; supplied syntax contracts are not a realization construction |
| GM.L0 | F l.588, 698-700 | `Movie.exists_regularLevel_avoiding`, `dense_commonRegularLevels` | `Lib/Movie/RegularLevels.lean` | T | S | TauCeti Sard | done | no sorry; countably many functions, finite forbidden heights; does not prove overlap cylinders |
| GM.L1 | F l.601-605 | `Movie.Syntax.eval_eq_of_moves`, `eval_eq_of_isotopic` | `Lib/Movie/Contracts.lean` | D+T | S | Mathlib relation closure | done | logical descent only; explicit `Presents`, `Complete`, `Sound`, `Relative` obligations on unconstructed syntax |
| GM.0 | germ-to-collared manifold dictionary | | `Lib/Movie/` | D+T | L | `Lasagna.Surface`, TauCeti level manifolds | partial (gm0: global continuation and tubular converse) | partial: germ equivalence preserves the full differential; stationary germ/label/chart changes give existing isotopy; interior regular-level atlas, embedding and tangent kernel proved. Global no-hole atlas and equivalence with covering regular presentations proved in `Movie/ClosedSurface.lean`; radial boundary/product germs and smooth local collar coordinates proved in `Movie/RadialCollars.lean`; intrinsic smooth normal frames/bundle and the exact ambient-motion germ dictionary are proved in `Movie/{NormalFraming,GermTransport}.lean`. `Movie/Continuation.lean` now gives a global regular continuation across all input boundaries, its smooth atlas and tangent kernel, the topology of the punctured carrier, and an exact converse characterization of the germ conditions. `TubeGerm.lean` constructs actual defining maps and labelled fillings from full compatible tubular/product collars; `TubeExistence.lean` obtains product tubes from supplied normal-bundle coordinates. `SurfaceOrientation.lean` proves the unique pointwise tangent-first orientation. Remaining: half-space atlas on the punctured carrier, local constancy and boundary compatibility of the induced orientation, and relative tubular extension with prescribed normal differential for arbitrary collared framed embeddings |
| GM.1a | F l.590-591 | `Movie.exists_link_pole` | `Lib/Movie/Geometric.lean` | T | S | radial germ rank | done | proved directly from radial invariance and surjective derivative; no diagram or sweep-around theorem |
| GM.1 | framed oriented relative link diagrams and realization | `Movie.Syntax.Presents` specialized to links | `Lib/Movie/` | D+T | XL | GM.0, TauCeti polygons | partial (gm1: polygonal, spherical and pole-chart leaves) | common polygon projections, explicit polygonal realization, actual spherical-link smooth atlas/finite components and germ-preserving Euclidean pole charts proved; framed event specification frozen; actual normal-gauge changes and degree-n axis models proved; circle parametrizations, relative framed approximation/twist extension, endpoints, pole-change isotopy/sweep and geometric event models remain |
| GM.1e | F l.582-601, 1272-1283 | frozen framed event vocabulary and algebra adapter | `Lib/Movie/FramedVocabulary.lean` | D+T | M | gl2 Diagram, Morse, Movie; R-map endpoints | done (gm1: vocabulary interface only) | frozen boundary/sign/framing specification, enforced component transport and exact existing Movie adapter; geometric templates, R-map normalization and GM.1 realization remain open |
| GM.1b | F l.582-586 | `PolygonFamily.exists_ne_zero_isRegularProjection`, `.dense_setOf_isRegularProjection` | `Lib/Movie/PolygonProjection.lean` | D+T | S | TauCeti regular projections/double points | done (gm1: polygonal leaf) | one projection regular on the entire finite union, including mixed-component double points; no smooth germ/framing/relative realization claim |
| GM.1c | F l.582-586 | finite polygon-link realization and connected components | `Lib/Movie/PolygonLink.lean` | D+T | S | TauCeti SimplePolygon | done (gm1: polygonal realization) | closed embedding of a finite union of circles onto the actual disjoint support, compactness, finite connected components and common regular projection; no smooth-germ/framing/relative collar bridge |
| GM.1d | F l.582-586, 590-591 | finite connected components of the actual framed spherical link | `Lib/Movie/LinkCharts.lean` | D+T | S-M | TauCeti regular levels, radial derivative | done (gm1: actual spherical link) | rank-three combined framing/radius equation, explicit smooth one-manifold atlas and inclusion embedding; actual support compact, locally connected and has finite connected components; no circle parametrizations or diagram realization yet |
| GM.1f | F l.582-586, 590-591 | pole-chart transport of the actual framed spherical link | `Lib/Movie/LinkPole.lean` | D+T | M | GM.1a, GM.1d, TauCeti stereographic charts | done (gm1: chart comparison only) | actual compact smooth embedded carrier in three-space; unchanged rank-two normal germ, exact overlap and framing-differential transport, cocycle and diffeomorphism of projected carriers; no standard-orientation certificate, pole-change ambient isotopy or sweep theorem |
| GM.1g | F l.582-586, 596-598 | normal-germ rotation and integer twist models | `Lib/Movie/LinkTwist.lean` | D+T | M | GM.1d, complex normal coordinates | done (gm1: supplied-gauge realization and axis models) | actual support-preserving radial germ changes, exact framing differential and protected-region laws; integer powers and degree-n rotation loops reuse TauCeti; arbitrary componentwise relative extension/classification remains open |
| GM.2 | F l.582-598 | `Movie.Syntax.Presents` specialized to framed fillings | `Lib/Movie/Contracts.lean` | D+T | XL | GM.0, GM.1, Morse/Cerf | partial (gm2: relative ambient lift adapter) | supplied small ambient Morse lifts now yield actual isotopic embeddings with finite regular height bands; constructing lifts, projection strata, elementary events, slabs and labels remain |
| GM.3 | F l.599-601 | `Movie.Syntax.Complete`, `.Sound` for ball movies | `Lib/Movie/Contracts.lean` | D+T | XL | GM.2, surface projection singularities | partial (gm3: scalar Cerf and value-crossing leaves; projection classification open) | finite scalar degenerate times, birth-death directions and generic simple crossings for supplied finite value branches proved; full relative projection genericity, oriented/framed Carter-Saito templates and distant exchanges remain; see `blueprint/notes-gm3-path-genericity.md` |
| GM.4 | F l.585-598 | moving charts, label collars, spherical pole transport | `Lib/Movie/` | D+T | L-XL | GM.1-GM.3, K.7 geometry | todo | 4-10k lines; only specified placement paths; not all ball charts isotopic |
| GM.5a | F l.692-700 | `Movie.dense_transverseLevels` | `Lib/Movie/Geometric.lean` | T | M-L | GM.0, GM.L0 | done (gm3) | proved using the actual carrier regular-level atlas, Sard and tangent-kernel equation; rank three for `(S.f, height)`; no holes |
| GM.5b | F l.588-598, 700-701 | `Movie.exists_isotopic_balls_off_cut` | `Lib/Movie/Geometric.lean` | T | L | TauCeti shrinking/extension, GM.0 | partial (gm6: relative disc-placement adapter; existence open) | `DiscPlacement.lean` uses TauCeti relative ambient disc configurations to transport the entire filling off any supplied forbidden set; configurations from arbitrary collared input charts and regular cuts remain unconstructed; `exists_isotopic_balls_off_cut` remains sorry |
| GM.5 | F l.698-713 | relative cut descent and overlap cylinders/bands/corners | `Lib/Movie/Contracts.lean` | D+T | XL | GM.2-GM.4, GM.5a-b | todo | 7-18k lines; `Relative` states only relative presentation; completeness and pasting still needed |
| GM.6a | F l.587-601 | `Movie.isotopic_local_generation` | `Lib/Movie/Geometric.lean` | T | L-XL | relative fragmentation, actual intermediate fillings | partial (gm6: actual-filling adapter; fragmentation open) | `Motion.lean` constructs transported fillings; `Fragmentation.lean` lifts supplied finite supported ambient factors and the terminal germ/reindex change; existence of factors and `isotopic_local_generation` remain sorry |
| GM.6b | F l.601-605, 700-713 | substitution, rounding, bends and pasting realization | `Lib/Movie/` | D+T | L-XL | GM.3, GM.5 | todo | 2.5-6.5k lines; includes common-surface compatibility for three caps |

### GM.2/GM.3 leaves (gm3)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| GM.2h | F l.582-598 | relative Morse heights and finite regular bands | `Lib/Movie/Height.lean` | T | S | TauCeti relative Morse, critical bands | done (gm3: scalar leaf) | relative Morse perturbation stationary near a closed set and finite regular height bands; several critical points can share one value; embedded perturbation/projection strata remain |
| GM.2e | F l.587-598 | relative small ambient displacements and embedded height-band realization | `Lib/Movie/{EmbeddedPerturbation,FramedPerturbation,EmbeddedHeight}.lean` | D+T | S-M | TauCeti perturbation/isotopy extension, GM.2h | done (gm2: conditional adapter) | no sorry; fixes the exterior, transports full framed germs/holes; finite regular bands after a supplied small ambient Morse lift; no generic-lift existence or event classification |
| GM.3t | F l.599-601 | support-relative ball presentation/completeness targets | `Lib/Movie/BallContracts.lean` | D | S | GM.1 frozen syntax, `RealizesMotion` | done (gm3: statements only) | explicit fixed-ball/open-collar motions, adapted intermediate movies, realization/coherence and presentation/completeness/soundness targets; no inhabitant or Carter-Saito list |
| GM.3h | F l.587-601 | `exists_relativeScalarCerf`, `finite_degenerateHeightTimes`, `exists_birthDeathDirection` | `Lib/Movie/ScalarCerf.lean` | T | S | TauCeti Cerf relative/persistence | done (gm3: scalar leaf) | compact Euclidean region, ends of parameter interval fixed, finitely many degenerate critical times and explicit kernel/cubic/unfolding data; no spatial collars, critical-value separation, embedded projection or movie classification |
| GM.3v | F l.587-601 | `ae_simpleValueCrossings`, `exists_small_simpleValueCrossings` | `Lib/Movie/ValueCrossings.lean` | T | S | TauCeti equal/lower-dimensional Sard, Haar disintegration | done (gm3: supplied-branch scalar leaf) | arbitrarily small independent constant offsets of finitely many differentiable value paths give transverse, nonsimultaneous crossings, finite on compact parameter sets; no branch construction, fixed ends/collars, or embedded realization |

### Recognition (owner `Lib/HomotopySphere/`)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| T.0 | | `ClosedSmooth4`, `standardS4` | `Lib/Topology/Manifold4.lean` | D | S | | done | |
| T.1 | | `ratHomology_finite` | `Lib/Interfaces/HomotopySphere.lean` | T | L | | done | via `Lib/HomotopySphere/Finiteness.lean` (compact smooth manifolds are retracts of finite unions of balls); degree two is used by T.4 |
| T.2 | Hurewicz, X l.906 | `intHomology_one_isZero` | same | T | M | | done | via `HomotopySphere.isZero_singularHomology_one` |
| T.3 | X l.905 | `intHomology_three_isZero` | same | T | XL | | done | replaces `intHomology_three_isZero_and_two_free`; freeness of `H₂` is no longer needed |
| T.4 | X l.905-906 | `intHomology_two_isZero_of_eulerChar` | same | T | L | T.1 | done | replaces `eulerChar4_eq`; via `HomotopySphere.isZero_singularHomology_two_of_euler` |
| T.4' | | `isZero_of_free_of_finrank_eq_zero` | same | T | S | | done | no longer used |
| T.5 | Hurewicz, Whitehead, X l.906-907 | `homotopyEquiv_sphere_of_homologySphere` | same | T | XL | | done | via `HomotopySphere.homotopyEquiv_sphere_of_isZero_singularHomology_two` |
| T.6 | X l.903-907 | `isIntegralHomologySphere4_of_eulerChar`, `homotopyEquiv_sphere_of_simplyConnected_of_eulerChar` | same | T | S | T.1-T.5 | done | |

### Layer F (paper F)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| F.1 | web/foam bicategory F l.1181-1200 | `FunctorialGl2Theory.disk` | `Lib/Interfaces/Gl2Disk.lean` | D (C1) | L-XL | | done | owner `Lib/Gl2/`; `T = 0` only; `disk m` is the arc category `Arc₀.dgCat` on the matching webs, not all disk webs (`Lib/Gl2/Disk.lean`) |
| F.2 | Lemma F:2.2 F l.1201-1247 | `Matching`, `Matching.circleCount`, `arcRank`, `FunctorialGl2Theory.hom_h`, `.hom_rank`, `.generate`; `FunctorialGl2Theory.end_web` | same | F, T | M-L | F.1 | done | proved for the model of `Lib/Gl2/Disk.lean` (`Matching.finrank_homDeg_toArc`, `Arc₀.isInternal_homDeg`); `end_web` done, using the added field `hom_finite` (Astra review item 7) and `Matching.circleCount_self` |
| F.3 | marking F l.1272-1306 | `ClosedEvaluation.evalFilling` (field, on fillings, with the three skein relations); `ClosedEvaluation.fromLasagna` (definition, by `Skein.lift`) | `Lib/Gluing/Theory.lean` | D (C3) | M-L | F.1, F.2 | todo | only the closed evaluation is recorded |
| F.4 | coherent planar action F l.1307-1454 | `CoherentDiskAlgebra` | same | D (C2) | XL | F.1-F.3 | todo | NO FAITHFUL STATEMENT, see Section 4 |
| F.5 | Lemma F:2.1 F l.1045-1180 | `CoherentDiskAlgebra` | same | D (C2) | XL | F.4 | todo | NO FAITHFUL STATEMENT |
| F.6 | reflection, adjunctions, turns F l.1455-1546 | `CoherentDiskAlgebra.turn`, `.turn_ff` | same | D+F (C2) | XL | F.4, F.5 | todo | dg shadow only |
| F.7 | Def `C(M;p)`, `A(S)` F l.313-376 | `FaceTheory` | same | D (C3) | XL | F.4-F.6 | todo | closed faces only |
| F.8 | Theorem F:1.1(1)-(3) F l.237-266 | `FaceTheory.generate`, `Excision`, `Excision.glue` | same | F | XL | F.7 | todo | (2) band adjoints not recorded |
| F.9 | Theorem F:1.1(4) first paragraph F l.267-280 | `ClosedEvaluation`, `.V`, `.evalFilling`, `.pos`, `.evalFilling_pos` (fields); `.fromLasagna`, `.torusPos`, `.fromLasagna_torus` (derived, `torusPos` is `pos` of `Filling.torusPairs`); `VacuumSewing.eval` | same | D+F | L-XL | F.8, F.3 | todo | |
| F.10 | Lemma F:1.2 F l.726-860 | (inside C3 and C8) | | | XL | F.8, F.6 | todo | NO SEPARATE STATEMENT; used at X l.1997 for cut conventions |
| F.11 | Theorem F:1.1(4) second paragraph F l.281-287 | no constructor field | | | XL | F.9, F.10 | out of scope | universal decomposition invariance removed; F l.284-286 allows fixed-decomposition filling map |
| F.12 | lifts, orbit decomposition F l.922-996 | `FaceTheory.Link` (lifted links) | same | D | L | F.8 | todo | orbit decomposition not recorded |
| F.13 | Prop F:3.1 F l.1614-1724 | (inside C4) | `Lib/Gluing/Sweep.lean` | | XL | F.4-F.6, F.2 | todo | NO SEPARATE STATEMENT |
| F.14 | Lemma F:3.2 F l.1734-1780 | (inside C4) | same | | L | F.13 | todo | NO SEPARATE STATEMENT; matrix part is an S target |
| F.15 | Prop F:3.5 affine part F l.2055-2086 | (inside C4) | same | | L | F.8-F.11, F.13 | todo | NO SEPARATE STATEMENT |
| F.16 | Prop F:3.6 F l.2103-2171 | (inside C4) | same | | M-L | F.15 | todo | NO SEPARATE STATEMENT |
| F.17 | Lemma F:4.1 F l.2245-2370 | (inside C4) | same | | L | F.2, F.8 | todo | NO SEPARATE STATEMENT |
| F.18 | Lemma F:4.2 F l.2371-2392 | (inside C4) | same | | M | F.17 | todo | NO SEPARATE STATEMENT |
| F.19 | Lemma F:4.3 F l.2418-2442 | `totalResidue`, `totalResidue_mul`, `dvd_of_totalResidue_eq_zero` | `Lib/Algebra/Toolkit.lean` | D+T | S-M | | done | early target |
| F.20 | Theorem F:4.4 F l.2456-2499 | `SweepTheory` (`.Word` a group, `.coeff_deg`, `.coeff_inv`, `.coeff_conj`, `.coeff_one`, `.width_one`, `.width_vac`, `.pole_bound`, `.leading`; trace identities at the vacuum: `.Lift`, `.vacT`, `.vacT_one`, `.vacT_conj`, `.vacT_comm`, `.vacT_trace`, `.vacValue_paired`) | `Lib/Gluing/Sweep.lean` | D+F | XL | F.8, F.12-F.19 | todo | constructed inside C8. Bidegree `(2m, -2m)` of the leading coefficient follows from `coeff_deg`. The interface does not characterise sweeps (second review, item 1): widths are not geometric intersection numbers because `FaceTheory.Link` has no geometry; the trace identities are recorded only at the vacuum |
| F.21 | Lemma F:5.1 F l.3001-3048 | `support_tensorProduct_subset` | same | T | S (full M-L) | | done | simplest case only |
| F.22 | Lemma F:5.2 F l.3052-3079 | (inside C4) | same | | M | F.20 | todo | NO SEPARATE STATEMENT |
| F.23 | Section F:5.2 F l.3088-3112 | `SweepTheory.vacValue`, `.vacValue_class` | same | D+F | L | F.20 | todo | |
| F.24 | Section F:5.3, Lemma F:5.3 F l.3113-3179 | `VacuumSewing.locEnd`, `PolygonModule.fin` | `Paper/Sewing.lean`, `Paper/Polygon.lean` | D | M-L | F.20 | todo | localizations are data |
| F.25 | Lemmas F:5.4, F:5.6 F l.3235-3513 | (inside C8, torus band) | | | L | | todo | NO SEPARATE STATEMENT |
| F.SA | Independent algebra of F.14-F.24 | `RankTwoTrace.det_mul`, `.paired_mul_det`, `Crossing.passage_intertwines`, `PoleSeries.leading_mul_unit_mod`, `bijective_smul_of_unit_mod`, `LengthFiltration.locallyNilpotent`, `isUnit_unit_sub`, `traceAlgebra_isIntegral` | `Lib/Gluing/SweepAlgebra/` | D+T | M | Mathlib | done | PR #96; no sorry; geometric sweep construction, smoothing cones, bar comparisons, pseudocharacter realization and categorical localization remain inputs; precise obligations in directory README |
| F.26 | F:6.1-F:6.9 F l.3562-4267 | none | | | L-XL | | todo | not needed for the headline |

### Part I (X Sections 2-3)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| I.1 | bundle `O`, seams, slots X l.467-523 | `KnotBarSphere.cutY` | `Paper/Construction.lean` | D (C6) | L | | in-progress (mfdbars: steps 1–3) | Route B: Table 1 and bar coefficients done (#113); seams 1,2 done (#123); seam 6 half-turn collar and local exceptional section done (mfdseam, #225); remaining global seam markings open; outer slots done #203; seam 7 corner extension done #178; stationary slots and polygon circuits done #160; bars reserved to mfdbars; step 4 reserved to mfdpi1 |
| I.2 | Table 1 X l.580-609 | `seamEuler` | same | D | S | I.1 | done | |
| I.3 | bars, matches, (2.2), Table 2 X l.610-656 | `barSeams`, `barTwistSum`, `barTwistSum_eq` | same | D+T | S | I.1, I.2 | done (combinatorics and shear boundary degrees); in-progress (mfdbar: geometric bar instances and concrete attachments) | `PantsDegree.lean`: actual boundary degrees and zero-sum extension proved; `BarPantsCollar.lean`: smooth sheared geometric collars, disjoint paired attaching map, actual section winding and cuff formulas proved; `BarAttachment.lean`: simultaneous open attachment, exact overlaps, native-model smoothness and conditional Hausdorffness proved; `BarFourModel.lean`: standard real-four atlases and conditional smooth attachment manifold proved; concrete seam inputs, bar instances and full geometric matches remain |
| I.4 | polygon circuits, monodromy X l.658-715 | `matchMatrix`, `matchMatrix_two_one_sq`, `_one_two_sq`, `_one_cube`, `_zero_sq`; `KnotBarSphere.euler` | `Lib/Algebra/Trace.lean`, `Paper/Construction.lean` | T, F | S+M | I.3 | done (matrices), todo (`euler`) | |
| I.5 | `X = W ∪ caps = O ∪_Y Z` X l.457-462, 711-715 | `KnotBarSphere.X`, `.o`, `.cap`, `.cap_pos`, `.cap_disjoint` | `Paper/Construction.lean` | D (C6) | M | I.1-I.4 | todo | |
| I.6.vk | groupoid van Kampen for open attachments X l.718–732 | | `Paper/Manifold/OpenGlueVanKampen.lean` | T | M | I.1, I.6 | done (mfdpi1: open-gluing pushout) | full-groupoid pushout and marked-basepoint pushout proved for every OpenGlue attachment, retaining component-meeting hypotheses; instantiation for exterior W still awaits geometric bars |
| I.6 | presentation (2.4)-(2.5) X l.732-745 | `KnotBarSphere.exterior_free` | same | F | M | I.1 | in-progress (mfdpi1) | first Artin comparison and global corner relation proved; two planar enclosing-word comparisons open; owner `Topology/` |
| I.6.corner | global basing for the corner relation X l.740-743 | | `Paper/Manifold/NodeCircle.lean` | T | M | I.6 | done (mfdpi1: global corner relation) | `NodeCircle.lean` compares the triangular node base loop with the small C circle through the two star-convex slit charts; both semicircles agree pointwise with filling coordinates; `ospace_corner` proves x₇=q⁻² with the marked q basing, without either remaining planar enclosing-word comparison |
| I.7 | self-transport X l.746-760 | `KnotBarSphere.exterior_free` | same | F | M | I.3 | todo | owner `Topology/` |
| I.8 | Lemma 2.1 X l.761-815 | `KnotBarSphere.exterior_free` | same | F | M | I.6, I.7 | todo | owner `Topology/` |
| I.9 | Theorem 2.2 X l.816-856 | `KnotBarSphere.exterior_free` | same | F | M | I.8, I.2, I.4 | todo | owner `Topology/` |
| I.10 | knot bar `H(K)`, (2.6) X l.857-888 | `BarGroups`, `normalClosure_eq_top_of_amalgam` | same | D+T | M | | done (group theorem and geometric input interface); todo (instances) | `Manifold/KnotBarPiece.lean`: actual collars/loops, marked (2.6) comparison as input, self-circle normal generation and smooth attaching collars proved; no unknot or satellite instance |
| I.11 | Proposition 2.3 X l.889-907 | `KnotBarSphere.simplyConnected`, `.euler`, `KnotBarSphere.homotopyEquiv_sphere` | same | F, T | M | I.9, I.10, T.6 | done (theorem), todo (fields) | |
| I.12 | `D(n)`, `K(p)` X l.926-963 | `KnotBarSphere.bars`, `.companion₁`, `.companion₂` (parameters `p₁ p₂`) | same | D (C6) | M | | done (peripheral gluing group); todo (geometric exteriors) | `Manifold/Satellite{Group,Filling}.lean`: concrete peripheral quotient, universal property, normal generation from constituent certificates, and cyclic-companion filling equivalence; the geometric link `L` and companion exteriors are not formalized |
| I.13 | surgery description X l.964-978 | none | | | M | | todo | off path |
| I.14 | Lemma 3.1 X l.991-1007 | `IsReduciblePair`, `companion_central`, `companion_active`, `two_add_add_inv_ne_four` | `Paper/Characters/Companion.lean` | | S-M | | done (irreducible case), todo (reducible case is trivial: topology of the satellite) | off path; owner `Paper/Characters/` |
| I.15 | passing to the double twist knot X l.1009-1027 | `MatchedPin.ρ`, `.tr_c`, `.tr_C` | `Paper/MatchedPin.lean` | D+F (C7) | M | I.12 | todo | owner `Paper/Characters/` |
| I.15r | link-companion gluing meridian regularity X l.1025, 2130-2138 | `BarGroups`, `MatchedPin` | `Paper/Construction.lean`, `Paper/MatchedPin.lean` | D+F (C7) | S | I.15 | done (interface) | `BarGroups.gluingMeridian`, `.gluingMeridian_mem`, `MatchedPin.regular_gluing`; X l.1025, generic `s = tr W` in Section 3.2; pin construction remains an obligation |
| I.16 | identities (3.2)-(3.4) X l.1040-1066 | `doubleTwistWord`, `trace_doubleTwistWord`, `doubleTwistWord_mul_sub`, `chebS`, `pow_eq_chebS` | `Lib/Algebra/Trace.lean` | T | S | | done | proved from `Paper/Characters/Trace.lean`, `DoubleTwist.lean` (which also have (3.3), (3.4), the `ℤ`-indexed Chebyshev form and the matrix realisation) |
| I.17 | genus of the `D(n)` curve X l.1068-1078 | `Characters.DoubleTwist.rational_constant` (external, sorry), `chebS_eq`, `doubleTwistCurve_rational_constant`, `doubleTwistCurve_rational_constant_neg` | `Paper/Characters/DoubleTwistCurve.lean` | T | XL (external) | I.16 | done (both signs, from the external statement); external statement todo | external: Macasieb-Petersen-van Luijk, stated for `n = ±2p`, `p ≥ 5` prime |
| I.18 | `h` generically nonzero X l.1079-1101 | `MatchedPin.generic`, `.h_def`, `.H'_def` | same | F (C7) | XL | I.17 | todo | hyperbolic geometry input; explicit longitude `DoubleTwist.longitude_commute` (`Recovery.lean`), external statement `External.longitude_trace_ne` |
| I.19 | varying the prime X l.1103-1116 | `DetectionSetup.p₁`, `.p₂`, `.prime₁`, `.prime₂`, `.distinct`, `.five_le₁`, `.five_le₂` | `Paper/Detection.lean` | D | M | I.16-I.18 | todo | polynomial step proved: `eq_zero_of_vanish_on_curves` (`Recovery.lean`), `DoubleTwist.limit_point` |
| I.20 | matching equations (3.6)-(3.7) X l.1117-1152 | `MatchingEquations`, `trace_commutator`, `trace_commutator_sub_two`, `PolygonMatched`, `MatchedPin.eqs`, `.matched`, `.Z_def` | `Lib/Algebra/Trace.lean`, `Paper/MatchedPin.lean` | D+T | S | | done (identities), todo (pin fields) | early target |
| I.21 | Proposition 3.2(1) X l.1153-1207 | `matchingJacobian`, `MatchedPin.dense`, `.jacobian`, `MatchedPin.exists_tangent` | `Paper/MatchedPin.lean` | F, T | M | I.15-I.20 | done (`exists_tangent`), todo (pin fields) | density: `not_isReduciblePair_of_trace_commutator`, `trace_eq_zero_of_normalizes_torus`, `isIntegral_tr_of_pow_eq_one` proved; `External.zariski_dense_SL2` external |
| I.22 | Proposition 3.2(2) X l.1208-1313 | `ExternalWord`, `ExternalWord.eval`, `BarGroups.piece`, `.incl`, `MatchedPin.rigid` | same, `Paper/Construction.lean` | F (C7) | L | I.17, I.20, I.21 | todo | restricted to external words (review item 1); partial results in `Paper/Characters/Matching.lean`; degree 36 on a nonempty Zariski open set proved in `GenericOpen.lean` (`exists_open_j_degree`) and descended to the knot data `(c, C, h, H')` in `Descent.lean` (`exists_open_j_degree_descended`), external inputs in `External.lean` |
| I.23 | Prop 3.2(3), Prop 3.3 X l.1164, 1327-1414 | `Characters.matched_family_constant` (3.2(3)), `exists_prime_congruent`, `SL2.pow_eq_one_of_eigenvalue`, `SL2.zpow_eq_zpow_of_modEq`, `natDegree_minpoly_dvd`, `pow_dvd_natDegree_minpoly` | `Paper/Characters/Matching.lean`, `Paper/Characters/GoodPrime.lean` | T | L | | partial | off path except through I.24; proved: choice of the primes (Dirichlet), periodicity at the auxiliary points, survival of the `ℓ`-part of a degree; not formalised: the statement of Proposition 3.3, cyclotomic degrees and disjointness, good reduction and henselian lifting |
| I.24 | Proposition 3.4 X l.1456-1629 | `NarrowMarking`, `MatchedPin.marking` | same | D+F | L-XL | I.21-I.23 | todo | `NarrowMarking` restated on a triangulation with `g + 1` vertices, genus at least two, cuffs in single vertex groups (review item 9), eigenvalue ratios in `AlgebraicClosure k` (review 2 finding 2), with `NarrowMarking.pants_relation` and `NarrowMarking.transcendental_sq_trace` proved; group theory of the proof in `Paper/Characters/Marking.lean`, Galois step (distinct quadratic characters give multiplicative independence) in `Paper/Characters/Galois.lean`, external inputs in `External.lean` |

### Part II (X Sections 4-6)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| II.1 | Claim 4.0 X l.1742-1816 | `AnnularTheory.Ann`, `.core`, `.cores_generate`, `.hom_h`, `.end_rank`; `AnnularComparison` (`.closure`, `.closure_trace`, `.closure_span`), `exists_annularComparison`, `PolygonData.annularTie` | `Paper/Annular.lean`, `Paper/AnnularClosure.lean` | D+F (C9) | M-L + XL | F.8, F.2, F.12, F.18 | todo | the coend formula X l.1752-1760 in length zero and `h = 0`; the full `HH(B(P, Q))` needs Hochschild complexes |
| II.2 | formula (4.1) X l.1818-1832 | `AnnularTheory.surface`, `.fibre`, `.formula_4_1` | same | D+F | M + XL | II.1 | todo | only the bounds are typed |
| II.3 | formula (4.2) X l.1836-1847 | `sqTrace`, `sqTrace_eq`, `sqTrace_smul`; `PolygonModule.fin_pair`, `.scalar_empty`, `.scalar_pair`; theorems `.thm_10_6_torus`, `.fin_torus` | `Lib/Algebra/Trace.lean`, `Paper/Polygon.lean` | T, F | S + XL | II.2, F.20 | done (algebra), todo (locality and scalar normalization), done (`thm_10_6_torus`, `fin_torus`) | |
| II.4 | Lemma 4.1 X l.1856-1961 | `AnnularTheory.seam`, `.fibrePow`, `.lemma_4_1` | `Paper/Annular.lean` | D+F | S-M + XL | II.2, II.3, F.17 | todo | cable seam clause not typed |
| II.5 | cuts, words, `W^ini`, width X l.1984-2028 | `VacuumSewing.sweeps`, `.Wini`, `.toIni`, `.Wzero`, `.zeroIncl`, `.extWord`, `.pinned`, `.capWord`, `.torus_sweep` | `Paper/Sewing.lean` | D (C8) | XL | F.9, F.10, F.20, F.24, I.24 | todo | NO FORMULA IN SOURCE; `pinned` ties `R` to the pin on external words; `torus_sweep` identifies the vacuum value of the polygon sweep with the paired torus insertion |
| II.6 | Theorem 5.A X l.2032-2253 | `VacuumSewing.thm_5A` | same | F | XL | II.5, F.20-F.24, I.22, I.24 | todo | statement, inputs and the thin steps (persistence, realization) written out in `blueprint/sec5-6.md`; algebraic steps proved in `Lib/Algebra/Support.lean`; the field stays a property of carriers until `W^ini` is defined |
| II.7 | `W`, comparison X l.2254-2362 | `VacuumSewing.W`, `.zeroToW` | same | D | XL | II.6, F.24, F.25 | todo | NO FORMULA IN SOURCE |
| II.8 | Theorem 5.B X l.2397-2691 | `VacuumSewing.torusBand`, `.line`, `.thm_5B_generate`, `.thm_5B_orthogonal` | same | D+F | XL | II.2-II.4, F.17, F.18, F.24, F.25 | todo | stacking and seam offsets not typed |
| II.9 | charge groups X l.2692-2794 | `VacuumSewing.Charge` | same | D | S | II.8 | todo | carrier only |
| II.10 | Proposition 5.1 X l.2719-2762 | `VacuumSewing.R`, `.pt`, `.locEnd`, `.seamAlg`, `.slotAlg`, `.seamToR`, `.slotToR`; `Excision` | same | D | L | II.8, II.9, F.25 | todo | graph tensor recorded as functors only |
| II.11 | Proposition 5.2 X l.2795-2844 | none | | | S-M | | todo | off path |
| II.12 | Proposition 5.3 X l.2851-3015 | none | | | XL | | todo | off path |
| II.13 | `W^e`, Proposition 5.4 X l.3016-3082 | `VacuumSewing.We`, `.incl0`, `.proj0`, `.prop_5_4` | same | D+F | L | II.10, II.8 | todo | direct-summand step is the bar splitting of H.9 (`blueprint/sec5-6.md`, Section 5) |
| II.14 | Lemma 6.1(i) X l.3147-3193 | `VacuumSewing.We` (identified with `W^red`) | same | D | S | II.13 | todo | NO SEPARATE STATEMENT |
| II.15 | `V(U)`, Lemma 6.2 X l.3194-3242 | `VacuumSewing.Wvert` | same | D | L-XL | F.8 | todo | NO SEPARATE STATEMENT |
| II.16 | Lemma 6.3 X l.3244-3272 | `VacuumSewing.Wvert` | same | D | M-L | II.15 | todo | NO SEPARATE STATEMENT |
| II.17 | Lemma 6.4 X l.3274-3375 | `VacuumSewing.Wvert` | same | D | L | II.8, II.15 | todo | NO SEPARATE STATEMENT |
| II.18 | Proposition 6.5 X l.3376-3420 | `VacuumSewing.prop_6_5`, `.prop_6_5_qi` | same | D+F | L | II.14-II.17 | todo | |
| II.19 | Lemma 6.6 X l.3464-3530 | `VacuumSewing.WvertA`, `.locMid`, `.lemma_6_6` | same | D+F | L-XL | II.6, II.18, F.21, F.23 | todo | proof structure checked in `blueprint/sec5-6.md`, Section 4; uses `exists_mem_of_subsingleton_localizedModule`, `two_mul_sq_eq_zero_of_belt` |
| II.20 | Lemma 6.7 X l.3549-3718 | `VacuumSewing.vertA` | same | D | L | II.15, II.3 | todo | NO SEPARATE STATEMENT |
| II.21 | `R, K, N`; Theorem 6.8 X l.3719-3788 | `VacuumSewing.Kmod`, `.N`, `.vertA`, `.kO`, `.torusN`, `VacuumSewing.vert` (composite of `prop_6_5`, `locMid`, `vertA` on cohomology), `VacuumSewing.Wclv` | same | D | M | II.16, II.18-II.20 | todo | see `blueprint/sec5-6.md`, Section 5 |

### Part III (X Sections 7-10)

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| III.1 | see H table | | | | | | | |
| III.2 | Proposition 7.2 X l.3934-4201 | `AnnularTheory.hom_h`, `.hom_delta`, `.end_rank` | `Paper/Annular.lean` | F (C9) | XL | II.1, F.2, F.8 | todo | owner `Paper/PlanarHom/`; spheres with 2-4 holes not typed; split into III.2a-III.2f |
| III.2a | degrees in the cut complex X l.4035-4057 | `PlanarHom.twiceDelta_nonneg`, `PlanarHom.twiceDelta_eq_zero_iff` | `Paper/PlanarHom/Degree.lean` | T | S | | done | arithmetic only; the degree formula itself is part of III.2c |
| III.2b | propagation along a track X l.4059-4114 | `PlanarHom.Spine.Word.not_respects_endFace`, `.endFace_eq_cases`, `.endFace_fiber`, `.not_digon_endFace`, `PlanarHom.Spine.respects_of_closed`, `PlanarHom.Spine.respects_of_endBoundary` | `Paper/PlanarHom/{CutWords,Propagation,Cycle}.lean` | T | L | | done | sign-independent; tested by `Paper/PlanarHom/Model.lean` |
| III.2c | cut complex of a spine, model faithfulness X l.4016-4062 | `PlanarHom.CutComplexModel` and its extension `PlanarHom.CutComplexTensorModel` (construct an instance for the spine data of two multicurves in normal form, with a quasi-isomorphism from the Hom complex of the two planar generators to `C`) | `Paper/PlanarHom/{Recovery,TensorModel}.lean` | D | L-XL | F.1, F.2, F.8 | partial (annular: normalized complex and Catalan identity sector); partial (annular: cut stacking/core presentations, unreduced differential; model open) | annular prerequisite: `Lib/Homological/Hochschild/{Words,Boundary,Chains,Identities,Differential,Descent,Grading,Complex}.lean` and `Lib/Annular/{ArcChains,RelativeChains}.lean` construct the actual positive and relative normalized cyclic tensor GComplex of the matching category, including multilinear boundary descent, internal bigrading and square-zero; `Lib/Annular/Normalization.lean` proves the scalar identity degree-zero category and the relative arrow quotient/positive-weight equivalence; `Hochschild/{Unreduced,Normalization,RelativeComplex}.lean` prove the actual relative quotient/positive chain isomorphism, an idempotent normalization projection, and its exact degenerate kernel; `Lib/Annular/IdentitySector.lean` identifies bidegree-zero chains with the free module on matching identities, and `Paper/PlanarHom/AnnularIdentityRank.lean` proves Catalan chain/cohomology rank for both presentations; no cut-model instance or Hom quasi-isomorphism yet (see `Lib/Annular/STATUS.md`). Owner `Lib/Gl2/` for the general spine; the fields are the complete list of facts about basis words and faces that III.2b, III.2d use: (1) `A → C` injective and degree-reflecting; (2) no chains in `δ < 0`; (3) `δ = 0` chains spanned by `Spine.Word` (flip bars, undotted digons); (4) the coefficient of each undotted flip-letter basis word in `d` of a degree-zero word is the sum of unit signs over the ports whose end face it is; (5) `A` is spanned by track-respecting basis words. The extension `CutComplexTensorModel` adds the internal bar faces and the tensor structure used by III.2e: (6) track labels `τ` with `Respects ↔ Preserves τ`, and the bidegree `(-r, r)` of a degree-zero word of bar length `r`; (7) `cross`, `cross_d`: the coefficient in `d` of a degree-zero chain of `A` on a basis word containing the product of two adjacent flips in different tracks is the unit-signed sum over the words with that internal face (`Spine.crossBoundary`); (8) `P`, `aw`, `aw_d`, `aw_unsorted`, `aw_deg`, `aw_indep`: the Alexander-Whitney chain map from `A` to the tensor product `P` of the annular cut complexes of the tracks, which on `δ = 0` kills unsorted words and is injective on sorted ones; (9) `bs`: the Brundan-Stroppel bound for `P`, which follows from the bound on each track by `GComplex.BrundanStroppelBound.tensor`. The surface Hom complex is not typed in the skeleton |
| III.2d | no degree-zero cycles in `C/A`; placement cofiber bound X l.4114, 4128-4130 | `PlanarHom.CutComplexModel.mem_range_of_d_mem_range`, `.cocycle_mem_range`, `.cone_cohGE` | same | T | M | III.2b, III.2c | done | `cone_cohGE` inherits `sorryAx` from the proof fields of `GComplex.cone` (H table) |
| III.2e | `A` is the tensor product of the annular Hom complexes X l.4062-4067, 4115-4127 | `PlanarHom.nonInterleaving_of_monotone_antitone`, `PlanarHom.nest_of_trackwise`, `PlanarHom.trackwiseEquiv`, `PlanarHom.Spine.respects_iff_track`, `PlanarHom.Spine.Planar` | `Paper/PlanarHom/{Tracks,TrackOrder,SwapMid,Shuffle,TensorModel,TensorBound,VertexSplit}.lean` | D+T | L | III.2c, F.2 | partial | owner `Paper/PlanarHom/`; done: two tracks cross an edge in the same order on both levels (`Spine.Planar.same_order`, from local planarity of the strand intervals, `Spine.Planar`), track labels do not interleave (`Spine.Planar.nonInterleaving_track`), track-respecting matchings are chosen track by track (`Spine.Planar.trackwiseEquiv`). Lowest-degree Künneth is `PlanarHom.ker_rTensor_inf_ker_lTensor` (`Paper/PlanarHom/BottomKunneth.lean`). Done on `δ = 0` (the part used downstream), from the interface `CutComplexTensorModel` of III.2c: adjacent flips in different tracks can be exchanged (`PlanarHom.swapMid`, `Spine.Word.swap`); a `δ = 0` cocycle of `A` is determined by its sorted words, i.e. is a shuffle (`Spine.bar_length_of_sorted`); hence `CutComplexTensorModel.bar_length_of_cocycle` and `CutComplexTensorModel.brundanStroppelBound` ("At weight zero only length zero contributes", X l.4130). The Brundan-Stroppel bound passes to tensor products of complexes with chains in `δ ≥ 0` by lowest-degree Künneth (`GComplex.BrundanStroppelBound.tensor`, `Paper/PlanarHom/TensorBound.lean`). Vertex circles and endpoint actions split along ribbons, at the level of index sets (`Spine.ribbon_eq_of_circ`, `Spine.circ_iff_of_eqOn_ribbon`, `Spine.Word.endMap_endFace_of_ribbon_ne`, `Spine.Word.circ_endFace_iff`, `Paper/PlanarHom/VertexSplit.lean`). `Spine.Planar` and non-interleaving are checked on the examples of `Model.lean`. Todo: the full Eilenberg-Zilber quasi-isomorphism in all degrees (the repo has no normalized bar, no tensor product of `DGCat`s; belongs in `Lib/Homological/EilenbergZilber.lean` after H.2); the sign and parity bookkeeping of X l.4119-4124 is not formalized. None of the typed `AnnularTheory` fields needs III.2e, since surfaces with 2-4 holes are not typed |
| III.2f | annular bound X l.3980-4012 | `AnnularCutModel` (construct: owner `Lib/Gl2/`), `GComplex.BrundanStroppelBound` (EXTERNAL statement), `AnnularCutModel.cohHLE`, `.cohGE`, `.finrank_Hdeg_zero`, `.Hdeg_eq_bot`; transfer lemmas `GComplex.Hom.QuasiIso.hdegEquiv`, `GComplex.QuasiIsomorphic.cohGE_iff`, `.cohHLE_iff`, `.finrank_Hdeg` | `Paper/PlanarHom/{AnnularBound,GradedTransfer}.lean` | D+T | M (theorems), XL (external) | F.2, F.8, EXT Brundan-Stroppel [51, (6.7)-(6.8), Cor 5.4] | done (theorems); partial (annular: normalized complex and Catalan identity sector); partial (annular: cut stacking/core presentations and unreduced differential); todo (model, external) | The actual matching positive cyclic tensor GComplex and its chain support are constructed in `Lib/Annular/ArcChains.lean`; the quotient boundary and its square-zero are proved in all lengths (`Lib/Homological/Hochschild/Descent.lean`); the degree-zero identity theorem and relative arrow quotient/positive-weight equivalence are proved (`Lib/Annular/Normalization.lean`); the relative normalized quotient and its inverse chain maps to positive chains are now constructed (`Lib/Annular/RelativeChains.lean`); `Lib/Annular/IdentitySector.lean` and `Paper/PlanarHom/AnnularIdentityRank.lean` prove the free matching-idempotent sector and Catalan chain/cohomology rank for both presentations; the unreduced cyclic differential and its all-length tensor descent, open raw bar contraction, planar cut-stacking pairing and seam-marked oriented core presentations are constructed in `Lib/Annular/{PlanarStack,OrientedCore}.lean` and `Hochschild/Unreduced{Boundary,Differential,Descent,Units}.lean`; cyclic degenerate contraction, annular dg category/geometric comparison (including the still-open FoamCat₀–Arc₀ equivalence after #191), and Brundan-Stroppel remain open. `AnnularTheory.hom_h`, `.hom_delta` follow from an `AnnularCutModel` of `Ann.Hom (core P) (core Q)` alone, and `.end_rank` from it with `finrank (C.deg 0 0) = catalan n`; the Brundan-Stroppel bound is needed only for concentration at `q = 0` on `δ = 0` (used by `prop_7_3`) |
| III.2g | padding, from powers to pure labels X l.4137-4201 | `PlanarHom.Incidence.d_comp_h_add`, `.ker_d_eq_range_d` (simplex contraction only) | `Paper/PlanarHom/Simplex.lean` | T | L | III.2f | todo | off the characteristic-zero path |
| III.3 | Proposition 7.3 X l.4202-4293 | `AnnularTheory.pure`, `.prop_7_3`, `AnnularTheory.hom_pure_eq_bot` | same | D+F | L-XL | III.2 | todo | |
| III.4 | fiber functor, `Π` X l.4294-4398 | `AnnularTheory.Pi`, `.nu` | same | D | XL | III.2, III.3, F.13, F.16 | todo | points only; owner `Lib/ArcGroup/` |
| III.5 | Lemma 7.4 X l.4399-4470 | `AnnularTheory.nu` | same | D | L | III.4 | todo | NO SEPARATE STATEMENT |
| III.6 | Lemmas 7.5, 7.6 X l.4471-4635 | `AnnularTheory.iwahori` | same | D | M-L | F.2, F.17, III.2 | todo | NO SEPARATE STATEMENT |
| III.7 | Proposition 7.7 X l.4641-4745 | `AnnularTheory.iwahori`, `.iwahori_eq`, `.sigma` | same | D | XL | III.4-III.6 | todo | NO SEPARATE STATEMENT; `iwahori_eq` pins `I^g` as the preimage of the Borel |
| III.8 | Lemma 7.8 X l.4755-4794 | `AnnularTheory.weylConst`, `.lemma_7_8`, `weyl_conj_upper` | same | F, T | L | III.7, F.14 | done (`weyl_conj_upper`), todo (fields) | |
| III.9 | surjectivity and kernel of `ν` X l.4796-4826 | `AnnularTheory.nu_surjective`, `.thm_7_1_bijective` | same | F | M-L | III.5, III.8, III.10 | todo | bijective on `k`-points (Astra review 2, finding 3) |
| III.10 | Lemma 7.9 X l.4830-4913 | `ArcGroup.PGL2Arc`, `ArcGroup.rationalCohomology`, `ArcGroup.CohomologyOfRankTwoArcs`; `AnnularTheory.lemma_7_9` | `Lib/ArcGroup/Basic.lean`, same | D+F | XL | | Step A partial (arcA: #124 cofree/injective acyclicity; #168 acyclicity of induction from linearly reductive subgroups; #173 equivariant homogeneous resolution, fixed-complex comparison and injective-resolution Shapiro under exact induction; concrete kernel/Hochschild identifications open); Step B partial (arcB: #95 degree-one differentiation; #147 all-degree Lie weight/jet stabilization and restricted relative vanishing, `Lib/ArcGroup/Unipotent/`); arcB #158: connected-group H¹ injectivity, vector-group H¹ bijectivity, actual CE target bridge; arcB #202: finite congruence-kernel Hopf algebras, tangent kernels and smooth arc quotients; arcB #212: first congruence-layer vector Hopf algebra, tangent module and actual H¹/CE bijectivity; rational/CE comparison and Lemma 7.9 todo | carrier is now the Hochschild cohomology of the arc Hopf algebra; constant-group vanishing and `H⁰ = k` proved; step C of `Lib/ArcGroup/STATUS.md` (`H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`, `ArcGroup.relativeCurrentCohomologyVanishes`) proved, steps A and B open; owner `Lib/ArcGroup/` |
| III.11 | Theorem 7.1 X l.3883-3901, 4915-4926 | `AnnularTheory.defect`, `.defectUnit`, `.thm_7_1_cofib`, `.defectAct`, `.defectUnit_invariant`, `.thm_7_1_invariants`; `exists_annularTheory` | same | D+F, T | XL | III.2-III.10 | todo | DEFECT NOT TIED TO `Ann`: `RL(X) ≃ D ⊗ X` is untyped |
| III.12 | Prop 8.1, Lemma 8.2 X l.4971-5073 | `PolygonModule.annular` | `Paper/Polygon.lean` | D | L | III.11, II.20 | todo (construction), audit done (sec8) | coherent realization, projection formula, equivariant `H²(D) ≃ H²(D_+)`, nontrivial rational cohomology and weight arguments are absent from the annular interface; detailed proof obligations in `blueprint/sec8-9.md` |
| III.13 | Proposition 8.3 X l.5155-5249 | `PolygonData.layer`, `.handle_filtration`; `Handles.PositiveComparison` | `Paper/Polygon.lean`, `Paper/Handles/Pages.lean` | D+T | XL | III.12, II.15 | partial (sec8) | tested double filtrations and relative propagation on both sides typed and proved; filtered disk operations, graph charts and their construction remain inputs |
| III.14 | graph estimate (8.2), Cor 8.4 X l.5250-5405 | `Handles.graph_degree`, `.positive_degree`, `.positive_left_bound`, `.positive_right_bound`; `PolygonData.cor_8_4_positive`, `.cor_8_4` | `Paper/Handles/Relative.lean`, `Paper/Polygon.lean` | D+T | L-XL | III.13, I.21 | partial (sec8) | numerical estimates and passage from tested double filtrations to strictness proved; layer bounds and handle chart remain fields; retains EVERY connective test module |
| III.15 | Theorem 8.5(1) X l.5454-5470 | `PolygonModule.slotJet`, `.jetToSlot`, `.thm_8_5_1`; `Handles.PositiveComparison.strict` | `Paper/Polygon.lean`, `Paper/Handles/Pages.lean` | D+F, T | L | III.11-III.14 | partial (sec8) | strictness from positive tested filtrations proved; intermediate classical collar, E₂ jet map, H⁰ identification, label retractions and coherent axis actions remain to construct; full clauses audited |
| III.16 | Theorem 8.5(2),(3) X l.5471-5721 | `Handles.PuncturedTorusBounds`, `.BoundaryComparison`; `PolygonModule.thm_8_5_3` | `Paper/Handles/Pages.lean`, `Paper/Polygon.lean` | D+F | L-XL | III.15 | partial (sec8) | punctured-torus bounds explicitly over joint jet ring; proper/full-boundary and first-jet-localized maps distinguished; central bar formulas, exceptional `(1,2)` local systems, density and gauge actions remain obligations |
| III.17 | Lemma 9.1, Prop 9.2 X l.5762-5839 | `CellResolution` (`.cell`, `.label`, `.shift`, `.filtration`, `.retract`), `CellResolution.hasRelativeBound`; `Handles.CounitResolution.bound`; fields `PageEstimate.resK`, `.resCone` | `Paper/Page.lean`, `Paper/Handles/Sewing.lean` | D+F, T | L | III.2, III.3 | partial (endgame, sec8) | the counit resolution, with cells that are retracts of shifted test modules (11.3); the dangling `sewingLayer` is removed; generic tested-filtration propagation and detailed Section 9 audit added; geometric block/retraction and coend constructions remain obligations |
| III.18 | Proposition 9.3 X l.5840-6010 | `Handles.CableResolution.bounds`; `PolygonModule.Jlegs`, `.Rcab`, `.cabUnit`, `.cableResolution`; `PolygonData.prop_9_3` | `Paper/Handles/Sewing.lean`, `Paper/Polygon.lean` | D+F, T | L-XL | III.17, III.15 | partial (sec8) | target and specified unit-cofiber bound ZERO proved from separate tested filtrations; geometric trace, cyclic boundary actions, unit identification and h-upper bound remain to construct |
| III.19 | Lemma 10.1 X l.6090-6177 | `PolygonModule.Af`, `.afDomain`, `.t`, `.t_nonconstant`; `PolygonModule.t_transcendental`, `.t_pow_linearIndependent` | same | D+F, T | L | I.21, I.20 | done (theorems), todo (fields) | |
| III.20 | class `b`, Lemma 10.5 X l.6281-6355 | `PolygonModule.u`, `.prop_9_3` | same | D | M-L | III.18, II.3 | todo | NO SEPARATE STATEMENT |
| III.21 | involution `u_j` (10.1) X l.6359-6379 | `PolygonModule.sectors` | same | D | M | III.20 | todo | see IV.11 |
| III.22 | Theorem 10.6 first paragraph X l.6380-6453, 6498-6523 | `PolygonData.thm_10_6_N`, `.afMod`, `.afCls`, `.word`, `.word_cohGE`, `.skel`, `.skel_zero`, `.skel_layer`, `.v0`, `.v0_lowest`; `PolygonData.thm_10_6_Nf`, `.cableScal_injective`, `.scal`, `.thm_10_6_injective`, `.thm_10_6_degree`; `PolygonModule.thm_10_6_positive` | same | D+F | L | III.14, III.15, III.18-III.21, III.1 | partial (sec11: cleaved interface; construction todo) | the injection is `A_f ↪ H_δ^0 V_{0,f}` (Proposition 9.3 and H.5) followed by the bar skeleta `PageEstimate/Interfaces.lean`: `CleavedPolygonModel` specifies both derived tensors; `CleavedBarBound.cohGE` proves the filtration implication. Residual-action realization, matching and horizontal/sector constructions remain open. See `blueprint/sec10-11.md`. |

### Part IV (X Sections 11-13) and end-game

| Id | Label | Lean name | File | Kind | Size | Deps | Status | Notes |
|---|---|---|---|---|---|---|---|---|
| IV.1 | pasting at a page X l.6764-6839 | `PageEstimate.R3o`, `.omit3o`, `.kO3`, `.PageLabel`, `.nodeInt`, `.test` | `Paper/Page.lean` | D (C11) | L | II.10, II.21, III.17 | todo | |
| IV.2 | Lemma 11.2 X l.6840-6870 | `PageEstimate.lemma_11_2` | same | T | M | IV.1, III.17 | done | from `resK`, `resCone` and `GComplex.DoubleFiltered.cohGE` (H.15) |
| IV.3 | Lemma 11.3 X l.6904-6958 | `PageEstimate.lemma_11_3`, case `(0,0)` of `.two_intersection` | same | F | L | II.10, III.15, F.20 | todo | |
| IV.4 | Lemma 11.4 X l.6970-7067 | `PageEstimate.crossing_stacks` | same | F | L | III.2, III.3, III.11 | todo | NO SEPARATE STATEMENT |
| IV.5 | Lemma 11.5 X l.7075-7152 | `PageEstimate.two_intersection` | same | F | L | III.2, II.4 | todo | NO SEPARATE STATEMENT |
| IV.6 | Section 11.5 X l.7153-7468 | `PageEstimate.two_intersection` | same | F | L-XL | IV.3-IV.5, F.17 | partial (sec11: finite certificates done; geometry todo) | framing table from figures `PageEstimate/{Braid,Framing}.lean`: kernel-checked meridian-word relation, signed normal-rotation shifts, slopes, parity and switch table. Identification with geometric framed/lifted half twists and closure movies remains open; no discrepancy found. |
| IV.7 | Section 11.6 X l.7469-7586 | `PageEstimate.crossing_stacks`, `PageEstimate.test_hasRelativeBound` | same | F, T | L | IV.4, IV.6 | partial (sec11: support induction done; movies todo) | `PageEstimate/Support.lean`: raising and fixed-target comparison arguments and strong intersection induction. `PageTestModel` exposes the geometric/truncation construction obligations. |
| IV.8 | Theorem 11.1 X l.6741-6752 | `PageEstimate.thm_11_1` | same | T | S | IV.2, IV.7 | done (conditional estimate; geometric inputs open) | `PageEstimate/Results.lean`: `page_estimate` uses the two counit resolutions and the explicit `PageTestModel`, without invoking `two_intersection` or `crossing_stacks`. |
| IV.9 | "Theorem 11.1_f" X l.7624-7632, 7962-7964 | `PageEstimate.R3f`, `.omit3f`, `.omit3f_surj`, `.loc3`, `.first_jet`, `.first_jet_cone`; `PageEstimate.thm_11_1_f` | same | D+F | M | IV.8, III.15, F.24 | partial (sec11: generic transfer done; comparison todo) | the sentence X l.7687-7688, 7962-7964 is the two fields; the theorem follows from IV.8 `PageCalculation.transfer_relative_bound` proves transfer for every right test from the derived base-change comparison; `localized_page_estimate` needs both module and vacuum-cofiber comparisons. Construction of these comparisons remains open. |
| IV.10 | diagram (13.1) X l.7954-8038 | `PageEstimate.Fp`, `.ptF`, `.lower`, `.lower_surj`, `.lower_strict`, `.lower_pt`, `.F1`, `.F2`, `.toF1`, `.toF1_equiv`, `.f12`, `.f2R`, `.f12_strict`, `.f2R_strict`, `.diagram`; `PageEstimate.sector_strict` | same | D+F, T | L | III.16, III.15, III.1 | todo (fields), done (`sector_strict`) | sector by sector; `diagram` is a `DGFunctor.NatQuasiIso`, transported by H.14; common-bar proof and model/rectification requirements audited in blueprint/sec12-13.md (PR #92) |
| IV.11 | sector decomposition X l.8039-8127 | `PolygonModule.sectors`, `PageEstimate.kO_plus`; A.5 | `Paper/Polygon.lean`, `Paper/Page.lean` | D+F | L | III.21, III.16 | todo | the involution is recorded as a `DGCat.SectorSplitting` of `R_f`, `N_f`, `K_f` |
| IV.12 | Theorem 13.1 X l.8132-8155 | `PageEstimate.thm_13_1`, `PageEstimate.scalFin_injective` | same | T | S | IV.9-IV.11, III.22, H.13 | done | proved from the fields through `DGCat.sector_survival` |
| G.1 | equality of images X l.8156-8173 | `Survival.ProductCap`, `VacuumSewing.cap_initial`, `.cap_neutral`, `.cap_vertical`, `PolygonModule.loc_cap_pair`, `.scalar_empty`, `.scalar_pair`; theorems `.torus_width_zero`, `.torus_vacuum`, `.vert_torus`, `.thm_10_6_torus`, `.fin_torus`, `.toFin_torusClass` | `Paper/Sewing.lean`, `Paper/Polygon.lean`, `Paper/Detection.lean` | F, T | L | II.6, II.13, II.14, II.21, III.22, F.9 | done (conditional theorems and proof audit); todo (geometric cap/locality construction) | PR #92 (sec13): marked ProductCap defines all torusN/torusZero representatives; all four old G.1 fields are theorems. Powers follow from single-pair normalization. Page.diagram remains input until actual seam bars/rectification exist; proof audit in blueprint/sec12-13.md |
| G.2 | Theorem 1.2 X l.269-272, 8156-8180 | `DetectionSetup.torus_detection` | `Paper/Detection.lean` | T | S | G.1, IV.12, III.19, A.1, A.2 | done | |
| G.3a | Theorem 1.1(1) X l.273-280 | `ClosedEvaluation.torusPairs_linearIndependent`, `DetectionSetup.torusPairs_linearIndependent` | `Lib/Gluing/Theory.lean`, `Paper/Detection.lean` | T | S | G.2, F.9 | done | over the field `k`, not `ℚ` |
| G.3b | Theorem 1.1(2), not diffeomorphic X l.281-293 | `LasagnaTheory.isEmpty_diffeo_of_linearIndependent`, `DetectionSetup.isEmpty_diffeo` | `Lib/Lasagna/Module.lean`, `Paper/Detection.lean` | T | S | G.3a, C5 | done | ordinary route |
| G.3ball | arbitrary-ball alternative, Astra Section 3 C; X l.62-64 | `TorusBallCompression.isEmpty_diffeo` | `Lib/Topology/TorusBallCompression.lean` | T | S | explicit detector, independence, arbitrary-ball compression | done | additional endpoint; instance still to be constructed |
| G.3c | homeomorphic to `S⁴` X l.292-293 | none | | | | | | not needed: target is a homotopy equivalence |
| G.4 | handles X l.297-300 | none | | | | F.26 | | not needed |
| G.5 | embeddings X l.301-306 | none | | | | | | not needed |
| MAIN | | `exists_exotic_sphere`, `smooth_poincare_dimension_four_false` | `Main.lean` | T | S | C3, C6-C11, I.11, G.3b | done | `Type` (universe 0) |

## 4. Places where no faithful statement could be made

1. **F.4-F.7, F.10 (coherent disk algebra, `C(M;p)`, Lemma F:1.2).** The statements are about
   homotopy-coherent actions of an operad of three-balls on stable categories. F l.288-290: "In
   this section we assume a coherent system of operations on three-balls, together with
   reflection, adjunctions and a marking by ordinary fillings"; F l.997: Theorem F:1.1 is
   "conditional on the disk data constructed next"; the construction (F l.1307-1546) is a
   sketch. `CoherentDiskAlgebra` records a dg shadow only.
2. **II.5, II.7 (`W^ini`, `G_-`, `W`).** No formula is displayed (X l.1984-2028, 2306-2313:
   "Thus the action includes the comparisons needed on strings of arbitrary length"). These
   complexes are data of `VacuumSewing`; Theorem 5.A is a field.
3. **G.1.** X l.8162-8173. Theorem 6.8 is stated only as "vacuum-preserving" (X l.3742-3745);
   preservation of the empty vector alone does not imply preservation of torus pairs.
   PR #92 replaces the four invented fields with a marked local product cap, universal
   naturality in its coefficient (needed from X l.3764-3774), localization of length-zero
   pairings, and the single-pair scalar normalization of Theorem 10.6. See
   `blueprint/sec12-13.md` for the complete conditional proof and the construction debt.
   `PageEstimate.diagram` still requires actual coherent seam bars and compatible dg models;
   the audit gives its common-bar formula, not an unconditional proof for arbitrary DGCat data.
4. **III.22.** "The cleaved description gives `N = P ⊗_{E_m} (Q_H ⊗_B R_c)`" (X l.6401) is
   asserted where it is used. No field.
5. **IV.9.** "Its estimate extends across first-jet inversion by restricting the localized test
   module to the ordinary algebra before tensoring" (X l.7962-7964). Field, not theorem.
6. **IV.6.** The shift table (X l.7449-7452) is derived from Figures 7 and 8 in prose
   (X l.7289-7456), for example "The two rotations thus add to `-2π` in the oriented normal
   bundle" (X l.7330-7332). Not transcribable from the text.
7. **IV.10.** "Both composites apply the inclusion `S_H → R_H`, sew the b-slots to `B` and
   insert the unit of `R_A`" (X l.7989-8001). Commutativity is recorded as an equality of dg
   natural quasi-isomorphism of dg functors in each sign sector (`DGFunctor.NatQuasiIso`).
   Before projection the two composites are the same map of bar constructions (X l.7998-8000);
   the sector projections are localizations at idempotents that are central only on cohomology
   (X l.8068-8073), so after projection only a comparison is available. Strictness is
   transported by `DGFunctor.IsStrict.of_natQuasiIso` (H.14).
8. **I.18.** The longitude trace of `K(p)` in the coordinates of the character curve is never
   displayed ("The longitude trace is polynomial in the meridian and product traces",
   X l.1100-1101). `h` is tied to a longitude element of the bar group (`BarGroups.long`).
9. **I.22.** "External character" is defined in prose (X l.1147-1152) as squared traces of "all
   words on its link exterior, companion exterior and free pair". `MatchedPin.rigid` is stated
   for `ExternalWord` only (words of one constituent `BarGroups.piece`, or the external circle),
   over every algebraically closed extension of the pin's field. Rigidity of mixed words of
   `π₁ H` is false (bending along the gluing tori), so no downstream node may use it.
10. **I.1, I.3, I.5, I.12.** "Seam", "slot", "bar", "match", "page", "pin" are defined in
    running prose (X l.467-715). The geometry is not formalized; `KnotBarSphere` does not
    characterize the manifold.
11. **III.14-III.18.** `Paper/Handles/` retains full relative test quantifiers, proves
    numerical graph estimates and filtration propagation, and distinguishes the additional
    relative comparisons of Theorem 8.5. `PolygonData` now ties cable estimates to its target and unit-cofiber tested
    filtrations; `PageEstimate` carries the action-preserving sewing cell resolutions. The geometric layer formulas, coherent collars
    and central bars, exceptional `(1,2)` chain calculation, and trace/cyclic comparisons
    remain construction obligations, not vagueness in the numerical bound. See
    `blueprint/sec8-9.md` for the complete line-by-line conditional proof and limitations.
12. **III.4-III.11.** Missing infrastructure rather than vagueness: affine group schemes,
    Tannakian reconstruction, rational cohomology (the latter now defined in `Lib/ArcGroup/Basic.lean`).

## 4a. Status against the adversarial review (`blueprint/astra-skeleton-review.md`)

| Item | Status | What was done, what remains |
|---|---|---|
| 2 (`thm_13_1` not provable) | resolved | Coverage fields on every functor; `thm_13_1` is proved from the fields and `DGCat.sector_survival`, modulo H.5-H.12 and III.1. |
| 3 (unprojected strictness) | resolved | `PolygonModule.sectors : DGCat.SectorSplitting`; `PageEstimate` has the sector factors `F1 χ`, `F2 χ`, sectorwise strictness, `toF1_equiv`, and `diagram` as an equality of dg functors. |
| 4 (universal detection) | resolved | `exists_detectionSetup : ∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionSetup G)`. |
| 8 (`SweepTheory` empty) | partly | `coeff_one` (`T_1 = 2`), `width_vac`, `coeff_deg` (bidegree), `coeff_inv`, `coeff_conj` (words form a group, sweeps depend on the free homotopy class); `leading` states invertibility of the leading coefficient itself; the trace identities of Theorem F:4.4 at the vacuum (`vacT_trace` and its companions). A formal instance still exists; inside a `VacuumSewing` it is excluded by `torus_sweep` and `pinned`, and `exists_sweepTheory` is removed. Geometric widths need links as geometric objects in `FaceTheory`. |
| 9 (`NarrowMarking` vacuous) | mostly | `two_le_genus`, the triangulation model (`triangle`, `two_faces`), 3.4(1) as `narrow` via `BarGroups.incl`; existence only claimed over `ℂ`; eigenvalue ratios quantified in `AlgebraicClosure k`, so cuffs have transcendental squared traces over every field. The Heegaard surface and its disk systems need the three-manifold `H`. |
| 10 (annular data disconnected) | partly | `AnnularComparison G.gl2 annular` ties `Ann` to the local theory by the coend formula of Claim 4.0 (length-zero terms, first coend relation, span in `h = 0`). The defect is still not the defect of a comparison functor: `RL(X) ≃ D ⊗ X` needs the derived category of graded rational `J`-modules, or rational cohomology with coefficients in complexes of comodules. |
| 11 (chain links replaced by conclusions) | mostly | `toClv` composes `prop_6_5`, `locMid`, `vertA`. `VacuumSewing.pinned` uses the pin. `thm_11_1_f`, `cor_8_4`, `thm_10_6_Nf`, `thm_10_6_injective`, `thm_10_6_degree` are theorems from finer fields (`first_jet`, `handle_filtration`, `cor_8_4_layer`, `skel`, `word_cohGE`, `v0_lowest`, `prop_9_3`). `lemma_11_2` and `fin_torus` are theorems from `resK`, `resCone` (Proposition 9.2), `fin_pair`, and single-pair scalar normalization (`thm_10_6_torus` is proved by induction). Open: the finer fields are still statements about data (`layer`, `word`, `cell`, `Wini`), not about formulas. |

### Second review (`blueprint/astra-skeleton-review-2.md`)

| Finding | Status | What was done, what remains |
|---|---|---|
| 1 (formal `SweepTheory`) | partly | See item 8 above. Bidegree and the trace identities are imposed; the geometric intersection number is not expressible. The dummy instance `Word := Unit`, `T = 2`, `P = 4` still satisfies `SweepTheory`, so the interface does not characterise sweeps. No theorem can be discharged by it any more: `exists_sweepTheory` is removed, and the instance is excluded from every `VacuumSewing` whose torus classes are independent (`torus_sweep` would give `c_{j+1} = 4 c_j`) and whose pin has an external word with `tr² ≠ 4` (`pinned` would make `0` invertible in `R`). Positive widths cannot be faked by the identity: `coeff_deg` puts the leading coefficient in bidegree `(2m, -2m)`. Remaining: make `FaceTheory.Link` geometric (owner `Lib/Gluing/`), then state `width` as the intersection number with the torus of the word. |
| 4 (pin and primes disconnected) | partly | `VacuumSewing.pinned` uses `pin.ρ` on external words; `KnotBarSphere.companion₁`, `.companion₂` use `p₁`, `p₂` (torus knot groups of the companions); `DetectionSetup.five_le₁`, `.five_le₂`. `BarGroups` still has no amalgam property and `MatchedPin.dense` is about the whole bar (owner `Paper/Characters/`). |
| 5 (polygon estimates not used) | mostly | `thm_11_1_f`, `cor_8_4`, `thm_10_6_Nf`, `thm_10_6_injective` are theorems from `first_jet`, `handle_filtration`, `cor_8_4_layer`, `skel`, `word_cohGE`, `v0_lowest`, `prop_9_3`. `lemma_11_2` is a theorem from the counit resolutions `resK`, `resCone` (`CellResolution`: cells are retracts of shifted test modules), so `PageLabel := Empty` no longer satisfies the interface; `sewingLayer` is replaced by `CellResolution`; `fin_torus` is a theorem from `fin_pair` (localization on the two factors) and `thm_10_6_torus` (now proved by induction from cap locality and single-pair normalization, PR #92). Open: `test`, `cell` and `layer` are abstract modules, not the Homs (11.3) of a constructed category; construction of the marked cap, its locality, and the scalar normalization remains open. |

The detection conclusion uses: the fields of `PolygonData` behind `thm_10_6_Nf`, `thm_10_6_injective`, `thm_10_6_degree`,
`thm_10_6_positive`, `sectors`, `fin_pair`, `loc_cap_pair`, `scalar_empty`, `scalar_pair`,
`t_nonconstant` (C10); every field of C11 from `R3f` on; `thm_5A`, the marked product cap,
`capToPos_marked`, `cap_initial`, `cap_neutral`, `cap_vertical` (C8); `fromLasagna_torus` and
`LasagnaTheory.invariance`, `sphere_rank` (C3; both are theorems of C5). Zero or empty data cannot satisfy these
together: `Af` is a domain containing a non-constant element and injects into `H N_f`, and
`thm_13_1` then forces `H W^fin ≠ 0`.

## 5. Suggested first hand-outs

1. H.2: `barTensor.d_sq` and `d_deg` (validates the bar signs), then H.1.
2. III.1 with H.4: `yoneda_hasRelativeBound`, `barTensor_yoneda_quasiIso`,
   `LeftModule.hasRelativeBound_of_strict`.
3. H.5: `LeftModule.pair_injective_of_cofiber_bound`.
4. H.6-H.12: the bar-construction lemmas behind `DGCat.sector_survival`
   (`Lib/Homological/Survival.lean`); Theorem 13.1 is proved from them.
5. I.16, I.20, II.3: the seven trace identities in `Lib/Algebra/Trace.lean`.
6. A.3-A.5, F.19: the toolkit lemmas in `Lib/Algebra/Toolkit.lean`.
7. (done) T.0-T.6, recognition.
8. I.10: `normalClosure_eq_top_of_amalgam`; III.8: `weyl_conj_upper`; I.21:
   `MatchedPin.exists_tangent`; F.2: `FunctorialGl2Theory.end_web`; F.21:
   `support_tensorProduct_subset`.
9. C1: `exists_functorialGl2Theory` (owner `Lib/Gl2/`): proved in `Lib/Gl2/Disk.lean`.
10. I.17: `Characters.DoubleTwist.rational_constant` (owner `Paper/Characters/`; decide whether
    to cite or prove). `doubleTwistCurve_rational_constant` and its `_neg` variant follow from it.

### GM.2 controlled ambient lift (gm2)

| ID | Scope | Status | Dependencies and remaining work |
|---|---|---|---|
| GM.2l | F l.587–598: construct controlled ambient Morse lifts | in-progress (gm2: controlled ambient lift) | Branch `codex-gm2-controlled-morse-lift`; ambient realization adapter #199 is prerequisite; projection strata and event/slab classification remain open |
