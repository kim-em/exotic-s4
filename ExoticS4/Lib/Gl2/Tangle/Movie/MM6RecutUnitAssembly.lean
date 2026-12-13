/-
Unified Carter–Saito MM6 recut, clip comparison, coefficient extraction, and
unit-one invariance assembly (ETW Lemma 4.12, l.1900–1924; Paper F l.599–601,
1201–1232, 1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Cuts
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6PairRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6StackRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Target
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Unit

/-!
# Unified MM6 Recut & Unit-Invariance Assembly

Library assembly combining eleven `Movie.MM6*` modules of the shaded `gl(2)` tangle/movie
layer into a Carter–Saito MM6 recut, clip-comparison, coefficient-extraction, and unit-one
invariance interface (ETW Lemma 4.12, l.1900–1924; Paper F l.599–601, 1201–1232, 1272–1283):

1. **Section 1 — MM6 Core Model, Cuts, Source Recut & Source Differential Package
   (`CoreCutSourcePackage`)**:
   Bridges `MM6`, `MM6Cuts`, `MM6SourceRecut`, and `MM6SourceDifferential` (with
   cross-links to `MM6Clip.mixed_blocks`, `MM6StackRecut.webRecut_inv_val`, and
   `MM6Recut.stackLeftCtx`/`stackRightCtx`): proves exact retract/idempotence
   calculus for `pairEquiv`, unifies `negative_blocks` and `mixed_blocks` into a
   two-sided R3 product-block law, establishes full admissibility/shift/degree
   and transpose-duality formulas for `sourceIso` and `sourceTerm` (identifying
   `sourceIso.hom.f = sourceBlocksIso.hom` and evaluating `sourceIso` directly on
   `sourceState` ↔ `srcOrientedState`), and factors `mixedCut`, `uniformCut`,
   `mixedSide`, and `uniformSide`.
2. **Section 2 — MM6 Pair Recut, Stack Recut & Full Recut Equivalence Package
   (`PairStackFullRecutPackage`)**:
   Bridges `MM6PairRecut`, `MM6StackRecut`, and `MM6Recut` (alongside
   `MM6SourceDifferential` and `MM6Cuts`): establishes general `CubeRecut`
   extensionality and transpose duality, proves Mac Lane's pentagon identity for
   three-strand stacking associators on the nose, and proves the complete exact
   chain-isomorphism dictionary identifying `Movie.MM6.pairRecut` with
   `MovieMove.MM6.pairBigonRecut`, `ReidemeisterThree.stackAssoc` with
   `MovieMove.MM6.stackAssocRecut`, `stackAbove`/`stackBelow` with
   `stackLeftUnitRecut`/`stackRightUnitRecut`, `Movie.MM6.sourceIso` with
   `MovieMove.MM6.sourceRecut.iso.symm`, `mixedCut` with `midMixedRecut`,
   `uniformCut` with `midUniformRecut`, and `diskStrandsRecut` with
   `pairStrandsRecut`.
3. **Section 3 — MM6 Target Complex & Clip Comparison Package
   (`TargetClipComparisonPackage`)**:
   Bridges `MM6Target` and `MM6Clip`: proves exact chain-isomorphism equality of
   both `targetRecut` presentations, lifts the dictionary to exact chain-map
   identities `sourceIso.hom ≫ uniformPath.hom = uniformEquivalence.hom` and
   `sourceIso.hom ≫ mixedPath.hom = mixedEquivalence.hom` (and inverses),
   develops full `ThroughTest` arithmetic and loop evaluations, packages
   `SignedEvaluatorComparison` directly for both tracks, and lifts all-oriented
   foam block equality across all eight colourings onto `uniformEquivalence` and
   `mixedEquivalence`.
4. **Section 4 — MM6 Coefficient Extraction & Unit Rigidity Package
   (`CoefficientUnitRigidityPackage`)**:
   Bridges `MM6Coefficient` and `MM6Unit` with `MM6Clip`: proves the exact bridge
   `parallelEntry (alternating a) φ = (srcMixedTest a).entry (survivingPairTest a) φ.f`,
   evaluates `parallelEntry` to `+1` on both `mixedEquivalence` and
   `uniformEquivalence`, develops `SimpleLocalHom` unit calculus and constructs
   explicit `StackInverse` / `SimpleLocalHom` witnesses on both source
   presentations and on `survivingPair`, and determines the unique unit `u = 1`
   in `MM6Unit.uniform_homotopic_mixed`, proving strict chain homotopy
   `uniformPath ~ mixedPath`, `uniformEquivalence ~ mixedEquivalence` (in both
   directions), triviality of `sourceLoop` and `targetLoop`, and the
   `targetBridgeRecut` homotopy square.
5. **Section 5 — Master MM6 Recut & Unit-Invariance Unifying Assembly
   (`MM6Side`, `MM6RecutUnitSystem`, `MM6CompleteUnitAssembly`)**:
   Combines all eleven `Movie.MM6*` modules under a two-sided polymorphic interface,
   bundled assemblies (both without and with `Function.Injective (algebraMap k R)`), and
   combined coherence theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM6RecutUnitAssembly

open CategoryTheory Equiv ReidemeisterThree ReidemeisterDiagram
open MovieTool MovieTool.R3Input MovieTool.R3Placement
open ExoticS4.Gl2.Tangle
open scoped Web

/-! ### Section 1: MM6 Core Model, Cuts, Source Recut & Source Differential Package -/

section CoreCutSource

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-! #### 1.1 Core contexts, diagram presentations, and R2/R3 local equivalences -/

/-- The uniform-side source diagram of `MM6SourceRecut` is definitionally `commonSource`. -/
theorem sourceDiagram_false_eq_commonSource :
    Movie.MM6.sourceDiagram (P := P) (k := k) false =
      MovieMove.MM6.commonSource (P := P) (k := k) :=
  rfl

/-- The mixed-side source diagram is the left-associated `tripleExterior true` plug. -/
theorem sourceDiagram_true_eq_plug :
    Movie.MM6.sourceDiagram (P := P) (k := k) true =
      (Movie.MM6.tripleExterior true).plug (leftSigned true false false) :=
  rfl

/-- `survivingExterior true` agrees with `stackLeftCtx survivingPair`. -/
theorem survivingExterior_true_eq_stackLeftCtx :
    Movie.MM6.survivingExterior (P := P) (k := k) true =
      MovieMove.MM6.stackLeftCtx Movie.MM6.survivingPair :=
  rfl

/-- `survivingExterior false` agrees with `stackRightCtx survivingPair`. -/
theorem survivingExterior_false_eq_stackRightCtx :
    Movie.MM6.survivingExterior (P := P) (k := k) false =
      MovieMove.MM6.stackRightCtx Movie.MM6.survivingPair :=
  rfl

/-- `pairBoundary front` always sends boundary cut `2` to `.inl true`. -/
@[simp] theorem pairBoundary_apply_two (front : Bool) :
    Movie.MM6.pairBoundary front 2 = .inl true := by
  cases front <;> rfl

/-- `pairBoundary front` agrees pointwise with `pairBoundaryEquiv front`. -/
theorem pairBoundary_eq_pairBoundaryEquiv (front : Bool) (i : Fin 3) :
    Movie.MM6.pairBoundary front i = MovieMove.MM6.pairBoundaryEquiv front i :=
  rfl

/-- `pairBoundary front` maps the active outer arc to `.inl false`. -/
@[simp] theorem pairBoundary_active (front : Bool) :
    Movie.MM6.pairBoundary front (Movie.MM6.pairArc front false) = .inl false := by
  cases front <;> rfl

/-- `pairBoundary front` maps the spare arc to `.inr ()`. -/
@[simp] theorem pairBoundary_spare (front : Bool) :
    Movie.MM6.pairBoundary front (Movie.MM6.pairArc front true) = .inr () := by
  cases front <;> rfl

/-- `pairExterior front` factors through `survivingExterior front` and `pairDisk front`. -/
theorem pairExterior_plug_eq (front : Bool) (D : Diagram P k Bool) :
    (Movie.MM6.pairExterior (P := P) (k := k) front).plug D =
      (Movie.MM6.survivingExterior front).plug ((Movie.MM6.pairDisk front).plug D) := by
  cases front <;> rfl

section CoreAlg

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Generic factorization of `pairExterior true`'s map functor through `stackLeftCtx`. -/
private theorem pairExterior_true_map {X Y : Diagram P k Bool} (f : X.complex ⟶ Y.complex) :
    (Movie.MM6.pairExterior (P := P) (k := k) true).map f =
      (MovieMove.MM6.stackLeftCtx (Movie.MM6.survivingPair (P := P) (k := k))).map
        ((Movie.MM6.pairDisk (P := P) (k := k) true).map f) := by
  dsimp only [Movie.MM6.pairExterior, MovieMove.MM6.stackLeftCtx, DiagramContext.map]
  rfl

/-- Generic factorization of `pairExterior false`'s map functor through `stackRightCtx`. -/
private theorem pairExterior_false_map {X Y : Diagram P k Bool} (f : X.complex ⟶ Y.complex) :
    (Movie.MM6.pairExterior (P := P) (k := k) false).map f =
      (MovieMove.MM6.stackRightCtx (Movie.MM6.survivingPair (P := P) (k := k))).map
        ((Movie.MM6.pairDisk (P := P) (k := k) false).map f) := by
  dsimp only [Movie.MM6.pairExterior, MovieMove.MM6.stackRightCtx, DiagramContext.map]
  rfl

/-- Front `pairEquiv true` factors through `stackLeftCtx survivingPair` applied to
`pairDiskEquiv true`. -/
theorem pairEquiv_true_hom_eq_ctx :
    (Movie.MM6.pairEquiv (P := P) (k := k) true).hom =
      (MovieMove.MM6.stackLeftCtx (Movie.MM6.survivingPair (P := P) (k := k))).map
        (MovieMove.MM6.pairDiskEquiv (P := P) (k := k) true).hom :=
  pairExterior_true_map (X := parallelBigon) (Y := r2Strands)
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).hom

/-- Back `pairEquiv false` factors through `stackRightCtx survivingPair` applied to
`pairDiskEquiv false`. -/
theorem pairEquiv_false_hom_eq_ctx :
    (Movie.MM6.pairEquiv (P := P) (k := k) false).hom =
      (MovieMove.MM6.stackRightCtx (Movie.MM6.survivingPair (P := P) (k := k))).map
        (MovieMove.MM6.pairDiskEquiv (P := P) (k := k) false).hom :=
  pairExterior_false_map (X := parallelBigon) (Y := r2Strands)
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).hom

/-- Inverse of front `pairEquiv true` factors through `stackLeftCtx survivingPair`. -/
theorem pairEquiv_true_inv_eq_ctx :
    (Movie.MM6.pairEquiv (P := P) (k := k) true).inv =
      (MovieMove.MM6.stackLeftCtx (Movie.MM6.survivingPair (P := P) (k := k))).map
        (MovieMove.MM6.pairDiskEquiv (P := P) (k := k) true).inv :=
  pairExterior_true_map (X := r2Strands) (Y := parallelBigon)
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).inv

/-- Inverse of back `pairEquiv false` factors through `stackRightCtx survivingPair`. -/
theorem pairEquiv_false_inv_eq_ctx :
    (Movie.MM6.pairEquiv (P := P) (k := k) false).inv =
      (MovieMove.MM6.stackRightCtx (Movie.MM6.survivingPair (P := P) (k := k))).map
        (MovieMove.MM6.pairDiskEquiv (P := P) (k := k) false).inv :=
  pairExterior_false_map (X := r2Strands) (Y := parallelBigon)
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).inv

/-- The local `pairDiskEquiv` also retains the exact matching-side identity `inv ≫ hom = 𝟙`. -/
theorem pairDiskEquiv_insert_remove (front : Bool) :
    (MovieMove.MM6.pairDiskEquiv (P := P) (k := k) front).inv ≫
      (MovieMove.MM6.pairDiskEquiv front).hom = 𝟙 _ := by
  let H := Movie.MM6.pairDisk (P := P) (k := k) front
  exact (H.map_comp (X := r2Strands) (Y := parallelBigon) (Z := r2Strands) _ _).symm.trans
    ((congrArg (H.map (X := r2Strands) (Y := r2Strands))
      FoamCat.RII.Parallel.inclusion_projection).trans (H.map_id _))

/-- `(pairEquiv front).hom ≫ (pairEquiv front).inv` is an exact idempotent chain map. -/
theorem pairEquiv_retract_idemp (front : Bool) :
    ((Movie.MM6.pairEquiv (P := P) (k := k) front).hom ≫
      (Movie.MM6.pairEquiv front).inv) ≫
    ((Movie.MM6.pairEquiv front).hom ≫
      (Movie.MM6.pairEquiv front).inv) =
    (Movie.MM6.pairEquiv front).hom ≫ (Movie.MM6.pairEquiv front).inv := by
  rw [Category.assoc, ← Category.assoc (Movie.MM6.pairEquiv front).inv,
    Movie.MM6.pair_insert_remove front, Category.id_comp]

/-- Absorption of `inv ≫ hom` on the right of `(pairEquiv front).hom`. -/
theorem pairEquiv_hom_inv_hom (front : Bool) :
    (Movie.MM6.pairEquiv (P := P) (k := k) front).hom ≫
      (Movie.MM6.pairEquiv front).inv ≫ (Movie.MM6.pairEquiv front).hom =
    (Movie.MM6.pairEquiv front).hom := by
  rw [Movie.MM6.pair_insert_remove front, Category.comp_id]

/-- Absorption of `inv ≫ hom` on the left of `(pairEquiv front).inv`. -/
theorem pairEquiv_inv_hom_inv (front : Bool) :
    (Movie.MM6.pairEquiv (P := P) (k := k) front).inv ≫
      (Movie.MM6.pairEquiv front).hom ≫ (Movie.MM6.pairEquiv front).inv =
    (Movie.MM6.pairEquiv front).inv := by
  rw [← Category.assoc, Movie.MM6.pair_insert_remove front, Category.id_comp]

/-- `(pairEquiv front).hom` is a split epimorphism with section `(pairEquiv front).inv`. -/
def pairEquivSplitEpi (front : Bool) :
    SplitEpi (Movie.MM6.pairEquiv (P := P) (k := k) front).hom where
  section_ := (Movie.MM6.pairEquiv front).inv
  id := Movie.MM6.pair_insert_remove front

/-- `(pairEquiv front).inv` is a split monomorphism with retraction `(pairEquiv front).hom`. -/
def pairEquivSplitMono (front : Bool) :
    SplitMono (Movie.MM6.pairEquiv (P := P) (k := k) front).inv where
  retraction := (Movie.MM6.pairEquiv front).hom
  id := Movie.MM6.pair_insert_remove front

/-- The R3 target diagram for either the mixed (`true`) or uniform (`false`) MM6 reading. -/
def r3TargetDiagram (mixed : Bool) : Diagram P k (Fin 3) :=
  (Movie.MM6.tripleExterior mixed).plug
    (if mixed then rightSigned true false false else leftSigned false false false)

/-- Unified two-sided R3 step: `mixedStep` when `mixed = true`, `negativeStep` when `false`. -/
def r3Step (mixed : Bool) :
    Cx.HEquiv (Movie.MM6.sourceDiagram (P := P) (k := k) mixed).complex
      (r3TargetDiagram mixed).complex :=
  match mixed with
  | true => Movie.MM6.mixedStep
  | false => Movie.MM6.negativeStep

/-- Unified two-sided R3 product-block theorem combining `MM6.negative_blocks` and
`MM6Clip.mixed_blocks` at every spectator resolution. -/
theorem r3Step_blocks (mixed : Bool)
    (s : Spectators (Movie.MM6.tripleExterior (P := P) (k := k) mixed)) :
    match mixed with
    | true =>
        let H := Movie.MM6.tripleExterior (P := P) (k := k) true
        let l := vertex (X := leftSigned true false false) H (leftOriented true false false) s
        let r := vertex (X := rightSigned true false false) H (rightOriented true false false) s
        ProductBlock (Movie.MM6.mixedStep.hom.f l r) ∧
          ProductBlock (Movie.MM6.mixedStep.inv.f r l)
    | false =>
        let H := Movie.MM6.tripleExterior (P := P) (k := k) false
        let l := vertex (X := leftSigned false false false) H (leftOriented false false false) s
        let r := vertex (X := rightSigned false false false) H (rightOriented false false false) s
        ProductBlock (Movie.MM6.negativeStep.hom.f r l) ∧
          ProductBlock (Movie.MM6.negativeStep.inv.f l r) := by
  cases mixed
  · exact Movie.MM6.negative_blocks s
  · exact MovieMove.MM6.mixed_blocks s

end CoreAlg

/-! #### 1.2 Source arc relabelling, resolution webs, and admissibility transport -/

/-- Relabelling `uniformSourceWeb` by `sourceLabels.symm` recovers `mixedSourceWeb`. -/
theorem uniformSourceWeb_relabel_symm (a b c d : Bool) :
    (Movie.MM6.uniformSourceWeb a b c d).relabel Movie.MM6.sourceLabels.symm =
      Movie.MM6.mixedSourceWeb a b c d := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun i => ?_)
  · rw [Web.relabel_next, Equiv.symm_symm]
    have h := Movie.MM6.source_next a b c d (Movie.MM6.sourceLabels x)
    rw [Web.relabel_next, Equiv.symm_apply_apply] at h
    rw [← h, Equiv.symm_apply_apply]
  · rw [Web.relabel_out]
    have h := Movie.MM6.source_out a b c d i
    rw [Web.relabel_out] at h
    rw [← h, Equiv.symm_apply_apply]

/-- Admissibility transport from `mixedSourceWeb` to `uniformSourceWeb`. -/
theorem mixedSourceWeb_adm_iff (a b c d : Bool) (σ : Movie.MM6.MixedSourceArcs → Bool) :
    (Movie.MM6.mixedSourceWeb a b c d).Adm σ ↔
      (Movie.MM6.uniformSourceWeb a b c d).Adm (σ ∘ Movie.MM6.sourceLabels.symm) := by
  rw [← Movie.MM6.source_web a b c d, Web.relabel_adm, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]

/-- Admissibility transport from `uniformSourceWeb` to `mixedSourceWeb`. -/
theorem uniformSourceWeb_adm_iff (a b c d : Bool) (τ : Movie.MM6.UniformSourceArcs → Bool) :
    (Movie.MM6.uniformSourceWeb a b c d).Adm τ ↔
      (Movie.MM6.mixedSourceWeb a b c d).Adm (τ ∘ Movie.MM6.sourceLabels) := by
  rw [← Movie.MM6.source_web a b c d, Web.relabel_adm]

/-- Inverse relabelling of `uniformSourceObject` recovers `mixedSourceObject`. -/
theorem uniformSourceObject_relabel_symm (a b c d : Bool) :
    (Movie.MM6.uniformSourceObject (P := P) (k := k) a b c d).relabel
      Movie.MM6.sourceLabels.symm = Movie.MM6.mixedSourceObject a b c d := by
  simp only [Movie.MM6.uniformSourceObject, Movie.MM6.mixedSourceObject, FoamCat.relabel,
    uniformSourceWeb_relabel_symm, add_assoc]

/-- Helper: stacking two straight-strand webs preserves admissibility of constant-on-strands
colourings. -/
private theorem stackWeb_adm_of_straight {E F : Type} (U : Web (Fin 3) E) (V : Web (Fin 3) F)
    (c : Fin 3 → Bool) (σ : E → Bool) (τ : F → Bool) (hU : U.Adm σ) (hV : V.Adm τ)
    (hUout : ∀ i, U.bdOut σ i = c i) (hUin : ∀ i, U.bdIn σ i = c i)
    (hVout : ∀ i, V.bdOut τ i = c i) (hVin : ∀ i, V.bdIn τ i = c i) :
    (stackWeb U V).Adm (Sum.elim σ τ) ∧
      (∀ i, (stackWeb U V).bdOut (Sum.elim σ τ) i = c i) ∧
      (∀ i, (stackWeb U V).bdIn (Sum.elim σ τ) i = c i) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr (Web.tensor_adm.mpr ⟨hU, hV⟩), ?_⟩
    rintro (i | i) hi
    · rw [Web.reglue_bdIn]
      fin_cases i
      · exact (hi ⟨0, rfl⟩).elim
      · exact (hi ⟨1, rfl⟩).elim
      · exact (hVin 2).trans (hUout 2).symm
    · rw [Web.reglue_bdIn]
      fin_cases i
      · exact (hUin 0).trans (hVout 0).symm
      · exact (hUin 1).trans (hVout 1).symm
      · exact (hi ⟨2, rfl⟩).elim
  · intro i
    fin_cases i
    · exact hUout 0
    · exact hUout 1
    · exact hVout 2
  · intro i
    fin_cases i
    · change Sum.elim σ τ ((stackWeb U V).next (.inl (U.out 0))) = c 0
      rw [stackWeb_next_upper U V 0]
      exact hVin 0
    · change Sum.elim σ τ ((stackWeb U V).next (.inl (U.out 1))) = c 1
      rw [stackWeb_next_upper U V 1]
      exact hVin 1
    · change Sum.elim σ τ ((stackWeb U V).next (.inr (V.out 2))) = c 2
      rw [stackWeb_next_lower U V 2]
      exact hUin 2

/-- The all-oriented mixed source state `sourceState c` is admissible for every colouring `c`. -/
theorem mixedSourceWeb_oriented_adm (c : Fin 3 → Bool) :
    (Movie.MM6.mixedSourceWeb true false false false).Adm (Movie.MM6.sourceState c) := by
  have hstr : ∀ b : Bool, (smoothing b false).Adm c ∧
      (∀ i, (smoothing b false).bdOut c i = c i) ∧
      (∀ i, (smoothing b false).bdIn c i = c i) := by
    intro b
    cases b <;> refine ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, fun _ => rfl, fun _ => rfl⟩
  have h1 := stackWeb_adm_of_straight (smoothing true false) (smoothing false false) c c c
    (hstr true).1 (hstr false).1 (hstr true).2.1 (hstr true).2.2 (hstr false).2.1 (hstr false).2.2
  have h2 := stackWeb_adm_of_straight _ (smoothing true false) c (Sum.elim c c) c
    h1.1 (hstr true).1 h1.2.1 h1.2.2 (hstr true).2.1 (hstr true).2.2
  have h3 := stackWeb_adm_of_straight _ (smoothing false false) c (Sum.elim (Sum.elim c c) c) c
    h2.1 (hstr false).1 h2.2.1 h2.2.2 (hstr false).2.1 (hstr false).2.2
  exact h3.1

section SourceAlg

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- General off-diagonal vanishing for `CubeRecut.matrix`. -/
theorem cubeRecut_matrix_of_ne {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {i : K.X.ι} {j : L.X.ι} (h : r.vertex i ≠ j) :
    r.matrix i j = 0 := by
  classical
  simp [CubeRecut.matrix, h]

/-- General off-diagonal vanishing for `CubeRecut.inverse`. -/
theorem cubeRecut_inverse_of_ne {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {j : L.X.ι} {i : K.X.ι} (h : j ≠ r.vertex i) :
    r.inverse j i = 0 := by
  classical
  simp [CubeRecut.inverse, h]

/-- General identification of `CubeRecut.iso.hom.f` with `MatIndex.coordinateHom`. -/
theorem cubeRecut_iso_hom_f_eq_coordinateHom {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    r.iso.hom.f = MatIndex.coordinateHom r.vertex (fun i => (r.term i).iso) := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  by_cases h : r.vertex i = j
  · subst h
    simp [CubeRecut.iso, CubeRecut.matrix, MatIndex.coordinateHom]
  · simp [CubeRecut.iso, CubeRecut.matrix, MatIndex.coordinateHom, h]

/-- General identification of `CubeRecut.iso.inv.f` with `MatIndex.coordinateInv`. -/
theorem cubeRecut_iso_inv_f_eq_coordinateInv {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    r.iso.inv.f = MatIndex.coordinateInv r.vertex (fun i => (r.term i).iso) := by
  classical
  refine Mat_.hom_ext _ _ fun j i => ?_
  by_cases h : j = r.vertex i
  · subst h
    simp [CubeRecut.iso, CubeRecut.inverse, MatIndex.coordinateInv]
  · have h' : r.vertex i ≠ j := Ne.symm h
    simp [CubeRecut.iso, CubeRecut.inverse, MatIndex.coordinateInv, h, h']

/-- The all-oriented vertex of the mixed source diagram `sourceDiagram true`. -/
abbrev vMixedSrc : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι :=
  (((true, false), false), false)

/-- `sourceIndex` sends the mixed all-oriented vertex `vMixedSrc` to `MovieMove.MM6.vSrc`. -/
@[simp] theorem sourceIndex_vSrc :
    Movie.MM6.sourceIndex (P := P) (k := k) vMixedSrc =
      MovieMove.MM6.vSrc (P := P) (k := k) :=
  rfl

/-- `sourceIndex.symm` sends `vSrc` back to `vMixedSrc`. -/
@[simp] theorem sourceIndex_symm_vSrc :
    (Movie.MM6.sourceIndex (P := P) (k := k)).symm MovieMove.MM6.vSrc =
      vMixedSrc (P := P) (k := k) :=
  rfl

/-- Exact homological degree formula on the mixed source diagram. -/
theorem mixed_source_deg (a b c d : Bool) :
    (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.deg (((a, b), c), d) =
      ((crossingDegree true a + crossingDegree false b) + crossingDegree false c) +
        crossingDegree false d :=
  rfl

/-- Exact homological degree formula on the uniform source diagram. -/
theorem uniform_source_deg (a b c d : Bool) :
    (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.deg (a, ((b, c), d)) =
      crossingDegree true a +
        ((crossingDegree false b + crossingDegree false c) + crossingDegree false d) :=
  rfl

/-- The all-oriented source vertex has homological degree `0` in both parenthesizations. -/
theorem source_oriented_deg_zero :
    (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.deg vMixedSrc = 0 ∧
    (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.deg MovieMove.MM6.vSrc = 0 :=
  ⟨rfl, rfl⟩

/-- At every mixed source vertex, the stored quantum shift equals its homological degree. -/
theorem mixed_source_shift_eq_deg
    (i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    ((Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.X i).shift =
      (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.deg i := by
  rcases i with ⟨⟨⟨a, b⟩, c⟩, d⟩
  rw [Movie.MM6.mixed_source_obj]
  rfl

/-- At every uniform source vertex, the stored quantum shift equals its homological degree. -/
theorem uniform_source_shift_eq_deg
    (j : (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X.ι) :
    ((Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X.X j).shift =
      (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.deg j := by
  rcases j with ⟨a, ⟨⟨b, c⟩, d⟩⟩
  rw [Movie.MM6.uniform_source_obj]
  rfl

/-! #### 1.3 Source chain isomorphism, block matrices, transpose duality, and states -/

/-- The underlying forward matrix of `sourceIso` agrees with `sourceBlocksIso.hom`. -/
theorem sourceIso_hom_f_eq_blocksIso :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom.f =
      (Movie.MM6.sourceBlocksIso (P := P) (k := k)).hom := by
  have h := cubeRecut_iso_hom_f_eq_coordinateHom (Movie.MM6.sourceRecut (P := P) (k := k))
  dsimp only [Movie.MM6.sourceRecut] at h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso, Movie.MM6.sourceBlocksIso,
    MatIndex.coordinateIso] at h ⊢
  exact h

/-- The underlying inverse matrix of `sourceIso` agrees with `sourceBlocksIso.inv`. -/
theorem sourceIso_inv_f_eq_blocksIso :
    (Movie.MM6.sourceIso (P := P) (k := k)).inv.f =
      (Movie.MM6.sourceBlocksIso (P := P) (k := k)).inv := by
  have h := cubeRecut_iso_inv_f_eq_coordinateInv (Movie.MM6.sourceRecut (P := P) (k := k))
  dsimp only [Movie.MM6.sourceRecut] at h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso, Movie.MM6.sourceBlocksIso,
    MatIndex.coordinateIso] at h ⊢
  exact h

/-- The on-diagonal vertex block of `sourceIso.hom` is `(sourceTerm i).iso.hom`. -/
@[simp] theorem sourceIso_hom_vertex
    (i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom.f i
      (Movie.MM6.sourceIndex (P := P) (k := k) i) =
      (Movie.MM6.sourceTerm (P := P) (k := k) i).iso.hom := by
  have h := CubeRecut.matrix_vertex (Movie.MM6.sourceRecut (P := P) (k := k)) i
  dsimp only [Movie.MM6.sourceRecut] at h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso]
  exact h

/-- The on-diagonal vertex block of `sourceIso.inv` is `(sourceTerm i).iso.inv`. -/
@[simp] theorem sourceIso_inv_vertex
    (i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    (Movie.MM6.sourceIso (P := P) (k := k)).inv.f
      (Movie.MM6.sourceIndex (P := P) (k := k) i) i =
      (Movie.MM6.sourceTerm (P := P) (k := k) i).iso.inv := by
  have h := CubeRecut.inverse_vertex (Movie.MM6.sourceRecut (P := P) (k := k)) i
  dsimp only [Movie.MM6.sourceRecut] at h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso]
  exact h

/-- Off-diagonal blocks of `sourceIso.hom` vanish identically. -/
theorem sourceIso_hom_of_ne {i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι}
    {j : (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X.ι}
    (h : Movie.MM6.sourceIndex (P := P) (k := k) i ≠ j) :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom.f i j = 0 := by
  have hm := cubeRecut_matrix_of_ne (Movie.MM6.sourceRecut (P := P) (k := k)) h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso]
  exact hm

/-- Off-diagonal blocks of `sourceIso.inv` vanish identically. -/
theorem sourceIso_inv_of_ne {j : (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X.ι}
    {i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι}
    (h : j ≠ Movie.MM6.sourceIndex (P := P) (k := k) i) :
    (Movie.MM6.sourceIso (P := P) (k := k)).inv.f j i = 0 := by
  have hm := cubeRecut_inverse_of_ne (Movie.MM6.sourceRecut (P := P) (k := k)) h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso]
  exact hm

/-- Every vertex block of `sourceTerm` has inverse matrix equal to the transpose of its forward
matrix, bridging `MM6SourceRecut` with `MM6StackRecut.webRecut_inv_val`. -/
theorem sourceTerm_inv_val_transpose
    (i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    (Movie.MM6.sourceTerm (P := P) (k := k) i).iso.inv.val =
      (Movie.MM6.sourceTerm (P := P) (k := k) i).iso.hom.val.transpose :=
  MovieMove.MM6.webRecut_inv_val (Movie.MM6.sourceTerm (P := P) (k := k) i)

/-- The inverse chain map `sourceIso.inv` commutes with the signed source differentials. -/
theorem sourceIso_inv_comm :
    (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.d ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv.f =
    (Movie.MM6.sourceIso (P := P) (k := k)).inv.f ≫
      (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.d :=
  (Movie.MM6.sourceIso (P := P) (k := k)).inv.comm

/-- Helper: `eqToHom` on the left preserves the underlying matrix when arc types agree. -/
private theorem eqToHom_comp_val {E : Type} [Fintype E] [DecidableEq E]
    {Y : FoamCat P k (Fin 3)} {W W' : Web (Fin 3) E} {n m : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k (Fin 3)) = ⟨E, W', m⟩)
    (f : (⟨E, W', m⟩ : FoamCat P k (Fin 3)) ⟶ Y) :
    (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

/-- Helper: matrix entries of an `identify ≫ relabel ≫ identify ≫ identify` chain. -/
private theorem relabel_val {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {W V : Web (Fin 3) E} {V' U : Web (Fin 3) F} {n m m' l : ℤ} (e : E ≃ F)
    (h₁ : (⟨E, W, n⟩ : FoamCat P k (Fin 3)) = ⟨E, V, m⟩)
    (h₂ : (⟨F, V.relabel e, m⟩ : FoamCat P k (Fin 3)) = ⟨F, V', m'⟩)
    (h₃ : (⟨F, V', m'⟩ : FoamCat P k (Fin 3)) = ⟨F, U, l⟩) (σ : E → Bool) (τ : F → Bool) :
    (eqToHom h₁ ≫ ((⟨E, V, m⟩ : FoamCat P k (Fin 3)).relabelIso e).hom ≫
      eqToHom h₂ ≫ eqToHom h₃).val σ τ = Web.chi (W.Adm σ ∧ τ ∘ e = σ) := by
  cases h₁; cases h₂; cases h₃
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

private theorem mixed_obj (a b c d : Bool) :
    (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.X (((a, b), c), d) =
      stackObject
        (stackObject
          (stackObject ((first (P := P) (k := k) true).complex.X.X a)
            ((second (P := P) (k := k) false).complex.X.X b))
          ((first (P := P) (k := k) false).complex.X.X c))
        ((second (P := P) (k := k) false).complex.X.X d) := by
  simp only [Movie.MM6.sourceDiagram_true]
  erw [stack_obj, stack_obj, stack_obj]

private theorem uniform_obj (a b c d : Bool) :
    (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X.X (a, ((b, c), d)) =
      stackObject ((first (P := P) (k := k) true).complex.X.X a)
        (stackObject
          (stackObject ((second (P := P) (k := k) false).complex.X.X b)
            ((first (P := P) (k := k) false).complex.X.X c))
          ((second (P := P) (k := k) false).complex.X.X d)) := by
  simp only [Movie.MM6.sourceDiagram_false]
  erw [stack_obj, stack_obj, stack_obj]

private theorem recut_val {a b c d : Bool} {X₁ X₂ X₃ X₄ : FoamCat P k (Fin 3)}
    {n₁ n₂ n₃ n₄ : ℤ}
    (e₁ : X₁ = ⟨Fin 3, smoothing true (!a), n₁⟩)
    (e₂ : X₂ = ⟨Fin 3, smoothing false b, n₂⟩)
    (e₃ : X₃ = ⟨Fin 3, smoothing true c, n₃⟩)
    (e₄ : X₄ = ⟨Fin 3, smoothing false d, n₄⟩)
    (h₁ : stackObject (stackObject (stackObject X₁ X₂) X₃) X₄ =
      Movie.MM6.mixedSourceObject a b c d)
    (h₂ : (Movie.MM6.mixedSourceObject (P := P) (k := k) a b c d).relabel
        Movie.MM6.sourceLabels = Movie.MM6.uniformSourceObject a b c d)
    (h₃ : Movie.MM6.uniformSourceObject a b c d =
      stackObject X₁ (stackObject (stackObject X₂ X₃) X₄))
    (σ : (stackObject (stackObject (stackObject X₁ X₂) X₃) X₄).E → Bool)
    (τ : (stackObject X₁ (stackObject (stackObject X₂ X₃) X₄)).E → Bool) :
    (eqToHom h₁ ≫
      ((Movie.MM6.mixedSourceObject (P := P) (k := k) a b c d).relabelIso
        Movie.MM6.sourceLabels).hom ≫ eqToHom h₂ ≫ eqToHom h₃).val σ τ =
      Web.chi ((stackObject (stackObject (stackObject X₁ X₂) X₃) X₄).web.Adm σ ∧
        τ ∘ (Equiv.sumCongr (Equiv.sumAssoc X₁.E X₂.E X₃.E) (Equiv.refl X₄.E)).trans
          (Equiv.sumAssoc X₁.E (X₂.E ⊕ X₃.E) X₄.E) = σ) := by
  subst e₁ e₂ e₃ e₄
  have h := relabel_val (P := P) (k := k) Movie.MM6.sourceLabels h₁ h₂ h₃ σ τ
  have hlab : (Equiv.sumCongr (Equiv.sumAssoc (Fin 3) (Fin 3) (Fin 3))
        (Equiv.refl (Fin 3))).trans (Equiv.sumAssoc (Fin 3) (Fin 3 ⊕ Fin 3) (Fin 3)) =
      Movie.MM6.sourceLabels :=
    Equiv.ext (by rintro (((_ | _) | _) | _) <;> rfl)
  exact h.trans (congrArg (fun e : Movie.MM6.MixedSourceArcs ≃ Movie.MM6.UniformSourceArcs =>
    Web.chi ((Movie.MM6.mixedSourceWeb a b c d).Adm σ ∧ τ ∘ e = σ)) hlab.symm)

/-- Helper: matrix entries of post-composing with `eqToHom`. -/
private theorem comp_eqToHom_val {X Y Z : FoamCat P k (Fin 3)}
    (f : X ⟶ Y) (h : Y = Z) (σ : X.E → Bool) (τ : Z.E → Bool) :
    (f ≫ eqToHom h).val σ τ = f.val σ (τ ∘ cast (congrArg FoamCat.E h)) := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- Helper: matrix entries of the four-step `identify ≫ relabel ≫ identify ≫ identify` web recut
with arbitrary source and target objects `X, Y`. -/
private theorem webRecut_source_val {X Y Z W' : FoamCat P k (Fin 3)}
    (e : Z.E ≃ W'.E) (h₁ : X = Z) (h₂ : Z.relabel e = W') (h₃ : W' = Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    (((FoamCat.WebRecut.identify h₁).then
      ((FoamCat.WebRecut.relabel Z e).then
        ((FoamCat.WebRecut.identify h₂).then
          (FoamCat.WebRecut.identify h₃)))).iso.hom).val σ τ =
      Web.chi (Z.web.Adm (σ ∘ cast (congrArg FoamCat.E h₁.symm)) ∧
        τ ∘ cast (congrArg FoamCat.E h₃) ∘ e = σ ∘ cast (congrArg FoamCat.E h₁.symm)) := by
  cases h₁; cases h₃
  simp only [FoamCat.WebRecut.iso, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  rw [comp_eqToHom_val]
  have hc : cast (congrArg FoamCat.E h₂) = id := funext fun x => cast_eq rfl x
  rw [hc, Function.comp_id]
  rfl

/-- Explicit matrix entry evaluation of `sourceTerm` at the all-oriented vertex `vMixedSrc` on
arbitrary pigment states. -/
theorem sourceTerm_oriented_val
    (σ : Movie.MM6.MixedSourceArcs → Bool) (τ : Movie.MM6.UniformSourceArcs → Bool) :
    ((Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.hom).val σ τ =
      Web.chi ((Movie.MM6.mixedSourceWeb true false false false).Adm σ ∧
        τ ∘ Movie.MM6.sourceLabels = σ) := by
  have h := webRecut_source_val Movie.MM6.sourceLabels
    (Movie.MM6.mixed_source_obj (P := P) (k := k) true false false false)
    (Movie.MM6.source_object (P := P) (k := k) true false false false)
    (Movie.MM6.uniform_source_obj (P := P) (k := k) true false false false).symm σ τ
  have hc₁ : cast (congrArg FoamCat.E
      (Movie.MM6.mixed_source_obj (P := P) (k := k) true false false false).symm) = id :=
    funext fun x => cast_eq rfl x
  have hc₃ : cast (congrArg FoamCat.E
      (Movie.MM6.uniform_source_obj (P := P) (k := k) true false false false).symm) = id :=
    funext fun x => cast_eq rfl x
  simp only [hc₁, hc₃, Function.comp_id, Function.id_comp] at h
  dsimp only [vMixedSrc, Movie.MM6.sourceTerm]
  exact h

/-- On any three-strand colouring `c`, `sourceState c` pulls back `srcOrientedState c` along
`sourceLabels`. -/
@[simp] theorem srcOrientedState_comp_sourceLabels (c : Fin 3 → Bool) :
    MovieMove.MM6.srcOrientedState (P := P) (k := k) c ∘ Movie.MM6.sourceLabels =
      Movie.MM6.sourceState c := by
  funext x
  rcases x with (((a | b) | d) | e) <;> rfl

/-- On any colouring `c`, `srcOrientedState c` equals `sourceState c ∘ sourceLabels.symm`. -/
theorem sourceState_comp_sourceLabels_symm (c : Fin 3 → Bool) :
    Movie.MM6.sourceState c ∘ Movie.MM6.sourceLabels.symm =
      MovieMove.MM6.srcOrientedState (P := P) (k := k) c := by
  funext x
  rcases x with (a | ((b | d) | e)) <;> rfl

/-- At the all-oriented vertex, `sourceIso.hom` sends `sourceState c` to `srcOrientedState c`
with Kronecker-delta entries across all target states `τ`. -/
theorem sourceIso_hom_oriented_apply (c : Fin 3 → Bool)
    (τ : Movie.MM6.UniformSourceArcs → Bool) :
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f vMixedSrc
      (Movie.MM6.sourceIndex (P := P) (k := k) vMixedSrc)).val (Movie.MM6.sourceState c) τ =
      Web.chi (τ = MovieMove.MM6.srcOrientedState (P := P) (k := k) c) := by
  rw [sourceIso_hom_vertex (P := P) (k := k) vMixedSrc,
    sourceTerm_oriented_val (P := P) (k := k) (Movie.MM6.sourceState c) τ]
  refine Web.chi_congr ?_
  rw [and_iff_right (mixedSourceWeb_oriented_adm c)]
  constructor
  · intro h
    funext x
    have hx := congrFun h (Movie.MM6.sourceLabels.symm x)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx
    rw [hx, ← sourceState_comp_sourceLabels_symm (P := P) (k := k) c]
    rfl
  · rintro rfl
    exact srcOrientedState_comp_sourceLabels (P := P) (k := k) c

/-- At the all-oriented vertex, `sourceIso.inv` sends `srcOrientedState c` to `sourceState c`
with Kronecker-delta entries across all source states `σ`. -/
theorem sourceIso_inv_oriented_apply (c : Fin 3 → Bool)
    (σ : Movie.MM6.MixedSourceArcs → Bool) :
    ((Movie.MM6.sourceIso (P := P) (k := k)).inv.f
      (Movie.MM6.sourceIndex (P := P) (k := k) vMixedSrc) vMixedSrc).val
      (MovieMove.MM6.srcOrientedState (P := P) (k := k) c) σ =
      Web.chi (σ = Movie.MM6.sourceState c) := by
  have ht := congrFun (congrFun (sourceTerm_inv_val_transpose (P := P) (k := k) vMixedSrc)
    (MovieMove.MM6.srcOrientedState (P := P) (k := k) c)) σ
  rw [sourceIso_inv_vertex (P := P) (k := k) vMixedSrc, ht, Matrix.transpose_apply,
    sourceTerm_oriented_val (P := P) (k := k) σ
      (MovieMove.MM6.srcOrientedState (P := P) (k := k) c)]
  refine Web.chi_congr ?_
  constructor
  · rintro ⟨_, h⟩
    rw [← h, srcOrientedState_comp_sourceLabels (P := P) (k := k) c]
  · rintro rfl
    exact ⟨mixedSourceWeb_oriented_adm c,
      srcOrientedState_comp_sourceLabels (P := P) (k := k) c⟩

/-! #### 1.4 Four-crossing cut recuts and side equivalences (`MM6Cuts`) -/

/-- Explicit chain-map factorization of `mixedSide.hom`. -/
theorem mixedSide_hom_eq :
    (Movie.MM6.mixedSide (P := P) (k := k)).hom =
      Movie.MM6.mixedStep.hom ≫ Movie.MM6.mixedCut.iso.hom ≫ (Movie.MM6.pairEquiv false).hom := by
  simp only [Movie.MM6.mixedSide, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]

/-- Explicit chain-map factorization of `mixedSide.inv`. -/
theorem mixedSide_inv_eq :
    (Movie.MM6.mixedSide (P := P) (k := k)).inv =
      (Movie.MM6.pairEquiv false).inv ≫ Movie.MM6.mixedCut.iso.inv ≫ Movie.MM6.mixedStep.inv := by
  simp only [Movie.MM6.mixedSide, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]

/-- Explicit chain-map factorization of `uniformSide.hom`. -/
theorem uniformSide_hom_eq :
    (Movie.MM6.uniformSide (P := P) (k := k)).hom =
      Movie.MM6.negativeStep.hom ≫ Movie.MM6.uniformCut.iso.hom ≫
        (Movie.MM6.pairEquiv true).hom := by
  simp only [Movie.MM6.uniformSide, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]

/-- Explicit chain-map factorization of `uniformSide.inv`. -/
theorem uniformSide_inv_eq :
    (Movie.MM6.uniformSide (P := P) (k := k)).inv =
      (Movie.MM6.pairEquiv true).inv ≫ Movie.MM6.uniformCut.iso.inv ≫
        Movie.MM6.negativeStep.inv := by
  simp only [Movie.MM6.uniformSide, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]

/-- Exact R2 retract cancellation inside `mixedSide` between `mixedCut` and `pairEquiv false`. -/
theorem mixedSide_inv_step_cancel :
    (Movie.MM6.pairEquiv (P := P) (k := k) false).inv ≫
      Movie.MM6.mixedCut.iso.inv ≫ Movie.MM6.mixedCut.iso.hom ≫
      (Movie.MM6.pairEquiv false).hom = 𝟙 _ := by
  rw [← Category.assoc Movie.MM6.mixedCut.iso.inv, Iso.inv_hom_id, Category.id_comp,
    Movie.MM6.pair_insert_remove false]

/-- Exact R2 retract cancellation inside `uniformSide` between `uniformCut` and `pairEquiv true`. -/
theorem uniformSide_inv_step_cancel :
    (Movie.MM6.pairEquiv (P := P) (k := k) true).inv ≫
      Movie.MM6.uniformCut.iso.inv ≫ Movie.MM6.uniformCut.iso.hom ≫
      (Movie.MM6.pairEquiv true).hom = 𝟙 _ := by
  rw [← Category.assoc Movie.MM6.uniformCut.iso.inv, Iso.inv_hom_id, Category.id_comp,
    Movie.MM6.pair_insert_remove true]

/-- Bundled Section 1 package unifying `MM6`, `MM6Cuts`, `MM6SourceRecut`, and
`MM6SourceDifferential`. -/
structure CoreCutSourcePackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Split-epimorphism witness for the parallel R2 projection at both bigon sites. -/
  pairSplitEpi : ∀ front : Bool,
    SplitEpi (Movie.MM6.pairEquiv (P := P) (k := k) front).hom
  /-- Exact matching-side R2 retract identity at both bigon sites. -/
  pair_retract : ∀ front : Bool,
    (Movie.MM6.pairEquiv (P := P) (k := k) front).inv ≫
      (Movie.MM6.pairEquiv front).hom = 𝟙 _
  /-- Exact idempotence of the R2 bigon projection-inclusion composite at both sites. -/
  pair_idemp : ∀ front : Bool,
    ((Movie.MM6.pairEquiv (P := P) (k := k) front).hom ≫
      (Movie.MM6.pairEquiv front).inv) ≫
    ((Movie.MM6.pairEquiv front).hom ≫ (Movie.MM6.pairEquiv front).inv) =
      (Movie.MM6.pairEquiv front).hom ≫ (Movie.MM6.pairEquiv front).inv
  /-- Forward matrix identity `sourceIso.hom.f = sourceBlocksIso.hom`. -/
  source_hom_blocks :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom.f =
      (Movie.MM6.sourceBlocksIso (P := P) (k := k)).hom
  /-- Inverse matrix identity `sourceIso.inv.f = sourceBlocksIso.inv`. -/
  source_inv_blocks :
    (Movie.MM6.sourceIso (P := P) (k := k)).inv.f =
      (Movie.MM6.sourceBlocksIso (P := P) (k := k)).inv
  /-- Transpose duality on every vertex block of `sourceTerm`. -/
  source_transpose : ∀ i : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.ι,
    (Movie.MM6.sourceTerm (P := P) (k := k) i).iso.inv.val =
      (Movie.MM6.sourceTerm (P := P) (k := k) i).iso.hom.val.transpose
  /-- All-oriented evaluation of `sourceIso.hom` across all 8 boundary colourings. -/
  source_oriented_hom : ∀ (c : Fin 3 → Bool) (τ : Movie.MM6.UniformSourceArcs → Bool),
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f vMixedSrc
      (Movie.MM6.sourceIndex (P := P) (k := k) vMixedSrc)).val (Movie.MM6.sourceState c) τ =
      Web.chi (τ = MovieMove.MM6.srcOrientedState (P := P) (k := k) c)
  /-- All-oriented evaluation of `sourceIso.inv` across all 8 boundary colourings. -/
  source_oriented_inv : ∀ (c : Fin 3 → Bool) (σ : Movie.MM6.MixedSourceArcs → Bool),
    ((Movie.MM6.sourceIso (P := P) (k := k)).inv.f
      (Movie.MM6.sourceIndex (P := P) (k := k) vMixedSrc) vMixedSrc).val
      (MovieMove.MM6.srcOrientedState (P := P) (k := k) c) σ =
      Web.chi (σ = Movie.MM6.sourceState c)
  /-- Explicit factorization of `mixedSide.hom`. -/
  mixed_side_hom :
    (Movie.MM6.mixedSide (P := P) (k := k)).hom =
      Movie.MM6.mixedStep.hom ≫ Movie.MM6.mixedCut.iso.hom ≫ (Movie.MM6.pairEquiv false).hom
  /-- Explicit factorization of `uniformSide.hom`. -/
  uniform_side_hom :
    (Movie.MM6.uniformSide (P := P) (k := k)).hom =
      Movie.MM6.negativeStep.hom ≫ Movie.MM6.uniformCut.iso.hom ≫
        (Movie.MM6.pairEquiv true).hom

/-- Canonical Section 1 package instance. -/
def coreCutSourcePackage : CoreCutSourcePackage R P k where
  pairSplitEpi := pairEquivSplitEpi
  pair_retract := Movie.MM6.pair_insert_remove
  pair_idemp := pairEquiv_retract_idemp
  source_hom_blocks := sourceIso_hom_f_eq_blocksIso
  source_inv_blocks := sourceIso_inv_f_eq_blocksIso
  source_transpose := sourceTerm_inv_val_transpose
  source_oriented_hom := sourceIso_hom_oriented_apply
  source_oriented_inv := sourceIso_inv_oriented_apply
  mixed_side_hom := mixedSide_hom_eq
  uniform_side_hom := uniformSide_hom_eq

end SourceAlg

end CoreCutSource

/-! ### Section 2: MM6 Pair Recut, Stack Recut & Full Recut Equivalence Package -/

section PairStackFullRecut

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-! #### 2.1 Pair recut combinatorics and arc-label identifications -/

/-- The active outer arc and spare arc at either site are distinct and both differ from `2`. -/
theorem pairArc_distinct (front : Bool) :
    Movie.MM6.pairArc front false ≠ Movie.MM6.pairArc front true ∧
    Movie.MM6.pairArc front false ≠ 2 ∧
    Movie.MM6.pairArc front true ≠ 2 := by
  cases front <;> decide

/-- `Movie.MM6.braidCrossing` is definitionally `MovieMove.MM6.siteGen`. -/
theorem braidCrossing_eq_siteGen (front positive : Bool) :
    Movie.MM6.braidCrossing (P := P) (k := k) front positive =
      MovieMove.MM6.siteGen front positive :=
  rfl

/-- `Movie.MM6.pairDiskWeb` is definitionally `MovieMove.MM6.pairDiskBigonWeb`. -/
theorem pairDiskWeb_eq_pairDiskBigonWeb (front i j : Bool) :
    Movie.MM6.pairDiskWeb front i j = MovieMove.MM6.pairDiskBigonWeb front i j :=
  rfl

/-- `Movie.MM6.pairStackWeb` is definitionally `MovieMove.MM6.stackedBigonWeb`. -/
theorem pairStackWeb_eq_stackedBigonWeb (front i j : Bool) :
    Movie.MM6.pairStackWeb front i j = MovieMove.MM6.stackedBigonWeb front i j :=
  rfl

/-- The arc-relabelling bijection `pairLabels front` of `MM6PairRecut` coincides identically with
`pairBigonArcEquiv front` of `MM6Recut`. -/
theorem pairLabels_eq_pairBigonArcEquiv (front : Bool) :
    Movie.MM6.pairLabels front = MovieMove.MM6.pairBigonArcEquiv front := by
  refine Equiv.ext fun x => ?_
  cases front <;> rcases x with (_ | (((_ | _) | (_ | _)) | ⟨⟩)) <;> rfl

/-- The normalized disk objects `pairDiskObject` and `pairDiskBigonSlot` agree identically. -/
theorem pairDiskObject_eq_pairDiskBigonSlot (front i j : Bool) :
    Movie.MM6.pairDiskObject (P := P) (k := k) front i j =
      MovieMove.MM6.pairDiskBigonSlot front i j := by
  cases i <;> cases j <;> rfl

/-- The normalized stacked objects `pairStackObject` and `stackedBigonSlot` agree identically. -/
theorem pairStackObject_eq_stackedBigonSlot (front i j : Bool) :
    Movie.MM6.pairStackObject (P := P) (k := k) front i j =
      MovieMove.MM6.stackedBigonSlot front i j := by
  cases i <;> cases j <;> rfl

/-- `diskStrandLabels front` agrees with `(pairBoundaryEquiv front).symm`. -/
theorem diskStrandLabels_eq_pairBoundaryEquiv_symm (front : Bool) :
    Movie.MM6.diskStrandLabels front = (MovieMove.MM6.pairBoundaryEquiv front).symm := by
  refine Equiv.ext fun x => (Equiv.eq_symm_apply _).mpr ?_
  cases front <;> rcases x with ((_ | _) | ⟨⟩) <;> rfl

section RecutAlg

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- `MovieMove.MM6.stackObj` is definitionally `ReidemeisterThree.stackObject`. -/
theorem stackObj_eq_stackObject (X Y : FoamCat P k (Fin 3)) :
    MovieMove.MM6.stackObj X Y = stackObject X Y :=
  rfl

/-- `extendStackLeft W σ` is identically `σ ∘ unitSource true W`. -/
theorem extendStackLeft_eq_unitSource {E : Type} (W : Web (Fin 3) E) (σ : E → Bool) :
    MovieMove.MM6.extendStackLeft W σ = σ ∘ unitSource true W := by
  funext x
  rcases x with c | x
  · fin_cases c <;> rfl
  · rfl

/-- `extendStackRight W σ` agrees with `σ ∘ unitSource false W ∘ (sumComm (Fin 3) E).symm`. -/
theorem extendStackRight_eq_unitSource {E : Type} (W : Web (Fin 3) E) (σ : E → Bool) :
    MovieMove.MM6.extendStackRight W σ =
      σ ∘ unitSource false W ∘ (Equiv.sumComm (Fin 3) E).symm := by
  funext x
  rcases x with x | c
  · rfl
  · fin_cases c <;> rfl

/-! #### 2.2 General `CubeRecut` extensionality and pair-recut identification -/

/-- Two `CubeRecut`s with identical vertex bijections and equal vertex forward morphisms induce
the exact same chain isomorphism. -/
theorem cubeRecut_iso_eq {C : Type} {K L : Cx (FoamCat P k C)}
    (r₁ r₂ : CubeRecut K L) (hv : r₁.vertex = r₂.vertex)
    (ht : ∀ i, (r₁.term i).iso.hom = (r₂.term i).iso.hom ≫
      eqToHom (congrArg L.X.X (congrFun (congrArg DFunLike.coe hv) i).symm)) :
    r₁.iso = r₂.iso := by
  classical
  refine Iso.ext (Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_))
  change r₁.matrix i j = r₂.matrix i j
  simp only [CubeRecut.matrix]
  by_cases h : r₂.vertex i = j
  · have h₁ : r₁.vertex i = j := (congrFun (congrArg DFunLike.coe hv) i).trans h
    rw [dite_eq_left h₁, dite_eq_left h, ht i, Category.assoc, eqToHom_trans]
  · have h₁ : r₁.vertex i ≠ j := fun h' => h ((congrFun (congrArg DFunLike.coe hv) i).symm.trans h')
    rw [dite_eq_right h₁, dite_eq_right h]

/-- Special case of `cubeRecut_iso_eq` when `r₁.vertex` and `r₂.vertex` agree pointwise. -/
theorem cubeRecut_iso_eq_of_vertex_eq {C : Type} {K L : Cx (FoamCat P k C)}
    (r₁ r₂ : CubeRecut K L) (hv : ∀ i, r₁.vertex i = r₂.vertex i)
    (ht : ∀ i, (r₁.term i).iso.hom =
      (r₂.term i).iso.hom ≫ eqToHom (congrArg L.X.X (hv i).symm)) :
    r₁.iso = r₂.iso :=
  cubeRecut_iso_eq r₁ r₂ (Equiv.ext hv) ht

/-- Every `CubeRecut` satisfies transpose duality between its forward and inverse vertex blocks. -/
theorem cubeRecut_inv_val_transpose {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) :
    (r.iso.inv.f (r.vertex i) i).val = (r.iso.hom.f i (r.vertex i)).val.transpose := by
  change (r.inverse (r.vertex i) i).val = (r.matrix i (r.vertex i)).val.transpose
  rw [r.inverse_vertex, r.matrix_vertex]
  exact MovieMove.MM6.webRecut_inv_val (r.term i)

/-- Every `FoamCat.WebRecut` preserves quantum shift and has transposed inverse matrix. -/
theorem webRecut_shift_and_transpose {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    X.shift = Y.shift ∧ r.iso.inv.val = r.iso.hom.val.transpose :=
  ⟨r.shift_eq, MovieMove.MM6.webRecut_inv_val r⟩

/-- Slot-level equality identifying the subdivision+relabelling core of `pairTerm` with
`pairBigonSlotRecut`. -/
private theorem pairSlot_iso_hom_eq (front i j : Bool) :
    (((Movie.MM6.pairDiskObject (P := P) (k := k) front i j).subdivisionIso (.inr ())).hom ≫
      (((Movie.MM6.pairDiskObject (P := P) (k := k) front i j).subdivide (.inr ())).relabelIso
        (Movie.MM6.pairLabels front)).hom ≫
      eqToHom (Movie.MM6.pair_object (P := P) (k := k) front i j)) =
    eqToHom (pairDiskObject_eq_pairDiskBigonSlot (P := P) (k := k) front i j) ≫
      (MovieMove.MM6.pairBigonSlotRecut (P := P) (k := k) front i j).iso.hom ≫
      eqToHom (pairStackObject_eq_stackedBigonSlot (P := P) (k := k) front i j).symm := by
  apply FoamCat.hom_ext
  ext σ τ
  rw [← Category.assoc,
    MovieMove.MM6.comp_identify_val (Movie.MM6.pair_object (P := P) (k := k) front i j),
    eqToHom_comp_val (pairDiskObject_eq_pairDiskBigonSlot (P := P) (k := k) front i j),
    MovieMove.MM6.comp_identify_val
      (pairStackObject_eq_stackedBigonSlot (P := P) (k := k) front i j).symm,
    MovieMove.MM6.pairBigonSlotRecut_val]
  let W := Movie.MM6.pairDiskWeb front i j
  let e := Movie.MM6.pairLabels front
  change (W.insertMat (.inr ()) ⬝ (W.subdivide (.inr ())).relabelMat e) σ τ = _
  rw [Web.insertMat_mul_apply]
  by_cases hA : W.Adm σ
  · have hA₁ : (W.subdivide (.inr ())).Adm (Web.extend (σ (.inr ())) σ) :=
      (Web.subdivide_adm W (.inr ()) _).mpr ⟨hA, rfl⟩
    rw [Web.chi_pos hA, one_mul]
    change Web.chi ((W.subdivide (.inr ())).Adm (Web.extend (σ (.inr ())) σ) ∧
      τ ∘ e = Web.extend (σ (.inr ())) σ) = _
    refine Web.chi_congr ?_
    have hA' : (MovieMove.MM6.pairDiskBigonWeb front i j).Adm σ := hA
    rw [and_iff_right hA₁, and_iff_right hA']
    have hlab : e = MovieMove.MM6.pairBigonArcEquiv front :=
      pairLabels_eq_pairBigonArcEquiv front
    constructor
    · intro hEq; funext x
      have hx := congrFun hEq (e.symm x)
      simpa [MovieMove.MM6.extendPairBigon, hlab] using hx
    · intro hEq; funext x
      rw [hEq]
      simp [MovieMove.MM6.extendPairBigon, hlab]
  · rw [Web.chi_neg hA, zero_mul, Web.chi_neg fun hn => hA hn.1]

/-- Pure category-theoretic sandwich lemma collapsing `eqToHom` chains around two equal cores. -/
private theorem eqToHom_pair_bridge {C : Type*} [Category C]
    {A B B' M₁ M₂ C' C'' D : C}
    (h₁ : A = B) (h₁' : A = B') (hB : B = B')
    (h₂ : M₂ = C') (h₃ : C' = D) (h₃' : C'' = D) (hC : C' = C'')
    (f₁ : B ⟶ M₁) (f₂ : M₁ ⟶ M₂) (g : B' ⟶ C'')
    (hfg : f₁ ≫ f₂ ≫ eqToHom h₂ = eqToHom hB ≫ g ≫ eqToHom hC.symm) :
    eqToHom h₁ ≫ (f₁ ≫ (f₂ ≫ (eqToHom h₂ ≫ eqToHom h₃))) =
      eqToHom h₁' ≫ (g ≫ eqToHom h₃') := by
  subst h₁; subst h₁'; subst h₂; subst h₃; subst h₃'
  simpa using hfg

/-- At every vertex `(i, j)`, the vertex morphism of `Movie.MM6.pairTerm` coincides with that of
`MovieMove.MM6.pairBigonTerm`. -/
theorem pairTerm_iso_hom_eq_pairBigonTerm (front i j : Bool) :
    (Movie.MM6.pairTerm (P := P) (k := k) front i j).iso.hom =
      (MovieMove.MM6.pairBigonTerm (P := P) (k := k) front ((i, j), ())).iso.hom ≫
        eqToHom (by cases front <;> rfl) := by
  cases front
  · simp only [eqToHom_refl, Category.comp_id]
    exact eqToHom_pair_bridge
      (Movie.MM6.pair_disk_obj (P := P) (k := k) false i j)
      (MovieMove.MM6.pairDiskBigon_obj (P := P) (k := k) false i j)
      (pairDiskObject_eq_pairDiskBigonSlot (P := P) (k := k) false i j)
      (Movie.MM6.pair_object (P := P) (k := k) false i j)
      (Movie.MM6.pair_stack_obj (P := P) (k := k) false i j).symm
      (MovieMove.MM6.stackedBigon_obj (P := P) (k := k) false i j).symm
      (pairStackObject_eq_stackedBigonSlot (P := P) (k := k) false i j)
      ((Movie.MM6.pairDiskObject (P := P) (k := k) false i j).subdivisionIso (.inr ())).hom
      (((Movie.MM6.pairDiskObject (P := P) (k := k) false i j).subdivide (.inr ())).relabelIso
        (Movie.MM6.pairLabels false)).hom
      (MovieMove.MM6.pairBigonSlotRecut (P := P) (k := k) false i j).iso.hom
      (pairSlot_iso_hom_eq false i j)
  · simp only [eqToHom_refl, Category.comp_id]
    exact eqToHom_pair_bridge
      (Movie.MM6.pair_disk_obj (P := P) (k := k) true i j)
      (MovieMove.MM6.pairDiskBigon_obj (P := P) (k := k) true i j)
      (pairDiskObject_eq_pairDiskBigonSlot (P := P) (k := k) true i j)
      (Movie.MM6.pair_object (P := P) (k := k) true i j)
      (Movie.MM6.pair_stack_obj (P := P) (k := k) true i j).symm
      (MovieMove.MM6.stackedBigon_obj (P := P) (k := k) true i j).symm
      (pairStackObject_eq_stackedBigonSlot (P := P) (k := k) true i j)
      ((Movie.MM6.pairDiskObject (P := P) (k := k) true i j).subdivisionIso (.inr ())).hom
      (((Movie.MM6.pairDiskObject (P := P) (k := k) true i j).subdivide (.inr ())).relabelIso
        (Movie.MM6.pairLabels true)).hom
      (MovieMove.MM6.pairBigonSlotRecut (P := P) (k := k) true i j).iso.hom
      (pairSlot_iso_hom_eq true i j)

/-- Exact chain-isomorphism equality identifying `Movie.MM6.pairRecut front` (`MM6PairRecut`) with
`MovieMove.MM6.pairBigonRecut front` (`MM6Recut`). -/
theorem pairRecut_iso_eq_pairBigonRecut_iso (front : Bool) :
    (Movie.MM6.pairRecut (P := P) (k := k) front).iso =
      (MovieMove.MM6.pairBigonRecut (P := P) (k := k) front).iso := by
  cases front
  · refine cubeRecut_iso_eq_of_vertex_eq _ _ (fun _ => rfl) fun ⟨⟨i, j⟩, ⟨⟩⟩ => ?_
    simpa [Movie.MM6.pairRecut, MovieMove.MM6.pairBigonRecut] using
      pairTerm_iso_hom_eq_pairBigonTerm (P := P) (k := k) false i j
  · refine cubeRecut_iso_eq_of_vertex_eq _ _ (fun _ => rfl) fun ⟨⟨i, j⟩, ⟨⟩⟩ => ?_
    simpa [Movie.MM6.pairRecut, MovieMove.MM6.pairBigonRecut] using
      pairTerm_iso_hom_eq_pairBigonTerm (P := P) (k := k) true i j

/-- Transpose evaluation of `(pairRecut front).iso.inv` at every bigon vertex. -/
theorem pairRecut_inv_val_transpose (front : Bool)
    (p : ((Movie.MM6.pairDisk (P := P) (k := k) front).plug parallelBigon).complex.X.ι) :
    ((Movie.MM6.pairRecut (P := P) (k := k) front).iso.inv.f
      ((Movie.MM6.pairRecut front).vertex p) p).val =
    ((Movie.MM6.pairRecut front).iso.hom.f
      p ((Movie.MM6.pairRecut front).vertex p)).val.transpose :=
  cubeRecut_inv_val_transpose (Movie.MM6.pairRecut front) p

/-- The contextualized bigon recuts in `survivingExterior front` agree identically. -/
theorem pairRecut_inContext_iso_eq (front : Bool) :
    (Recut.inContext (Movie.MM6.survivingExterior (P := P) (k := k) front)
      (Recut.cube (Movie.MM6.pairRecut front)).reverse).iso =
    (Recut.inContext (Movie.MM6.survivingExterior front)
      (Recut.cube (MovieMove.MM6.pairBigonRecut front)).reverse).iso := by
  simp only [Recut.iso, pairRecut_iso_eq_pairBigonRecut_iso]

/-! #### 2.3 Stack associator, Mac Lane pentagon, and left/right unit identification -/

/-- Exact isomorphism equality between `ReidemeisterThree.stackAssocTerm` and
`MovieMove.MM6.stackAssocWebRecut`. -/
theorem stackAssocTerm_iso_eq_stackAssocWebRecut (X Y Z : FoamCat P k (Fin 3)) :
    (stackAssocTerm X Y Z).iso = (MovieMove.MM6.stackAssocWebRecut X Y Z).iso :=
  Iso.ext rfl

/-- Exact chain-isomorphism equality identifying `ReidemeisterThree.stackAssoc` (`StackAssoc`)
with `MovieMove.MM6.stackAssocRecut` (`MM6StackRecut`). -/
theorem stackAssoc_iso_eq_stackAssocRecut_iso (A B C : Diagram P k (Fin 3)) :
    (stackAssoc A B C).iso = (MovieMove.MM6.stackAssocRecut A B C).iso :=
  cubeRecut_iso_eq_of_vertex_eq _ _ (fun _ => rfl) fun _ => by
    simp only [stackAssoc, MovieMove.MM6.stackAssocRecut, eqToHom_refl, Category.comp_id]
    rfl

/-- Inverse matrix formula for `stackAssocWebRecut` via transpose duality. -/
theorem stackAssocWebRecut_inv_val (X Y Z : FoamCat P k (Fin 3))
    (τ : X.E ⊕ (Y.E ⊕ Z.E) → Bool) (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) :
    (MovieMove.MM6.stackAssocWebRecut X Y Z).iso.inv.val τ σ =
      Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ ∧
        τ ∘ Equiv.sumAssoc X.E Y.E Z.E = σ) := by
  rw [MovieMove.MM6.webRecut_inv_val, Matrix.transpose_apply,
    MovieMove.MM6.stackAssocWebRecut_val]
  rfl

/-- Helper: admissibility of `stackWeb` after reassociating the left three factors of a
four-fold stack. -/
private theorem stackWeb_four_adm_step {E₁ E₂ E₃ E₄ : Type}
    (W₁ : Web (Fin 3) E₁) (W₂ : Web (Fin 3) E₂) (W₃ : Web (Fin 3) E₃) (W₄ : Web (Fin 3) E₄)
    (σ : ((E₁ ⊕ E₂) ⊕ E₃) ⊕ E₄ → Bool)
    (hσ : (stackWeb (stackWeb (stackWeb W₁ W₂) W₃) W₄).Adm σ) :
    (stackWeb (stackWeb W₁ (stackWeb W₂ W₃)) W₄).Adm
      (σ ∘ (Equiv.sumCongr (Equiv.sumAssoc E₁ E₂ E₃) (Equiv.refl E₄)).symm) := by
  have hL := MovieMove.MM6.stackWeb_adm_left hσ
  have hR := MovieMove.MM6.stackWeb_adm_right hσ
  refine (Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr (Web.tensor_adm.mpr ⟨?_, hR⟩), ?_⟩
  · rw [← MovieMove.MM6.stackWeb_assoc, Web.relabel_adm]
    simpa [Function.comp_def] using hL
  · intro c hc
    have hre := ((Web.reindex_adm stackingBoundary).mp hσ).2 c hc
    rcases c with u | u
    · rw [Web.reglue_bdIn] at hre ⊢
      fin_cases u
      · exact (hc ⟨0, rfl⟩).elim
      · exact (hc ⟨1, rfl⟩).elim
      · have h2 : (stackWeb W₁ (stackWeb W₂ W₃)).bdOut
            ((σ ∘ (Equiv.sumCongr (Equiv.sumAssoc E₁ E₂ E₃) (Equiv.refl E₄)).symm) ∘ Sum.inl) 2 =
            (stackWeb (stackWeb W₁ W₂) W₃).bdOut (σ ∘ Sum.inl) 2 := by
          rw [← MovieMove.MM6.stackWeb_assoc]
          rfl
        exact hre.trans h2.symm
    · rw [Web.reglue_bdIn] at hre ⊢
      fin_cases u
      · have h0 : (stackWeb W₁ (stackWeb W₂ W₃)).bdIn
            ((σ ∘ (Equiv.sumCongr (Equiv.sumAssoc E₁ E₂ E₃) (Equiv.refl E₄)).symm) ∘ Sum.inl) 0 =
            (stackWeb (stackWeb W₁ W₂) W₃).bdIn (σ ∘ Sum.inl) 0 := by
          rw [← MovieMove.MM6.stackWeb_assoc]
          simp [Web.bdIn, Web.relabel_next, Web.relabel_out, Function.comp_def]
        exact h0.trans hre
      · have h1 : (stackWeb W₁ (stackWeb W₂ W₃)).bdIn
            ((σ ∘ (Equiv.sumCongr (Equiv.sumAssoc E₁ E₂ E₃) (Equiv.refl E₄)).symm) ∘ Sum.inl) 1 =
            (stackWeb (stackWeb W₁ W₂) W₃).bdIn (σ ∘ Sum.inl) 1 := by
          rw [← MovieMove.MM6.stackWeb_assoc]
          simp [Web.bdIn, Web.relabel_next, Web.relabel_out, Function.comp_def]
        exact h1.trans hre
      · exact (hc ⟨2, rfl⟩).elim

/-- Helper: matrix entries of `(stackAssocWebRecut X Y Z) ⊗ 𝟙 W`. -/
private theorem stackHom_assoc_id_val (X Y Z W : FoamCat P k (Fin 3))
    (ξ : ((X.E ⊕ Y.E) ⊕ Z.E) ⊕ W.E → Bool) (η : (X.E ⊕ (Y.E ⊕ Z.E)) ⊕ W.E → Bool) :
    (MovieMove.MM6.stackHom (MovieMove.MM6.stackAssocWebRecut X Y Z).iso.hom (𝟙 W)).val ξ η =
      Web.chi ((stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm ξ ∧
        η ∘ Equiv.sumCongr (Equiv.sumAssoc X.E Y.E Z.E) (Equiv.refl W.E) = ξ) := by
  let e₁ := Equiv.sumCongr (Equiv.sumAssoc X.E Y.E Z.E) (Equiv.refl W.E)
  have hval := MovieMove.MM6.stackHom_val (MovieMove.MM6.stackAssocWebRecut X Y Z).iso.hom (𝟙 W) ξ η
  rw [hval, MovieMove.MM6.stackAssocWebRecut_val, FoamCat.id_val]
  have hadmEq : (stackWeb (MovieMove.MM6.stackObj (MovieMove.MM6.stackObj X Y) Z).web W.web).Adm
      ξ ↔ (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm ξ := Iff.rfl
  rw [Web.chi_congr hadmEq]
  by_cases hξ : (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm ξ
  · rw [Web.chi_pos hξ, one_mul]
    have hLξ := MovieMove.MM6.stackWeb_adm_left hξ
    have hRξ := MovieMove.MM6.stackWeb_adm_right hξ
    by_cases hη : η ∘ e₁ = ξ
    · have hηL : (η ∘ Sum.inl) ∘ Equiv.sumAssoc X.E Y.E Z.E = ξ ∘ Sum.inl := by
        funext u; exact congrFun hη (.inl u)
      have hηR : η ∘ Sum.inr = ξ ∘ Sum.inr := by
        funext u; exact congrFun hη (.inr u)
      rw [Web.chi_pos ⟨hξ, hη⟩, hηR, Web.proj_apply_self, Web.chi_pos hRξ, mul_one]
      exact Web.chi_pos ⟨hLξ, hηL⟩
    · rw [Web.chi_neg (fun hn => hη hn.2)]
      by_cases hηR : ξ ∘ Sum.inr = η ∘ Sum.inr
      · have hηL : ¬ ((η ∘ Sum.inl) ∘ Equiv.sumAssoc X.E Y.E Z.E = ξ ∘ Sum.inl) := by
          intro hL; apply hη; funext x
          rcases x with u | u
          · exact congrFun hL u
          · exact (congrFun hηR u).symm
        change Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm (ξ ∘ Sum.inl) ∧
          (η ∘ Sum.inl) ∘ Equiv.sumAssoc X.E Y.E Z.E = ξ ∘ Sum.inl) * _ = 0
        rw [Web.chi_neg (fun hn => hηL hn.2), zero_mul]
      · rw [Web.proj_apply_ne _ hηR, mul_zero]
  · rw [Web.chi_neg hξ, zero_mul, Web.chi_neg (fun hn => hξ hn.1)]

/-- Helper: matrix entries of `𝟙 X ⊗ (stackAssocWebRecut Y Z W)`. -/
private theorem stackHom_id_assoc_val (X Y Z W : FoamCat P k (Fin 3))
    (ξ : X.E ⊕ ((Y.E ⊕ Z.E) ⊕ W.E) → Bool) (η : X.E ⊕ (Y.E ⊕ (Z.E ⊕ W.E)) → Bool) :
    (MovieMove.MM6.stackHom (𝟙 X) (MovieMove.MM6.stackAssocWebRecut Y Z W).iso.hom).val ξ η =
      Web.chi ((stackWeb X.web (stackWeb (stackWeb Y.web Z.web) W.web)).Adm ξ ∧
        η ∘ Equiv.sumCongr (Equiv.refl X.E) (Equiv.sumAssoc Y.E Z.E W.E) = ξ) := by
  let e₃ := Equiv.sumCongr (Equiv.refl X.E) (Equiv.sumAssoc Y.E Z.E W.E)
  have hval := MovieMove.MM6.stackHom_val (𝟙 X) (MovieMove.MM6.stackAssocWebRecut Y Z W).iso.hom ξ η
  rw [hval, MovieMove.MM6.stackAssocWebRecut_val, FoamCat.id_val]
  have hadmEq : (stackWeb X.web (MovieMove.MM6.stackObj (MovieMove.MM6.stackObj Y Z) W).web).Adm
      ξ ↔ (stackWeb X.web (stackWeb (stackWeb Y.web Z.web) W.web)).Adm ξ := Iff.rfl
  rw [Web.chi_congr hadmEq]
  by_cases hξ : (stackWeb X.web (stackWeb (stackWeb Y.web Z.web) W.web)).Adm ξ
  · rw [Web.chi_pos hξ, one_mul]
    have hLξ := MovieMove.MM6.stackWeb_adm_left hξ
    have hRξ := MovieMove.MM6.stackWeb_adm_right hξ
    by_cases hη : η ∘ e₃ = ξ
    · have hηL : η ∘ Sum.inl = ξ ∘ Sum.inl := by
        funext u; exact congrFun hη (.inl u)
      have hηR : (η ∘ Sum.inr) ∘ Equiv.sumAssoc Y.E Z.E W.E = ξ ∘ Sum.inr := by
        funext u; exact congrFun hη (.inr u)
      rw [Web.chi_pos ⟨hξ, hη⟩, hηL, Web.proj_apply_self, Web.chi_pos hLξ, one_mul]
      exact Web.chi_pos ⟨hRξ, hηR⟩
    · rw [Web.chi_neg (fun hn => hη hn.2)]
      by_cases hηL : ξ ∘ Sum.inl = η ∘ Sum.inl
      · have hηR : ¬ ((η ∘ Sum.inr) ∘ Equiv.sumAssoc Y.E Z.E W.E = ξ ∘ Sum.inr) := by
          intro hR; apply hη; funext x
          rcases x with u | u
          · exact (congrFun hηL u).symm
          · exact congrFun hR u
        change _ * Web.chi ((stackWeb (stackWeb Y.web Z.web) W.web).Adm (ξ ∘ Sum.inr) ∧
          (η ∘ Sum.inr) ∘ Equiv.sumAssoc Y.E Z.E W.E = ξ ∘ Sum.inr) = 0
        rw [Web.chi_neg (fun hn => hηR hn.2), mul_zero]
      · rw [Web.proj_apply_ne _ hηL, zero_mul]
  · rw [Web.chi_neg hξ, zero_mul, Web.chi_neg (fun hn => hξ hn.1)]

/-- Helper: matrix entries of the two-step left-to-middle-to-right associator
`(stackAssocWebRecut X₁ X₂ X₃ ⊗ 𝟙 X₄) ≫ stackAssocWebRecut X₁ (X₂ ⊗ X₃) X₄`. -/
private theorem stackAssoc_twoStep_val (X₁ X₂ X₃ X₄ : FoamCat P k (Fin 3))
    (σ : ((X₁.E ⊕ X₂.E) ⊕ X₃.E) ⊕ X₄.E → Bool)
    (τ : X₁.E ⊕ ((X₂.E ⊕ X₃.E) ⊕ X₄.E) → Bool) :
    (MovieMove.MM6.stackHom (MovieMove.MM6.stackAssocWebRecut X₁ X₂ X₃).iso.hom (𝟙 X₄) ≫
      (MovieMove.MM6.stackAssocWebRecut X₁ (MovieMove.MM6.stackObj X₂ X₃) X₄).iso.hom).val σ τ =
      Web.chi ((stackWeb (stackWeb (stackWeb X₁.web X₂.web) X₃.web) X₄.web).Adm σ ∧
        τ ∘ (Equiv.sumCongr (Equiv.sumAssoc X₁.E X₂.E X₃.E) (Equiv.refl X₄.E)).trans
          (Equiv.sumAssoc X₁.E (X₂.E ⊕ X₃.E) X₄.E) = σ) := by
  let e₁ := Equiv.sumCongr (Equiv.sumAssoc X₁.E X₂.E X₃.E) (Equiv.refl X₄.E)
  let e₂ := Equiv.sumAssoc X₁.E (X₂.E ⊕ X₃.E) X₄.E
  rw [FoamCat.comp_val, Matrix.mul_apply]
  refine (Finset.sum_eq_single (σ ∘ e₁.symm) (fun ρ _ hρ => ?_) (by simp)).trans ?_
  · rw [stackHom_assoc_id_val, Web.chi_neg (fun hn => hρ (by
      rw [← hn.2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id])), zero_mul]
  · rw [stackHom_assoc_id_val, MovieMove.MM6.stackAssocWebRecut_val]
    have hadm₂ : (stackWeb (stackWeb X₁.web (MovieMove.MM6.stackObj X₂ X₃).web) X₄.web).Adm
        (σ ∘ e₁.symm) ↔
        (stackWeb (stackWeb X₁.web (stackWeb X₂.web X₃.web)) X₄.web).Adm (σ ∘ e₁.symm) := Iff.rfl
    change Web.chi _ * Web.chi ((stackWeb (stackWeb X₁.web
      (MovieMove.MM6.stackObj X₂ X₃).web) X₄.web).Adm (σ ∘ e₁.symm) ∧ τ ∘ e₂ = σ ∘ e₁.symm) = _
    by_cases hσ : (stackWeb (stackWeb (stackWeb X₁.web X₂.web) X₃.web) X₄.web).Adm σ
    · have h1 : (σ ∘ e₁.symm) ∘ e₁ = σ := by
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      have hA2 := hadm₂.mpr (stackWeb_four_adm_step X₁.web X₂.web X₃.web X₄.web σ hσ)
      rw [Web.chi_pos ⟨hσ, h1⟩, one_mul]
      refine Web.chi_congr ?_
      rw [and_iff_right hA2, and_iff_right hσ]
      constructor
      · intro hEq; funext x
        have hx := congrFun hEq (e₁ x)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx
        exact hx
      · intro hEq; funext x
        have hx : τ (e₂ (e₁ (e₁.symm x))) = σ (e₁.symm x) := congrFun hEq (e₁.symm x)
        rw [e₁.apply_symm_apply] at hx
        exact hx
    · rw [Web.chi_neg (fun hn => hσ hn.1), zero_mul, Web.chi_neg (fun hn => hσ hn.1)]

/-- Object-level Mac Lane pentagon identity for `stackAssocWebRecut` on four `FoamCat` objects. -/
theorem stackAssocWebRecut_pentagon (X Y Z W : FoamCat P k (Fin 3)) :
    (MovieMove.MM6.stackAssocWebRecut (MovieMove.MM6.stackObj X Y) Z W).iso.hom ≫
      (MovieMove.MM6.stackAssocWebRecut X Y (MovieMove.MM6.stackObj Z W)).iso.hom =
    MovieMove.MM6.stackHom (MovieMove.MM6.stackAssocWebRecut X Y Z).iso.hom (𝟙 W) ≫
      (MovieMove.MM6.stackAssocWebRecut X (MovieMove.MM6.stackObj Y Z) W).iso.hom ≫
      MovieMove.MM6.stackHom (𝟙 X) (MovieMove.MM6.stackAssocWebRecut Y Z W).iso.hom := by
  apply FoamCat.hom_ext
  ext σ τ
  let eL := (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).trans (Equiv.sumAssoc X.E Y.E (Z.E ⊕ W.E))
  let e₁ := Equiv.sumCongr (Equiv.sumAssoc X.E Y.E Z.E) (Equiv.refl W.E)
  let e₂ := Equiv.sumAssoc X.E (Y.E ⊕ Z.E) W.E
  let e₃ := Equiv.sumCongr (Equiv.refl X.E) (Equiv.sumAssoc Y.E Z.E W.E)
  have he_eq : (e₁.trans e₂).trans e₃ = eL := by
    refine Equiv.ext fun x => ?_
    rcases x with (((_ | _) | _) | _) <;> rfl
  have hLHSev : ((MovieMove.MM6.stackAssocWebRecut (MovieMove.MM6.stackObj X Y) Z W).iso.hom ≫
      (MovieMove.MM6.stackAssocWebRecut X Y (MovieMove.MM6.stackObj Z W)).iso.hom).val σ τ =
      Web.chi ((stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm σ ∧
        τ ∘ eL = σ) := by
    rw [FoamCat.comp_val, MovieMove.MM6.stackAssocWebRecut_val,
      MovieMove.MM6.stackAssocWebRecut_val, Matrix.mul_apply]
    refine (Finset.sum_eq_single (σ ∘ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm)
      (fun ρ _ hρ => ?_) (by simp)).trans ?_
    · change Web.chi (_ ∧ ρ ∘ Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E = σ) * _ = 0
      rw [Web.chi_neg (fun hn => hρ (funext fun x => by
        rw [← hn.2]
        exact congrArg ρ ((Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).apply_symm_apply x).symm)),
        zero_mul]
    · change Web.chi ((stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm σ ∧
        (σ ∘ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm) ∘ Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E = σ) *
        Web.chi ((stackWeb (stackWeb X.web Y.web) (stackWeb Z.web W.web)).Adm
          (σ ∘ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm) ∧
          τ ∘ Equiv.sumAssoc X.E Y.E (Z.E ⊕ W.E) =
            σ ∘ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm) = _
      by_cases hσ : (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm σ
      · have h1 : (σ ∘ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm) ∘
            Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E = σ := by
          rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
        have hA1 : (stackWeb (stackWeb X.web Y.web) (stackWeb Z.web W.web)).Adm
            (σ ∘ (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm) := by
          rw [← MovieMove.MM6.stackWeb_assoc, Web.relabel_adm, Function.comp_assoc,
            Equiv.symm_comp_self, Function.comp_id]
          exact hσ
        rw [Web.chi_pos ⟨hσ, h1⟩, one_mul]
        refine Web.chi_congr ?_
        rw [and_iff_right hA1, and_iff_right hσ]
        constructor
        · intro hEq; funext x
          have hx := congrFun hEq (Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E x)
          simpa [Function.comp_def, eL] using hx
        · intro hEq; funext x
          have hx := congrFun hEq ((Equiv.sumAssoc (X.E ⊕ Y.E) Z.E W.E).symm x)
          simpa [Function.comp_def, eL] using hx
      · rw [Web.chi_neg (fun hn => hσ hn.1), zero_mul, Web.chi_neg (fun hn => hσ hn.1)]
  have hRHSev : ((MovieMove.MM6.stackHom (MovieMove.MM6.stackAssocWebRecut X Y Z).iso.hom (𝟙 W) ≫
      (MovieMove.MM6.stackAssocWebRecut X (MovieMove.MM6.stackObj Y Z) W).iso.hom) ≫
      MovieMove.MM6.stackHom (𝟙 X) (MovieMove.MM6.stackAssocWebRecut Y Z W).iso.hom).val σ τ =
      Web.chi ((stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm σ ∧
        τ ∘ eL = σ) := by
    rw [FoamCat.comp_val, Matrix.mul_apply]
    refine (Finset.sum_eq_single (σ ∘ (e₁.trans e₂).symm) (fun ρ _ hρ => ?_) (by simp)).trans ?_
    · rw [stackAssoc_twoStep_val, Web.chi_neg (fun hn => hρ (funext fun x => by
        rw [← hn.2]
        exact congrArg ρ ((e₁.trans e₂).apply_symm_apply x).symm)), zero_mul]
    · rw [stackAssoc_twoStep_val, stackHom_id_assoc_val]
      by_cases hσ : (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm σ
      · have h1 : (σ ∘ (e₁.trans e₂).symm) ∘ (e₁.trans e₂) = σ := by
          rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
        have hA2 := stackWeb_four_adm_step X.web Y.web Z.web W.web σ hσ
        have hA3 : (stackWeb X.web (stackWeb (stackWeb Y.web Z.web) W.web)).Adm
            (σ ∘ (e₁.trans e₂).symm) := by
          rw [← MovieMove.MM6.stackWeb_assoc, Web.relabel_adm]
          simpa [Function.comp_def, e₁, e₂] using hA2
        rw [Web.chi_pos ⟨hσ, h1⟩, one_mul, ← he_eq]
        refine Web.chi_congr ?_
        rw [and_iff_right hA3, and_iff_right hσ]
        constructor
        · intro hEq; funext x
          have hx := congrFun hEq ((e₁.trans e₂) x)
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx
          exact hx
        · intro hEq; funext x
          have hx := congrFun hEq ((e₁.trans e₂).symm x)
          simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at hx
          exact hx
      · rw [Web.chi_neg (fun hn => hσ hn.1), zero_mul, Web.chi_neg (fun hn => hσ hn.1)]
  rw [← Category.assoc]
  exact hLHSev.trans hRHSev.symm

/-- Helper: off-diagonal vanishing of `(stackLeftCtx D).map (stackAssocRecut A B C).iso.hom`. -/
private theorem stackLeftCtx_assoc_offDiag (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι)
    (x : (stack A (stack B C)).complex.X.ι × D.complex.X.ι) (hx : x ≠ ((a, (b, c)), d)) :
    ((MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f
      (((a, b), c), d) x = 0 := by
  rcases x with ⟨⟨a₁, ⟨b₁, c₁⟩⟩, d₁⟩
  let r := MovieMove.MM6.stackAssocRecut A B C
  change MovieMove.MM6.stackHom (r.matrix ((a, b), c) (a₁, (b₁, c₁))) ((𝟙 D.complex.X) d d₁) = 0
  by_cases hd : d = d₁
  · subst hd
    have hne : r.vertex ((a, b), c) ≠ (a₁, (b₁, c₁)) := fun he => hx (by rw [← he]; rfl)
    rw [cubeRecut_matrix_of_ne r hne]
    change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
      (FoamCat.tensor.map 0 _)) = 0
    simp only [Pairing.map_zero_left, Functor.map_zero]
  · rw [Mat_.id_apply_of_ne _ _ _ hd]
    change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
      (FoamCat.tensor.map _ 0)) = 0
    simp only [Pairing.map_zero_right, Functor.map_zero]

/-- Helper: off-diagonal vanishing of `(stackRightCtx A).map (stackAssocRecut B C D).iso.hom`. -/
private theorem stackRightCtx_assoc_offDiag (A B C D : Diagram P k (Fin 3))
    (a a' : A.complex.X.ι) (b b' : B.complex.X.ι) (c c' : C.complex.X.ι) (d d' : D.complex.X.ι)
    (h : ¬ (a = a' ∧ b = b' ∧ c = c' ∧ d = d')) :
    ((MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
      (a, ((b, c), d)) (a', (b', (c', d'))) = 0 := by
  let r := MovieMove.MM6.stackAssocRecut B C D
  change MovieMove.MM6.stackHom ((𝟙 A.complex.X) a a')
    (r.matrix ((b, c), d) (b', (c', d'))) = 0
  by_cases ha : a = a'
  · subst ha
    have hne : r.vertex ((b, c), d) ≠ (b', (c', d')) := fun he => by
      change (b, (c, d)) = (b', (c', d')) at he
      simp only [Prod.mk.injEq] at he
      exact h ⟨rfl, he.1, he.2.1, he.2.2⟩
    rw [cubeRecut_matrix_of_ne r hne]
    change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
      (FoamCat.tensor.map _ 0)) = 0
    simp only [Pairing.map_zero_right, Functor.map_zero]
  · rw [Mat_.id_apply_of_ne _ _ _ ha]
    change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
      (FoamCat.tensor.map 0 _)) = 0
    simp only [Pairing.map_zero_left, Functor.map_zero]

/-- Helper computing the LHS matrix entry in `stackAssocRecut_pentagon`. -/
private theorem stackAssocRecut_pentagon_lhs (A B C D : Diagram P k (Fin 3))
    (a a' : A.complex.X.ι) (b b' : B.complex.X.ι) (c c' : C.complex.X.ι) (d d' : D.complex.X.ι) :
    (((MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom).f)
      (((a, b), c), d) (a', (b', (c', d'))) =
      ((MovieMove.MM6.stackAssocRecut (stack A B) C D).term (((a, b), c), d)).iso.hom ≫
        (MovieMove.MM6.stackAssocRecut A B (stack C D)).matrix
          ((a, b), (c, d)) (a', (b', (c', d'))) :=
  (MovieMove.MM6.stackAssocRecut (stack A B) C D).matrix_comp
    (MovieMove.MM6.stackAssocRecut A B (stack C D)).matrix (((a, b), c), d) (a', (b', (c', d')))

/-- Helper computing the RHS matrix entry in `stackAssocRecut_pentagon`. -/
private theorem stackAssocRecut_pentagon_rhs (A B C D : Diagram P k (Fin 3))
    (a a' : A.complex.X.ι) (b b' : B.complex.X.ι) (c c' : C.complex.X.ι) (d d' : D.complex.X.ι) :
    (((MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f)
      (((a, b), c), d) (a', (b', (c', d'))) =
      ((MovieMove.MM6.stackLeftCtx D).map
        (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f (((a, b), c), d) ((a, (b, c)), d) ≫
        ((MovieMove.MM6.stackAssocRecut A (stack B C) D).term ((a, (b, c)), d)).iso.hom ≫
        ((MovieMove.MM6.stackRightCtx A).map
          (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
          (a, ((b, c), d)) (a', (b', (c', d'))) := by
  classical
  change (((MovieMove.MM6.stackLeftCtx D).map
      (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f ≫
    ((MovieMove.MM6.stackAssocRecut A (stack B C) D).matrix ≫
      ((MovieMove.MM6.stackRightCtx A).map
        (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f))
      (((a, b), c), d) (a', (b', (c', d'))) = _
  rw [Mat_.comp_apply]
  refine (Finset.sum_eq_single
    ((((a, (b, c)), d) : (stack A (stack B C)).complex.X.ι × D.complex.X.ι))
    (fun x _ hx => by rw [stackLeftCtx_assoc_offDiag A B C D a b c d x hx, Limits.zero_comp])
    (by simp)).trans ?_
  exact congrArg (((MovieMove.MM6.stackLeftCtx D).map
    (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f (((a, b), c), d) ((a, (b, c)), d) ≫ ·)
    ((MovieMove.MM6.stackAssocRecut A (stack B C) D).matrix_comp
      ((MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
      ((a, (b, c)), d) (a', (b', (c', d'))))

/-- Entry formula for `(stackLeftCtx D).map φ`. -/
private theorem stackLeftCtx_map_f {X Y : Diagram P k (Fin 3)} (D : Diagram P k (Fin 3))
    (φ : X.complex ⟶ Y.complex) (i : X.complex.X.ι) (j : Y.complex.X.ι)
    (d d' : D.complex.X.ι) :
    ((MovieMove.MM6.stackLeftCtx D).map φ).f (i, d) (j, d') =
      MovieMove.MM6.stackHom (φ.f i j) ((𝟙 D.complex.X) d d') := rfl

/-- Entry formula for `(stackRightCtx A).map φ`. -/
private theorem stackRightCtx_map_f (A : Diagram P k (Fin 3)) {X Y : Diagram P k (Fin 3)}
    (φ : X.complex ⟶ Y.complex) (a a' : A.complex.X.ι)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) :
    ((MovieMove.MM6.stackRightCtx A).map φ).f (a, i) (a', j) =
      MovieMove.MM6.stackHom ((𝟙 A.complex.X) a a') (φ.f i j) := rfl

/-- Diagonal entry of `(stackLeftCtx D).map (stackAssocRecut A B C).iso.hom`. -/
private theorem stackLeftCtx_assoc_diag (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    ((MovieMove.MM6.stackLeftCtx D).map
        (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f (((a, b), c), d) ((a, (b, c)), d) =
      MovieMove.MM6.stackHom
        ((MovieMove.MM6.stackAssocRecut A B C).term ((a, b), c)).iso.hom
        (𝟙 (D.complex.X.X d)) := by
  rw [stackLeftCtx_map_f, Mat_.id_apply_self]
  exact congrArg (fun g => MovieMove.MM6.stackHom g (𝟙 (D.complex.X.X d)))
    ((MovieMove.MM6.stackAssocRecut A B C).matrix_vertex ((a, b), c))

/-- Diagonal entry of `(stackRightCtx A).map (stackAssocRecut B C D).iso.hom`. -/
private theorem stackRightCtx_assoc_diag (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    ((MovieMove.MM6.stackRightCtx A).map
        (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f (a, ((b, c), d)) (a, (b, (c, d))) =
      MovieMove.MM6.stackHom (𝟙 (A.complex.X.X a))
        ((MovieMove.MM6.stackAssocRecut B C D).term ((b, c), d)).iso.hom := by
  rw [stackRightCtx_map_f, Mat_.id_apply_self]
  exact congrArg (MovieMove.MM6.stackHom (𝟙 (A.complex.X.X a)))
    ((MovieMove.MM6.stackAssocRecut B C D).matrix_vertex ((b, c), d))

/-- Diagonal term-level pentagon identity for `stackAssocRecut`. -/
private theorem stackAssocRecut_pentagon_mid (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    ((MovieMove.MM6.stackAssocRecut (stack A B) C D).term (((a, b), c), d)).iso.hom ≫
      ((MovieMove.MM6.stackAssocRecut A B (stack C D)).term ((a, b), (c, d))).iso.hom =
    MovieMove.MM6.stackHom
        ((MovieMove.MM6.stackAssocRecut A B C).term ((a, b), c)).iso.hom
        (𝟙 (D.complex.X.X d)) ≫
      ((MovieMove.MM6.stackAssocRecut A (stack B C) D).term ((a, (b, c)), d)).iso.hom ≫
      MovieMove.MM6.stackHom (𝟙 (A.complex.X.X a))
        ((MovieMove.MM6.stackAssocRecut B C D).term ((b, c), d)).iso.hom := by
  dsimp only [MovieMove.MM6.stackAssocRecut, stack, Diagram.compose, Diagram.complex, Cx.map,
    CategoryTheory.Functor.mapMat_, Pairing.tensor, Pairing.matObj, FoamCat.tensor]
  exact stackAssocWebRecut_pentagon (A.complex.X.X a) (B.complex.X.X b)
    (C.complex.X.X c) (D.complex.X.X d)

/-- Matrix-level diagonal LHS evaluation in `stackAssocRecut_pentagon`. -/
private theorem stackAssocRecut_pentagon_diag_lhs (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    (((MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom).f
      (((a, b), c), d) (a, (b, (c, d)))).val =
    (((MovieMove.MM6.stackAssocRecut (stack A B) C D).term (((a, b), c), d)).iso.hom ≫
      ((MovieMove.MM6.stackAssocRecut A B (stack C D)).term ((a, b), (c, d))).iso.hom).val := by
  have hLHS := stackAssocRecut_pentagon_lhs A B C D a a b b c c d d
  have hL : (MovieMove.MM6.stackAssocRecut A B (stack C D)).matrix
      ((a, b), (c, d)) (a, (b, (c, d))) =
      ((MovieMove.MM6.stackAssocRecut A B (stack C D)).term ((a, b), (c, d))).iso.hom :=
    (MovieMove.MM6.stackAssocRecut A B (stack C D)).matrix_vertex ((a, b), (c, d))
  rw [congrArg Subtype.val hLHS, FoamCat.comp_val, FoamCat.comp_val, congrArg Subtype.val hL]

/-- Matrix-level diagonal RHS evaluation in `stackAssocRecut_pentagon`. -/
private theorem stackAssocRecut_pentagon_diag_rhs (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    (((MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
      (((a, b), c), d) (a, (b, (c, d)))).val =
    (MovieMove.MM6.stackHom
        ((MovieMove.MM6.stackAssocRecut A B C).term ((a, b), c)).iso.hom
        (𝟙 (D.complex.X.X d)) ≫
      ((MovieMove.MM6.stackAssocRecut A (stack B C) D).term ((a, (b, c)), d)).iso.hom ≫
      MovieMove.MM6.stackHom (𝟙 (A.complex.X.X a))
        ((MovieMove.MM6.stackAssocRecut B C D).term ((b, c), d)).iso.hom).val := by
  have hRHS := stackAssocRecut_pentagon_rhs A B C D a a b b c c d d
  have hLeft := stackLeftCtx_assoc_diag A B C D a b c d
  have hRight := stackRightCtx_assoc_diag A B C D a b c d
  rw [congrArg Subtype.val hRHS]
  simp only [FoamCat.comp_val]
  rw [congrArg Subtype.val hLeft, congrArg Subtype.val hRight]

/-- Diagonal entry equality in `stackAssocRecut_pentagon`. -/
private theorem stackAssocRecut_pentagon_diag (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    ((MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom).f
      (((a, b), c), d) (a, (b, (c, d))) =
    ((MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
      (((a, b), c), d) (a, (b, (c, d))) := by
  apply FoamCat.hom_ext
  exact (stackAssocRecut_pentagon_diag_lhs A B C D a b c d).trans
    ((congrArg Subtype.val (stackAssocRecut_pentagon_mid A B C D a b c d)).trans
      (stackAssocRecut_pentagon_diag_rhs A B C D a b c d).symm)

/-- Off-diagonal entry equality in `stackAssocRecut_pentagon`. -/
private theorem stackAssocRecut_pentagon_offDiag (A B C D : Diagram P k (Fin 3))
    (a a' : A.complex.X.ι) (b b' : B.complex.X.ι) (c c' : C.complex.X.ι) (d d' : D.complex.X.ι)
    (h : ¬ (a = a' ∧ b = b' ∧ c = c' ∧ d = d')) :
    ((MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom).f
      (((a, b), c), d) (a', (b', (c', d'))) =
    ((MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
      (((a, b), c), d) (a', (b', (c', d'))) := by
  have hL0 : (MovieMove.MM6.stackAssocRecut A B (stack C D)).matrix
      ((a, b), (c, d)) (a', (b', (c', d'))) = 0 := by
    refine cubeRecut_matrix_of_ne (MovieMove.MM6.stackAssocRecut A B (stack C D)) fun he => ?_
    change (a, (b, (c, d))) = (a', (b', (c', d'))) at he
    simp only [Prod.mk.injEq] at he
    exact h ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  have hR0 := stackRightCtx_assoc_offDiag A B C D a a' b b' c c' d d' h
  apply FoamCat.hom_ext
  ext σ τ
  have eLHS : (((MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom).f
      (((a, b), c), d) (a', (b', (c', d')))).val σ τ = 0 := by
    rw [congrArg Subtype.val (stackAssocRecut_pentagon_lhs A B C D a a' b b' c c' d d'),
      FoamCat.comp_val, congrArg Subtype.val hL0, FoamCat.zero_val, Matrix.mul_zero,
      Matrix.zero_apply]
  have eRHS : (((MovieMove.MM6.stackLeftCtx D).map
        (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map
        (MovieMove.MM6.stackAssocRecut B C D).iso.hom).f
      (((a, b), c), d) (a', (b', (c', d')))).val σ τ = 0 := by
    rw [congrArg Subtype.val (stackAssocRecut_pentagon_rhs A B C D a a' b b' c c' d d'),
      FoamCat.comp_val, FoamCat.comp_val, congrArg Subtype.val hR0, FoamCat.zero_val,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_apply]
  exact eLHS.trans eRHS.symm

/-- Exact Mac Lane pentagon coherence for `stackAssocRecut` on any four three-strand diagrams
`A, B, C, D`: both reassociation routes from `(((A B) C) D)` to `(A (B (C D)))` yield the
exact same chain map. -/
theorem stackAssocRecut_pentagon (A B C D : Diagram P k (Fin 3)) :
    (MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom =
    (MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom := by
  classical
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
  rcases p with ⟨⟨⟨a, b⟩, c⟩, d⟩
  rcases q with ⟨a', ⟨b', ⟨c', d'⟩⟩⟩
  by_cases h : a = a' ∧ b = b' ∧ c = c' ∧ d = d'
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact stackAssocRecut_pentagon_diag A B C D a b c d
  · exact stackAssocRecut_pentagon_offDiag A B C D a a' b b' c c' d d' h

/-- Helper computing the pullback source map of `cutThreeRecut` publicly via `CutStrand`. -/
private theorem cutThree_pullback_source {E : Type} [DecidableEq E] (above : Bool)
    (V : Web (Fin 3) E) :
    V.cutSource 0 above ∘ (V.cutStrand 0 above).cutSource 1 above ∘
      ((V.cutStrand 0 above).cutStrand 1 above).cutSource 2 (!above) =
      unitSource above V ∘ unitLabels E := by
  have h01 : (V.cutStrand 0 above).out 1 = some (V.out 1) :=
    V.cutStrand_out_of_ne above (by decide)
  have h02 : (V.cutStrand 0 above).out 2 = some (V.out 2) :=
    V.cutStrand_out_of_ne above (by decide)
  have h12 : ((V.cutStrand 0 above).cutStrand 1 above).out 2 = some (some (V.out 2)) := by
    rw [Web.cutStrand_out_of_ne _ _ (by decide), h02]
  have hn0 : ∀ p : E, p ≠ V.out 0 → (V.cutStrand 0 above).next (some p) = some (V.next p) :=
    fun p hp => V.cutStrand_next_of_ne 0 above hp
  have hn1 : ∀ p : Option E, p ≠ some (V.out 1) →
      ((V.cutStrand 0 above).cutStrand 1 above).next (some p) =
        some ((V.cutStrand 0 above).next p) := fun p hp =>
    Web.cutStrand_next_of_ne _ 1 above (by rwa [h01])
  funext x
  rcases x with _ | _ | _ | x
  · cases above
    · simp [Web.cutSource, unitSource, unitLabels, h12]
    · simp only [Function.comp_apply, Web.cutSource, Option.elim, Bool.not_true, h12]
      rw [hn1 _ (by simp), hn0 _ (V.out.injective.ne (by decide))]
      simp [unitSource, unitLabels]
  · cases above
    · simp only [Function.comp_apply, Web.cutSource, Option.elim, id, h01, Bool.false_eq_true,
        ite_false]
      rw [hn0 _ (V.out.injective.ne (by decide))]
      simp [unitSource, unitLabels]
    · simp [Web.cutSource, unitSource, unitLabels, h01]
  · cases above <;> simp [Web.cutSource, unitSource, unitLabels]
  · rfl

/-- Public pullback matrix formula for `ReidemeisterThree.aboveTerm`. -/
theorem aboveTerm_val_eq (X : FoamCat P k (Fin 3)) (σ : X.E → Bool) (τ : Fin 3 ⊕ X.E → Bool) :
    (aboveTerm X).iso.hom.val σ τ =
      Web.chi (X.web.Adm σ ∧ τ = MovieMove.MM6.extendStackLeft X.web σ) := by
  have hcut : FoamCat.IsPullback (cutThreeRecut true X).iso.hom
      (unitSource true X.web ∘ unitLabels X.E) := by
    have h := (FoamCat.isPullback_cutRecut X 0 true).comp
      ((FoamCat.isPullback_cutRecut (X.cutStrand 0 true) 1 true).comp
        (FoamCat.isPullback_cutRecut ((X.cutStrand 0 true).cutStrand 1 true) 2 false)
        fun σ hσ => Web.cutStrand_adm _ _ _ hσ) fun σ hσ => Web.cutStrand_adm _ _ _ hσ
    exact (congrArg (FoamCat.IsPullback _) (cutThree_pullback_source true X.web)).mp h
  have hadm : ∀ ξ, X.web.Adm ξ → (cutThree true X.web).Adm
      (ξ ∘ unitSource true X.web ∘ unitLabels X.E) := fun ξ hξ => by
    have h3 := Web.cutStrand_adm _ 2 false
      (Web.cutStrand_adm _ 1 true (Web.cutStrand_adm X.web 0 true hξ))
    have hsrc : X.web.cutSource 0 true ∘ (X.web.cutStrand 0 true).cutSource 1 true ∘
        ((X.web.cutStrand 0 true).cutStrand 1 true).cutSource 2 false =
        unitSource true X.web ∘ unitLabels X.E := cutThree_pullback_source true X.web
    simp only [Function.comp_assoc] at h3
    rwa [hsrc] at h3
  have hcomp := hcut.comp (FoamCat.isPullback_relabel
    (⟨Option (Option (Option X.E)), cutThree true X.web, X.shift⟩ : FoamCat P k (Fin 3))
    (unitLabels X.E)) hadm
  have hm : (unitSource true X.web ∘ unitLabels X.E) ∘ (unitLabels X.E).symm =
      unitSource true X.web := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hcomp' : FoamCat.IsPullback ((cutThreeRecut true X).iso.hom ≫
      ((⟨Option (Option (Option X.E)), cutThree true X.web, X.shift⟩ :
        FoamCat P k (Fin 3)).relabelIso (unitLabels X.E)).hom) (unitSource true X.web) :=
    (congrArg (FoamCat.IsPullback _) hm).mp hcomp
  have heq : (aboveTerm X).iso.hom.val =
      ((cutThreeRecut true X).iso.hom ≫
        ((⟨Option (Option (Option X.E)), cutThree true X.web, X.shift⟩ :
          FoamCat P k (Fin 3)).relabelIso (unitLabels X.E)).hom).val := by
    change ((cutThreeRecut true X).iso.hom ≫
      (((⟨Option (Option (Option X.E)), cutThree true X.web, X.shift⟩ :
        FoamCat P k (Fin 3)).relabelIso (unitLabels X.E)).hom ≫
      eqToHom (above_object X))).val = _
    rw [← Category.assoc]
    exact MovieMove.MM6.comp_identify_val (above_object X) _
  rw [heq, hcomp' σ τ, extendStackLeft_eq_unitSource]

/-- Public pullback matrix formula for `ReidemeisterThree.belowTerm`. -/
theorem belowTerm_val_eq (X : FoamCat P k (Fin 3)) (σ : X.E → Bool) (τ : X.E ⊕ Fin 3 → Bool) :
    (belowTerm X).iso.hom.val σ τ =
      Web.chi (X.web.Adm σ ∧ τ = MovieMove.MM6.extendStackRight X.web σ) := by
  have hcut : FoamCat.IsPullback (cutThreeRecut false X).iso.hom
      (unitSource false X.web ∘ unitLabels X.E) := by
    have h := (FoamCat.isPullback_cutRecut X 0 false).comp
      ((FoamCat.isPullback_cutRecut (X.cutStrand 0 false) 1 false).comp
        (FoamCat.isPullback_cutRecut ((X.cutStrand 0 false).cutStrand 1 false) 2 true)
        fun σ hσ => Web.cutStrand_adm _ _ _ hσ) fun σ hσ => Web.cutStrand_adm _ _ _ hσ
    exact (congrArg (FoamCat.IsPullback _) (cutThree_pullback_source false X.web)).mp h
  have hadm : ∀ ξ, X.web.Adm ξ → (cutThree false X.web).Adm
      (ξ ∘ unitSource false X.web ∘ unitLabels X.E) := fun ξ hξ => by
    have h3 := Web.cutStrand_adm _ 2 true
      (Web.cutStrand_adm _ 1 false (Web.cutStrand_adm X.web 0 false hξ))
    have hsrc : X.web.cutSource 0 false ∘ (X.web.cutStrand 0 false).cutSource 1 false ∘
        ((X.web.cutStrand 0 false).cutStrand 1 false).cutSource 2 true =
        unitSource false X.web ∘ unitLabels X.E := cutThree_pullback_source false X.web
    simp only [Function.comp_assoc] at h3
    rwa [hsrc] at h3
  let e := (unitLabels X.E).trans (Equiv.sumComm (Fin 3) X.E)
  have hcomp := hcut.comp (FoamCat.isPullback_relabel
    (⟨Option (Option (Option X.E)), cutThree false X.web, X.shift⟩ : FoamCat P k (Fin 3)) e) hadm
  have hm : (unitSource false X.web ∘ unitLabels X.E) ∘ e.symm =
      unitSource false X.web ∘ (Equiv.sumComm (Fin 3) X.E).symm := by
    funext x
    simp [e]
  have hcomp' : FoamCat.IsPullback ((cutThreeRecut false X).iso.hom ≫
      ((⟨Option (Option (Option X.E)), cutThree false X.web, X.shift⟩ :
        FoamCat P k (Fin 3)).relabelIso e).hom)
      (unitSource false X.web ∘ (Equiv.sumComm (Fin 3) X.E).symm) :=
    (congrArg (FoamCat.IsPullback _) hm).mp hcomp
  have heq : (belowTerm X).iso.hom.val =
      ((cutThreeRecut false X).iso.hom ≫
        ((⟨Option (Option (Option X.E)), cutThree false X.web, X.shift⟩ :
          FoamCat P k (Fin 3)).relabelIso e).hom).val := by
    change ((cutThreeRecut false X).iso.hom ≫
      (((⟨Option (Option (Option X.E)), cutThree false X.web, X.shift⟩ :
        FoamCat P k (Fin 3)).relabelIso e).hom ≫
      eqToHom (below_object X))).val = _
    rw [← Category.assoc]
    exact MovieMove.MM6.comp_identify_val (below_object X) _
  rw [heq, hcomp' σ τ, extendStackRight_eq_unitSource]

/-- Exact isomorphism equality identifying `aboveTerm X` (`StackUnit`) with
`stackLeftUnitWebRecut X` (`MM6StackRecut`). -/
theorem aboveTerm_iso_eq_stackLeftUnitWebRecut (X : FoamCat P k (Fin 3)) :
    (aboveTerm X).iso = (MovieMove.MM6.stackLeftUnitWebRecut X).iso := by
  refine Iso.ext (FoamCat.hom_ext ?_)
  ext σ τ
  rw [aboveTerm_val_eq, MovieMove.MM6.stackLeftUnitWebRecut_val]

/-- Exact isomorphism equality identifying `belowTerm X` (`StackUnit`) with
`stackRightUnitWebRecut X` (`MM6StackRecut`). -/
theorem belowTerm_iso_eq_stackRightUnitWebRecut (X : FoamCat P k (Fin 3)) :
    (belowTerm X).iso = (MovieMove.MM6.stackRightUnitWebRecut X).iso := by
  refine Iso.ext (FoamCat.hom_ext ?_)
  ext σ τ
  rw [belowTerm_val_eq, MovieMove.MM6.stackRightUnitWebRecut_val]

/-- Exact chain-isomorphism equality identifying `ReidemeisterThree.stackAbove D` (`StackUnit`)
with `MovieMove.MM6.stackLeftUnitRecut D` (`MM6StackRecut`). -/
theorem stackAbove_iso_eq_stackLeftUnitRecut_iso (D : Diagram P k (Fin 3)) :
    (stackAbove D).iso = (MovieMove.MM6.stackLeftUnitRecut D).iso :=
  cubeRecut_iso_eq_of_vertex_eq _ _ (fun _ => rfl) fun i => by
    simp only [stackAbove, MovieMove.MM6.stackLeftUnitRecut, eqToHom_refl, Category.comp_id]
    exact congrArg Iso.hom (aboveTerm_iso_eq_stackLeftUnitWebRecut (D.complex.X.X i))

/-- Exact chain-isomorphism equality identifying `ReidemeisterThree.stackBelow D` (`StackUnit`)
with `MovieMove.MM6.stackRightUnitRecut D` (`MM6StackRecut`). -/
theorem stackBelow_iso_eq_stackRightUnitRecut_iso (D : Diagram P k (Fin 3)) :
    (stackBelow D).iso = (MovieMove.MM6.stackRightUnitRecut D).iso :=
  cubeRecut_iso_eq_of_vertex_eq _ _ (fun _ => rfl) fun i => by
    simp only [stackBelow, MovieMove.MM6.stackRightUnitRecut, eqToHom_refl, Category.comp_id]
    exact congrArg Iso.hom (belowTerm_iso_eq_stackRightUnitWebRecut (D.complex.X.X i))

/-! #### 2.4 Full cut-recut equivalence dictionary (`MM6SourceDifferential` + `MM6Cuts`) -/

/-- Helper comparing `sourceTerm (((a, b), c), d)` against the two-step associator on objects. -/
private theorem sourceTerm_eq_twoStep (a b c d : Bool) :
    (Movie.MM6.sourceTerm (P := P) (k := k) (((a, b), c), d)).iso.hom =
      MovieMove.MM6.stackHom
        (MovieMove.MM6.stackAssocWebRecut
          ((first (P := P) (k := k) true).complex.X.X a)
          ((second (P := P) (k := k) false).complex.X.X b)
          ((first (P := P) (k := k) false).complex.X.X c)).iso.hom
        (𝟙 ((second (P := P) (k := k) false).complex.X.X d)) ≫
      (MovieMove.MM6.stackAssocWebRecut
        ((first (P := P) (k := k) true).complex.X.X a)
        ((stack (second (P := P) (k := k) false) (first false)).complex.X.X (b, c))
        ((second (P := P) (k := k) false).complex.X.X d)).iso.hom := by
  apply FoamCat.hom_ext
  ext σ τ
  have hL := recut_val (first_positive_obj a) (second_negative_obj b)
    (first_negative_obj c) (second_negative_obj d)
    ((mixed_obj a b c d).symm.trans (Movie.MM6.mixed_source_obj a b c d))
    (Movie.MM6.source_object a b c d)
    ((Movie.MM6.uniform_source_obj a b c d).symm.trans (uniform_obj a b c d))
    σ τ
  have hR := stackAssoc_twoStep_val
    ((first (P := P) (k := k) true).complex.X.X a)
    ((second (P := P) (k := k) false).complex.X.X b)
    ((first (P := P) (k := k) false).complex.X.X c)
    ((second (P := P) (k := k) false).complex.X.X d)
    σ τ
  exact hL.trans hR.symm

/-- Helper computing `(MovieMove.MM6.sourceRecut).iso.symm.hom` as a two-step chain map. -/
private theorem sourceRecut_iso_symm_hom_eq :
    (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.symm.hom =
      (MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (second false) (first false)).iso.hom ≫
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (stack (second false) (first false)) (second false)).iso.hom := by
  simp only [MovieMove.MM6.sourceRecut, Recut.iso, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, DiagramContext.mapIso]

/-- Helper evaluating a matrix entry of the two-step associator `sourceRecut.iso.symm.hom`. -/
private theorem sourceRecut_twoStep_entry (a b c d a' b' c' d' : Bool) :
    (((MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (second false) (first false)).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
        (stack (second false) (first false)) (second false)).iso.hom).f)
      (((a, b), c), d) (a', ((b', c'), d')) =
      ((MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (second false) (first false)).iso.hom).f
        (((a, b), c), d) ((a', (b', c')), d') ≫
      ((MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
        (stack (second false) (first false)) (second false)).term ((a', (b', c')), d')).iso.hom :=
  (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
    (stack (second false) (first false)) (second false)).comp_matrix_vertex
    ((MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
      (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
        (second false) (first false)).iso.hom).f
    (((a, b), c), d) ((a', (b', c')), d')

/-- Generic diagonal matrix identity for the two-step associator on abstract diagrams
`A, B, C, D`. -/
private theorem twoStep_stackAssoc_entry_val (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    (((MovieMove.MM6.stackLeftCtx D).map
        (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom).f
      (((a, b), c), d) (a, ((b, c), d))).val =
      (MovieMove.MM6.stackHom
          (MovieMove.MM6.stackAssocWebRecut (A.complex.X.X a) (B.complex.X.X b)
            (C.complex.X.X c)).iso.hom (𝟙 (D.complex.X.X d)) ≫
        (MovieMove.MM6.stackAssocWebRecut (A.complex.X.X a)
          ((stack B C).complex.X.X (b, c)) (D.complex.X.X d)).iso.hom).val := by
  have h1 : (((MovieMove.MM6.stackLeftCtx D).map
        (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom).f
      (((a, b), c), d) (a, ((b, c), d))) =
      ((MovieMove.MM6.stackLeftCtx D).map
        (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f
        (((a, b), c), d) ((a, (b, c)), d) ≫
      ((MovieMove.MM6.stackAssocRecut A (stack B C) D).term ((a, (b, c)), d)).iso.hom :=
    (MovieMove.MM6.stackAssocRecut A (stack B C) D).comp_matrix_vertex
      ((MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom).f
      (((a, b), c), d) ((a, (b, c)), d)
  have h2 := stackLeftCtx_assoc_diag A B C D a b c d
  rw [congrArg Subtype.val h1, FoamCat.comp_val, FoamCat.comp_val, congrArg Subtype.val h2]
  rfl

/-- Diagonal entry identification between `sourceIso.hom` and `sourceRecut.iso.symm.hom`. -/
private theorem sourceIso_eq_sourceRecut_diag (a b c d : Bool) :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom.f (((a, b), c), d) (a, ((b, c), d)) =
      (((MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
          (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
            (second false) (first false)).iso.hom ≫
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (stack (second false) (first false)) (second false)).iso.hom).f)
        (((a, b), c), d) (a, ((b, c), d)) := by
  apply FoamCat.hom_ext
  have hv := sourceIso_hom_vertex (P := P) (k := k) (((a, b), c), d)
  dsimp only [Movie.MM6.sourceIndex, Equiv.coe_fn_mk] at hv
  have hL := congrArg Subtype.val (hv.trans (sourceTerm_eq_twoStep (P := P) (k := k) a b c d))
  have hR := twoStep_stackAssoc_entry_val
    (first (P := P) (k := k) true) (second false) (first false) (second false) a b c d
  exact hL.trans hR.symm

/-- Off-diagonal entry identification between `sourceIso.hom` and `sourceRecut.iso.symm.hom`. -/
private theorem sourceIso_eq_sourceRecut_offDiag (a b c d a' b' c' d' : Bool)
    (h : ¬ (a = a' ∧ b = b' ∧ c = c' ∧ d = d')) :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom.f (((a, b), c), d) (a', ((b', c'), d')) =
      (((MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
          (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
            (second false) (first false)).iso.hom ≫
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (stack (second false) (first false)) (second false)).iso.hom).f)
        (((a, b), c), d) (a', ((b', c'), d')) := by
  have hne : Movie.MM6.sourceIndex (P := P) (k := k) (((a, b), c), d) ≠
      (a', ((b', c'), d')) := by
    intro he
    change (a, ((b, c), d)) = (a', ((b', c'), d')) at he
    cases he
    exact h ⟨rfl, rfl, rfl, rfl⟩
  have h0 := stackLeftCtx_assoc_offDiag
    (first (P := P) (k := k) true) (second false) (first false) (second false)
    a b c d ((a', (b', c')), d') fun he => by
      change ((a', (b', c')), d') = ((a, (b, c)), d) at he
      cases he
      exact h ⟨rfl, rfl, rfl, rfl⟩
  apply FoamCat.hom_ext
  ext σ τ
  have eL : ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f
      (((a, b), c), d) (a', ((b', c'), d'))).val σ τ = 0 := by
    rw [congrArg Subtype.val (sourceIso_hom_of_ne (P := P) (k := k) hne), FoamCat.zero_val,
      Matrix.zero_apply]
  have eR : ((((MovieMove.MM6.stackLeftCtx (second (P := P) (k := k) false)).map
        (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
          (second false) (first false)).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut (first (P := P) (k := k) true)
        (stack (second false) (first false)) (second false)).iso.hom).f)
      (((a, b), c), d) (a', ((b', c'), d'))).val σ τ = 0 := by
    rw [congrArg Subtype.val (sourceRecut_twoStep_entry (P := P) (k := k) a b c d a' b' c' d'),
      FoamCat.comp_val, congrArg Subtype.val h0, FoamCat.zero_val, Matrix.zero_mul,
      Matrix.zero_apply]
  exact eL.trans eR.symm

/-- Exact chain-isomorphism equality identifying `Movie.MM6.sourceIso` (`MM6SourceDifferential`)
with `(MovieMove.MM6.sourceRecut).iso.symm` (`MM6Recut`). -/
theorem sourceIso_eq_sourceRecut_iso_symm :
    Movie.MM6.sourceIso (P := P) (k := k) =
      (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.symm := by
  refine Iso.ext ?_
  rw [sourceRecut_iso_symm_hom_eq]
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  rcases i with ⟨⟨⟨a, b⟩, c⟩, d⟩
  rcases j with ⟨a', ⟨⟨b', c'⟩, d'⟩⟩
  by_cases h : a = a' ∧ b = b' ∧ c = c' ∧ d = d'
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact sourceIso_eq_sourceRecut_diag a b c d
  · exact sourceIso_eq_sourceRecut_offDiag a b c d a' b' c' d' h

/-- Exact chain-isomorphism equality identifying `Movie.MM6.mixedCut` (`MM6Cuts`) with
`MovieMove.MM6.midMixedRecut` (`MM6Recut`). -/
theorem mixedCut_iso_eq_midMixedRecut_iso :
    (Movie.MM6.mixedCut (P := P) (k := k)).iso =
      (MovieMove.MM6.midMixedRecut (P := P) (k := k)).iso := by
  simp only [Movie.MM6.mixedCut, MovieMove.MM6.midMixedRecut, Recut.iso,
    stackAssoc_iso_eq_stackAssocRecut_iso, pairRecut_iso_eq_pairBigonRecut_iso]
  rfl

/-- Exact chain-isomorphism equality identifying `Movie.MM6.uniformCut` (`MM6Cuts`) with
`MovieMove.MM6.midUniformRecut` (`MM6Recut`). -/
theorem uniformCut_iso_eq_midUniformRecut_iso :
    (Movie.MM6.uniformCut (P := P) (k := k)).iso =
      (MovieMove.MM6.midUniformRecut (P := P) (k := k)).iso := by
  refine Iso.ext ?_
  simp only [Movie.MM6.uniformCut, Movie.MM6.uniformInner, MovieMove.MM6.midUniformRecut,
    Recut.iso, Iso.trans_hom, Category.assoc,
    stackAssoc_iso_eq_stackAssocRecut_iso, pairRecut_iso_eq_pairBigonRecut_iso]
  rfl

/-- Exact chain-isomorphism equality identifying `Movie.MM6.diskStrandsRecut front` (`MM6Target`)
with `MovieMove.MM6.pairStrandsRecut front` (`MM6Recut`). -/
theorem diskStrandsRecut_iso_eq_pairStrandsRecut_iso (front : Bool) :
    (Movie.MM6.diskStrandsRecut (P := P) (k := k) front).iso =
      (MovieMove.MM6.pairStrandsRecut (P := P) (k := k) front).iso := by
  refine cubeRecut_iso_eq_of_vertex_eq _ _ (fun _ => rfl) fun ⟨⟨⟩, ⟨⟩⟩ => ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply FoamCat.hom_ext
  ext σ τ
  rw [MovieMove.MM6.pairStrandsRecut_val]
  change ((((⟨Bool ⊕ Unit, Movie.MM6.diskStrandsWeb front, 0 + 0⟩ :
      FoamCat P k (Fin 3)).relabelIso (Movie.MM6.diskStrandLabels front)).hom) ≫
    eqToHom (Movie.MM6.diskStrands_object front)).val σ τ = _
  rw [MovieMove.MM6.comp_identify_val (Movie.MM6.diskStrands_object front),
    diskStrandLabels_eq_pairBoundaryEquiv_symm front]
  have hAdm : (Movie.MM6.diskStrandsWeb front).Adm σ := by
    intro p hp
    have hmem : p ∈ Set.range (Movie.MM6.diskStrandsWeb front).out :=
      ⟨Movie.MM6.diskStrandLabels front p, by
        cases front <;> rcases p with ((_ | _) | ⟨⟩) <;> rfl⟩
    exact (hp hmem).elim
  change (Movie.MM6.diskStrandsWeb front).relabelMat
    (MovieMove.MM6.pairBoundaryEquiv front).symm σ τ = _
  simp only [Web.relabelMat, hAdm, true_and]

/-- Bundled Section 2 package unifying `MM6PairRecut`, `MM6StackRecut`, and `MM6Recut` with the
complete chain-isomorphism dictionary across `MM6SourceDifferential` and `MM6Cuts`. -/
structure PairStackFullRecutPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Source chain isomorphism comparing the mixed and uniform 4-crossing presentations. -/
  sourceIso : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex ≅
    (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex
  /-- Exact equality `pairRecut.iso = pairBigonRecut.iso` at both bigon sites. -/
  pair_recut_eq : ∀ front : Bool,
    (Movie.MM6.pairRecut (P := P) (k := k) front).iso =
      (MovieMove.MM6.pairBigonRecut (P := P) (k := k) front).iso
  /-- Exact equality `stackAssoc.iso = stackAssocRecut.iso` for all triples of diagrams. -/
  stack_assoc_eq : ∀ A B C : Diagram P k (Fin 3),
    (stackAssoc A B C).iso = (MovieMove.MM6.stackAssocRecut A B C).iso
  /-- Exact Mac Lane pentagon coherence for `stackAssocRecut`. -/
  stack_assoc_pentagon : ∀ A B C D : Diagram P k (Fin 3),
    (MovieMove.MM6.stackAssocRecut (stack A B) C D).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A B (stack C D)).iso.hom =
    (MovieMove.MM6.stackLeftCtx D).map (MovieMove.MM6.stackAssocRecut A B C).iso.hom ≫
      (MovieMove.MM6.stackAssocRecut A (stack B C) D).iso.hom ≫
      (MovieMove.MM6.stackRightCtx A).map (MovieMove.MM6.stackAssocRecut B C D).iso.hom
  /-- Exact equality `stackAbove.iso = stackLeftUnitRecut.iso` for every diagram. -/
  stack_left_unit_eq : ∀ D : Diagram P k (Fin 3),
    (stackAbove D).iso = (MovieMove.MM6.stackLeftUnitRecut D).iso
  /-- Exact equality `stackBelow.iso = stackRightUnitRecut.iso` for every diagram. -/
  stack_right_unit_eq : ∀ D : Diagram P k (Fin 3),
    (stackBelow D).iso = (MovieMove.MM6.stackRightUnitRecut D).iso
  /-- Exact equality `Movie.MM6.sourceIso = MovieMove.MM6.sourceRecut.iso.symm`. -/
  source_recut_eq :
    Movie.MM6.sourceIso (P := P) (k := k) =
      (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.symm
  /-- Exact equality `Movie.MM6.mixedCut.iso = MovieMove.MM6.midMixedRecut.iso`. -/
  mixed_cut_eq :
    (Movie.MM6.mixedCut (P := P) (k := k)).iso =
      (MovieMove.MM6.midMixedRecut (P := P) (k := k)).iso
  /-- Exact equality `Movie.MM6.uniformCut.iso = MovieMove.MM6.midUniformRecut.iso`. -/
  uniform_cut_eq :
    (Movie.MM6.uniformCut (P := P) (k := k)).iso =
      (MovieMove.MM6.midUniformRecut (P := P) (k := k)).iso
  /-- Exact equality `diskStrandsRecut.iso = pairStrandsRecut.iso` at both sites. -/
  disk_strands_eq : ∀ front : Bool,
    (Movie.MM6.diskStrandsRecut (P := P) (k := k) front).iso =
      (MovieMove.MM6.pairStrandsRecut (P := P) (k := k) front).iso

/-- Canonical Section 2 package instance. -/
def pairStackFullRecutPackage : PairStackFullRecutPackage R P k where
  sourceIso := Movie.MM6.sourceIso (P := P) (k := k)
  pair_recut_eq := pairRecut_iso_eq_pairBigonRecut_iso
  stack_assoc_eq := stackAssoc_iso_eq_stackAssocRecut_iso
  stack_assoc_pentagon := stackAssocRecut_pentagon
  stack_left_unit_eq := stackAbove_iso_eq_stackLeftUnitRecut_iso
  stack_right_unit_eq := stackBelow_iso_eq_stackRightUnitRecut_iso
  source_recut_eq := sourceIso_eq_sourceRecut_iso_symm
  mixed_cut_eq := mixedCut_iso_eq_midMixedRecut_iso
  uniform_cut_eq := uniformCut_iso_eq_midUniformRecut_iso
  disk_strands_eq := diskStrandsRecut_iso_eq_pairStrandsRecut_iso

end RecutAlg

end PairStackFullRecut

/-! ### Section 3: MM6 Target Complex & Clip Comparison Package -/

section TargetClipComparison

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 3.1 Target recuts, bridge factorization, and exact path-equivalence identities -/

/-- Exact chain-isomorphism equality identifying `Movie.MM6.targetRecut front` (`MM6Target`)
with `MovieMove.MM6.targetRecut front` (`MM6Recut`) at both bigon sites. -/
theorem targetRecut_iso_eq (front : Bool) :
    (Movie.MM6.targetRecut (P := P) (k := k) front).iso =
      (MovieMove.MM6.targetRecut (P := P) (k := k) front).iso := by
  cases front
  · simp only [Movie.MM6.targetRecut, MovieMove.MM6.targetRecut, Recut.iso,
      diskStrandsRecut_iso_eq_pairStrandsRecut_iso, stackBelow_iso_eq_stackRightUnitRecut_iso]
    rfl
  · simp only [Movie.MM6.targetRecut, MovieMove.MM6.targetRecut, Recut.iso,
      diskStrandsRecut_iso_eq_pairStrandsRecut_iso, stackAbove_iso_eq_stackLeftUnitRecut_iso]
    rfl

/-- `targetBridgeRecut.iso` intertwines the two `Movie.MM6.targetRecut` chain isomorphisms. -/
theorem targetBridgeRecut_iso_eq_movie :
    (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso =
      (Movie.MM6.targetRecut (P := P) (k := k) true).iso ≪≫
        (Movie.MM6.targetRecut (P := P) (k := k) false).iso.symm := by
  simp only [MovieMove.MM6.targetBridgeRecut, Recut.iso, targetRecut_iso_eq]

/-- Forward bridge compatibility: transporting along `targetBridgeRecut` then `targetRecut false`
equals `targetRecut true`. -/
theorem targetBridgeRecut_comp_target_false :
    (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.hom ≫
      (Movie.MM6.targetRecut (P := P) (k := k) false).iso.hom =
    (Movie.MM6.targetRecut (P := P) (k := k) true).iso.hom := by
  rw [targetBridgeRecut_iso_eq_movie]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Backward bridge compatibility: transporting along `targetBridgeRecut.iso.inv` then
`targetRecut true` equals `targetRecut false`. -/
theorem targetBridgeRecut_inv_comp_target_true :
    (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.inv ≫
      (Movie.MM6.targetRecut (P := P) (k := k) true).iso.hom =
    (Movie.MM6.targetRecut (P := P) (k := k) false).iso.hom := by
  rw [targetBridgeRecut_iso_eq_movie]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Exact chain-map identity: `sourceIso.hom ≫ uniformPath.hom = uniformEquivalence.hom`. -/
theorem sourceIso_comp_uniformPath_hom :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.uniformPath (P := P) (k := k)).hom =
    (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom := by
  simp only [Movie.MM6.uniformEquivalence, Movie.MM6.uniformSide, MovieMove.MM6.uniformPath,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, uniformCut_iso_eq_midUniformRecut_iso, targetRecut_iso_eq,
    Category.assoc]

/-- Exact inverse chain-map identity: `uniformPath.inv ≫ sourceIso.inv = uniformEquivalence.inv`. -/
theorem uniformPath_inv_comp_sourceIso_inv :
    (MovieMove.MM6.uniformPath (P := P) (k := k)).inv ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv =
    (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv := by
  simp only [Movie.MM6.uniformEquivalence, Movie.MM6.uniformSide, MovieMove.MM6.uniformPath,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, uniformCut_iso_eq_midUniformRecut_iso, targetRecut_iso_eq,
    Category.assoc]

/-- Exact chain-map identity: `sourceIso.hom ≫ mixedPath.hom = mixedEquivalence.hom`. -/
theorem sourceIso_comp_mixedPath_hom :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom =
    (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom := by
  have hcancel : (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.hom = 𝟙 _ := by
    rw [sourceIso_eq_sourceRecut_iso_symm]
    exact (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.inv_hom_id
  simp only [Movie.MM6.mixedEquivalence, Movie.MM6.mixedSide, MovieMove.MM6.mixedPath,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, mixedCut_iso_eq_midMixedRecut_iso, targetRecut_iso_eq,
    ← Category.assoc]
  rw [hcancel, Category.id_comp]

/-- Exact inverse chain-map identity: `mixedPath.inv ≫ sourceIso.inv = mixedEquivalence.inv`. -/
theorem mixedPath_inv_comp_sourceIso_inv :
    (MovieMove.MM6.mixedPath (P := P) (k := k)).inv ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv =
    (Movie.MM6.mixedEquivalence (P := P) (k := k)).inv := by
  have hcancel : (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.inv ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv = 𝟙 _ := by
    rw [sourceIso_eq_sourceRecut_iso_symm]
    exact (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.inv_hom_id
  simp only [Movie.MM6.mixedEquivalence, Movie.MM6.mixedSide, MovieMove.MM6.mixedPath,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, mixedCut_iso_eq_midMixedRecut_iso, targetRecut_iso_eq,
    Category.assoc]
  rw [hcancel, Category.comp_id]

/-- Converse transport: `sourceRecut.iso.hom ≫ uniformEquivalence.hom = uniformPath.hom`. -/
theorem sourceRecut_comp_uniformEquivalence_hom :
    (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.hom ≫
      (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom =
    (MovieMove.MM6.uniformPath (P := P) (k := k)).hom := by
  rw [← sourceIso_comp_uniformPath_hom, ← Category.assoc, sourceIso_eq_sourceRecut_iso_symm,
    Iso.symm_hom, Iso.hom_inv_id, Category.id_comp]

/-- Converse transport: `sourceRecut.iso.hom ≫ mixedEquivalence.hom = mixedPath.hom`. -/
theorem sourceRecut_comp_mixedEquivalence_hom :
    (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.hom ≫
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom =
    (MovieMove.MM6.mixedPath (P := P) (k := k)).hom := by
  rw [← sourceIso_comp_mixedPath_hom, ← Category.assoc, sourceIso_eq_sourceRecut_iso_symm,
    Iso.symm_hom, Iso.hom_inv_id, Category.id_comp]

/-! #### 3.2 `ThroughTest` arithmetic, equivalence evaluations, and signed evaluator bridge -/

/-- Strands `0` and `2` carry distinct colours in `alternating a`. -/
theorem alternating_zero_ne_two (a : Bool) :
    MovieMove.MM6.alternating a 0 ≠ MovieMove.MM6.alternating a 2 := by
  cases a <;> decide

/-- Strands `1` and `2` carry distinct colours in `alternating a`. -/
theorem alternating_one_ne_two (a : Bool) :
    MovieMove.MM6.alternating a 1 ≠ MovieMove.MM6.alternating a 2 := by
  cases a <;> decide

/-- Strands `0` and `1` carry the same colour `a` in `alternating a`. -/
theorem alternating_zero_eq_one (a : Bool) :
    MovieMove.MM6.alternating a 0 = MovieMove.MM6.alternating a 1 :=
  rfl

/-- Negating the alternating parameter flips every strand colour. -/
theorem alternating_not (a : Bool) (c : Fin 3) :
    MovieMove.MM6.alternating (!a) c = !MovieMove.MM6.alternating a c := by
  cases a <;> fin_cases c <;> rfl

/-- The alternating through-entry of the zero matrix is `0`. -/
@[simp] theorem throughTest_entry_zero {a : Bool} {D E : Diagram P k (Fin 3)}
    (u : MovieMove.MM6.ThroughTest (P := P) (k := k) a D) (v : MovieMove.MM6.ThroughTest a E) :
    u.entry v 0 = 0 :=
  rfl

/-- The alternating through-entry is additive in the chain map matrix. -/
theorem throughTest_entry_add {a : Bool} {D E : Diagram P k (Fin 3)}
    (u : MovieMove.MM6.ThroughTest (P := P) (k := k) a D) (v : MovieMove.MM6.ThroughTest a E)
    (f g : D.complex.X ⟶ E.complex.X) :
    u.entry v (f + g) = u.entry v f + u.entry v g :=
  rfl

/-- The alternating through-entry preserves negation. -/
theorem throughTest_entry_neg {a : Bool} {D E : Diagram P k (Fin 3)}
    (u : MovieMove.MM6.ThroughTest (P := P) (k := k) a D) (v : MovieMove.MM6.ThroughTest a E)
    (f : D.complex.X ⟶ E.complex.X) :
    u.entry v (-f) = -u.entry v f :=
  rfl

/-- `sourceIso.hom` evaluates to `+1` between `srcMixedTest a` and `srcUniformTest a`. -/
theorem sourceIso_through_hom (a : Bool) :
    (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcUniformTest a) (Movie.MM6.sourceIso (P := P) (k := k)).hom.f = 1 := by
  have h := sourceIso_hom_oriented_apply (P := P) (k := k) (MovieMove.MM6.alternating a)
    (MovieMove.MM6.srcOrientedState (P := P) (k := k) (MovieMove.MM6.alternating a))
  rw [Web.chi_pos rfl] at h
  exact h

/-- `sourceIso.inv` evaluates to `+1` between `srcUniformTest a` and `srcMixedTest a`. -/
theorem sourceIso_through_inv (a : Bool) :
    (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcMixedTest a) (Movie.MM6.sourceIso (P := P) (k := k)).inv.f = 1 :=
  (MovieMove.MM6.srcMixedTest a).entry_inv_one (MovieMove.MM6.srcUniformTest a)
    (Cx.HEquiv.ofIso (Movie.MM6.sourceIso (P := P) (k := k))) (sourceIso_through_hom a)

/-- `Movie.MM6.uniformEquivalence.hom` evaluates to `+1` on both alternating tests. -/
theorem uniformEquivalence_through_hom (a : Bool) :
    (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a)
      (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom.f = 1 := by
  rw [← sourceIso_comp_uniformPath_hom]
  change (MovieMove.MM6.srcMixedTest a).entry (MovieMove.MM6.survivingPairTest a)
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f ≫
      (MovieMove.MM6.uniformPath (P := P) (k := k)).hom.f) = 1
  rw [MovieMove.MM6.ThroughTest.entry_comp (MovieMove.MM6.srcMixedTest a)
    (MovieMove.MM6.srcUniformTest a) (MovieMove.MM6.survivingPairTest a),
    sourceIso_through_hom a, MovieMove.MM6.uniformPath_through_hom a, one_mul]

/-- `Movie.MM6.uniformEquivalence.inv` evaluates to `+1` on both alternating tests. -/
theorem uniformEquivalence_through_inv (a : Bool) :
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcMixedTest a)
      (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv.f = 1 :=
  (MovieMove.MM6.srcMixedTest a).entry_inv_one (MovieMove.MM6.survivingPairTest a)
    Movie.MM6.uniformEquivalence (uniformEquivalence_through_hom a)

/-- `Movie.MM6.mixedEquivalence.hom` evaluates to `+1` on both alternating tests. -/
theorem mixedEquivalence_through_hom (a : Bool) :
    (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a)
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom.f = 1 := by
  rw [← sourceIso_comp_mixedPath_hom]
  change (MovieMove.MM6.srcMixedTest a).entry (MovieMove.MM6.survivingPairTest a)
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f ≫
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom.f) = 1
  rw [MovieMove.MM6.ThroughTest.entry_comp (MovieMove.MM6.srcMixedTest a)
    (MovieMove.MM6.srcUniformTest a) (MovieMove.MM6.survivingPairTest a),
    sourceIso_through_hom a, MovieMove.MM6.mixedPath_through_hom a, one_mul]

/-- `Movie.MM6.mixedEquivalence.inv` evaluates to `+1` on both alternating tests. -/
theorem mixedEquivalence_through_inv (a : Bool) :
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcMixedTest a)
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).inv.f = 1 :=
  (MovieMove.MM6.srcMixedTest a).entry_inv_one (MovieMove.MM6.survivingPairTest a)
    Movie.MM6.mixedEquivalence (mixedEquivalence_through_hom a)

/-- Both full MM6 loops evaluate to `+1` in BOTH directions (forward and inverse). -/
theorem loops_both_directions_through (a : Bool) :
    (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcUniformTest a) MovieMove.MM6.sourceLoop.hom.f = 1 ∧
    (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcUniformTest a) MovieMove.MM6.sourceLoop.inv.f = 1 ∧
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) MovieMove.MM6.targetLoop.hom.f = 1 ∧
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) MovieMove.MM6.targetLoop.inv.f = 1 := by
  have hl := MovieMove.MM6.loop_through (P := P) (k := k) a
  exact ⟨hl.1,
    (MovieMove.MM6.srcUniformTest a).entry_inv_one (MovieMove.MM6.srcUniformTest a)
      MovieMove.MM6.sourceLoop hl.1,
    hl.2,
    (MovieMove.MM6.survivingPairTest a).entry_inv_one (MovieMove.MM6.survivingPairTest a)
      MovieMove.MM6.targetLoop hl.2⟩

/-- Nontrivial `SignedEvaluatorComparison` witness transporting `(uniformEquivalence,
mixedEquivalence)` along `sourceIso` to `(uniformPath, mixedPath)`. -/
theorem signedEvaluator_sourceIso_bridge (a : Bool) :
    Movie.SignedEvaluatorComparison
      (Movie.MM6.sourceIso (P := P) (k := k))
      (Iso.refl (Movie.MM6.survivingPair (P := P) (k := k)).complex)
      (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom
      (MovieMove.MM6.uniformPath (P := P) (k := k)).hom
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom
      (fun φ ψ =>
        (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
          (MovieMove.MM6.survivingPairTest a) φ.f =
          (MovieMove.MM6.srcUniformTest a).entry (MovieMove.MM6.survivingPairTest a) ψ.f) where
  left := by
    have h : (Movie.MM6.sourceIso (P := P) (k := k)).inv ≫
        (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom ≫
        (Iso.refl (Movie.MM6.survivingPair (P := P) (k := k)).complex).hom =
        (MovieMove.MM6.uniformPath (P := P) (k := k)).hom := by
      rw [Iso.refl_hom, Category.comp_id, ← sourceIso_comp_uniformPath_hom, Iso.inv_hom_id_assoc]
    exact congrArg (fun φ =>
      (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
        (MovieMove.MM6.survivingPairTest a) φ.f) h
  right := by
    have h : (Movie.MM6.sourceIso (P := P) (k := k)).inv ≫
        (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom ≫
        (Iso.refl (Movie.MM6.survivingPair (P := P) (k := k)).complex).hom =
        (MovieMove.MM6.mixedPath (P := P) (k := k)).hom := by
      rw [Iso.refl_hom, Category.comp_id, ← sourceIso_comp_mixedPath_hom, Iso.inv_hom_id_assoc]
    exact congrArg (fun φ =>
      (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
        (MovieMove.MM6.survivingPairTest a) φ.f) h

/-! #### 3.3 All-oriented foam block equality lifted to `MM6Target` equivalences -/

/-- Helper: single-term matrix composition when `sourceIso.hom` is on the left. -/
private theorem sourceIso_hom_comp_vMixedSrc {L : Cx (FoamCat P k (Fin 3))}
    (g : (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X ⟶ L.X) (j : L.X.ι) :
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f ≫ g) vMixedSrc j =
      (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.hom ≫
        g MovieMove.MM6.vSrc j := by
  have h := (Movie.MM6.sourceRecut (P := P) (k := k)).matrix_comp g vMixedSrc j
  dsimp only [Movie.MM6.sourceRecut, Movie.MM6.sourceIndex, Equiv.coe_fn_mk, vMixedSrc] at h
  dsimp only [Movie.MM6.sourceIso, CubeRecut.iso, vMixedSrc, MovieMove.MM6.vSrc]
  exact h

/-- Helper: single-term matrix composition when `sourceIso.inv` is on the right. -/
private theorem comp_sourceIso_inv_vMixedSrc {L : Cx (FoamCat P k (Fin 3))}
    (g : L.X ⟶ (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X) (i : L.X.ι) :
    (g ≫ (Movie.MM6.sourceIso (P := P) (k := k)).inv.f) i vMixedSrc =
      g i MovieMove.MM6.vSrc ≫
        (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.inv := by
  classical
  have hv := sourceIso_inv_vertex (P := P) (k := k) vMixedSrc
  dsimp only [Movie.MM6.sourceIndex, Equiv.coe_fn_mk, vMixedSrc] at hv
  rw [Mat_.comp_apply]
  refine (Finset.sum_eq_single
    (a := ((true, ((false, false), false)) :
      (Movie.MM6.sourceDiagram (P := P) (k := k) false).complex.X.ι))
    (fun x _ hx => ?_) (by simp)).trans ?_
  · have hx' : x ≠ Movie.MM6.sourceIndex (P := P) (k := k) vMixedSrc := hx
    rw [sourceIso_inv_of_ne hx', Limits.comp_zero]
  · dsimp only [vMixedSrc, MovieMove.MM6.vSrc]
    exact congrArg (g i (true, ((false, false), false)) ≫ ·) hv

/-- Exact equality of the all-oriented foam blocks of `uniformEquivalence.hom` and
`mixedEquivalence.hom` across all eight three-strand boundary colourings. -/
theorem equivalence_oriented_block_eq_hom :
    (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt =
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt := by
  rw [← sourceIso_comp_uniformPath_hom, ← sourceIso_comp_mixedPath_hom]
  change ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f ≫
      (MovieMove.MM6.uniformPath (P := P) (k := k)).hom.f) vMixedSrc MovieMove.MM6.vTgt =
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom.f ≫
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom.f) vMixedSrc MovieMove.MM6.vTgt
  rw [sourceIso_hom_comp_vMixedSrc, sourceIso_hom_comp_vMixedSrc]
  exact congrArg ((Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.hom ≫ ·)
    (MovieMove.MM6.oriented_block_eq_hom (P := P) (k := k))

/-- Exact equality of the all-oriented foam blocks of `uniformEquivalence.inv` and
`mixedEquivalence.inv` across all eight three-strand boundary colourings. -/
theorem equivalence_oriented_block_eq_inv :
    (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc =
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc := by
  rw [← uniformPath_inv_comp_sourceIso_inv, ← mixedPath_inv_comp_sourceIso_inv]
  change ((MovieMove.MM6.uniformPath (P := P) (k := k)).inv.f ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv.f) MovieMove.MM6.vTgt vMixedSrc =
    ((MovieMove.MM6.mixedPath (P := P) (k := k)).inv.f ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv.f) MovieMove.MM6.vTgt vMixedSrc
  rw [comp_sourceIso_inv_vMixedSrc, comp_sourceIso_inv_vMixedSrc]
  exact congrArg (· ≫ (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.inv)
    (MovieMove.MM6.oriented_block_eq_inv (P := P) (k := k))

/-- At the all-oriented vertex, `uniformEquivalence.hom` and `mixedEquivalence.inv` are exact
mutual inverses in `FoamCat P k (Fin 3)`. -/
theorem equivalence_oriented_block_hom_inv :
    (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt ≫
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc =
    𝟙 ((Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.X vMixedSrc) := by
  have hu : (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt =
      (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.hom ≫
        (MovieMove.MM6.uniformPath (P := P) (k := k)).hom.f
          MovieMove.MM6.vSrc MovieMove.MM6.vTgt := by
    rw [← sourceIso_comp_uniformPath_hom]
    exact sourceIso_hom_comp_vMixedSrc (MovieMove.MM6.uniformPath (P := P) (k := k)).hom.f
      MovieMove.MM6.vTgt
  have hm : (Movie.MM6.mixedEquivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc =
      (MovieMove.MM6.mixedPath (P := P) (k := k)).inv.f
        MovieMove.MM6.vTgt MovieMove.MM6.vSrc ≫
        (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.inv := by
    rw [← mixedPath_inv_comp_sourceIso_inv]
    exact comp_sourceIso_inv_vMixedSrc (MovieMove.MM6.mixedPath (P := P) (k := k)).inv.f
      MovieMove.MM6.vTgt
  rw [hu, hm, Category.assoc,
    ← Category.assoc ((MovieMove.MM6.uniformPath (P := P) (k := k)).hom.f _ _),
    MovieMove.MM6.oriented_block_hom_inv (P := P) (k := k), Category.id_comp, Iso.hom_inv_id]

/-- At the all-oriented vertex, `uniformEquivalence.inv` and `mixedEquivalence.hom` are exact
mutual inverses in `FoamCat P k (Fin 3)`. -/
theorem equivalence_oriented_block_inv_hom :
    (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc ≫
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt =
    𝟙 ((Movie.MM6.survivingPair (P := P) (k := k)).complex.X.X MovieMove.MM6.vTgt) := by
  have hu : (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc =
      (MovieMove.MM6.uniformPath (P := P) (k := k)).inv.f
        MovieMove.MM6.vTgt MovieMove.MM6.vSrc ≫
        (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.inv := by
    rw [← uniformPath_inv_comp_sourceIso_inv]
    exact comp_sourceIso_inv_vMixedSrc (MovieMove.MM6.uniformPath (P := P) (k := k)).inv.f
      MovieMove.MM6.vTgt
  have hm : (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt =
      (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.hom ≫
        (MovieMove.MM6.mixedPath (P := P) (k := k)).hom.f
          MovieMove.MM6.vSrc MovieMove.MM6.vTgt := by
    rw [← sourceIso_comp_mixedPath_hom]
    exact sourceIso_hom_comp_vMixedSrc (MovieMove.MM6.mixedPath (P := P) (k := k)).hom.f
      MovieMove.MM6.vTgt
  rw [hu, hm, Category.assoc,
    ← Category.assoc (Movie.MM6.sourceTerm (P := P) (k := k) vMixedSrc).iso.inv,
    Iso.inv_hom_id, Category.id_comp]
  exact MovieMove.MM6.oriented_block_inv_hom (P := P) (k := k)

/-- Bundled Section 3 package unifying `MM6Target` and `MM6Clip`. -/
structure TargetClipComparisonPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Uniform-side homotopy equivalence `sourceDiagram true ≃ survivingPair`. -/
  uniformEquiv : Cx.HEquiv (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex
    Movie.MM6.survivingPair.complex
  /-- Mixed-side homotopy equivalence `sourceDiagram true ≃ survivingPair`. -/
  mixedEquiv : Cx.HEquiv (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex
    Movie.MM6.survivingPair.complex
  /-- Exact equality of target recut chain isomorphisms at both sites. -/
  target_recut_eq : ∀ front : Bool,
    (Movie.MM6.targetRecut (P := P) (k := k) front).iso =
      (MovieMove.MM6.targetRecut (P := P) (k := k) front).iso
  /-- Exact chain-map transport `sourceIso.hom ≫ uniformPath.hom = uniformEquiv.hom`. -/
  uniform_path_transport_hom :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.uniformPath (P := P) (k := k)).hom = uniformEquiv.hom
  /-- Exact chain-map transport `sourceIso.hom ≫ mixedPath.hom = mixedEquiv.hom`. -/
  mixed_path_transport_hom :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom = mixedEquiv.hom
  /-- Exact inverse transport `uniformPath.inv ≫ sourceIso.inv = uniformEquiv.inv`. -/
  uniform_path_transport_inv :
    (MovieMove.MM6.uniformPath (P := P) (k := k)).inv ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv = uniformEquiv.inv
  /-- Exact inverse transport `mixedPath.inv ≫ sourceIso.inv = mixedEquiv.inv`. -/
  mixed_path_transport_inv :
    (MovieMove.MM6.mixedPath (P := P) (k := k)).inv ≫
      (Movie.MM6.sourceIso (P := P) (k := k)).inv = mixedEquiv.inv
  /-- Alternating through-test evaluation `+1` on both equivalences in both directions. -/
  through_eval : ∀ a : Bool,
    (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) uniformEquiv.hom.f = 1 ∧
    (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) mixedEquiv.hom.f = 1 ∧
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcMixedTest a) uniformEquiv.inv.f = 1 ∧
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcMixedTest a) mixedEquiv.inv.f = 1
  /-- All-oriented foam block equality in forward and inverse directions. -/
  oriented_blocks_eq :
    uniformEquiv.hom.f vMixedSrc MovieMove.MM6.vTgt =
      mixedEquiv.hom.f vMixedSrc MovieMove.MM6.vTgt ∧
    uniformEquiv.inv.f MovieMove.MM6.vTgt vMixedSrc =
      mixedEquiv.inv.f MovieMove.MM6.vTgt vMixedSrc
  /-- All-oriented mutual invertibility of `uniformEquiv` against `mixedEquiv`. -/
  oriented_blocks_inv :
    uniformEquiv.hom.f vMixedSrc MovieMove.MM6.vTgt ≫
      mixedEquiv.inv.f MovieMove.MM6.vTgt vMixedSrc =
      𝟙 ((Movie.MM6.sourceDiagram (P := P) (k := k) true).complex.X.X vMixedSrc) ∧
    uniformEquiv.inv.f MovieMove.MM6.vTgt vMixedSrc ≫
      mixedEquiv.hom.f vMixedSrc MovieMove.MM6.vTgt =
      𝟙 ((Movie.MM6.survivingPair (P := P) (k := k)).complex.X.X MovieMove.MM6.vTgt)

/-- Canonical Section 3 package instance. -/
def targetClipComparisonPackage : TargetClipComparisonPackage R P k where
  uniformEquiv := Movie.MM6.uniformEquivalence
  mixedEquiv := Movie.MM6.mixedEquivalence
  target_recut_eq := targetRecut_iso_eq
  uniform_path_transport_hom := sourceIso_comp_uniformPath_hom
  mixed_path_transport_hom := sourceIso_comp_mixedPath_hom
  uniform_path_transport_inv := uniformPath_inv_comp_sourceIso_inv
  mixed_path_transport_inv := mixedPath_inv_comp_sourceIso_inv
  through_eval a := ⟨uniformEquivalence_through_hom a, mixedEquivalence_through_hom a,
    uniformEquivalence_through_inv a, mixedEquivalence_through_inv a⟩
  oriented_blocks_eq := ⟨equivalence_oriented_block_eq_hom, equivalence_oriented_block_eq_inv⟩
  oriented_blocks_inv := ⟨equivalence_oriented_block_hom_inv, equivalence_oriented_block_inv_hom⟩

end TargetClipComparison

/-! ### Section 4: MM6 Coefficient Extraction & Unit Rigidity Package -/

section CoefficientUnitRigidity

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 4.1 `parallelEntry` ↔ `ThroughTest` bridge and coefficient linearity (`MM6Coefficient`) -/

/-- `parallelEntry σ` is `k`-linear with respect to `Cx.smulMap`. -/
theorem parallelEntry_smul (σ : Fin 3 → Bool) (c : k)
    (φ : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex ⟶
      Movie.MM6.survivingPair.complex) :
    Movie.MM6.parallelEntry σ (Cx.smulMap c φ) =
      algebraMap k R c * Movie.MM6.parallelEntry σ φ :=
  Algebra.smul_def c (Movie.MM6.parallelEntry σ φ)

/-- Exact bridge between `MM6Coefficient.parallelEntry` and `MM6Clip.ThroughTest.entry` on every
chain map `φ : (sourceDiagram true).complex ⟶ survivingPair.complex` and every alternating
colouring `alternating a`. -/
theorem parallelEntry_alternating_eq_throughTest (a : Bool)
    (φ : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex ⟶
      Movie.MM6.survivingPair.complex) :
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a) φ =
      (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
        (MovieMove.MM6.survivingPairTest a) φ.f :=
  rfl

/-- `parallelEntry` evaluates `mixedEquivalence.hom` to `+1` on both alternating colourings. -/
theorem parallelEntry_mixedEquivalence (a : Bool) :
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a)
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom = 1 := by
  rw [parallelEntry_alternating_eq_throughTest]
  exact mixedEquivalence_through_hom a

/-- `parallelEntry` evaluates `uniformEquivalence.hom` to `+1` on both alternating colourings. -/
theorem parallelEntry_uniformEquivalence (a : Bool) :
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a)
      (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom = 1 := by
  rw [parallelEntry_alternating_eq_throughTest]
  exact uniformEquivalence_through_hom a

/-- Pure coefficient determination: any scalar `c : k` witnessing a homotopy
`uniformEquivalence.hom ~ c • mixedEquivalence.hom` over an injective scalar map `k → R`
must equal `1`. -/
theorem scalar_eq_one_of_equivalence_homotopic (hinj : Function.Injective (algebraMap k R))
    (c : k) (h : Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap c Movie.MM6.mixedEquivalence.hom)) :
    c = 1 := by
  apply hinj
  have hp := Movie.MM6.parallelEntry_homotopic (P := P) (k := k)
    (MovieMove.MM6.alternating false) (alternating_zero_ne_two false)
    (alternating_one_ne_two false) h
  rw [parallelEntry_uniformEquivalence false, parallelEntry_smul,
    parallelEntry_mixedEquivalence false, mul_one] at hp
  rw [map_one]
  exact hp.symm

/-- Unit-level specialization of `scalar_eq_one_of_equivalence_homotopic`: any unit `u : kˣ`
comparing `uniformEquivalence` and `mixedEquivalence` must be `u = 1`. -/
theorem unit_eq_one_of_equivalence_homotopic (hinj : Function.Injective (algebraMap k R))
    (u : kˣ) (h : Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) Movie.MM6.mixedEquivalence.hom)) :
    u = 1 :=
  Units.ext (scalar_eq_one_of_equivalence_homotopic hinj (u : k) h)

/-! #### 4.2 `SimpleLocalHom` unit calculus and `StackInverse` on sources and target (`MM6Unit`) -/

/-- Helper: `Cx.smulMap 1 f = f` for any chain map `f`. -/
theorem smulMap_one_eq {A : Type*} [Category A] [Preadditive A] {k' : Type*} [CommRing k']
    [Linear k' A] {K L : Cx A} (f : K ⟶ L) :
    Cx.smulMap (1 : k') f = f :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => one_smul k' (f.f i j))

/-- Helper: `Cx.smulMap` respects scalar multiplication `a • (b • f) = (a * b) • f`. -/
theorem smulMap_smulMap {A : Type*} [Category A] [Preadditive A] {k' : Type*} [CommRing k']
    [Linear k' A] {K L : Cx A} (a b : k') (f : K ⟶ L) :
    Cx.smulMap a (Cx.smulMap b f) = Cx.smulMap (a * b) f :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => (mul_smul a b (f.f i j)).symm)

/-- Helper: `Cx.smulMap` preserves chain homotopy. -/
theorem homotopic_smulMap {A : Type*} [Category A] [Preadditive A] {k' : Type*} [CommRing k']
    [Linear k' A] {K L : Cx A} (a : k') {f g : K ⟶ L} (h : Cx.Homotopic f g) :
    Cx.Homotopic (Cx.smulMap a f) (Cx.smulMap a g) := by
  have h' := h.comp_left (Cx.smulMap a (𝟙 L))
  rwa [Cx.comp_smulMap, Cx.comp_smulMap, Category.comp_id, Category.comp_id] at h'

/-- If two homotopy equivalences satisfy `e'.hom ~ u • e.hom`, then `e.hom ~ u⁻¹ • e'.hom`
and `e'.inv ~ u⁻¹ • e.inv`. -/
theorem hequiv_unit_symm_and_inv {A : Type*} [Category A] [Preadditive A] {k' : Type*}
    [CommRing k'] [Linear k' A] {K L : Cx A} (e e' : Cx.HEquiv K L) (u : k'ˣ)
    (h : Cx.Homotopic e'.hom (Cx.smulMap (u : k') e.hom)) :
    Cx.Homotopic e.hom (Cx.smulMap ((u⁻¹ : k'ˣ) : k') e'.hom) ∧
      Cx.Homotopic e'.inv (Cx.smulMap ((u⁻¹ : k'ˣ) : k') e.inv) := by
  have h1 : Cx.Homotopic e.hom (Cx.smulMap ((u⁻¹ : k'ˣ) : k') e'.hom) := by
    have hs := homotopic_smulMap ((u⁻¹ : k'ˣ) : k') h.symm
    rw [smulMap_smulMap, Units.inv_mul, smulMap_one_eq] at hs
    exact hs
  have h2 : Cx.Homotopic e'.inv (Cx.smulMap ((u⁻¹ : k'ˣ) : k') e.inv) := by
    have ha : Cx.Homotopic (e'.inv ≫ e'.hom ≫ e.inv) (e'.inv ≫ Cx.smulMap (u : k') e.hom ≫ e.inv) :=
      (h.comp_left e.inv).comp_right e'.inv
    have hL : Cx.Homotopic (e'.inv ≫ e'.hom ≫ e.inv) e.inv := by
      rw [← Category.assoc]
      have := e'.inv_hom.comp_left e.inv
      rwa [Category.id_comp] at this
    have hR : Cx.Homotopic (e'.inv ≫ Cx.smulMap (u : k') e.hom ≫ e.inv)
        (Cx.smulMap (u : k') e'.inv) := by
      rw [Cx.smulMap_comp, Cx.comp_smulMap]
      have := (e.hom_inv.comp_right e'.inv).trans (Cx.Homotopic.of_eq (Category.comp_id e'.inv))
      exact homotopic_smulMap (u : k') this
    have hu := (hL.symm.trans ha).trans hR
    have hinv := homotopic_smulMap ((u⁻¹ : k'ˣ) : k') hu.symm
    rw [smulMap_smulMap, Units.inv_mul, smulMap_one_eq] at hinv
    exact hinv
  exact ⟨h1, h2⟩

/-- Explicit `StackInverse` for the left-associated 4-crossing MM6 source `sourceDiagram true`. -/
def mixedSourceInverse :
    StackInverse (P := P) (k := k) (Movie.MM6.sourceDiagram (P := P) (k := k) true)
      (stack (second true) (stack (first true) (stack (second true) (first false)))) :=
  (((StackInverse.crossing true true).stack (StackInverse.crossing false false)).stack
    (StackInverse.crossing true false)).stack (StackInverse.crossing false false)

/-- Explicit `StackInverse` for the uniform-side 4-crossing MM6 source `commonSource`. -/
def uniformSourceInverse :
    StackInverse (P := P) (k := k) (MovieMove.MM6.commonSource (P := P) (k := k))
      (stack (stack (second true) (stack (first true) (second true))) (first false)) :=
  (StackInverse.crossing true true).stack
    (((StackInverse.crossing false false).stack (StackInverse.crossing true false)).stack
      (StackInverse.crossing false false))

/-- `SimpleLocalHom` on the surviving target `survivingPair` from `MM6Unit.survivingInverse`. -/
def survivingSimple (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (Movie.MM6.survivingPair (P := P) (k := k)).complex
      Movie.MM6.survivingPair.complex :=
  (Movie.MM6.survivingInverse (P := P) (k := k)).simple hinj

/-- `SimpleLocalHom` on the mixed-side source `sourceDiagram true`. -/
def mixedSourceSimple (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex
      (Movie.MM6.sourceDiagram true).complex :=
  (mixedSourceInverse (P := P) (k := k)).simple hinj

/-- `SimpleLocalHom` on the uniform-side source `commonSource`. -/
def uniformSourceSimple (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (MovieMove.MM6.commonSource (P := P) (k := k)).complex
      MovieMove.MM6.commonSource.complex :=
  (uniformSourceInverse (P := P) (k := k)).simple hinj

/-! #### 4.3 Unit-one determination and strict MM6 chain-homotopy equivalence -/

/-- Exact unit-one theorem for `MM6Unit.uniform_homotopic_mixed`: under `hinj`, the two sides
`uniformEquivalence.hom` and `mixedEquivalence.hom` are strictly chain homotopic (unit `u = 1`). -/
theorem uniformEquivalence_homotopic_mixedEquivalence
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom := by
  obtain ⟨u, hu, _⟩ := Movie.MM6.uniform_homotopic_mixed (P := P) (k := k) hinj
  have h1 : u = 1 := unit_eq_one_of_equivalence_homotopic hinj u hu
  subst h1
  simpa only [Units.val_one, smulMap_one_eq] using hu

/-- Strict chain homotopy of the inverse equivalences
`uniformEquivalence.inv ~ mixedEquivalence.inv`. -/
theorem uniformEquivalence_inv_homotopic_mixedEquivalence_inv
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).inv := by
  have h := uniformEquivalence_homotopic_mixedEquivalence (P := P) (k := k) hinj
  have h1 : Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap ((1 : kˣ) : k) Movie.MM6.mixedEquivalence.hom) := by
    simpa only [Units.val_one, smulMap_one_eq] using h
  have hinv := (hequiv_unit_symm_and_inv Movie.MM6.mixedEquivalence Movie.MM6.uniformEquivalence
    (1 : kˣ) h1).2
  simpa only [inv_one, Units.val_one, smulMap_one_eq] using hinv

/-- Every unit `u : kˣ` witnessing `MM6Unit.uniform_homotopic_mixed` is uniquely `1`, and `1`
itself witnesses the homotopy. -/
theorem uniform_homotopic_mixed_unit_eq_one (hinj : Function.Injective (algebraMap k R)) :
    ∀ u : kˣ, Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) Movie.MM6.mixedEquivalence.hom) ↔ u = 1 := by
  intro u
  constructor
  · exact unit_eq_one_of_equivalence_homotopic hinj u
  · rintro rfl
    simpa only [Units.val_one, smulMap_one_eq] using
      uniformEquivalence_homotopic_mixedEquivalence (P := P) (k := k) hinj

/-- Strict chain homotopy of the `MM6Clip` paths: `uniformPath.hom ~ mixedPath.hom`. -/
theorem uniformPath_homotopic_mixedPath (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).hom
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom := by
  have h := (uniformEquivalence_homotopic_mixedEquivalence (P := P) (k := k) hinj).comp_right
    (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.hom
  rwa [sourceRecut_comp_uniformEquivalence_hom, sourceRecut_comp_mixedEquivalence_hom] at h

/-- Strict chain homotopy of the inverse `MM6Clip` paths: `uniformPath.inv ~ mixedPath.inv`. -/
theorem uniformPath_inv_homotopic_mixedPath_inv (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).inv
      (MovieMove.MM6.mixedPath (P := P) (k := k)).inv := by
  have h := (uniformEquivalence_inv_homotopic_mixedEquivalence_inv (P := P) (k := k) hinj).comp_left
    (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.inv
  rw [← uniformPath_inv_comp_sourceIso_inv, ← mixedPath_inv_comp_sourceIso_inv,
    Category.assoc, Category.assoc, sourceIso_eq_sourceRecut_iso_symm,
    Iso.symm_inv, Iso.hom_inv_id, Category.comp_id, Category.comp_id] at h
  exact h

/-- `MM6Clip` uniqueness: `u = 1` is the unique unit comparing `uniformPath` and `mixedPath`. -/
theorem uniformPath_existsUnique_unit (hinj : Function.Injective (algebraMap k R)) :
    ∃! u : kˣ, Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).hom
      (Cx.smulMap (u : k) MovieMove.MM6.mixedPath.hom) :=
  (survivingSimple (P := P) (k := k) hinj).existsUnique_unit rfl
    MovieMove.MM6.mixedPath MovieMove.MM6.uniformPath

/-- The full MM6 source round-trip loop `sourceLoop` is homotopic to `𝟙` in both directions. -/
theorem sourceLoop_homotopic_id (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MovieMove.MM6.sourceLoop (P := P) (k := k)).hom (𝟙 _) ∧
      Cx.Homotopic (MovieMove.MM6.sourceLoop (P := P) (k := k)).inv (𝟙 _) := by
  constructor
  · have h1 := (uniformPath_homotopic_mixedPath (P := P) (k := k) hinj).comp_left
      (MovieMove.MM6.mixedPath (P := P) (k := k)).inv
    exact h1.trans (MovieMove.MM6.mixedPath (P := P) (k := k)).hom_inv
  · have h2 := (uniformPath_inv_homotopic_mixedPath_inv (P := P) (k := k) hinj).comp_right
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom
    exact h2.trans (MovieMove.MM6.mixedPath (P := P) (k := k)).hom_inv

/-- The full MM6 target round-trip loop `targetLoop` is homotopic to `𝟙` in both directions. -/
theorem targetLoop_homotopic_id (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MovieMove.MM6.targetLoop (P := P) (k := k)).hom (𝟙 _) ∧
      Cx.Homotopic (MovieMove.MM6.targetLoop (P := P) (k := k)).inv (𝟙 _) := by
  constructor
  · have h1 := (uniformPath_inv_homotopic_mixedPath_inv (P := P) (k := k) hinj).comp_left
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom
    exact h1.trans (MovieMove.MM6.mixedPath (P := P) (k := k)).inv_hom
  · have h2 := (uniformPath_homotopic_mixedPath (P := P) (k := k) hinj).comp_right
      (MovieMove.MM6.mixedPath (P := P) (k := k)).inv
    exact h2.trans (MovieMove.MM6.mixedPath (P := P) (k := k)).inv_hom

/-- Direct homotopy square comparing `MM6Cuts.uniformSide` and `MM6Cuts.mixedSide` via
`MM6SourceDifferential.sourceIso` and `MM6Recut.targetBridgeRecut`. -/
theorem sides_bridge_homotopy_square (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic
      ((Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
        (Movie.MM6.uniformSide (P := P) (k := k)).hom ≫
        (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.hom)
      (Movie.MM6.mixedSide (P := P) (k := k)).hom := by
  have h := (uniformEquivalence_homotopic_mixedEquivalence (P := P) (k := k) hinj).comp_left
    (Movie.MM6.targetRecut (P := P) (k := k) false).iso.inv
  have hL : (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom ≫
      (Movie.MM6.targetRecut (P := P) (k := k) false).iso.inv =
      (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
        (Movie.MM6.uniformSide (P := P) (k := k)).hom ≫
        (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.hom := by
    rw [targetBridgeRecut_iso_eq_movie]
    simp only [Movie.MM6.uniformEquivalence, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
      Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hR : (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom ≫
      (Movie.MM6.targetRecut (P := P) (k := k) false).iso.inv =
      (Movie.MM6.mixedSide (P := P) (k := k)).hom := by
    simp only [Movie.MM6.mixedEquivalence, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rwa [hL, hR] at h

/-- Bundled Section 4 package unifying `MM6Coefficient` and `MM6Unit` (with `MM6Clip`). -/
structure CoefficientUnitRigidityPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Injectivity of the scalar ring map `k → R`. -/
  scalar_inj : Function.Injective (algebraMap k R)
  /-- `SimpleLocalHom` witness on the surviving two-crossing target `2- 1-`. -/
  targetSimple : Cx.SimpleLocalHom (k := k)
    (Movie.MM6.survivingPair (P := P) (k := k)).complex Movie.MM6.survivingPair.complex
  /-- `SimpleLocalHom` witness on the mixed-side four-crossing source `1+ 2- 1- 2-`. -/
  mixedSourceSimple : Cx.SimpleLocalHom (k := k)
    (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex (Movie.MM6.sourceDiagram true).complex
  /-- `SimpleLocalHom` witness on the uniform-side four-crossing source `commonSource`. -/
  uniformSourceSimple : Cx.SimpleLocalHom (k := k)
    (MovieMove.MM6.commonSource (P := P) (k := k)).complex MovieMove.MM6.commonSource.complex
  /-- Exact bridge between `parallelEntry` and `ThroughTest.entry` on alternating colourings. -/
  parallel_through_bridge : ∀ (a : Bool)
      (φ : (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex ⟶
        Movie.MM6.survivingPair.complex),
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a) φ =
      (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
        (MovieMove.MM6.survivingPairTest a) φ.f
  /-- `parallelEntry` evaluates both equivalences to `+1` on both alternating colourings. -/
  parallel_eval_one : ∀ a : Bool,
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a)
      (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom = 1 ∧
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a)
      (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom = 1
  /-- Exact unit-one rigidity characterization for `MM6Unit.uniform_homotopic_mixed`. -/
  unit_eq_one_iff : ∀ u : kˣ,
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) Movie.MM6.mixedEquivalence.hom) ↔ u = 1
  /-- Strict homotopy `uniformEquivalence ~ mixedEquivalence` in both directions. -/
  equivalence_homotopic :
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      Movie.MM6.mixedEquivalence.hom ∧
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv
      Movie.MM6.mixedEquivalence.inv
  /-- Strict homotopy `uniformPath ~ mixedPath` in both directions. -/
  clip_path_homotopic :
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).hom
      MovieMove.MM6.mixedPath.hom ∧
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).inv
      MovieMove.MM6.mixedPath.inv
  /-- Triviality of both MM6 round-trip loops `sourceLoop` and `targetLoop`. -/
  loops_trivial :
    Cx.Homotopic (MovieMove.MM6.sourceLoop (P := P) (k := k)).hom (𝟙 _) ∧
    Cx.Homotopic (MovieMove.MM6.sourceLoop (P := P) (k := k)).inv (𝟙 _) ∧
    Cx.Homotopic (MovieMove.MM6.targetLoop (P := P) (k := k)).hom (𝟙 _) ∧
    Cx.Homotopic (MovieMove.MM6.targetLoop (P := P) (k := k)).inv (𝟙 _)
  /-- Direct homotopy square relating `uniformSide` and `mixedSide` across `targetBridgeRecut`. -/
  bridge_square :
    Cx.Homotopic
      ((Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
        (Movie.MM6.uniformSide (P := P) (k := k)).hom ≫
        (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.hom)
      (Movie.MM6.mixedSide (P := P) (k := k)).hom

/-- Canonical Section 4 package instance under `hinj : Function.Injective (algebraMap k R)`. -/
def coefficientUnitRigidityPackage (hinj : Function.Injective (algebraMap k R)) :
    CoefficientUnitRigidityPackage R P k where
  scalar_inj := hinj
  targetSimple := survivingSimple hinj
  mixedSourceSimple := mixedSourceSimple hinj
  uniformSourceSimple := uniformSourceSimple hinj
  parallel_through_bridge := parallelEntry_alternating_eq_throughTest
  parallel_eval_one a := ⟨parallelEntry_uniformEquivalence a, parallelEntry_mixedEquivalence a⟩
  unit_eq_one_iff := uniform_homotopic_mixed_unit_eq_one hinj
  equivalence_homotopic := ⟨uniformEquivalence_homotopic_mixedEquivalence hinj,
    uniformEquivalence_inv_homotopic_mixedEquivalence_inv hinj⟩
  clip_path_homotopic := ⟨uniformPath_homotopic_mixedPath hinj,
    uniformPath_inv_homotopic_mixedPath_inv hinj⟩
  loops_trivial :=
    ⟨(sourceLoop_homotopic_id hinj).1, (sourceLoop_homotopic_id hinj).2,
     (targetLoop_homotopic_id hinj).1, (targetLoop_homotopic_id hinj).2⟩
  bridge_square := sides_bridge_homotopy_square hinj

end CoefficientUnitRigidity

/-! ### Section 5: Master MM6 Recut & Unit-Invariance Unifying Assembly -/

section MasterAssembly

/-- The two readings of Carter–Saito movie move MM6 (`mixed` R3+back R2 vs `uniform` R3+front). -/
inductive MM6Side : Type
  | mixed
  | uniform
  deriving DecidableEq, Repr

namespace MM6Side

/-- Swap the two sides of MM6. -/
def other : MM6Side → MM6Side
  | mixed => uniform
  | uniform => mixed

/-- Swapping sides twice is the identity. -/
@[simp] theorem other_other (s : MM6Side) : s.other.other = s := by
  cases s <;> rfl

/-- Boolean indicator `true` for the mixed side, `false` for the uniform side. -/
def isMixed : MM6Side → Bool
  | mixed => true
  | uniform => false

/-- Boolean indicator `true` for front R2 removal (`uniform`), `false` for back R2 (`mixed`). -/
def isFront : MM6Side → Bool
  | mixed => false
  | uniform => true

/-- `isFront` is the negation of `isMixed`. -/
@[simp] theorem isFront_eq_not_isMixed (s : MM6Side) : s.isFront = !s.isMixed := by
  cases s <;> rfl

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The full `MM6Target` homotopy equivalence `(sourceDiagram true).complex ≃ survivingPair.complex`
for side `s`. -/
def equivalence (s : MM6Side) :
    Cx.HEquiv (Movie.MM6.sourceDiagram (P := P) (k := k) true).complex
      Movie.MM6.survivingPair.complex :=
  match s with
  | mixed => Movie.MM6.mixedEquivalence
  | uniform => Movie.MM6.uniformEquivalence

/-- The full `MM6Clip` homotopy equivalence `commonSource.complex ≃ survivingPair.complex`
for side `s`. -/
def clipPath (s : MM6Side) :
    Cx.HEquiv (MovieMove.MM6.commonSource (P := P) (k := k)).complex
      Movie.MM6.survivingPair.complex :=
  match s with
  | mixed => MovieMove.MM6.mixedPath
  | uniform => MovieMove.MM6.uniformPath

/-- Exact chain-map transport linking `s.equivalence` and `s.clipPath` across `sourceIso` in
both directions, uniformly for both sides `s : MM6Side`. -/
theorem equivalence_transport (s : MM6Side) :
    (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫ (s.clipPath (P := P) (k := k)).hom =
      (s.equivalence (P := P) (k := k)).hom ∧
    (s.clipPath (P := P) (k := k)).inv ≫ (Movie.MM6.sourceIso (P := P) (k := k)).inv =
      (s.equivalence (P := P) (k := k)).inv := by
  cases s
  · exact ⟨sourceIso_comp_mixedPath_hom, mixedPath_inv_comp_sourceIso_inv⟩
  · exact ⟨sourceIso_comp_uniformPath_hom, uniformPath_inv_comp_sourceIso_inv⟩

/-- Every MM6 side evaluates to `+1` on `ThroughTest` (both directions) and `parallelEntry`. -/
theorem eval_one (s : MM6Side) (a : Bool) :
    (MovieMove.MM6.srcMixedTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) (s.equivalence (P := P) (k := k)).hom.f = 1 ∧
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcMixedTest a) (s.equivalence (P := P) (k := k)).inv.f = 1 ∧
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a)
      (s.equivalence (P := P) (k := k)).hom = 1 ∧
    (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) (s.clipPath (P := P) (k := k)).hom.f = 1 ∧
    (MovieMove.MM6.survivingPairTest (P := P) (k := k) a).entry
      (MovieMove.MM6.srcUniformTest a) (s.clipPath (P := P) (k := k)).inv.f = 1 := by
  cases s
  · exact ⟨mixedEquivalence_through_hom a, mixedEquivalence_through_inv a,
      parallelEntry_mixedEquivalence a,
      MovieMove.MM6.mixedPath_through_hom a, MovieMove.MM6.mixedPath_through_inv a⟩
  · exact ⟨uniformEquivalence_through_hom a, uniformEquivalence_through_inv a,
      parallelEntry_uniformEquivalence a,
      MovieMove.MM6.uniformPath_through_hom a, MovieMove.MM6.uniformPath_through_inv a⟩

/-- Any two sides `s₁ s₂ : MM6Side` agree identically on the all-oriented foam block in both
directions, for both `equivalence` and `clipPath`. -/
theorem oriented_block_eq (s₁ s₂ : MM6Side) :
    (s₁.equivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt =
      (s₂.equivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt ∧
    (s₁.equivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc =
      (s₂.equivalence (P := P) (k := k)).inv.f MovieMove.MM6.vTgt vMixedSrc ∧
    (s₁.clipPath (P := P) (k := k)).hom.f MovieMove.MM6.vSrc MovieMove.MM6.vTgt =
      (s₂.clipPath (P := P) (k := k)).hom.f MovieMove.MM6.vSrc MovieMove.MM6.vTgt ∧
    (s₁.clipPath (P := P) (k := k)).inv.f MovieMove.MM6.vTgt MovieMove.MM6.vSrc =
      (s₂.clipPath (P := P) (k := k)).inv.f MovieMove.MM6.vTgt MovieMove.MM6.vSrc := by
  cases s₁ <;> cases s₂
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨equivalence_oriented_block_eq_hom.symm, equivalence_oriented_block_eq_inv.symm,
      MovieMove.MM6.oriented_block_eq_hom.symm, MovieMove.MM6.oriented_block_eq_inv.symm⟩
  · exact ⟨equivalence_oriented_block_eq_hom, equivalence_oriented_block_eq_inv,
      MovieMove.MM6.oriented_block_eq_hom, MovieMove.MM6.oriented_block_eq_inv⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Any two sides `s₁ s₂ : MM6Side` are strictly chain homotopic in both directions under
`Function.Injective (algebraMap k R)`. -/
theorem side_homotopic (hinj : Function.Injective (algebraMap k R)) (s₁ s₂ : MM6Side) :
    Cx.Homotopic (s₁.equivalence (P := P) (k := k)).hom (s₂.equivalence.hom) ∧
    Cx.Homotopic (s₁.equivalence (P := P) (k := k)).inv (s₂.equivalence.inv) ∧
    Cx.Homotopic (s₁.clipPath (P := P) (k := k)).hom (s₂.clipPath.hom) ∧
    Cx.Homotopic (s₁.clipPath (P := P) (k := k)).inv (s₂.clipPath.inv) := by
  cases s₁ <;> cases s₂
  · exact ⟨Cx.Homotopic.refl _, Cx.Homotopic.refl _, Cx.Homotopic.refl _, Cx.Homotopic.refl _⟩
  · exact ⟨(uniformEquivalence_homotopic_mixedEquivalence hinj).symm,
      (uniformEquivalence_inv_homotopic_mixedEquivalence_inv hinj).symm,
      (uniformPath_homotopic_mixedPath hinj).symm,
      (uniformPath_inv_homotopic_mixedPath_inv hinj).symm⟩
  · exact ⟨uniformEquivalence_homotopic_mixedEquivalence hinj,
      uniformEquivalence_inv_homotopic_mixedEquivalence_inv hinj,
      uniformPath_homotopic_mixedPath hinj,
      uniformPath_inv_homotopic_mixedPath_inv hinj⟩
  · exact ⟨Cx.Homotopic.refl _, Cx.Homotopic.refl _, Cx.Homotopic.refl _, Cx.Homotopic.refl _⟩

end MM6Side

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- MM6 recut and comparison system over any `CommRing R` with `Invertible (2 : R)` and
`Algebra k R` (without assuming `algebraMap k R` injective), combining Sections 1–3 and the
coefficient/through-test comparisons. -/
structure MM6RecutUnitSystem (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Section 1 package (`MM6`, `MM6Cuts`, `MM6SourceRecut`, `MM6SourceDifferential`). -/
  core : CoreCutSourcePackage R P k
  /-- Section 2 package (`MM6PairRecut`, `MM6StackRecut`, `MM6Recut`). -/
  recuts : PairStackFullRecutPackage R P k
  /-- Section 3 package (`MM6Target`, `MM6Clip`). -/
  targetClip : TargetClipComparisonPackage R P k
  /-- Two-sided transport law across `sourceIso`. -/
  side_transport : ∀ s : MM6Side,
    (Movie.MM6.sourceIso (P := P) (k := k)).hom ≫ (s.clipPath (P := P) (k := k)).hom =
      (s.equivalence (P := P) (k := k)).hom ∧
    (s.clipPath (P := P) (k := k)).inv ≫ (Movie.MM6.sourceIso (P := P) (k := k)).inv =
      (s.equivalence (P := P) (k := k)).inv
  /-- Two-sided `+1` evaluation on `ThroughTest` and `parallelEntry`. -/
  side_eval_one : ∀ (s : MM6Side) (a : Bool),
    Movie.MM6.parallelEntry (MovieMove.MM6.alternating a)
      (s.equivalence (P := P) (k := k)).hom = 1 ∧
    (MovieMove.MM6.srcUniformTest (P := P) (k := k) a).entry
      (MovieMove.MM6.survivingPairTest a) (s.clipPath (P := P) (k := k)).hom.f = 1
  /-- Two-sided all-oriented foam block equality across all eight colourings. -/
  side_oriented_eq : ∀ s₁ s₂ : MM6Side,
    (s₁.equivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt =
      (s₂.equivalence (P := P) (k := k)).hom.f vMixedSrc MovieMove.MM6.vTgt ∧
    (s₁.clipPath (P := P) (k := k)).hom.f MovieMove.MM6.vSrc MovieMove.MM6.vTgt =
      (s₂.clipPath (P := P) (k := k)).hom.f MovieMove.MM6.vSrc MovieMove.MM6.vTgt

/-- Canonical MM6 recut and comparison system over `(R, P, k)` with `Invertible (2 : R)`. -/
def mm6RecutUnitSystem : MM6RecutUnitSystem R P k where
  core := coreCutSourcePackage
  recuts := pairStackFullRecutPackage
  targetClip := targetClipComparisonPackage
  side_transport := MM6Side.equivalence_transport
  side_eval_one s a := ⟨(MM6Side.eval_one s a).2.2.1, (MM6Side.eval_one s a).2.2.2.1⟩
  side_oriented_eq s₁ s₂ := ⟨(MM6Side.oriented_block_eq s₁ s₂).1,
    (MM6Side.oriented_block_eq s₁ s₂).2.2.1⟩

/-- Complete MM6 recut, clip-comparison, and unit-one invariance assembly unifying all eleven
`Movie.MM6*` leaf modules under `Function.Injective (algebraMap k R)`. -/
structure MM6CompleteUnitAssembly (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] extends MM6RecutUnitSystem R P k where
  /-- Section 4 unit-rigidity and coefficient-extraction package (`MM6Coefficient`, `MM6Unit`). -/
  rigidity : CoefficientUnitRigidityPackage R P k
  /-- Polymorphic strict chain homotopy between any two MM6 sides in both directions. -/
  sides_homotopic : ∀ s₁ s₂ : MM6Side,
    Cx.Homotopic (s₁.equivalence (P := P) (k := k)).hom (s₂.equivalence.hom) ∧
    Cx.Homotopic (s₁.equivalence (P := P) (k := k)).inv (s₂.equivalence.inv) ∧
    Cx.Homotopic (s₁.clipPath (P := P) (k := k)).hom (s₂.clipPath.hom) ∧
    Cx.Homotopic (s₁.clipPath (P := P) (k := k)).inv (s₂.clipPath.inv)

/-- Canonical complete MM6 assembly under `hinj : Function.Injective (algebraMap k R)`. -/
def mm6CompleteUnitAssembly (hinj : Function.Injective (algebraMap k R)) :
    MM6CompleteUnitAssembly R P k where
  toMM6RecutUnitSystem := mm6RecutUnitSystem
  rigidity := coefficientUnitRigidityPackage hinj
  sides_homotopic := MM6Side.side_homotopic hinj

/-- Master exact recut-dictionary theorem unifying all chain-isomorphism identifications across
`MM6SourceDifferential`, `MM6PairRecut`, `MM6StackRecut`, `MM6Cuts`, `MM6Recut`, `MM6Target`,
and `MM6Clip`. -/
theorem mm6_recut_equivalence_master :
    (Movie.MM6.sourceIso (P := P) (k := k) =
      (MovieMove.MM6.sourceRecut (P := P) (k := k)).iso.symm) ∧
    (∀ front : Bool,
      (Movie.MM6.pairRecut (P := P) (k := k) front).iso =
        (MovieMove.MM6.pairBigonRecut (P := P) (k := k) front).iso) ∧
    (∀ front : Bool,
      (Movie.MM6.diskStrandsRecut (P := P) (k := k) front).iso =
        (MovieMove.MM6.pairStrandsRecut (P := P) (k := k) front).iso) ∧
    (∀ front : Bool,
      (Movie.MM6.targetRecut (P := P) (k := k) front).iso =
        (MovieMove.MM6.targetRecut (P := P) (k := k) front).iso) ∧
    ((Movie.MM6.mixedCut (P := P) (k := k)).iso =
      (MovieMove.MM6.midMixedRecut (P := P) (k := k)).iso) ∧
    ((Movie.MM6.uniformCut (P := P) (k := k)).iso =
      (MovieMove.MM6.midUniformRecut (P := P) (k := k)).iso) ∧
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.uniformPath (P := P) (k := k)).hom =
        (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom) ∧
    ((Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
      (MovieMove.MM6.mixedPath (P := P) (k := k)).hom =
        (Movie.MM6.mixedEquivalence (P := P) (k := k)).hom) :=
  ⟨sourceIso_eq_sourceRecut_iso_symm,
   pairRecut_iso_eq_pairBigonRecut_iso,
   diskStrandsRecut_iso_eq_pairStrandsRecut_iso,
   targetRecut_iso_eq,
   mixedCut_iso_eq_midMixedRecut_iso,
   uniformCut_iso_eq_midUniformRecut_iso,
   sourceIso_comp_uniformPath_hom,
   sourceIso_comp_mixedPath_hom⟩

/-- Master MM6 unit-one and strict chain-homotopy invariance theorem unifying all eleven
`Movie.MM6*` modules under `Function.Injective (algebraMap k R)`. -/
theorem mm6_homotopy_unit_one_master (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      Movie.MM6.mixedEquivalence.hom ∧
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv
      Movie.MM6.mixedEquivalence.inv ∧
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).hom
      MovieMove.MM6.mixedPath.hom ∧
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).inv
      MovieMove.MM6.mixedPath.inv ∧
    (∀ u : kˣ, Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) Movie.MM6.mixedEquivalence.hom) ↔ u = 1) ∧
    Cx.Homotopic (MovieMove.MM6.sourceLoop (P := P) (k := k)).hom (𝟙 _) ∧
    Cx.Homotopic (MovieMove.MM6.targetLoop (P := P) (k := k)).hom (𝟙 _) ∧
    Cx.Homotopic
      ((Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
        (Movie.MM6.uniformSide (P := P) (k := k)).hom ≫
        (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.hom)
      (Movie.MM6.mixedSide (P := P) (k := k)).hom :=
  ⟨uniformEquivalence_homotopic_mixedEquivalence hinj,
   uniformEquivalence_inv_homotopic_mixedEquivalence_inv hinj,
   uniformPath_homotopic_mixedPath hinj,
   uniformPath_inv_homotopic_mixedPath_inv hinj,
   uniform_homotopic_mixed_unit_eq_one hinj,
   (sourceLoop_homotopic_id hinj).1,
   (targetLoop_homotopic_id hinj).1,
   sides_bridge_homotopy_square hinj⟩

/-- `[FaithfulSMul k R]` specialization of `mm6_homotopy_unit_one_master`. -/
theorem mm6_faithfulSMul_master [FaithfulSMul k R] :
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      Movie.MM6.mixedEquivalence.hom ∧
    Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).inv
      Movie.MM6.mixedEquivalence.inv ∧
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).hom
      MovieMove.MM6.mixedPath.hom ∧
    Cx.Homotopic (MovieMove.MM6.uniformPath (P := P) (k := k)).inv
      MovieMove.MM6.mixedPath.inv ∧
    (∀ u : kˣ, Cx.Homotopic (Movie.MM6.uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) Movie.MM6.mixedEquivalence.hom) ↔ u = 1) ∧
    Cx.Homotopic (MovieMove.MM6.sourceLoop (P := P) (k := k)).hom (𝟙 _) ∧
    Cx.Homotopic (MovieMove.MM6.targetLoop (P := P) (k := k)).hom (𝟙 _) ∧
    Cx.Homotopic
      ((Movie.MM6.sourceIso (P := P) (k := k)).hom ≫
        (Movie.MM6.uniformSide (P := P) (k := k)).hom ≫
        (MovieMove.MM6.targetBridgeRecut (P := P) (k := k)).iso.hom)
      (Movie.MM6.mixedSide (P := P) (k := k)).hom :=
  mm6_homotopy_unit_one_master (FaithfulSMul.algebraMap_injective k R)

end MasterAssembly

end ExoticS4.Gl2.Tangle.Movie.MM6RecutUnitAssembly
