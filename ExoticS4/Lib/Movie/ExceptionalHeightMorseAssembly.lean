/-
Unified pure-library assembly for ambient Morse height realization, intrinsic framed Morse
readings, framed exceptional chart catalogues, signed model placement, MM6 grouped reference
words, MM7 physical critical-height / supported-shear / recut-cylinder realization, and
MM8/MM9/MM11 critical-height separation and Whitney minor avoidance
(GM.2/GM.3; C3/C5a; Paper F l.578–601, 698–713, 1272–1319; Bar–Natan Figs. 11–13).
-/
module

public import ExoticS4.Lib.Movie.MorseRealization
public import ExoticS4.Lib.Movie.DistinctHeightRealization
public import ExoticS4.Lib.Movie.IntrinsicMorseReading
public import ExoticS4.Lib.Movie.MorseCollisionMinors
public import ExoticS4.Lib.Movie.MorsePassageHeights
public import ExoticS4.Lib.Movie.FramedExceptionalCatalogue
public import ExoticS4.Lib.Movie.SignedModelPlacement
public import ExoticS4.Lib.Movie.MM6GroupedReference
public import ExoticS4.Lib.Movie.MM6PassageRegression
public import ExoticS4.Lib.Movie.MM7CriticalHeights
public import ExoticS4.Lib.Movie.MM7RecutRealizations
public import ExoticS4.Lib.Movie.MM7ReferenceReading
public import ExoticS4.Lib.Movie.ProjectionMM7SupportedShear
public import ExoticS4.Lib.Movie.MM8CompactHeights
public import ExoticS4.Lib.Movie.MM8HorizontalAvoidance
public import ExoticS4.Lib.Movie.MM8WhitneyMinor
public import ExoticS4.Lib.Movie.MM9HeightExclusion
public import ExoticS4.Lib.Movie.MM11CriticalHeights

/-!
# Exceptional Height & Ambient Morse Realization Assembly

This pure-library assembly unifies ambient Morse-height realization with exceptional movie-move
(`MM6–MM11`) critical-height separation toward GM.2/GM.3 (C3/C5a; Paper F l.578–601, 698–713,
1272–1319; Bar–Natan Figs. 11–13):

1. **Ambient Morse-height & framed distinct-height realization (`AmbientMorseHeightAtlas`)**:
   Unifies `MorseRealization`, `DistinctHeightRealization`, `IntrinsicMorseReading`,
   `MorseCollisionMinors`, and `MorsePassageHeights`, bundling relative ambient Morse bands,
   distinct-height cut-avoiding framed perturbations on compact punctured surfaces, intrinsic
   normal coordinates and framed graph placements on elementary Morse slabs, and moving-track
   height separation with independent minor diagnostics.

2. **Framed exceptional chart catalogue & signed model placement**:
   Wires `FramedExceptionalCatalogue`, `SignedModelPlacement`, `MM6GroupedReference`, and
   `MM6PassageRegression`, combining explicit ordered normal charts and simultaneous supported
   ambient motions across all fifteen exceptional model kinds, signed evaluator transport through
   chamber deformations to chain homotopies, and the complete MM6 sweep-chart crossing trichotomy
   and passage-test discrimination.

3. **Complete MM7 physical critical-height, supported-shear & recut-cylinder realization
   (`MM7PhysicalRealizationPackage`)**:
   Unifies `MM7CriticalHeights`, `ProjectionMM7SupportedShear`, `MM7ReferenceReading`, and
   `MM7RecutRealizations`, combining physical `(R1, R2)` height separation on horizontal branch
   charts, compactly supported lateral shears fixing all four complementary axes, fixed-collar
   T6 R1/R2/bottom closing geometry, and the four stationary product-cylinder recut realizations.

4. **Unified MM8/MM9/MM11 critical-height separation & Whitney minor avoidance
   (`HigherMoveHeightExclusionPackage`)**:
   Combines `MM8CompactHeights`, `MM8HorizontalAvoidance`, `MM8WhitneyMinor`,
   `MM9HeightExclusion`, and `MM11CriticalHeights`, chaining the Whitney minor tests and lateral
   tilt perturbations directly into `MM8HeightChart` linear height separation, uniform compact
   parameter-family gaps, MM9 cubic double-height cusp injectivity, and MM11 Cerf birth–death
   critical-value separation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalHeightMorseAssembly

open Set Filter Function CategoryTheory TauCeti MeasureTheory
open scoped Manifold ContDiff Topology NNReal

/-! ### Section 1: Ambient Morse-Height & Framed Distinct-Height Realization -/

section AmbientMorseHeight

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Compactly supported relative ambient Morse perturbation together with its finite regular
height bands on a compact boundaryless embedded manifold (Paper F l.587–598). -/
structure RelativeMorseBandsPackage [CompactSpace M]
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (height : V →L[ℝ] ℝ) (U : Set V) where
  /-- The ambient smooth diffeotopy realizing the Morse height perturbation. -/
  motion : Diffeotopy 𝓘(ℝ, V) ∞ V
  /-- Compact support of the ambient diffeotopy. -/
  support : Set V
  /-- Compactness of `support`. -/
  isCompact_support : IsCompact support
  /-- Pointwise fixity outside `support`. -/
  fixed_outside_support : ∀ t, ∀ x ∉ support, motion (t, x) = x
  /-- Pointwise fixity outside the open perturbation window `U`. -/
  fixed_outside_window : ∀ t, ∀ x ∉ U, motion (t, x) = x
  /-- The transported embedding remains a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => motion.final (e x))
  /-- Finite regular critical height bands for the transported height function. -/
  bands : HeightBands I (fun x => height (motion.final (e x)))

/-- Construct a `RelativeMorseBandsPackage` from a height that is already Morse on the protected
exterior `(e ⁻¹' U)ᶜ` (Paper F l.587–598). -/
theorem exists_relativeMorseBandsPackage [CompactSpace M] [T2Space M]
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (height : V →L[ℝ] ℝ) (v : V) (hv : height v = 1)
    {U : Set V} (hU : IsOpen U)
    (hfC : IsMorseOn I (fun x => height (e x)) (e ⁻¹' U)ᶜ) :
    Nonempty (RelativeMorseBandsPackage e height U) := by
  obtain ⟨Φ, K, hK, hout, hfix, hemb, ⟨hb⟩⟩ :=
    exists_relativeEmbeddedMorseHeightBands e he height v hv hU hfC
  exact ⟨⟨Φ, K, hK, hout, hfix, hemb, hb⟩⟩

omit [FiniteDimensional ℝ E] in
/-- On a compact boundaryless embedded manifold whose height is Morse with all critical points
inside `e ⁻¹' U`, an arbitrarily small compactly supported ambient motion produces finite regular
height bands, separates all critical values, and avoids any finite set of forbidden cut heights
(Paper F l.587–598, 698–713). -/
theorem exists_relativeEmbeddedDistinctHeightBands [CompactSpace M]
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (height : V →L[ℝ] ℝ) (v : V) (hv : height v = 1)
    (hm : IsMorse I (fun x => height (e x)))
    {U : Set V} (hU : IsOpen U)
    (hregular : criticalPoints I (fun x => height (e x)) ⊆ e ⁻¹' U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ pkg : RelativeMorseBandsPackage e height U,
      pkg.support ⊆ U ∧
      (∀ t y, ‖pkg.motion (t, y) - y‖ < ε) ∧
      IsMorse I (fun x => height (pkg.motion.final (e x))) ∧
      InjOn (fun x => height (pkg.motion.final (e x)))
        (criticalPoints I (fun x => height (pkg.motion.final (e x)))) ∧
      (∀ x ∈ criticalPoints I (fun x => height (pkg.motion.final (e x))),
        height (pkg.motion.final (e x)) ∉ cuts) := by
  have hmU : IsMorseOn I (fun x => height (e x)) univ := isMorseOn_univ.mpr hm
  have hregU : criticalPoints I (fun x => height (e x)) ∩ univ ⊆ e ⁻¹' U := by
    simpa only [inter_univ] using hregular
  obtain ⟨Φ, K, hK, hKU, hout, hfix, hsmall, hm', -, hinj, havoid⟩ :=
    exists_relativeEmbeddedDistinctHeights e he height v hv isCompact_univ hmU hU hregU hcuts ε hε
  have hmFinal : IsMorse I (fun x => height (Φ.final (e x))) := isMorseOn_univ.mp hm'
  obtain ⟨bands⟩ := nonempty_heightBands_of_isMorse hmFinal
  refine ⟨⟨Φ, K, hK, hout, hfix, isSmoothEmbedding_diffeomorph_comp he Φ.final, bands⟩,
    hKU, hsmall, hmFinal, ?_, ?_⟩
  · simpa only [inter_univ] using hinj
  · intro x hx
    exact havoid x ⟨hx, mem_univ x⟩

/-- Framed distinct-height ambient realization atlas on a compact punctured framed surface
`D : RegularContinuation S holes`, bundling the supported diffeotopy, framed surface transport,
Morse criticality, distinct critical heights, cut avoidance, and defining-equation transport
(Paper F l.587–598, 698–713). -/
structure AmbientMorseHeightAtlas {S : SurfaceData E4} {holes : Set E4}
    (D : RegularContinuation S holes) (height : E4 →L[ℝ] ℝ)
    (U : Set E4) (cuts : Set ℝ) (ε : ℝ≥0) where
  /-- The small compactly supported ambient diffeotopy in `E4`. -/
  motion : Diffeotopy (𝓡 4) ∞ E4
  /-- Compact support of `motion` contained in `U`. -/
  support : Set E4
  /-- Compactness of `support`. -/
  isCompact_support : IsCompact support
  /-- Support containment inside the open window `U`. -/
  support_subset : support ⊆ U
  /-- Pointwise fixity outside `support`. -/
  fixed_outside_support : ∀ t, ∀ y ∉ support, motion (t, y) = y
  /-- Pointwise fixity outside `U`. -/
  fixed_outside_window : ∀ t, ∀ y ∉ U, motion (t, y) = y
  /-- Uniform ambient displacement bound by `ε`. -/
  small_displacement : ∀ t y, ‖motion (t, y) - y‖ < ε
  /-- The transported surface with transported holes remains framed. -/
  framed : IsFramedSurface (S.map motion.final.toEquiv) (motion.final '' holes)
  /-- The transported height is Morse on the compact portion `D.portion`. -/
  morse : letI := D.chartedSpace
    IsMorseOn 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height (motion.final x.val)) D.portion
  /-- Finiteness of critical points on `D.portion`. -/
  finite_critical : letI := D.chartedSpace
    (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
      (fun x : D.sheet.carrier => height (motion.final x.val)) ∩ D.portion).Finite
  /-- Distinct critical points on `D.portion` attain distinct physical heights. -/
  distinct_heights : letI := D.chartedSpace
    InjOn (fun x : D.sheet.carrier => height (motion.final x.val))
      (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (motion.final x.val)) ∩ D.portion)
  /-- All critical heights on `D.portion` avoid the prescribed finite cut set `cuts`. -/
  avoids_cuts : letI := D.chartedSpace
    ∀ x ∈ criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
      (fun x : D.sheet.carrier => height (motion.final x.val)) ∩ D.portion,
      height (motion.final x.val) ∉ cuts
  /-- Exact pullback of the defining map along `motion.final`. -/
  transports_defining : ∀ x, (S.map motion.final.toEquiv).f (motion.final x) = S.f x
  /-- Defining map invariance outside the open perturbation window `U`. -/
  fixes_defining_outside : ∀ x ∉ U, (S.map motion.final.toEquiv).f x = S.f x

namespace AmbientMorseHeightAtlas

variable {S : SurfaceData E4} {holes : Set E4} {D : RegularContinuation S holes}
  {height : E4 →L[ℝ] ℝ} {U : Set E4} {cuts : Set ℝ} {ε : ℝ≥0}

/-- At the final time `t = 1`, the ambient motion fixes every point outside the open window `U`. -/
theorem final_fixed_outside_window (atlas : AmbientMorseHeightAtlas D height U cuts ε)
    {y : E4} (hy : y ∉ U) : atlas.motion.final y = y := by
  simpa only [Diffeotopy.final_apply] using atlas.fixed_outside_window 1 y hy

/-- Distinct critical points on `D.portion` have strictly unequal transported physical heights. -/
theorem critical_height_ne (atlas : AmbientMorseHeightAtlas D height U cuts ε) :
    letI := D.chartedSpace
    ∀ {x y : D.sheet.carrier},
      x ∈ criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun z : D.sheet.carrier => height (atlas.motion.final z.val)) ∩ D.portion →
      y ∈ criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun z : D.sheet.carrier => height (atlas.motion.final z.val)) ∩ D.portion →
      x ≠ y → height (atlas.motion.final x.val) ≠ height (atlas.motion.final y.val) := by
  let := D.chartedSpace
  intro x y hx hy hne heq
  exact hne (atlas.distinct_heights hx hy heq)

/-- The critical-value image on `D.portion` is finite and completely disjoint from `cuts`. -/
theorem critical_values_finite_and_disjoint
    (atlas : AmbientMorseHeightAtlas D height U cuts ε) :
    letI := D.chartedSpace
    let vals := (fun x : D.sheet.carrier => height (atlas.motion.final x.val)) ''
      (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
        (fun x : D.sheet.carrier => height (atlas.motion.final x.val)) ∩ D.portion)
    vals.Finite ∧ Disjoint vals cuts := by
  let := D.chartedSpace
  refine ⟨atlas.finite_critical.image _, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hcut
  exact atlas.avoids_cuts x hx hcut

end AmbientMorseHeightAtlas

/-- Construct an `AmbientMorseHeightAtlas` on any compact punctured framed carrier whose height is
Morse on `D.portion` with critical locus inside `U` (Paper F l.587–598, 698–713). -/
theorem exists_ambientMorseHeightAtlas
    {S : SurfaceData E4} {holes : Set E4} (D : RegularContinuation S holes)
    (hcompact : IsCompact S.carrier) (height : E4 →L[ℝ] ℝ)
    (v : E4) (hv : height v = 1) {U : Set E4} (hU : IsOpen U)
    (hm : letI := D.chartedSpace
      IsMorseOn 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height x.val) D.portion)
    (hregular : letI := D.chartedSpace
      criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height x.val) ∩ D.portion ⊆
        Subtype.val ⁻¹' U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) (ε : ℝ≥0) (hε : 0 < ε) :
    Nonempty (AmbientMorseHeightAtlas D height U cuts ε) := by
  let := D.chartedSpace
  obtain ⟨Φ, K, hK, hKU, hout, hfix, hsmall, hfr, hm', hfin, hinj, havoid, htrans, hfixf⟩ :=
    D.exists_relativeFramedDistinctHeights hcompact height v hv hU hm hregular hcuts ε hε
  exact ⟨⟨Φ, K, hK, hKU, hout, hfix, hsmall, hfr, hm', hfin, hinj, havoid, htrans, hfixf⟩⟩

/-- Combined intrinsic normal coordinates and framed Morse graph placement for an elementary Morse
slab inside a hole-free reading window `W` (Paper F l.583–598). -/
structure IntrinsicMorseReadingPackage {S : SurfaceData E4} {hole : Set E4}
    (C : RegularContinuation S hole) {Wspace : Type} [NormedAddCommGroup Wspace]
    [NormedSpace ℝ Wspace] (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel Wspace⟯ SlabSpace Wspace)
    {a b : ℝ} (D : letI := C.chartedSpace
      ElementaryMorseSlab 𝓘(ℝ, Fin 2 → ℝ) (fun p : C.sheet.carrier => (A p.val).1) a b)
    (W : Set (SlabSpace Wspace)) where
  /-- Intrinsic smooth normal chart around the slab's critical point. -/
  normalChart : OpenPartialHomeomorph (SlabSpace Wspace) (E2 × MorseModel.Domain)
  /-- The slab critical point lies in the source of `normalChart`. -/
  mem_normalChart : letI := C.chartedSpace; A D.point.val ∈ normalChart.source
  /-- The normal chart source lies inside the reading window `W`. -/
  normalChart_subset : normalChart.source ⊆ W
  /-- The normal chart centers the critical point at `(0, 0)`. -/
  normalChart_centered : letI := C.chartedSpace; normalChart (A D.point.val) = (0, 0)
  /-- Smoothness of `normalChart` on its source. -/
  normalChart_smooth : ContDiffOn ℝ ∞ normalChart normalChart.source
  /-- Smoothness of `normalChart.symm` on its target. -/
  normalChart_symm_smooth : ContDiffOn ℝ ∞ normalChart.symm normalChart.target
  /-- First coordinate agrees with the transported ordered defining map `S.f ∘ A.symm`. -/
  normalChart_defining : ∀ p ∈ normalChart.source, (normalChart p).1 = S.f (A.symm p)
  /-- Zero-fiber height is nondegenerate at `0`. -/
  zeroFiber_nondegenerate : IsNondegenerateCriticalPoint
    (fun v : MorseModel.Domain => (normalChart.symm (0, v)).1) 0
  /-- Zero-fiber Morse index equals the intrinsic manifold Morse index. -/
  zeroFiber_index : letI := C.chartedSpace
    morseIndex (fun v : MorseModel.Domain => (normalChart.symm (0, v)).1) 0 =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (fun p : C.sheet.carrier => (A p.val).1) D.point
  /-- Morse model kind (`cup`, `saddle`, or `cap`). -/
  kind : MorseModel.Kind
  /-- Framed graph placement preserving exact height, carrier, and ordered defining equation. -/
  placement : letI := C.chartedSpace
    MorseModel.FramedGraphPlacement kind (S.map A.toEquiv) (A D.point.val)
  /-- Model index matches the intrinsic manifold Morse index. -/
  kind_index : letI := C.chartedSpace
    kind.index =
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (fun p : C.sheet.carrier => (A p.val).1) D.point
  /-- Placement chart stays inside the reading window intersected with the slab height band. -/
  placement_subset : placement.chart.source ⊆ W ∩ Prod.fst ⁻¹' Ioo a b

/-- Construct an `IntrinsicMorseReadingPackage` for any elementary Morse slab in a hole-free open
reading window `W` (Paper F l.583–598). -/
theorem exists_intrinsicMorseReadingPackage {S : SurfaceData E4} {hole : Set E4}
    (C : RegularContinuation S hole) {Wspace : Type} [NormedAddCommGroup Wspace]
    [NormedSpace ℝ Wspace] (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel Wspace⟯ SlabSpace Wspace)
    {a b : ℝ} (D : letI := C.chartedSpace
      ElementaryMorseSlab 𝓘(ℝ, Fin 2 → ℝ) (fun p : C.sheet.carrier => (A p.val).1) a b)
    {W : Set (SlabSpace Wspace)} (hW : IsOpen W)
    (hxW : letI := C.chartedSpace; A D.point.val ∈ W)
    (hclear : ∀ p ∈ W, A.symm p ∉ hole) :
    Nonempty (IntrinsicMorseReadingPackage C A D W) := by
  let := C.chartedSpace
  obtain ⟨φ, hxφ, hsub, h0, hφ, hφi, hdef, hnd, hidx⟩ :=
    C.exists_intrinsicNormalCoordinates A D W hW hxW
  obtain ⟨kind, G, hkidx, hGsub⟩ :=
    C.exists_intrinsicFramedGraphPlacement A D W hW hxW hclear
  exact ⟨⟨φ, hxφ, hsub, h0, hφ, hφi, hdef, hnd, hidx, kind, G, hkidx, hGsub⟩⟩

/-- Moving branch/double track and Morse critical-point track at a constrained Morse passage
(`MM12–MM15`), certifying local uniqueness and noncentral height separation (Paper F l.599–601). -/
structure MorsePassageTracksPackage (B H : (ℝ × ℝ) × ℝ → ℝ) where
  /-- Solved vertical critical-point section `v = u (s, x)`. -/
  verticalSection : ℝ × ℝ → ℝ
  /-- Moving horizontal coordinate `x = a s` of the Morse critical point. -/
  morseTrack : ℝ → ℝ
  /-- Moving constrained site `(x, v) = q s` cutting out `B = vSlope H = 0`. -/
  constrainedTrack : ℝ → ℝ × ℝ
  /-- Central normalization of `morseTrack`. -/
  morseTrack_zero : morseTrack 0 = 0
  /-- Central normalization of `verticalSection`. -/
  verticalSection_zero : verticalSection 0 = 0
  /-- Central normalization of `constrainedTrack`. -/
  constrainedTrack_zero : constrainedTrack 0 = 0
  /-- Local equivalence for constrained sites near the origin. -/
  constrained_iff : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ),
    B z = 0 ∧ MorseCollision.vSlope H z = 0 ↔ (z.1.2, z.2) = constrainedTrack z.1.1
  /-- Local equivalence for source Morse critical points near the origin. -/
  morse_iff : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ),
    MorseCollision.xSlope H z = 0 ∧ MorseCollision.vSlope H z = 0 ↔
      z.1.2 = morseTrack z.1.1 ∧ z.2 = verticalSection z.1
  /-- Physical height coincidence forces central time `s = 0`. -/
  height_eq_imp_zero : ∀ᶠ s in 𝓝 (0 : ℝ),
    H ((s, (constrainedTrack s).1), (constrainedTrack s).2) =
      H ((s, morseTrack s), verticalSection (s, morseTrack s)) → s = 0

/-- At noncentral times in a punctured neighborhood of `0`, the constrained site and the moving
Morse critical point have strictly unequal physical heights. -/
theorem MorsePassageTracksPackage.eventually_height_ne {B H : (ℝ × ℝ) × ℝ → ℝ}
    (pkg : MorsePassageTracksPackage B H) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      H ((s, (pkg.constrainedTrack s).1), (pkg.constrainedTrack s).2) ≠
        H ((s, pkg.morseTrack s), pkg.verticalSection (s, pkg.morseTrack s)) :=
  ((eventually_nhdsWithin_of_eventually_nhds pkg.height_eq_imp_zero).and
    self_mem_nhdsWithin).mono fun _ ⟨himp, hne⟩ heq => hne (himp heq)

/-- Construct a `MorsePassageTracksPackage` from the fixed-time and spacetime rank tests on the
unsolved equations `(B, xSlope H, vSlope H)` (Paper F l.599–601). -/
theorem exists_morsePassageTracksPackage {B H : (ℝ × ℝ) × ℝ → ℝ}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0) (hHW : ContDiffOn ℝ ∞ H W)
    (hB : ContDiffAt ℝ ∞ B 0) (hb : B 0 = 0)
    (hx : MorseCollision.xSlope H 0 = 0) (hv : MorseCollision.vSlope H 0 = 0)
    (hpiv : iteratedDeriv 2 (fun v : ℝ => H (0, v)) 0 ≠ 0)
    (hdet : MorseCollision.minor H (0, 1) ≠ 0)
    (hfixed : Surjective (fderiv ℝ (fun w : ℝ × ℝ =>
      (B ((0, w.1), w.2), MorseCollision.vSlope H ((0, w.1), w.2))) 0))
    (hpass : Surjective (fderiv ℝ (fun z =>
      (B z, MorseCollision.xSlope H z, MorseCollision.vSlope H z)) 0)) :
    Nonempty (MorsePassageTracksPackage B H) := by
  obtain ⟨u, a, q, ha, hu, hq, hcon, hmor, hgap⟩ :=
    MorseCollision.exists_tracks_of_passage hW hHW hB hb hx hv hpiv hdet hfixed hpass
  exact ⟨⟨u, a, q, ha, hu, hq, hcon, hmor, hgap⟩⟩

/-- At any noncentral time `s ≠ 0`, the saddle critical height separates from the fixed Whitney
branch height if and only if the depth Hessian parameter `δ` is nonzero (Paper F l.599–601). -/
theorem saddle_height_separated_iff {δ s : ℝ} (hs : s ≠ 0) :
    MorseCollision.saddleHeight δ s (2 * δ * s) (-s) ≠
      MorseCollision.saddleHeight δ s 0 0 ↔ δ ≠ 0 := by
  have hgap := (MorseCollision.saddle_critical_gap δ s 0 0).2
  rw [← sub_ne_zero, hgap, mul_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero 2 hs⟩⟩

/-- Consolidated minor diagnostics for horizontal and height-critical branches (`MM7`, `MM12/13`):
resolved secant independence from Whitney derivative `δ`, centered 3×3 passage-rank factorization,
inward double-height Hessian identity, and saddle-branch crossing gap (Paper F l.587–601). -/
theorem morseCollision_minor_diagnostics (δ s t v : ℝ) (hδ : 0 ≤ δ) (hv : v ≠ 0)
    (a b c d e f g : ℝ) :
    (MorseCollision.branchLateral δ s t v = MorseCollision.branchLateral δ s t (-v) ↔
      t = (v ^ 2) ^ 2 - s * v ^ 2) ∧
    deriv (fun t' => deriv (MorseCollision.branchLateral δ 0 t') 0) 0 = δ ∧
    (Surjective (!![0, a, b; c, d, e; 0, f, g] : Matrix (Fin 3) (Fin 3) ℝ).mulVec ↔
      c ≠ 0 ∧ a * g - b * f ≠ 0) ∧
    (deriv (fun r : ℝ => r ^ 2) v = 0 ∧ deriv (MorseCollision.saddleHeight δ s t) v = 0 ↔
      t = 0 ∧ v = 0) ∧
    MorseCollision.saddleHeight δ s (2 * δ * s) (-s) -
      MorseCollision.saddleHeight δ s 0 0 = δ * s ^ 2 :=
  ⟨MorseCollision.branchLateral_secant hδ hv,
    MorseCollision.branchLateral_whitney δ,
    MorseCollision.centeredBranch_rank a b c d e f g,
    MorseCollision.saddle_branch_iff δ s t v,
    (MorseCollision.saddle_critical_gap δ s t v).2⟩

/-- Direct re-export of the inward double-height Hessian identity along a signed sheet velocity
at a Morse branch (Paper F l.599–601, `MM12/13`). -/
theorem morseCollision_inward_height {H : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {r : ℝ → ℝ}
    (hH : ContDiffAt ℝ 2 H (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0) (hr : ContDiffAt ℝ ∞ r 0)
    (hcrit : fderiv ℝ H (γ 0) = 0) (he : H ∘ γ =ᶠ[𝓝 0] fun v => r (v ^ 2)) :
    2 * deriv r 0 = fderiv ℝ (fderiv ℝ H) (γ 0) (deriv γ 0) (deriv γ 0) :=
  MorseCollision.inward_height_of_critical_branch hH hγ hr hcrit he

end AmbientMorseHeight

/-! ### Section 2: Framed Exceptional Chart Catalogue & Signed Model Placement -/

section FramedExceptionalAndMM6

/-- Bundled framed chart catalogue entry for an exceptional kind `k` and parameter `p`,
providing explicit `FramedSheet` realizations for every participating sheet (Paper F l.596–601). -/
structure FramedExceptionalChartPackage (k : ExceptionalKind)
    (p : ExceptionalModel.Parameters k) where
  /-- Explicit ordered normal-coordinate framed chart for every participating sheet. -/
  framed : ∀ i : Fin (ExceptionalModel.charts k p).count,
    ExceptionalModel.FramedSheet (fun s => (ExceptionalModel.charts k p).sheet s i)

/-- Canonical framed chart package for any of the fifteen exceptional model kinds and parameters
(Paper F l.596–601; Bar–Natan Figs. 11–13). -/
def framedExceptionalChartPackage (k : ExceptionalKind) (p : ExceptionalModel.Parameters k) :
    FramedExceptionalChartPackage k p :=
  ⟨ExceptionalModel.Charts.framed k p⟩

/-- Every sheet in the exceptional model catalogue cuts out its exact lifted range via its
ordered normal defining map with everywhere surjective differential (Paper F l.596–601). -/
theorem framedExceptional_normal_regularity (k : ExceptionalKind)
    (p : ExceptionalModel.Parameters k) (i : Fin (ExceptionalModel.charts k p).count)
    (s : ℝ) (z : FlagAmbientSpace) :
    let M := ExceptionalModel.Charts.framed k p i
    ContDiff ℝ ∞ (M.normal s) ∧
    Surjective (fderiv ℝ (M.normal s) z) ∧
    (M.normal s z = 0 ↔ z ∈ range ((ExceptionalModel.charts k p).sheet s i)) :=
  let M := ExceptionalModel.Charts.framed k p i
  ⟨M.smooth_normal s, M.surjective_fderiv_normal s z, M.normal_eq_zero_iff s z⟩

/-- Any individual sheet of any exceptional model admits a compactly supported ambient motion
pulling back its full ordered defining map on a prescribed compact core `A` (Paper F l.596–601). -/
theorem framedExceptional_supportedMotion (k : ExceptionalKind)
    (p : ExceptionalModel.Parameters k) (i : Fin (ExceptionalModel.charts k p).count)
    {A U : Set FlagAmbientSpace} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ∩ tsupport (ExceptionalModel.Charts.framed k p i).displacement ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) z, z ∈ A →
          (ExceptionalModel.Charts.framed k p i).normal
              ((unitInterval.smoothTransition t : ℝ) * s) (Ψ (t, z)) =
            (ExceptionalModel.Charts.framed k p i).normal 0 z :=
  (ExceptionalModel.Charts.framed k p i).exists_supportedMotion hA hU hAU

/-- Simultaneous compactly supported ambient realization across ALL participating sheets of any
exceptional model `k` with parameters `p`, given disjoint open lift neighborhoods `U i` containing
compact chart cores `A i` (Paper F l.596–601; applies including to distant exchanges). -/
theorem framedExceptional_simultaneousMotion (k : ExceptionalKind)
    (p : ExceptionalModel.Parameters k)
    {A U : Fin (ExceptionalModel.charts k p).count → Set FlagAmbientSpace}
    (hA : ∀ i, IsCompact (A i)) (hU : ∀ i, IsOpen (U i))
    (hAU : ∀ i, A i ⊆ U i) (hsep : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ ⋃ i, U i → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) i z, z ∈ A i →
          (ExceptionalModel.Charts.framed k p i).normal
              ((unitInterval.smoothTransition t : ℝ) * s) (Ψ (t, z)) =
            (ExceptionalModel.Charts.framed k p i).normal 0 z :=
  ExceptionalModel.FramedSheet.exists_simultaneousSupportedMotion
    (ExceptionalModel.Charts.framed k p) hA hU hAU hsep

/-- Complete signed placement package for an exceptional chart `chart : FlagModelChart catalogue q`,
unifying boundary readings, chamber deformation tracks, recut-cylinder homotopy invariance,
and endpoint reference calibration (Paper F l.596–601, 1272–1302; Bar–Natan Figs. 11–13). -/
structure SignedModelPlacementPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {family : FlagFamily M}
    {catalogue : FlagModelCatalogue} {point : ExceptionalPoint family}
    {A : Type*} [Category A] [Preadditive A] {K L U V : Gl2.Tangle.Cx A}
    {Presentation : Type*} {recut : Presentation → Presentation → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    (chart : FlagModelChart catalogue point) (eval : Presentation → (K ⟶ L))
    (source : K ≅ U) (target : L ≅ V) (f g : U ⟶ V) where
  /-- Boundary reading across the model family selected by `chart.variant`. -/
  boundary : ExceptionalModel.BoundaryReading (catalogue.family chart.variant) recut reads
  /-- Actual pair of boundary movie presentations read at the two sides of `chart`. -/
  pair : Presentation × Presentation
  /-- Chamber deformation reading connecting `pair` to the parameterized model boundary. -/
  track : ExceptionalModel.ChamberReading chart.deformation recut reads pair
    (boundary.sides chart.parameter)
  /-- Every elementary recut induces a chain homotopy on evaluated morphisms. -/
  cylinder : ∀ x y, recut x y → Gl2.Tangle.Cx.Homotopic (eval x) (eval y)
  /-- Signed calibration of the model family's reference pair in the endpoint chart. -/
  calibrated :
    let ref := boundary.sides (catalogue.family chart.variant).reference
    Gl2.Tangle.Movie.SignedEvaluatorComparison source target (eval ref.1) (eval ref.2)
      f g Gl2.Tangle.Cx.Homotopic

namespace SignedModelPlacementPackage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {family : FlagFamily M} {catalogue : FlagModelCatalogue} {point : ExceptionalPoint family}
  {A : Type*} [Category A] [Preadditive A] {K L U V : Gl2.Tangle.Cx A}
  {Presentation : Type*} {recut : Presentation → Presentation → Prop}
  {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
  {chart : FlagModelChart catalogue point} {eval : Presentation → (K ⟶ L)}
  {source : K ≅ U} {target : L ≅ V} {f g : U ⟶ V}

/-- Transport both signed reference calibrations to the placed boundary readings of `chart`
(Paper F l.596–601, 1272–1302). -/
theorem comparison
    (pkg : SignedModelPlacementPackage (recut := recut) (reads := reads)
      chart eval source target f g) :
    Gl2.Tangle.Movie.SignedEvaluatorComparison source target
      (eval pkg.pair.1) (eval pkg.pair.2) f g Gl2.Tangle.Cx.Homotopic :=
  chart.signed_comparison pkg.boundary pkg.pair pkg.track eval pkg.cylinder
    source target f g pkg.calibrated

/-- If the calibrated reference maps `f` and `g` are chain homotopic in the endpoint chart,
then the actual placed boundary evaluations `eval pkg.pair.1` and `eval pkg.pair.2` are chain
homotopic (Paper F l.596–601, 1272–1302). -/
theorem homotopic_of_ref_homotopic
    (pkg : SignedModelPlacementPackage (recut := recut) (reads := reads)
      chart eval source target f g)
    (href : Gl2.Tangle.Cx.Homotopic f g) :
    Gl2.Tangle.Cx.Homotopic (eval pkg.pair.1) (eval pkg.pair.2) :=
  pkg.comparison.homotopic href

end SignedModelPlacementPackage

/-- The orientation-preserving MM6 sweep linear equivalence `(planarChart, planarChartInv)`
(Paper F l.599–601; ETW l.1900–1924). -/
def mm6SweepLinearEquiv : ExceptionalQuadruple.Plane ≃ₗ[ℝ] ExceptionalQuadruple.Plane where
  toFun := ExceptionalTriple.MM6Reference.planarChart
  invFun := ExceptionalTriple.MM6Reference.planarChartInv
  left_inv := ExceptionalTriple.MM6Reference.planarChart_inverse.1
  right_inv := ExceptionalTriple.MM6Reference.planarChart_inverse.2
  map_add' p q := Prod.ext
    (by dsimp [ExceptionalTriple.MM6Reference.planarChart]; ring)
    (by dsimp [ExceptionalTriple.MM6Reference.planarChart]; ring)
  map_smul' c p := Prod.ext
    (by dsimp [ExceptionalTriple.MM6Reference.planarChart]; ring)
    (by dsimp [ExceptionalTriple.MM6Reference.planarChart]; ring)

/-- The MM6 sweep linear equivalence preserves planar orientation determinants. -/
theorem mm6SweepLinearEquiv_det (u v : ExceptionalQuadruple.Plane) :
    ExceptionalQuadruple.planarDet (mm6SweepLinearEquiv u) (mm6SweepLinearEquiv v) =
      ExceptionalQuadruple.planarDet u v :=
  ExceptionalTriple.MM6Reference.planarChart_det u v

/-- Complete MM6 crossing-order trichotomy across the three regular chambers (`s < -d`, `|s| < d`,
`d < s`) and both triple-incidence walls (`s = ±d`), matched with the crossing signs and grouped
reference braid words (Paper F l.599–601; ETW l.1900–1924). -/
theorem mm6_crossing_ordering_trichotomy (s d : ℝ) (hs : -(1 / 4 : ℝ) < s)
    (hd : 0 < d) (hd' : d < 1 / 4) :
    let lvl := ExceptionalTriple.MM6Reference.level
    (s < -d → lvl s d .ac < lvl s d .bc ∧ lvl s d .bc < lvl s d .abLeft ∧
      lvl s d .abLeft < lvl s d .abRight) ∧
    (|s| < d → lvl s d .abLeft < lvl s d .bc ∧ lvl s d .bc < lvl s d .ac ∧
      lvl s d .ac < lvl s d .abRight) ∧
    (d < s → lvl s d .abLeft < lvl s d .abRight ∧ lvl s d .abRight < lvl s d .ac ∧
      lvl s d .ac < lvl s d .bc) ∧
    (lvl (-d) d .abLeft = lvl (-d) d .ac ∧ lvl (-d) d .bc = lvl (-d) d .ac ∧
      lvl (-d) d .ac < lvl (-d) d .abRight) ∧
    (lvl d d .abRight = lvl d d .ac ∧ lvl d d .bc = lvl d d .ac ∧
      lvl d d .abLeft < lvl d d .ac) ∧
    (∀ c : ExceptionalTriple.MM6Reference.Crossing,
      c.positive = true ↔ 0 < ExceptionalTriple.MM6Reference.crossingDet s d c) ∧
    (ExceptionalTriple.MM6Reference.read ![1, 0, 2] [.abLeft, .bc, .ac, .abRight] =
        some [(true, true), (false, false), (true, false), (false, false)] ∧
      ExceptionalTriple.MM6Reference.read ![1, 0, 2] [.ac, .bc, .abLeft, .abRight] =
        some [(false, false), (true, false), (false, true), (false, false)] ∧
      ExceptionalTriple.MM6Reference.read ![1, 0, 2] [.abLeft, .abRight, .ac, .bc] =
        some [(true, true), (true, false), (false, false), (true, false)] ∧
      ExceptionalTriple.MM6Reference.read ![1, 0, 2] [.ac, .bc] =
        some [(false, false), (true, false)]) :=
  ⟨fun h => ExceptionalTriple.MM6Reference.order_left s d hs hd h,
    fun h => ExceptionalTriple.MM6Reference.order_inside s d hd' h,
    fun h => ExceptionalTriple.MM6Reference.order_right s d hd h,
    ExceptionalTriple.MM6Reference.left_triple_levels d hd,
    ExceptionalTriple.MM6Reference.right_triple_levels d hd,
    ExceptionalTriple.MM6Reference.positive_iff_det s d hd,
    ExceptionalTriple.MM6Reference.reference_words⟩

/-- Unified MM6 sheet-intersection, monotonicity, tangent, and starting-cut summary on the
negative level `t = -d²` (Paper F l.599–601; ETW l.1900–1924). -/
theorem mm6_reference_geometry_summary (s d : ℝ) (hs : -(1 / 4 : ℝ) < s)
    (hd : 0 < d) (hd' : d < 1 / 4) :
    StrictMonoOn
      (fun x : ℝ =>
        (ExceptionalTriple.MM6Reference.planarChart
          (ExceptionalTriple.atTangency s 1 (x, -(d ^ 2))).1.1).2)
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
    StrictMono
      (fun x : ℝ =>
        (ExceptionalTriple.MM6Reference.planarChart
          (ExceptionalTriple.atTangency s 0 (x, -(d ^ 2))).1.1).2) ∧
    StrictMono
      (fun x : ℝ =>
        (ExceptionalTriple.MM6Reference.planarChart
          (ExceptionalTriple.atTangency s 2 (x, -(d ^ 2))).1.1).2) ∧
    (∀ e : ExceptionalTriple.MM6Reference.Crossing,
      ExceptionalTriple.MM6Reference.level s d e =
        (ExceptionalTriple.MM6Reference.planarChart (match e with
          | .abLeft => (ExceptionalTriple.atTangency s 0 (-d, -(d ^ 2))).1.1
          | .abRight => (ExceptionalTriple.atTangency s 0 (d, -(d ^ 2))).1.1
          | .ac => (ExceptionalTriple.atTangency s 0 (s, -(d ^ 2))).1.1
          | .bc => (ExceptionalTriple.atTangency s 1 (s, -(d ^ 2))).1.1)).2) ∧
    (∀ x y : ℝ,
      ((ExceptionalTriple.atTangency s 0 (x, -(d ^ 2))).1.1 =
          (ExceptionalTriple.atTangency s 1 (y, -(d ^ 2))).1.1 ↔
        x = y ∧ (x = -d ∨ x = d)) ∧
      ((ExceptionalTriple.atTangency s 0 (x, -(d ^ 2))).1.1 =
          (ExceptionalTriple.atTangency s 2 (y, -(d ^ 2))).1.1 ↔
        x = s ∧ y = 0) ∧
      ((ExceptionalTriple.atTangency s 1 (x, -(d ^ 2))).1.1 =
          (ExceptionalTriple.atTangency s 2 (y, -(d ^ 2))).1.1 ↔
        x = s ∧ y = s ^ 2 - d ^ 2)) ∧
    (let p := (ExceptionalTriple.atTangency s 1 (-(1 / 2), -(d ^ 2))).1.1
      let l := (ExceptionalTriple.MM6Reference.planarChart p).2
      let a := (ExceptionalTriple.atTangency s 0 (l, -(d ^ 2))).1.1
      let c := (ExceptionalTriple.atTangency s 2 (4 * (l - s), -(d ^ 2))).1.1
      (ExceptionalTriple.MM6Reference.planarChart a).2 = l ∧
        (ExceptionalTriple.MM6Reference.planarChart c).2 = l ∧
        (ExceptionalTriple.MM6Reference.planarChart p).1 <
          (ExceptionalTriple.MM6Reference.planarChart a).1 ∧
        (ExceptionalTriple.MM6Reference.planarChart a).1 <
          (ExceptionalTriple.MM6Reference.planarChart c).1) :=
  ⟨ExceptionalTriple.MM6Reference.parabola_sweep_mono s d,
    (ExceptionalTriple.MM6Reference.line_sweep_mono s d).1,
    (ExceptionalTriple.MM6Reference.line_sweep_mono s d).2,
    ExceptionalTriple.MM6Reference.level_is_chart s d,
    fun x y => ⟨ExceptionalTriple.MM6Reference.ab_intersects_iff s d x y,
      ExceptionalTriple.MM6Reference.ac_intersects_iff s d x y,
      ExceptionalTriple.MM6Reference.bc_intersects_iff s d x y⟩,
    ExceptionalTriple.MM6Reference.starting_cut s d hs hd hd'⟩

/-- Passage-test discrimination at MM6: the shared double height `fun z => -z.2 ^ 2` is Morse,
the moving third strand (`id`) satisfies `CrossesDoubleExtremum`, whereas the frozen strand
(`fun _ => 0`) fails `CrossesDoubleExtremum` despite passing all persistent concurrency and
tangency checks (Paper F l.578–601). -/
theorem mm6_passage_discrimination :
    FlagConfiguration.IsMorseDoubleHeight (fun z => -z.2 ^ 2) ∧
    FlagConfiguration.CrossesDoubleExtremum (fun z => -z.2 ^ 2) id ∧
    ¬FlagConfiguration.CrossesDoubleExtremum (fun z => -z.2 ^ 2) (fun _ => 0) ∧
    (∀ s : ℝ, ExceptionalTriple.Concurrent (fun _ => ExceptionalTriple.atTangency 0) s 0 (0, 0)) :=
  ⟨ExceptionalTriple.frozen_atTangency.2.2.1,
    ExceptionalTriple.moving_atTangency_passage,
    ExceptionalTriple.frozen_atTangency.2.2.2,
    ExceptionalTriple.frozen_atTangency.1⟩

end FramedExceptionalAndMM6

/-! ### Section 3: Complete MM7 Critical-Height, Supported-Shear & Recut-Cylinder Realization -/

section MM7Realization

/-- Physical `(R1, R2)` critical-height separation data on a horizontal `FlagBranchChart`
(Paper F l.599–601, `MM7`). -/
structure MM7PhysicalHeightGapPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {A : FlagFamily M} {s₀ : ℝ} {p : M}
    (b : FlagBranchChart A s₀ p) where
  /-- Time-normalized reparametrization `u (s, ξ)` of the resolved double. -/
  timeParam : ℝ × ℝ → ℝ
  /-- Squared-separation track `ξ = a s` of the moving R2 event. -/
  separationTrack : ℝ → ℝ
  /-- Central normalization `a 0 = 0`. -/
  separationTrack_zero : separationTrack 0 = 0
  /-- Nonzero crossing speed through the branch boundary `deriv a 0 ≠ 0`. -/
  deriv_separationTrack_ne_zero : deriv separationTrack 0 ≠ 0
  /-- Unique critical fiber characterization near the origin. -/
  critical_iff : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
    deriv (fun x => b.reduced.height (timeParam (z.1, x), x)) z.2 = 0 ↔
      z.2 = separationTrack z.1
  /-- On the physical side `0 < a s`, the R1 boundary point and R2 interior pair share elapsed
  time `s₀ + s` and attain strictly unequal physical movie heights. -/
  physical_gap : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < separationTrack s →
    let l := (timeParam (s, 0), (0 : ℝ))
    let r := (timeParam (s, separationTrack s), √(separationTrack s))
    b.signed.time l = s₀ + s ∧ b.signed.time r = s₀ + s ∧
    (b.signed.chart l).val.2 0 = (b.signed.chart l).val.2 1 ∧
    (b.signed.chart r).val.2 0 ≠ (b.signed.chart r).val.2 1 ∧
    b.signed.height A 0 l ≠ b.signed.height A 0 r

/-- Construct an `MM7PhysicalHeightGapPackage` for any horizontal `FlagBranchChart`
(Paper F l.599–601). -/
theorem exists_mm7PhysicalHeightGapPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {A : FlagFamily M} {s₀ : ℝ} {p : M}
    (b : FlagBranchChart A s₀ p) (h : b.reduced.IsHorizontal) :
    Nonempty (MM7PhysicalHeightGapPackage b) := by
  obtain ⟨u, a, ha, hda, hcrit, hgap⟩ := b.exists_signed_height_gap h
  exact ⟨⟨u, a, ha, hda, hcrit, hgap⟩⟩

/-- Because `separationTrack 0 = 0` and `deriv separationTrack 0 ≠ 0`, the physical side
`0 < separationTrack s` occurs on one complete punctured half-neighborhood of `0`
(specifically whenever `0 < deriv separationTrack 0 * s`). -/
theorem MM7PhysicalHeightGapPackage.eventually_physical_side_iff {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] {A : FlagFamily M}
    {s₀ : ℝ} {p : M} {b : FlagBranchChart A s₀ p} (pkg : MM7PhysicalHeightGapPackage b) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      0 < pkg.separationTrack s ↔ 0 < deriv pkg.separationTrack 0 * s := by
  have hd : HasDerivAt pkg.separationTrack (deriv pkg.separationTrack 0) 0 :=
    (differentiableAt_of_deriv_ne_zero pkg.deriv_separationTrack_ne_zero).hasDerivAt
  have hlim : Tendsto (fun s => pkg.separationTrack s / s) (𝓝[≠] 0)
      (𝓝 (deriv pkg.separationTrack 0)) := by
    simpa [slope_def_field, pkg.separationTrack_zero] using
      (show Tendsto (fun s => slope pkg.separationTrack 0 s) _ _ from hd.tendsto_slope)
  have hpos := (hlim.mul_const (deriv pkg.separationTrack 0)).eventually_const_lt
    (mul_self_pos.mpr pkg.deriv_separationTrack_ne_zero)
  refine (hpos.and self_mem_nhdsWithin).mono fun s ⟨h, hs⟩ => ?_
  have heq : pkg.separationTrack s / s * deriv pkg.separationTrack 0 * s ^ 2 =
      pkg.separationTrack s * (deriv pkg.separationTrack 0 * s) := by
    field_simp
  have hprod : 0 < pkg.separationTrack s * (deriv pkg.separationTrack 0 * s) :=
    heq ▸ mul_pos h (sq_pos_of_ne_zero hs)
  exact (mul_pos_iff.mp hprod).elim
    (fun ⟨h1, h2⟩ => iff_of_true h1 h2)
    (fun ⟨h1, h2⟩ => iff_of_false h1.not_gt h2.not_gt)

/-- Compactly supported framed lateral-shear package on an MM7 split chart, fixing all four
complementary coordinates (`outer time, movie height, second planar coordinate, depth`) globally
and transporting the ordered normal equation on a central germ (Paper F l.596–601). -/
structure MM7SupportedShearPackage
    (A B : ProjectionBranch.MM7.SplitGraph.Base → ℝ) (h : ℝ × ℝ → ℝ)
    (U : Set (ProjectionBranch.MM7.SplitGraph.Axes × ℝ)) where
  /-- Compactly supported ambient diffeotopy realizing the lateral shear. -/
  motion : Diffeotopy 𝓘(ℝ, ProjectionBranch.MM7.SplitGraph.Axes × ℝ) ∞
    (ProjectionBranch.MM7.SplitGraph.Axes × ℝ)
  /-- Compact support contained in `U`. -/
  support : Set (ProjectionBranch.MM7.SplitGraph.Axes × ℝ)
  /-- Compactness of `support`. -/
  isCompact_support : IsCompact support
  /-- Support containment inside `U`. -/
  support_subset : support ⊆ U
  /-- Pointwise fixity outside `support`. -/
  fixed_outside_support : ∀ t z, z ∉ support → motion (t, z) = z
  /-- Global preservation of all four fixed axes. -/
  fixed_axes : ∀ t z, (motion (t, z)).1 = z.1
  /-- Germ agreement with the split-graph shear path and exact normal transport at `t = 1`. -/
  germ_shear_and_normal : ∀ᶠ z in 𝓝 0,
    (∀ t : unitInterval,
      ProjectionBranch.MM7.SplitGraph.ambient (motion (t, z)) =
        ProjectionBranch.MM7.SplitGraph.shear (unitInterval.smoothTransition t) A B h
          z.1.1.1 (ProjectionBranch.MM7.SplitGraph.ambient z)) ∧
    ProjectionBranch.HeightGraph.normal (fun p => h (p.1, p.2 ^ 2)) z.1.1.1
        (ProjectionBranch.MM7.SplitGraph.ambient (motion.final z)) =
      ProjectionBranch.MM7.SplitGraph.normal A B z.1.1.1
        (ProjectionBranch.MM7.SplitGraph.ambient z)

/-- Construct an `MM7SupportedShearPackage` for any smooth centered split-graph comparison
(Paper F l.596–601). -/
theorem exists_mm7SupportedShearPackage
    {A B : ProjectionBranch.MM7.SplitGraph.Base → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0) {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {U : Set (ProjectionBranch.MM7.SplitGraph.Axes × ℝ)} (hU : U ∈ 𝓝 0) :
    Nonempty (MM7SupportedShearPackage A B h U) := by
  obtain ⟨Φ, K, hc, hKU, hfix, haxes, hgerm⟩ :=
    ProjectionBranch.MM7.SplitGraph.exists_supported_framed_shear hA hB hA0 hh hU
  exact ⟨⟨Φ, K, hc, hKU, hfix, haxes, hgerm⟩⟩

/-- At `t = 1`, the supported MM7 shear fixes all four complementary axes globally and is the
identity outside `pkg.support`. -/
theorem MM7SupportedShearPackage.final_properties
    {A B : ProjectionBranch.MM7.SplitGraph.Base → ℝ} {h : ℝ × ℝ → ℝ}
    {U : Set (ProjectionBranch.MM7.SplitGraph.Axes × ℝ)}
    (pkg : MM7SupportedShearPackage A B h U) (z : ProjectionBranch.MM7.SplitGraph.Axes × ℝ) :
    (pkg.motion.final z).1 = z.1 ∧ (z ∉ pkg.support → pkg.motion.final z = z) :=
  ⟨by simpa only [Diffeotopy.final_apply] using pkg.fixed_axes 1 z,
    fun hz => by simpa only [Diffeotopy.final_apply] using pkg.fixed_outside_support 1 z hz⟩

/-- Complete stationary MM7 product-cylinder recut realization package at reference framing `ref`,
bundling all four recut realizations (`e0`, `e1`, `e2`, `e3`) and all six framing transports along
`ReferenceWord.moving` (Paper F l.582–601, 1272–1283). -/
structure MM7RecutCylinderPackage {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (ref : ℤ) where
  /-- Stationary `e0` realization at offsets `(0, 0)`. -/
  startRecut : RecutRealization
    (MM7Endpoints.ProductCylinder.templates (P := P) (k := k))
    (MM7Endpoints.Presentation.initial.decorated ref)
    (MM7Endpoints.Presentation.initial.decorated ref)
    0 0 (Gl2.Tangle.MovieTool.CubeRecut.identity
      Gl2.Tangle.ReidemeisterDiagram.positiveStrand.complex)
    MM7Endpoints.ProductCylinder.evalStart
  /-- Stationary `e1` realization at offsets `(0, 1)`. -/
  firstRecut : RecutRealization
    (MM7Endpoints.ProductCylinder.templates (P := P) (k := k))
    (MM7Endpoints.Presentation.firstCurl.decorated ref)
    (MM7Endpoints.Presentation.secondSource.decorated ref)
    0 1 Gl2.Tangle.MovieTool.MM7Recut.e1
    MM7Endpoints.ProductCylinder.evalFirst
  /-- Stationary `e2` realization at offsets `(0, 0)`. -/
  bigonRecut : RecutRealization
    (MM7Endpoints.ProductCylinder.templates (P := P) (k := k))
    (MM7Endpoints.Presentation.secondTarget.decorated ref)
    (MM7Endpoints.Presentation.bigon.decorated ref)
    0 0 Gl2.Tangle.MovieTool.MM7Recut.e2
    MM7Endpoints.ProductCylinder.evalBigon
  /-- Stationary `e3` realization at offsets `(1, 0)`. -/
  endRecut : RecutRealization
    (MM7Endpoints.ProductCylinder.templates (P := P) (k := k))
    (MM7Endpoints.Presentation.finalMatching.decorated ref)
    (MM7Endpoints.Presentation.initial.decorated ref)
    1 0 (MM7Endpoints.ProductCylinder.across Gl2.Tangle.MovieTool.MM7Recut.final_complex)
    MM7Endpoints.ProductCylinder.evalEnd
  /-- Positive curl framing transport for step 1 of `ReferenceWord.moving`. -/
  positiveCurlFraming :
    MM7Endpoints.ReferenceClip.positiveCurl.Framing (P := P) (k := k) ref
  /-- Negative curl framing transport for step 3 of `ReferenceWord.moving`. -/
  negativeCurlFraming :
    MM7Endpoints.ReferenceClip.negativeCurl.Framing (P := P) (k := k) ref
  /-- Bigon removal framing transport for step 5 of `ReferenceWord.moving`. -/
  removeBigonFraming :
    MM7Endpoints.ReferenceClip.removeBigon.Framing (P := P) (k := k) ref
  /-- Recut framing transport for every stationary recut `r`. -/
  recutFraming : ∀ r : MM7Endpoints.Recut,
    (MM7Endpoints.ReferenceClip.recut r).Framing (P := P) (k := k) ref

/-- Canonical `MM7RecutCylinderPackage` assembling all four stationary product-cylinder recuts
and all framing transports along `ReferenceWord.moving` (Paper F l.582–601, 1272–1283). -/
def mm7RecutCylinderPackage {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (ref : ℤ) :
    MM7RecutCylinderPackage P k ref where
  startRecut := MM7Endpoints.ProductCylinder.startRealization ref
  firstRecut := MM7Endpoints.ProductCylinder.firstRealization ref
  bigonRecut := MM7Endpoints.ProductCylinder.bigonRealization ref
  endRecut := MM7Endpoints.ProductCylinder.endRealization ref
  positiveCurlFraming := MM7Endpoints.ReferenceClip.framing ref .positiveCurl
  negativeCurlFraming := MM7Endpoints.ReferenceClip.framing ref .negativeCurl
  removeBigonFraming := MM7Endpoints.ReferenceClip.framing ref .removeBigon
  recutFraming r := MM7Endpoints.ReferenceClip.framing ref (.recut r)

/-- Uniform quantum-offset invariance and depth-carry identity across the MM7 recut cylinder
templates (Paper F l.582–601, 1272–1283). -/
theorem mm7_recut_cylinder_invariants {R : Type} [CommRing R] {P : Gl2.Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {C : Type} {K L : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k C)}
    (r : Gl2.Tangle.MovieTool.CubeRecut K L) (n : ℤ)
    {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (g : AdditionalTemplate
      (MM7Endpoints.ProductCylinder.templates (P := P) (k := k)) B .planarIsotopy D E)
    (scene : MM7Endpoints.Scene) :
    MM7Endpoints.ProductCylinder.carry g scene = id ∧
    (Gl2.Tangle.FoamCat.shiftCx n).map r.iso.hom = (r.offset n).iso.hom ∧
    K = (Gl2.Tangle.FoamCat.shiftCx 0).obj K :=
  ⟨MM7Endpoints.ProductCylinder.carry_eq g scene,
    MM7Endpoints.ProductCylinder.offset_hom r n,
    MM7Endpoints.ProductCylinder.zero_offset K⟩

/-- Complete T6 fixed-collar reference geometry for MM7: active-core identification, R1/R2 chart
and normal-gauge transports, stationary recut equality, outer-crossing exclusion, and mirrored
bottom closing comparison (Paper F l.589–601; Bar–Natan Fig. 12 l.1298–1319). -/
theorem mm7_reference_reading_geometry
    (s r ε t u : ℝ) (hs : |s| ≤ 1 / 4) (hr : |r| ≤ 1 / 4) (ht : |t| ≤ 1 / 4)
    (he : ε ^ 2 = 1) (hscale : 0 < ε * (u ^ 2 - s)) (hu : 0 < u) (hcore : u ^ 2 ≤ 1)
    (z : ProjectionBranch.HeightGraph.Ambient) :
    MM7Endpoints.referenceLift (s, t) u =
      ProjectionBranch.HeightGraph.lift ProjectionBranch.MM7.relativeHeight s (t, u) ∧
    MM7Endpoints.r1Chart s ε he (MM7Endpoints.referenceLift (s, t) u) =
      ProjectionBranch.HeightGraph.lift (MM7Endpoints.r1Height ε) 0
        (t, Real.sqrt (ε * (u ^ 2 - s)) * u) ∧
    MM7Endpoints.r2Chart s (MM7Endpoints.referenceLift (s, t) (-u)) =
      (ExceptionalModel.ordinary .r2).sheet 0 (0 : Fin 2) (t + s ^ 2 / 4, u ^ 2 - s / 2) ∧
    MM7Endpoints.r2Chart s (MM7Endpoints.referenceLift (s, t) u) =
      (ExceptionalModel.ordinary .r2).sheet 0 (1 : Fin 2) (t + s ^ 2 / 4, u ^ 2 - s / 2) ∧
    (∀ rec : MM7Endpoints.Recut,
      MM7Endpoints.referenceLift rec.source.scene.level u =
        MM7Endpoints.referenceLift rec.target.scene.level u ∧
      T6.normal rec.source.scene.level z = T6.normal rec.target.scene.level z) ∧
    (∀ {v w : ℝ}, 1 ≤ v ^ 2 →
      (T6.horizontal (s, t) v, v ^ 2) = (T6.horizontal (s, t) w, w ^ 2) → v = w) ∧
    Function.Injective (MM7Endpoints.ReferenceBottom.mirrored s) ∧
    MM7Endpoints.ReferenceBottom.chart s r hs hr
        (MM7Endpoints.ReferenceBottom.mirrored s u) =
      MM7Endpoints.ReferenceBottom.mirrored r u ∧
    T6.shear (s, -1 / 16) (r, -1 / 16) (MM7Endpoints.referenceLift (s, -1 / 16) u) =
      MM7Endpoints.referenceLift (r, -1 / 16) u ∧
    T6.normal (r, -1 / 16) (T6.shear (s, -1 / 16) (r, -1 / 16) z) =
      T6.normal (s, -1 / 16) z ∧
    (∀ p : ℝ × ℝ, 2 ≤ p.2 → MM7Endpoints.ReferenceBottom.chart s r hs hr p = p) := by
  have hR2 := MM7Endpoints.referenceR2_charts s t u hu hcore
  have hclose := MM7Endpoints.ReferenceBottom.closingGeometry s r hs hr u z
  exact ⟨MM7Endpoints.referenceLift_core (s, t) u hcore,
    MM7Endpoints.referenceR1_chart s ε t u he hscale hcore,
    hR2.1, hR2.2,
    fun rec => MM7Endpoints.referenceLift_recut rec u z,
    fun hv heq => MM7Endpoints.reference_no_outer_crossing (s, t) hs ht hv heq,
    MM7Endpoints.ReferenceBottom.injective_mirrored hs,
    hclose.1, hclose.2.1, hclose.2.2,
    fun p hp => MM7Endpoints.ReferenceBottom.chart_fixed s r hs hr p hp⟩

/-- Complete MM7 physical realization package uniting physical `(R1, R2)` height separation on a
horizontal branch chart, a compactly supported framed lateral shear, and the four stationary
product-cylinder recut realizations (Paper F l.582–601, 1272–1283). -/
structure MM7PhysicalRealizationPackage
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {F : FlagFamily M} {s₀ : ℝ} {p : M} (b : FlagBranchChart F s₀ p)
    (A B : ProjectionBranch.MM7.SplitGraph.Base → ℝ) (h : ℝ × ℝ → ℝ)
    (U : Set (ProjectionBranch.MM7.SplitGraph.Axes × ℝ))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (ref : ℤ) where
  /-- Physical `(R1, R2)` critical-height separation on the horizontal branch chart `b`. -/
  heightGap : MM7PhysicalHeightGapPackage b
  /-- Compactly supported framed lateral shear on the split graph. -/
  supportedShear : MM7SupportedShearPackage A B h U
  /-- Stationary product-cylinder recuts and framing transports along `ReferenceWord.moving`. -/
  recutCylinders : MM7RecutCylinderPackage P k ref

/-- Construct a complete `MM7PhysicalRealizationPackage` from a horizontal branch chart and
centered split-graph comparison data (Paper F l.582–601, 1272–1283). -/
theorem exists_mm7PhysicalRealizationPackage
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {F : FlagFamily M} {s₀ : ℝ} {p : M} (b : FlagBranchChart F s₀ p)
    (hHoriz : b.reduced.IsHorizontal)
    {A B : ProjectionBranch.MM7.SplitGraph.Base → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0) {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {U : Set (ProjectionBranch.MM7.SplitGraph.Axes × ℝ)} (hU : U ∈ 𝓝 0)
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (ref : ℤ) :
    Nonempty (MM7PhysicalRealizationPackage b A B h U P k ref) := by
  obtain ⟨hg⟩ := exists_mm7PhysicalHeightGapPackage b hHoriz
  obtain ⟨hs⟩ := exists_mm7SupportedShearPackage hA hB hA0 hh hU
  exact ⟨⟨hg, hs, mm7RecutCylinderPackage P k ref⟩⟩

end MM7Realization

/-! ### Section 4: Unified MM8/MM9/MM11 Critical-Height Separation & Whitney Minor Avoidance -/

section HigherMoveHeightExclusion

/-- Chaining `MM8WhitneyMinor.raw_minors_of_solved_double` into `MM8Germ.exists_heightChart`
and `MM8HeightChart.exists_linear_gap` / `eventually_no_exchange`: a solved internal double with
nonzero Whitney height minor and nondegenerate geometric slopes yields a full `MM8HeightChart`
with linear critical-height separation and no-exchange exclusion (Paper F l.587–601, S3-01b/d). -/
theorem mm8_solved_double_to_heightChart
    {B : MM8Germ.Equation} {H : ℝ × ℝ → ℝ} {e : ℝ}
    (hB : ContDiffAt ℝ ∞ B 0) (h0 : B 0 = 0)
    (hH : DifferentiableAt ℝ H 0) (hH0 : H 0 = 0) (he : e ≠ 0)
    (boundary : (fun s : ℝ => B ((s, 0), H (s, 0))) =ᶠ[𝓝 0] fun _ => 0)
    (inward : (fun ξ : ℝ => B ((0, ξ), H (0, ξ))) =ᶠ[𝓝[≥] 0] fun _ => 0)
    (hWhitney : fderiv ℝ B 0 (0, 1) ≠ 0) (hs : fderiv ℝ H 0 (1, 0) ≠ 0)
    (hx : fderiv ℝ H 0 (0, 1) ≠ 0) (hi : fderiv ℝ H 0 (0, 1) + e ≠ 0) :
    ∃ c : MM8HeightChart, c.e = e ∧
      (∀ᶠ z : MM8Germ.Coordinates in 𝓝 0, B z = 0 ↔ c.incidence z.1 = z.2 + e * z.1.2) ∧
      (∃ k > 0, ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        k * |s| ≤ |c.r1 s| ∧ k * |s| ≤ |c.r3 (c.separation s)| ∧
        k * |s| ≤ |c.r3 (c.separation s) - c.r1 s|) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z.1 ≠ 0 →
        c.r1 z.1 ≠ 0 ∧ (0 < z.2 → c.incidence z = 0 →
          c.r3 z.2 ≠ 0 ∧ c.r3 z.2 ≠ c.r1 z.1)) := by
  have hraw := MM8WhitneyMinor.raw_minors_of_solved_double
    (hB.differentiableAt (by simp)) hH hH0 boundary inward hWhitney hs hx hi
  obtain ⟨c, hce, hgraph⟩ :=
    MM8Germ.exists_heightChart hB h0 he hWhitney hraw.1 hraw.2.1 hraw.2.2
  exact ⟨c, hce, hgraph, c.exists_linear_gap, c.eventually_no_exchange⟩

/-- Relative lateral-tilt avoidance for MM8: for almost every `(a₁, a₂) : ℝ × ℝ`, the cubic-linear
lateral perturbation `tiltLateral Y χ a` realizes `tilt B χ a` as its exact odd equation, keeps
the Whitney height minor fixed at every candidate `edge s`, and ensures all three mixed-branch
minors hold at every incidence `tilt B χ a (edge s) = 0` (Paper F l.587–601, S3-01b/c). -/
theorem mm8_tilted_realization_and_avoidance
    {Y : MM8Germ.Coordinates → ℝ} (hY : ContDiff ℝ ∞ Y)
    {B : MM8Germ.Equation} (hB : ContDiff ℝ ∞ B) (hOdd : MM8Germ.IsOddEquation Y B)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (e : ℝ)
    (hfixed : ∀ s, χ s = 0 → B (MM8Germ.edge s) ≠ 0) :
    ∀ᵐ a : ℝ × ℝ ∂Measure.addHaar,
      MM8Germ.IsOddEquation (MM8Germ.tiltLateral Y χ a) (MM8Germ.tilt B χ a) ∧
      (∀ s, fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge s) (0, 1) =
        fderiv ℝ B (MM8Germ.edge s) (0, 1)) ∧
      (∀ s, MM8Germ.tilt B χ a (MM8Germ.edge s) = 0 →
        deriv (fun r => MM8Germ.tilt B χ a (MM8Germ.edge r)) s ≠ 0 ∧
        fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge s) ((0, 1), 0) ≠ 0 ∧
        fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge s) ((0, 1), 0) ≠
          e * fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge s) (0, 1)) :=
  (MM8Germ.ae_relative_mixed_minors hB hc e hfixed).mono fun a ha =>
    ⟨hOdd.of_lateral_tilt hY hc a,
      fun s => MM8Germ.tilt_height_minor hB hc a s,
      ha⟩

/-- Cross-module bridge from `MM8HorizontalAvoidance` to `MM8GeometricIncidence` and
`MM8HeightExclusion`: when a tilted odd equation vanishes at the origin and satisfies the
a.e. mixed-minor conditions together with a nonzero original Whitney minor, it directly produces
an `MM8HeightChart` with linear height separation (Paper F l.587–601). -/
theorem mm8_tilted_heightChart_at_zero
    {B : MM8Germ.Equation} (hB : ContDiff ℝ ∞ B)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (a : ℝ × ℝ) {e : ℝ} (he : e ≠ 0)
    (hzero : MM8Germ.tilt B χ a 0 = 0)
    (hWhitney : fderiv ℝ B 0 (0, 1) ≠ 0)
    (hpass : deriv (fun r => MM8Germ.tilt B χ a (MM8Germ.edge r)) 0 ≠ 0)
    (hinward : fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge 0) ((0, 1), 0) ≠ 0)
    (hbranch : fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge 0) ((0, 1), 0) ≠
      e * fderiv ℝ (MM8Germ.tilt B χ a) (MM8Germ.edge 0) (0, 1)) :
    ∃ c : MM8HeightChart, c.e = e ∧
      (∀ᶠ z : MM8Germ.Coordinates in 𝓝 0,
        MM8Germ.tilt B χ a z = 0 ↔ c.incidence z.1 = z.2 + e * z.1.2) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z.1 ≠ 0 →
        c.r1 z.1 ≠ 0 ∧ (0 < z.2 → c.incidence z = 0 →
          c.r3 z.2 ≠ 0 ∧ c.r3 z.2 ≠ c.r1 z.1)) := by
  have hT : ContDiff ℝ ∞ (MM8Germ.tilt B χ a) :=
    hB.add ((hc.comp contDiff_fst.fst).mul
      (contDiff_const.add (contDiff_const.mul contDiff_fst.snd)))
  have hedge0 : MM8Germ.edge 0 = 0 := rfl
  have hWhitT : fderiv ℝ (MM8Germ.tilt B χ a) 0 (0, 1) ≠ 0 := by
    rw [← hedge0, MM8Germ.tilt_height_minor hB hc a 0]
    exact hWhitney
  have hline : HasDerivAt MM8Germ.edge ((1, 0), 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))).prodMk
      (hasDerivAt_const 0 (0 : ℝ))
  have hcomp :=
    (hT.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hedge0.symm
  have hs : fderiv ℝ (MM8Germ.tilt B χ a) 0 ((1, 0), 0) ≠ 0 :=
    hcomp.deriv.symm ▸ hpass
  obtain ⟨c, hce, hgraph⟩ :=
    MM8Germ.exists_heightChart hT.contDiffAt hzero he hWhitT hs
      (hedge0 ▸ hinward) (hedge0 ▸ hbranch)
  exact ⟨c, hce, hgraph, c.eventually_no_exchange⟩

/-- Uniform MM8 separation across a compact parameter set of centers `K`: a single positive slope
`k > 0` and one neighborhood of `(elapsed time, squared separation)` enforce all three strict
height inequalities simultaneously for every `p ∈ K` (Paper F l.578–601, S3-01b). -/
theorem mm8_compact_family_separation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) {I : P × (ℝ × ℝ) → ℝ} (hI : ContDiff ℝ ∞ I)
    {e : ℝ} (he : e ≠ 0) (center : ∀ p ∈ K, I (p, 0, 0) = 0)
    (boundary : ∀ p ∈ K, fderiv ℝ I (p, 0, 0) (0, 1, 0) ≠ 0)
    (inward : ∀ p ∈ K, fderiv ℝ I (p, 0, 0) (0, 0, 1) ≠ 0)
    (branch : ∀ p ∈ K, fderiv ℝ I (p, 0, 0) (0, 0, 1) ≠ e) :
    ∃ k > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ p ∈ K,
      k * |z.1| ≤ |I (p, z.1, 0)| ∧
      (z.1 ≠ 0 → I (p, z.1, 0) ≠ 0) ∧
      (I (p, z) = 0 →
        k * |z.1| ≤ |-e * z.2| ∧
        k * |z.1| ≤ |-e * z.2 - I (p, z.1, 0)| ∧
        (z.1 ≠ 0 → -e * z.2 ≠ 0 ∧ -e * z.2 ≠ I (p, z.1, 0))) := by
  obtain ⟨k, hk, hgap⟩ := MM8HeightChart.compact_linear_gap hK hI he center boundary inward branch
  refine ⟨k, hk, hgap.mono fun z hz p hp => ?_⟩
  obtain ⟨h1, hroot⟩ := hz p hp
  refine ⟨h1, fun hz1 => abs_pos.mp ((mul_pos hk (abs_pos.mpr hz1)).trans_le h1), fun hI0 => ?_⟩
  obtain ⟨h3, h31⟩ := hroot hI0
  refine ⟨h3, h31, fun hz1 => ?_⟩
  have hpos := mul_pos hk (abs_pos.mpr hz1)
  exact ⟨abs_pos.mp (hpos.trans_le h3), sub_ne_zero.mp (abs_pos.mp (hpos.trans_le h31))⟩

/-- Model diagnostic comparing `δ > 0` versus `δ = 0` in `MM8WhitneyMinor.oddEquation`: both share
the identical solved zero set `t = s + ξ` and physical secant factorization, while `δ > 0` passes
all four raw derivatives for `e = 1` and `δ = 0` collapses the entire raw differential to zero
(Paper F l.587–601, S3-01d). -/
theorem mm8_whitney_minor_degeneration_comparison (δ s ξ t v : ℝ) (hδ : 0 < δ) :
    MM8WhitneyMinor.lateral δ s t v - MM8WhitneyMinor.lateral δ s t (-v) =
      2 * v * MM8WhitneyMinor.oddEquation δ ((s, v ^ 2), t) ∧
    (MM8WhitneyMinor.oddEquation δ ((s, ξ), t) = 0 ↔ t = s + ξ) ∧
    (MM8WhitneyMinor.oddEquation 0 ((s, ξ), t) = 0 ↔ t = s + ξ) ∧
    fderiv ℝ (MM8WhitneyMinor.oddEquation δ) 0 (0, 1) ≠ 0 ∧
    fderiv ℝ (MM8WhitneyMinor.oddEquation δ) 0 ((1, 0), 0) ≠ 0 ∧
    fderiv ℝ (MM8WhitneyMinor.oddEquation δ) 0 ((0, 1), 0) ≠ 0 ∧
    fderiv ℝ (MM8WhitneyMinor.oddEquation δ) 0 ((0, 1), 0) ≠
      1 * fderiv ℝ (MM8WhitneyMinor.oddEquation δ) 0 (0, 1) ∧
    (∀ w, fderiv ℝ (MM8WhitneyMinor.oddEquation 0) 0 w = 0) := by
  refine ⟨MM8WhitneyMinor.lateral_secant δ s t v,
    MM8WhitneyMinor.oddEquation_zero_iff hδ.le s ξ t,
    MM8WhitneyMinor.oddEquation_zero_iff le_rfl s ξ t, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [MM8WhitneyMinor.oddEquation_derivative] using hδ.ne'
  · simpa [MM8WhitneyMinor.oddEquation_derivative] using hδ.ne'
  · simpa [MM8WhitneyMinor.oddEquation_derivative] using hδ.ne'
  · simp only [MM8WhitneyMinor.oddEquation_derivative, Prod.fst_zero, Prod.snd_zero]
    linarith
  · intro w
    simp [MM8WhitneyMinor.oddEquation_derivative]

/-- MM9 double-height cusp separation package on a `FlagDoubleTimeChart`, uniting fixed-interval
critical-height injectivity with local depth-order stability (Paper F l.587–601). -/
structure MM9CuspSeparationPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2} (D : FlagDoubleTimeChart A q) where
  /-- Fixed source interval around `0` in the double-curve fiber coordinate. -/
  interval : Set ℝ
  /-- Neighborhood property `interval ∈ 𝓝 0`. -/
  interval_mem_nhds : interval ∈ 𝓝 (0 : ℝ)
  /-- Eventual injectivity of physical height on fiber critical points inside `interval`. -/
  injOn_critical : ∀ᶠ s : ℝ in 𝓝 0,
    InjOn (fun x => D.chart.height A 0 (s, x))
      {x ∈ interval | deriv (fun y => D.chart.height A 0 (s, y)) x = 0}
  /-- Over/under depth order on the double locus remains constant near the cusp. -/
  depth_order : ∀ᶠ z : FlagSourcePlane in 𝓝 0, ∀ i j,
    A.depth (D.chart.time z) ((D.chart.chart z).val.2 i) <
      A.depth (D.chart.time z) ((D.chart.chart z).val.2 j) ↔
    A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j)

/-- Construct an `MM9CuspSeparationPackage` for any double-height cusp `IsDoubleHeightCusp`
(Paper F l.587–601). -/
theorem exists_mm9CuspSeparationPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2} (D : FlagDoubleTimeChart A q)
    (h : IsDoubleHeightCusp (D.chart.height A 0)) :
    Nonempty (MM9CuspSeparationPackage D) := by
  obtain ⟨V, hV, hinj⟩ := D.eventually_injOn_critical_height h
  exact ⟨⟨V, hV, hinj, D.eventually_depth_order⟩⟩

/-- Distinct critical points inside the MM9 cusp interval attain strictly unequal physical movie
heights on every nearby outer-time slice. -/
theorem MM9CuspSeparationPackage.eventually_critical_height_ne {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2} {D : FlagDoubleTimeChart A q}
    (pkg : MM9CuspSeparationPackage D) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ {x y : ℝ},
      x ∈ pkg.interval → deriv (fun u => D.chart.height A 0 (s, u)) x = 0 →
      y ∈ pkg.interval → deriv (fun u => D.chart.height A 0 (s, u)) y = 0 →
      x ≠ y → D.chart.height A 0 (s, x) ≠ D.chart.height A 0 (s, y) :=
  pkg.injOn_critical.mono fun _ hs _ _ hx hdx hy hdy hne heq =>
    hne (hs ⟨hx, hdx⟩ ⟨hy, hdy⟩ heq)

/-- MM11 birth–death critical-height separation package, unifying the time-preserving Cerf chart
and exact `(4 / 3) * σ t * √(σ t)` critical-value difference with spatial critical-height
injectivity on a single source neighborhood (Paper F l.587–601). -/
structure MM11BirthDeathSeparationPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Normalized Cerf bifurcation parameter `σ` with `σ s = 0` and `deriv σ s ≠ 0`. -/
  sigma : ℝ → ℝ
  /-- Additive height baseline `c` along the birth–death slice. -/
  baseline : ℝ → ℝ
  /-- Time-preserving `C¹` Cerf chart straightening `A.heightInChart p`. -/
  cerfChart : OpenPartialHomeomorph (ℝ × FlagSourcePlane)
    (ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ FlagSourcePlane - 1)))
  /-- Vanishing of `sigma` at the central time `s`. -/
  sigma_center : sigma s = 0
  /-- Transverse bifurcation speed `deriv sigma s ≠ 0`. -/
  deriv_sigma_ne_zero : deriv sigma s ≠ 0
  /-- Membership of `(s, chartAt p p)` in the Cerf chart source. -/
  center_mem : (s, chartAt FlagSourcePlane p p) ∈ cerfChart.source
  /-- Centering of the Cerf chart at `(s, 0, 0)`. -/
  center_eq : cerfChart (s, chartAt FlagSourcePlane p p) = (s, 0, 0)
  /-- Time preservation on the chart source. -/
  time_preserve : ∀ z ∈ cerfChart.source, (cerfChart z).1 = z.1
  /-- Time preservation on the chart target. -/
  inv_time_preserve : ∀ z ∈ cerfChart.target, (cerfChart.symm z).1 = z.1
  /-- Exact `4 / 3 * σ t * √(σ t)` gap between the two axial critical values near `s`. -/
  axial_gap : ∀ᶠ t in 𝓝 s,
    (t, -√(sigma t), (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ FlagSourcePlane - 1)))) ∈
      cerfChart.target ∧
    (t, √(sigma t), (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ FlagSourcePlane - 1)))) ∈
      cerfChart.target ∧
    A.heightInChart p t (cerfChart.symm (t, -√(sigma t), 0)).2 -
      A.heightInChart p t (cerfChart.symm (t, √(sigma t), 0)).2 =
      4 * sigma t * √(sigma t) / 3
  /-- Fixed source-chart neighborhood separating all distinct spatial critical points. -/
  sourceNbhd : Set FlagSourcePlane
  /-- Neighborhood property `sourceNbhd ∈ 𝓝 (chartAt p p)`. -/
  sourceNbhd_mem : sourceNbhd ∈ 𝓝 (chartAt FlagSourcePlane p p)
  /-- Eventual injectivity of `A.heightInChart p t` on spatial critical points in `sourceNbhd`. -/
  injOn_critical : ∀ᶠ t in 𝓝 s,
    InjOn (A.heightInChart p t) {y ∈ sourceNbhd | fderiv ℝ (A.heightInChart p t) y = 0}

/-- Construct an `MM11BirthDeathSeparationPackage` from `A.IsHeightBirthDeath s p`
(Paper F l.587–601). -/
theorem exists_mm11BirthDeathSeparationPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {p : M} (h : A.IsHeightBirthDeath s p) :
    Nonempty (MM11BirthDeathSeparationPackage A s p) := by
  obtain ⟨σ, c, e, hσ0, hσd, hmem, hcent, ht, hit, -, -, -, hgap⟩ := h.exists_value_chart
  obtain ⟨V, hV, hinj⟩ := h.eventually_injOn_critical_height
  exact ⟨⟨σ, c, e, hσ0, hσd, hmem, hcent, ht, hit, hgap, V, hV, hinj⟩⟩

/-- On the birth side (`0 < pkg.sigma t`), the two axial critical values in the MM11 Cerf chart
are strictly ordered with positive gap `4 * σ t * √(σ t) / 3 > 0` (Paper F l.599–601). -/
theorem MM11BirthDeathSeparationPackage.eventually_strict_axial_order {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {p : M} (pkg : MM11BirthDeathSeparationPackage A s p) :
    ∀ᶠ t in 𝓝 s, 0 < pkg.sigma t →
      A.heightInChart p t (pkg.cerfChart.symm (t, √(pkg.sigma t), 0)).2 <
        A.heightInChart p t (pkg.cerfChart.symm (t, -√(pkg.sigma t), 0)).2 :=
  pkg.axial_gap.mono fun t ⟨_, _, hdiff⟩ hpos => by
    have hgt : 0 < 4 * pkg.sigma t * √(pkg.sigma t) / 3 := by
      have hsq : 0 < √(pkg.sigma t) := Real.sqrt_pos.mpr hpos
      positivity
    linarith

/-- Distinct spatial critical points inside `pkg.sourceNbhd` have strictly unequal physical heights
for every nearby outer time `t` (Paper F l.599–601). -/
theorem MM11BirthDeathSeparationPackage.eventually_critical_height_ne {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {s : ℝ} {p : M} (pkg : MM11BirthDeathSeparationPackage A s p) :
    ∀ᶠ t in 𝓝 s, ∀ {y z : FlagSourcePlane},
      y ∈ pkg.sourceNbhd → fderiv ℝ (A.heightInChart p t) y = 0 →
      z ∈ pkg.sourceNbhd → fderiv ℝ (A.heightInChart p t) z = 0 →
      y ≠ z → A.heightInChart p t y ≠ A.heightInChart p t z :=
  pkg.injOn_critical.mono fun _ ht _ _ hy hdy hz hdz hne heq =>
    hne (ht ⟨hy, hdy⟩ ⟨hz, hdz⟩ heq)

/-- Unified higher-move (`MM8 / MM9 / MM11`) critical-height separation package, combining a
compact-parameter MM8 linear gap, an MM9 double-height cusp separation package, and an MM11
birth–death Cerf separation package (Paper F l.578–601; GM.2/GM.3). -/
structure HigherMoveHeightExclusionPackage
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : Set P) (I : P × (ℝ × ℝ) → ℝ) (e : ℝ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2} (D : FlagDoubleTimeChart A q)
    (s : ℝ) (p : M) where
  /-- Uniform positive MM8 height-gap slope across the compact center family `K`. -/
  mm8Slope : ℝ
  /-- Positivity of `mm8Slope`. -/
  mm8Slope_pos : 0 < mm8Slope
  /-- Uniform MM8 linear critical-height bounds across `K`. -/
  mm8UniformGap : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ c ∈ K,
    mm8Slope * |z.1| ≤ |I (c, z.1, 0)| ∧
    (I (c, z) = 0 →
      mm8Slope * |z.1| ≤ |-e * z.2| ∧
      mm8Slope * |z.1| ≤ |-e * z.2 - I (c, z.1, 0)|)
  /-- MM9 double-height cusp separation and depth-order package on `D`. -/
  mm9 : MM9CuspSeparationPackage D
  /-- MM11 birth–death Cerf chart and critical-height injectivity package at `(s, p)`. -/
  mm11 : MM11BirthDeathSeparationPackage A s p

/-- Assemble a `HigherMoveHeightExclusionPackage` from compact-family MM8 jet bounds, an MM9
double-height cusp, and an MM11 height birth–death (Paper F l.578–601). -/
theorem exists_higherMoveHeightExclusionPackage
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) {I : P × (ℝ × ℝ) → ℝ} (hI : ContDiff ℝ ∞ I)
    {e : ℝ} (he : e ≠ 0) (center : ∀ c ∈ K, I (c, 0, 0) = 0)
    (boundary : ∀ c ∈ K, fderiv ℝ I (c, 0, 0) (0, 1, 0) ≠ 0)
    (inward : ∀ c ∈ K, fderiv ℝ I (c, 0, 0) (0, 0, 1) ≠ 0)
    (branch : ∀ c ∈ K, fderiv ℝ I (c, 0, 0) (0, 0, 1) ≠ e)
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 2} (D : FlagDoubleTimeChart A q)
    (hCusp : IsDoubleHeightCusp (D.chart.height A 0))
    {s : ℝ} {p : M} (hBD : A.IsHeightBirthDeath s p) :
    Nonempty (HigherMoveHeightExclusionPackage K I e D s p) := by
  obtain ⟨k, hk, hgap⟩ :=
    MM8HeightChart.compact_linear_gap hK hI he center boundary inward branch
  obtain ⟨pkg9⟩ := exists_mm9CuspSeparationPackage D hCusp
  obtain ⟨pkg11⟩ := exists_mm11BirthDeathSeparationPackage hBD
  exact ⟨⟨k, hk, hgap, pkg9, pkg11⟩⟩

end HigherMoveHeightExclusion

end ExoticS4.Movie.ExceptionalHeightMorseAssembly
