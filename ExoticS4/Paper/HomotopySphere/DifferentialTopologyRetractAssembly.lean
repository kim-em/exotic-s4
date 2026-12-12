/-
Differential topology and smooth neighborhood-retract assembly bridging all fifteen leaves of
`ExoticS4/Lib/HomotopySphere/GeometricTopology/SmoothEmbedding/` and
`ExoticS4/Lib/HomotopySphere/DifferentialTopology/`: local regularity, compactly supported ambient
motions, closed-set smooth extensions, smooth retracts, ambient differentials, calculus rules,
tangent-space splittings, local diffeomorphisms, parameterized families, embeddings, compact-open
stability, smooth relative extensions, retraction germs, chart-compatible retracts, and compact
manifold neighborhood retracts.
-/
module

public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.Calculus
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.ChartCompatibleRetracts
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.CompactOpen
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.Differential
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.Embeddings
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.Families
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.LocalDiffeomorphisms
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.ManifoldRetracts
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.RetractionGerms
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.SmoothOn
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.SmoothRetracts
public import ExoticS4.Lib.HomotopySphere.DifferentialTopology.TangentSpaces
public import ExoticS4.Lib.HomotopySphere.GeometricTopology.SmoothEmbedding.ClosedSets
public import ExoticS4.Lib.HomotopySphere.GeometricTopology.SmoothEmbedding.LocalRegularity
public import ExoticS4.Lib.HomotopySphere.GeometricTopology.SmoothEmbedding.SupportedMotion

/-!
# Differential Topology and Smooth Neighborhood-Retract Assembly

This module unifies the fifteen module-system leaves of
`ExoticS4.Lib.HomotopySphere.GeometricTopology.SmoothEmbedding` and
`ExoticS4.Lib.HomotopySphere.DifferentialTopology` into a cohesive differential-topology assembly:

1. **Local Regularity & Supported-Motion Package (`SmoothEmbeddingMotionPackage`)**
   (`LocalRegularity`, `SupportedMotion`, `ClosedSets`):
   establishes the groupoid/action laws and conjugation-support calculus for `SmoothHomeomorph`,
   combines `LocalRegularity.partialHomeomorph_of_compact`,
   `SupportedMotion.exists_small_perturbation`, and `ClosedSets.exists_smooth_extension` into
   compactly supported smooth extensions, perturbation stability of compact regular embeddings,
   and support-disjoint perturbations preserving prescribed closed-set extensions.
2. **Smooth Retract Differential & Tangent-Splitting Package (`RetractDifferentialPackage`)**
   (`SmoothRetracts`, `Differential`, `Calculus`, `TangentSpaces`):
   constructs the canonical internal direct-sum splitting
   `Ambient X ≃L[ℝ] tangentSpace x × normalSpace x` induced by the idempotent `tangentProjection`,
   proves functoriality of `tangentMap` under composition, products, embeddings, retractions
   (`d_embed`, `d_retract`), and linear equivalences (`differential_iso`), and establishes
   rank-preservation and tangent-space splittings for immersions, submersions, and local
   diffeomorphisms.
3. **Track Immersion, Embedding & Compact-Open Germ Extension (`embedding_track_leftInverseGerms`)**
   (`LocalDiffeomorphisms`, `Families`, `Embeddings`, `CompactOpen`, `SmoothOn`):
   bridges `LocalDiffeoAt.prodMap`, `LocalDiffeoAt.track`, `EmbeddingOn.track`,
   `compactOpenNhds_uniform`, and `EmbeddingOn.exists_leftInverseGerms` into parameterized
   track-inverse germs, compact-open uniform stability, relative smooth germ extensions, and the
   bundled `EmbeddingTrackPackage`.
4. **Compact Manifold Neighborhood-Retract Package (`compact_manifold_smoothRetract_package`)**
   (`RetractionGerms`, `ChartCompatibleRetracts`, `ManifoldRetracts`):
   composes `exists_retract_of_compatible_embedding`, `exists_compatible_retract`, and
   `exists_retract_of_manifold` into `ManifoldSmoothRetractPackage` with full tangent-projection,
   chart-equivalence, product-manifold, and global left-inverse-germ API.
5. **Top-Level Master Unifying Theorems**:
   connects all four packages via ambient compactly supported isotopies of compact smooth manifolds
   (`compact_manifold_ambient_isotopy_assembly` and `compact_manifold_local_field_isotopy_assembly`)
   and multi-manifold parameterized embedding-track stability
   (`compact_manifold_embedding_track_assembly`).
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.DifferentialTopologyRetractAssembly

open Set Function Filter Topology Metric Module
open scoped ContDiff NNReal Manifold OAI.DifferentialTopology

/-!
## Section 1: Local Regularity, Supported Ambient Motion & Closed-Set Smooth Extensions
-/

section SmoothEmbeddingMotion

open OAI.GeometricTopology.SmoothEmbedding

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Two `SmoothHomeomorph`s are equal if their underlying functions agree pointwise. -/
theorem smoothHomeomorph_ext {a b : SmoothHomeomorph E} (h : ∀ x, a x = b x) : a = b := by
  cases a
  cases b
  congr
  ext x
  exact h x

/-- Coercion of `SmoothHomeomorph.identity` is the identity map. -/
@[simp]
theorem smoothHomeomorph_identity_apply (x : E) :
    SmoothHomeomorph.identity x = x := rfl

/-- Coercion of `SmoothHomeomorph.compose` evaluates right-to-left (`b (a x)`). -/
@[simp]
theorem smoothHomeomorph_compose_apply (a b : SmoothHomeomorph E) (x : E) :
    (a.compose b) x = b (a x) := rfl

/-- Associativity of `SmoothHomeomorph.compose`. -/
theorem smoothHomeomorph_compose_assoc (a b c : SmoothHomeomorph E) :
    (a.compose b).compose c = a.compose (b.compose c) :=
  smoothHomeomorph_ext fun _ ↦ rfl

/-- Left unit law for `SmoothHomeomorph.identity`. -/
@[simp]
theorem smoothHomeomorph_identity_compose (a : SmoothHomeomorph E) :
    SmoothHomeomorph.identity.compose a = a :=
  smoothHomeomorph_ext fun _ ↦ rfl

/-- Right unit law for `SmoothHomeomorph.identity`. -/
@[simp]
theorem smoothHomeomorph_compose_identity (a : SmoothHomeomorph E) :
    a.compose SmoothHomeomorph.identity = a :=
  smoothHomeomorph_ext fun _ ↦ rfl

/-- Left inverse evaluation for `SmoothHomeomorph.inverse`. -/
@[simp]
theorem smoothHomeomorph_inverse_apply_apply [CompleteSpace E]
    (a : SmoothHomeomorph E) (x : E) :
    a.inverse (a x) = x :=
  a.homeomorph.symm_apply_apply x

/-- Right inverse evaluation for `SmoothHomeomorph.inverse`. -/
@[simp]
theorem smoothHomeomorph_apply_inverse_apply [CompleteSpace E]
    (a : SmoothHomeomorph E) (x : E) :
    a (a.inverse x) = x :=
  a.homeomorph.apply_symm_apply x

/-- Composing a `SmoothHomeomorph` with its inverse yields `identity`. -/
@[simp]
theorem smoothHomeomorph_compose_inverse [CompleteSpace E] (a : SmoothHomeomorph E) :
    a.compose a.inverse = SmoothHomeomorph.identity :=
  smoothHomeomorph_ext fun x ↦ a.homeomorph.symm_apply_apply x

/-- Composing the inverse with a `SmoothHomeomorph` yields `identity`. -/
@[simp]
theorem smoothHomeomorph_inverse_compose [CompleteSpace E] (a : SmoothHomeomorph E) :
    a.inverse.compose a = SmoothHomeomorph.identity :=
  smoothHomeomorph_ext fun x ↦ a.homeomorph.apply_symm_apply x

/-- Involution law for `SmoothHomeomorph.inverse`. -/
@[simp]
theorem smoothHomeomorph_inverse_inverse [CompleteSpace E] (a : SmoothHomeomorph E) :
    a.inverse.inverse = a :=
  smoothHomeomorph_ext fun _ ↦ rfl

/-- Anti-homomorphism law for `SmoothHomeomorph.inverse` on compositions. -/
theorem smoothHomeomorph_inverse_compose_rev [CompleteSpace E]
    (a b : SmoothHomeomorph E) :
    (a.compose b).inverse = b.inverse.compose a.inverse :=
  smoothHomeomorph_ext fun _ ↦ rfl

/-- A `SmoothHomeomorph` supported in `U` maps `U` onto `U`. -/
theorem smoothHomeomorph_image_eq_of_supportedIn {a : SmoothHomeomorph E} {U : Set E}
    (ha : a.SupportedIn U) : (⇑a) '' U = U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (ha.mem_iff x).mpr hx
  · intro hy
    refine ⟨a.homeomorph.symm y, ?_, a.homeomorph.apply_symm_apply y⟩
    exact (ha.mem_iff _).mp (by simpa using hy)

/-- A `SmoothHomeomorph` supported in `U` has preimage `a ⁻¹' U = U`. -/
theorem smoothHomeomorph_preimage_eq_of_supportedIn {a : SmoothHomeomorph E} {U : Set E}
    (ha : a.SupportedIn U) : (⇑a) ⁻¹' U = U := by
  ext x
  exact ha.mem_iff x

/-- Conjugating a `SmoothHomeomorph` supported in `U` by `b` yields a `SmoothHomeomorph`
supported in `b '' U`. -/
theorem smoothHomeomorph_supportedIn_conj [CompleteSpace E] {a : SmoothHomeomorph E}
    (b : SmoothHomeomorph E) {U : Set E} (ha : a.SupportedIn U) :
    (b.inverse.compose (a.compose b)).SupportedIn ((⇑b) '' U) := by
  obtain ⟨K, hKU, hKcomp, hKfix⟩ := ha
  refine ⟨(⇑b) '' K, image_mono hKU, hKcomp.image b.homeomorph.continuous, ?_⟩
  intro x hx
  have hinv : b.inverse x ∉ K := by
    intro hmem
    exact hx ⟨b.inverse x, hmem, smoothHomeomorph_apply_inverse_apply b x⟩
  change b (a (b.inverse x)) = x
  rw [hKfix (b.inverse x) hinv, smoothHomeomorph_apply_inverse_apply]

/-- Post-composing a `RegularEmbedding` with an ambient `SmoothHomeomorph` preserves
`RegularEmbedding` and leaves the map unchanged outside the preimage of the support. -/
theorem regularEmbedding_comp_smoothHomeomorph {f : E → F} {K : Set E} {U : Set F}
    (hf : RegularEmbedding f K) (a : SmoothHomeomorph F) (ha : a.SupportedIn U) :
    RegularEmbedding ((⇑a) ∘ f) K ∧ EqOn ((⇑a) ∘ f) f (K \ f ⁻¹' U) := by
  refine ⟨hf.compose (a.regularEmbedding univ) (mapsTo_univ _ _), ?_⟩
  intro x hx
  exact ha.apply_of_notMem a hx.2

/-- Twisting the `OpenPartialHomeomorph` of a compact `RegularEmbedding` by an ambient
`SmoothHomeomorph` produces an `OpenPartialHomeomorph` for `a ∘ f` with explicit inverse
regularity on the shifted target. -/
theorem exists_partialHomeomorph_of_compact_comp_smoothHomeomorph
    [CompleteSpace E] {f : E → F} {K : Set E}
    (hf : RegularEmbedding f K) (hK : IsCompact K) (a : SmoothHomeomorph F) :
    ∃ e : OpenPartialHomeomorph E F,
      K ⊆ e.source ∧
      RegularEmbedding (⇑e) e.source ∧
      RegularEmbedding (⇑e.symm) e.target ∧
      (⇑e) = (⇑a) ∘ f := by
  have hcomp : RegularEmbedding ((⇑a) ∘ f) K :=
    hf.compose (a.regularEmbedding univ) (mapsTo_univ _ _)
  obtain ⟨e, hKe, hreg, hsymm, he⟩ := hcomp.partialHomeomorph_of_compact hK
  exact ⟨e, hKe, he ▸ hreg, hsymm, he⟩

/-- On a compact regular embedding, any compactly supported smooth vector field `V` in `F`
supported in `U` generates a neighborhood of `0 : ℝ` on which the ambient push `y ↦ y + t • V y`
is a `SmoothHomeomorph` supported in `U` whose post-composition with `f` extends to a regular
`OpenPartialHomeomorph` agreeing with `f` outside `f ⁻¹' U`. -/
theorem exists_small_perturbed_partialHomeomorph
    [CompleteSpace E] [CompleteSpace F] [Nontrivial F]
    {f : E → F} {K : Set E} {U : Set F} {V : F → F}
    (hf : RegularEmbedding f K) (hK : IsCompact K)
    (hV : ContDiff ℝ ∞ V) (hsupp : HasCompactSupport V) (hU : tsupport V ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∃ (b : SmoothHomeomorph F) (e : OpenPartialHomeomorph E F),
        b.SupportedIn U ∧
        (∀ y, b y = y + t • V y) ∧
        K ⊆ e.source ∧
        RegularEmbedding (⇑e) e.source ∧
        RegularEmbedding (⇑e.symm) e.target ∧
        (⇑e) = (⇑b) ∘ f ∧
        EqOn (⇑e) f (K \ f ⁻¹' U) := by
  filter_upwards [SmoothHomeomorph.exists_small_perturbation hV hsupp hU] with t ht
  obtain ⟨b, hbU, hb_eq⟩ := ht
  obtain ⟨e, hKe, hreg, hsymm, he⟩ :=
    exists_partialHomeomorph_of_compact_comp_smoothHomeomorph hf hK b
  have hagree : EqOn (⇑e) f (K \ f ⁻¹' U) := by
    rw [he]
    exact (regularEmbedding_comp_smoothHomeomorph hf b hbU).2
  exact ⟨b, e, hbU, hb_eq, hKe, hreg, hsymm, he, hagree⟩

/-- Local smooth germs on a compact set `K` inside an open set `U` admit a globally smooth
extension that agrees with `f` on `K` and has compact support contained in `U`. -/
theorem exists_smooth_extension_supportedIn [FiniteDimensional ℝ E]
    {K U : Set E} {f : E → F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hgerms : ∀ x ∈ K, ∃ g, SmoothNear g x ∧ g =ᶠ[𝓝[K] x] f) :
    ∃ g : E → F,
      ContDiff ℝ ∞ g ∧
      EqOn g f K ∧
      HasCompactSupport g ∧
      tsupport g ⊆ U := by
  obtain ⟨g₀, hg₀, hEq⟩ := exists_smooth_extension hK hgerms
  obtain ⟨b, hb, hbsupp, hbcomp, hbone, _⟩ := exists_smooth_cutoff hK hU hKU
  refine ⟨fun x ↦ b x • g₀ x, hb.smul hg₀, ?_, ?_, ?_⟩
  · intro x hx
    have hbx : b x = 1 := hbone.self_of_nhdsSet x hx
    simp only [hbx, one_smul]
    exact hEq hx
  · exact hbcomp.smul_right
  · exact (tsupport_smul_subset_left b g₀).trans hbsupp

/-- Local smooth germs of a vector field on a compact subset `K ⊆ U` (`U` open) extend to a
globally smooth compactly supported vector field `W` supported in `U` together with small ambient
motions `b_t` supported in `U` that displace points of `K` by `t • V x`. -/
theorem exists_small_perturbation_of_local_germs
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K U : Set E} {V : E → E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hgerms : ∀ x ∈ K, ∃ W, SmoothNear W x ∧ W =ᶠ[𝓝[K] x] V) :
    ∃ W : E → E,
      ContDiff ℝ ∞ W ∧
      EqOn W V K ∧
      HasCompactSupport W ∧
      tsupport W ⊆ U ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        ∃ b : SmoothHomeomorph E,
          b.SupportedIn U ∧
          (∀ x, b x = x + t • W x) ∧
          (∀ x ∈ K, b x = x + t • V x) := by
  obtain ⟨W, hW, hEq, hcomp, htsupp⟩ :=
    exists_smooth_extension_supportedIn hK hU hKU hgerms
  refine ⟨W, hW, hEq, hcomp, htsupp, ?_⟩
  filter_upwards [SmoothHomeomorph.exists_small_perturbation hW hcomp htsupp] with t ht
  obtain ⟨b, hbU, hb_eq⟩ := ht
  refine ⟨b, hbU, hb_eq, fun x hx ↦ ?_⟩
  rw [hb_eq x, hEq hx]

/-- Given a compact set `K ⊆ E`, local smooth germs of `f : E → F` on `K`, and a compactly
supported smooth vector field `V` on `F` supported in `U` disjoint from `f '' K`, there is a
smooth extension `g` of `f` on `K` whose ambient perturbations `b_t ∘ g` remain globally smooth,
are displaced by `t • V (g x)`, and still agree identically with `f` on `K`. -/
theorem exists_perturbation_preserving_compact_extension
    [FiniteDimensional ℝ E] [CompleteSpace F] [Nontrivial F]
    {K : Set E} {U : Set F} {f : E → F} {V : F → F}
    (hK : IsCompact K)
    (hgerms : ∀ x ∈ K, ∃ g, SmoothNear g x ∧ g =ᶠ[𝓝[K] x] f)
    (hV : ContDiff ℝ ∞ V) (hsupp : HasCompactSupport V) (hU : tsupport V ⊆ U)
    (hdisj : Disjoint (f '' K) U) :
    ∃ g : E → F,
      ContDiff ℝ ∞ g ∧
      EqOn g f K ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        ∃ b : SmoothHomeomorph F,
          b.SupportedIn U ∧
          ContDiff ℝ ∞ ((⇑b) ∘ g) ∧
          EqOn ((⇑b) ∘ g) f K ∧
          (∀ x, ((⇑b) ∘ g) x = g x + t • V (g x)) := by
  obtain ⟨g, hg, hEq⟩ := exists_smooth_extension hK hgerms
  refine ⟨g, hg, hEq, ?_⟩
  filter_upwards [SmoothHomeomorph.exists_small_perturbation hV hsupp hU] with t ht
  obtain ⟨b, hbU, hb_eq⟩ := ht
  refine ⟨b, hbU, (b.cont le_rfl).comp hg, ?_, fun x ↦ hb_eq (g x)⟩
  intro x hx
  have hfx_not : f x ∉ U := by
    intro hmem
    exact disjoint_left.mp hdisj ⟨x, hx, rfl⟩ hmem
  change b (g x) = f x
  rw [hEq hx, hbU.apply_of_notMem b hfx_not]

/-- Bundled local-regularity, cutoff, and supported-motion package for a compact regular
embedding `f : E → F` on `K`. -/
structure SmoothEmbeddingMotionPackage
    [FiniteDimensional ℝ E] [CompleteSpace F]
    (f : E → F) (K : Set E) where
  /-- Compactness of the domain `K`. -/
  isCompact : IsCompact K
  /-- The open partial homeomorphism extending `f` on a neighborhood of `K`. -/
  partialHomeomorph : OpenPartialHomeomorph E F
  /-- `K` lies inside the open source of `partialHomeomorph`. -/
  subset_source : K ⊆ partialHomeomorph.source
  /-- Regularity of `partialHomeomorph` on its source. -/
  regular_source : RegularEmbedding (⇑partialHomeomorph) partialHomeomorph.source
  /-- Regularity of the inverse on the target. -/
  regular_target : RegularEmbedding (⇑partialHomeomorph.symm) partialHomeomorph.target
  /-- The partial homeomorphism agrees everywhere with `f`. -/
  coe_eq : (⇑partialHomeomorph) = f
  /-- Smooth cutoff equal to `1` near `K` with compact support in `partialHomeomorph.source`. -/
  cutoff : E → ℝ
  /-- Global smoothness of the cutoff. -/
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  /-- The cutoff is supported inside `partialHomeomorph.source`. -/
  cutoff_tsupport : tsupport cutoff ⊆ partialHomeomorph.source
  /-- Compactness of the support of the cutoff. -/
  cutoff_compact : HasCompactSupport cutoff
  /-- The cutoff equals `1` on a neighborhood of `K`. -/
  cutoff_one_nhds : ∀ᶠ x in 𝓝ˢ K, cutoff x = 1
  /-- The cutoff takes values in `[0, 1]`. -/
  cutoff_mem_Icc : ∀ x, cutoff x ∈ Icc 0 1

namespace SmoothEmbeddingMotionPackage

/-- Construct a `SmoothEmbeddingMotionPackage` from any `RegularEmbedding` on a compact set `K`. -/
def ofCompact [FiniteDimensional ℝ E] [CompleteSpace F]
    {f : E → F} {K : Set E} (hf : RegularEmbedding f K) (hK : IsCompact K) :
    SmoothEmbeddingMotionPackage f K := by
  have he := hf.partialHomeomorph_of_compact hK
  let e := Classical.choose he
  have he_spec := Classical.choose_spec he
  have hcut := exists_smooth_cutoff hK e.open_source he_spec.1
  let b := Classical.choose hcut
  have hb_spec := Classical.choose_spec hcut
  exact
    { isCompact := hK
      partialHomeomorph := e
      subset_source := he_spec.1
      regular_source := he_spec.2.2.2.symm ▸ he_spec.2.1
      regular_target := he_spec.2.2.1
      coe_eq := he_spec.2.2.2
      cutoff := b
      cutoff_smooth := hb_spec.1
      cutoff_tsupport := hb_spec.2.1
      cutoff_compact := hb_spec.2.2.1
      cutoff_one_nhds := hb_spec.2.2.2.1
      cutoff_mem_Icc := hb_spec.2.2.2.2 }

variable [FiniteDimensional ℝ E] [CompleteSpace F] {f : E → F} {K : Set E}

/-- Recover `RegularEmbedding f K` from a `SmoothEmbeddingMotionPackage`. -/
theorem regularEmbedding (P : SmoothEmbeddingMotionPackage f K) : RegularEmbedding f K := by
  have h := P.regular_source.mono P.subset_source
  rwa [P.coe_eq] at h

/-- A `SmoothEmbeddingMotionPackage` yields a globally smooth map agreeing with `f` on `𝓝ˢ K`
and supported inside `P.partialHomeomorph.source`. -/
theorem exists_global_smooth_representative (P : SmoothEmbeddingMotionPackage f K) :
    ∃ g : E → F,
      ContDiff ℝ ∞ g ∧
      g =ᶠ[𝓝ˢ K] f ∧
      HasCompactSupport g ∧
      tsupport g ⊆ P.partialHomeomorph.source := by
  refine ⟨fun x ↦ P.cutoff x • f x, ?_, ?_, P.cutoff_compact.smul_right,
    (tsupport_smul_subset_left P.cutoff f).trans P.cutoff_tsupport⟩
  · apply SmoothNear.contDiff
    intro x
    by_cases hx : x ∈ tsupport P.cutoff
    · have hfx : SmoothNear f x := by
        have hreg := P.regular_source.regularAt x (P.cutoff_tsupport hx)
        rw [P.coe_eq] at hreg
        exact hreg.smoothNear
      exact (SmoothNear.of P.cutoff_smooth).smul hfx
    · refine (SmoothNear.of (f := fun _ : E ↦ (0 : F)) contDiff_const).congr_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport P.cutoff).compl_mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · filter_upwards [P.cutoff_one_nhds] with x hx
    simp [hx]

/-- Post-composing a `SmoothEmbeddingMotionPackage` with any small ambient perturbation `b_t`
yields perturbed `SmoothEmbeddingMotionPackage`s for all `t` in a neighborhood of `0`. -/
theorem eventually_perturbed_package [Nontrivial F]
    (P : SmoothEmbeddingMotionPackage f K) {U : Set F} {V : F → F}
    (hV : ContDiff ℝ ∞ V) (hsupp : HasCompactSupport V) (hU : tsupport V ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∃ b : SmoothHomeomorph F,
        b.SupportedIn U ∧
        (∀ y, b y = y + t • V y) ∧
        Nonempty (SmoothEmbeddingMotionPackage ((⇑b) ∘ f) K) ∧
        EqOn ((⇑b) ∘ f) f (K \ f ⁻¹' U) := by
  filter_upwards [SmoothHomeomorph.exists_small_perturbation hV hsupp hU] with t ht
  obtain ⟨b, hbU, hb_eq⟩ := ht
  have hcomp := regularEmbedding_comp_smoothHomeomorph P.regularEmbedding b hbU
  exact ⟨b, hbU, hb_eq, ⟨ofCompact hcomp.1 P.isCompact⟩, hcomp.2⟩

end SmoothEmbeddingMotionPackage

end SmoothEmbeddingMotion

/-!
## Section 2: Smooth Retract Differential & Tangent-Splitting Package
-/

section RetractDifferential

open OAI.GeometricTopology.SmoothEmbedding
open OAI.DifferentialTopology

variable {X Y Z W E F : Type}
  [TopologicalSpace X] [SmoothRetract X]
  [TopologicalSpace Y] [SmoothRetract Y]
  [TopologicalSpace Z] [SmoothRetract Z]
  [TopologicalSpace W] [SmoothRetract W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The complementary normal subspace `ker (tangentProjection x) ⊆ Ambient X` at `x : X`. -/
def normalSpace (x : X) : Submodule ℝ (Ambient X) :=
  LinearMap.ker (tangentProjection x).toLinearMap

/-- Membership in `normalSpace x` means annihilation by `tangentProjection x`. -/
@[simp]
theorem mem_normalSpace_iff {x : X} {v : Ambient X} :
    v ∈ normalSpace x ↔ tangentProjection x v = 0 :=
  Iff.rfl

/-- Idempotency of `tangentProjection x` as a continuous linear map. -/
@[simp]
theorem tangentProjection_comp_self (x : X) :
    (tangentProjection x).comp (tangentProjection x) = tangentProjection x := by
  ext v
  exact tangentProjection_tangentProjection x v

/-- `v - tangentProjection x v` always lies in `normalSpace x`. -/
theorem sub_tangentProjection_mem_normalSpace (x : X) (v : Ambient X) :
    v - tangentProjection x v ∈ normalSpace x := by
  rw [mem_normalSpace_iff, map_sub, tangentProjection_tangentProjection, sub_self]

/-- The ambient vector space splits as an internal direct sum of `tangentSpace x` and
`normalSpace x`. -/
theorem isCompl_tangentSpace_normalSpace (x : X) :
    IsCompl (tangentSpace x) (normalSpace x) := by
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot, tangentSpace_eq, mem_normalSpace_iff]
    constructor
    · rintro ⟨hv1, hv2⟩
      exact hv1.symm.trans hv2
    · rintro rfl
      exact ⟨map_zero _, map_zero _⟩
  · rw [codisjoint_iff]
    ext v
    simp only [Submodule.mem_top, iff_true]
    rw [Submodule.mem_sup]
    refine ⟨tangentProjection x v, tangentSpace_eq.mpr (tangentProjection_tangentProjection x v),
      v - tangentProjection x v, sub_tangentProjection_mem_normalSpace x v, ?_⟩
    abel

/-- Continuous linear projection `Ambient X →L[ℝ] normalSpace x` complementary to
`projectTangent x`. -/
def projectNormal (x : X) : Ambient X →L[ℝ] normalSpace x :=
  (ContinuousLinearMap.id ℝ (Ambient X) - tangentProjection x).codRestrict
    (normalSpace x) (sub_tangentProjection_mem_normalSpace x)

@[simp]
theorem projectNormal_apply_val (x : X) (v : Ambient X) :
    (projectNormal x v).val = v - tangentProjection x v := rfl

@[simp]
theorem projectTangent_apply_val (x : X) (v : Ambient X) :
    (projectTangent x v).val = tangentProjection x v := rfl

/-- Canonical linear equivalence `Ambient X ≃ₗ[ℝ] tangentSpace x × normalSpace x`. -/
def ambientSplitEquiv (x : X) : Ambient X ≃ₗ[ℝ] tangentSpace x × normalSpace x where
  toFun v := (projectTangent x v, projectNormal x v)
  invFun p := p.1.val + p.2.val
  left_inv v := by
    change tangentProjection x v + (v - tangentProjection x v) = v
    abel
  right_inv p := by
    ext
    · change tangentProjection x (p.1.val + p.2.val) = p.1.val
      rw [map_add, tangentSpace_eq.mp p.1.property, mem_normalSpace_iff.mp p.2.property, add_zero]
    · change p.1.val + p.2.val - tangentProjection x (p.1.val + p.2.val) = p.2.val
      rw [map_add, tangentSpace_eq.mp p.1.property, mem_normalSpace_iff.mp p.2.property, add_zero,
        add_sub_cancel_left]
  map_add' _ _ := by
    ext <;> simp [map_add]
  map_smul' _ _ := by
    ext <;> simp [map_smul]

/-- Continuous linear equivalence `Ambient X ≃L[ℝ] tangentSpace x × normalSpace x`. -/
def ambientSplitCLE (x : X) : Ambient X ≃L[ℝ] tangentSpace x × normalSpace x :=
  (ambientSplitEquiv x).toContinuousLinearEquiv

@[simp]
theorem ambientSplitCLE_apply (x : X) (v : Ambient X) :
    ambientSplitCLE x v = (projectTangent x v, projectNormal x v) := rfl

@[simp]
theorem ambientSplitCLE_symm_apply (x : X) (p : tangentSpace x × normalSpace x) :
    (ambientSplitCLE x).symm p = p.1.val + p.2.val := rfl

/-- Exact dimension splitting `localDim x + finrank (normalSpace x) = finrank (Ambient X)`. -/
theorem finrank_tangentSpace_add_normalSpace (x : X) :
    localDim x + Module.finrank ℝ (normalSpace x) = Module.finrank ℝ (Ambient X) := by
  have h := (ambientSplitEquiv x).finrank_eq
  rw [Module.finrank_prod] at h
  exact h.symm

/-- The local dimension never exceeds the dimension of the ambient space. -/
theorem localDim_le_finrank_ambient (x : X) :
    localDim x ≤ Module.finrank ℝ (Ambient X) := by
  have h := finrank_tangentSpace_add_normalSpace x
  omega

/-- Positive local dimension at any point implies the ambient space is nontrivial. -/
theorem nontrivial_ambient_of_localDim_pos (x : X) (h : 0 < localDim x) :
    Nontrivial (Ambient X) := by
  have hpos : 0 < Module.finrank ℝ (Ambient X) :=
    lt_of_lt_of_le h (localDim_le_finrank_ambient x)
  exact Module.finrank_pos_iff.mp hpos

/-- For a vector space retract, the normal space is trivial. -/
@[simp]
theorem normalSpace_vector (x : E) : normalSpace x = ⊥ := by
  ext v
  change tangentProjection x v = 0 ↔ v = 0
  rw [tangentProjection_apply_vector]

/-- The normal space of a product splits coordinatewise. -/
theorem normalSpace_split {x : X} {y : Y} {p : Ambient (X × Y)} :
    p ∈ normalSpace (x, y) ↔ p.1 ∈ normalSpace x ∧ p.2 ∈ normalSpace y := by
  rw [mem_normalSpace_iff, mem_normalSpace_iff, mem_normalSpace_iff, tangentProjection_mk]
  exact Prod.mk_eq_zero

/-- Linear equivalence `normalSpace (x, y) ≃ₗ[ℝ] normalSpace x × normalSpace y`. -/
def normalPair (x : X) (y : Y) : normalSpace (x, y) ≃ₗ[ℝ] normalSpace x × normalSpace y where
  toFun p :=
    (⟨p.val.1, (normalSpace_split.mp p.property).1⟩,
     ⟨p.val.2, (normalSpace_split.mp p.property).2⟩)
  invFun u := ⟨(u.1.val, u.2.val), normalSpace_split.mpr ⟨u.1.property, u.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension additivity for normal spaces of products. -/
theorem finrank_normalSpace_split (u : X × Y) :
    Module.finrank ℝ (normalSpace u) =
      Module.finrank ℝ (normalSpace u.1) + Module.finrank ℝ (normalSpace u.2) :=
  (normalPair u.1 u.2).finrank_eq.trans Module.finrank_prod

/-- The tangent map of the identity is the identity linear map on `tangentSpace x`. -/
@[simp]
theorem tangentMap_id (x : X) :
    (SmoothAt.id x).tangentMap = LinearMap.id := by
  ext v
  exact tangentSpace_eq.mp v.property

/-- Functoriality (chain rule) of `SmoothAt.tangentMap`. -/
theorem tangentMap_comp {f : X → Y} {g : Y → Z} {x : X}
    (hf : SmoothAt f x) (hg : SmoothAt g (f x)) :
    (hf.thenComp hg).tangentMap = hg.tangentMap.comp hf.tangentMap := by
  ext v
  exact differential_apply_comp hf hg v.val

/-- Congruence of `SmoothAt.tangentMap` for locally equal maps with the same value at `x`. -/
theorem tangentMap_congrNear {f f' : X → Y} {x : X}
    (hf : SmoothAt f x) (hf' : SmoothAt f' x) (h : f' =ᶠ[𝓝 x] f) :
    ∀ v : tangentSpace x, (hf'.tangentMap v).val = (hf.tangentMap v).val := by
  intro v
  exact congrArg (fun L : Ambient X →L[ℝ] Ambient Y ↦ L v.val) (differential_congrNear h)

/-- Compatibility of `SmoothAt.tangentMap` with `Prod.map` and `tangentPair`. -/
theorem tangentMap_prodMap_comm {f : X → Y} {h : W → Z} {x : X} {w : W}
    (hf : SmoothAt f x) (hh : SmoothAt h w) (v : tangentSpace (x, w)) :
    tangentPair (f x) (h w) ((hf.split hh).tangentMap v) =
      (hf.tangentMap (tangentPair x w v).1, hh.tangentMap (tangentPair x w v).2) := by
  have hd : differential (Prod.map f h) (x, w) v.val =
      (differential f x v.val.1, differential h w v.val.2) := by
    rw [differential_split hf hh]
    rfl
  ext
  · exact congrArg Prod.fst hd
  · exact congrArg Prod.snd hd

/-- `d_embed` expressed as an equality of continuous linear maps `Ambient X →L[ℝ] Ambient X`. -/
theorem differential_embed_eq_tangentProjection (x : X) :
    differential (embed (X := X)) x = tangentProjection x := by
  ext v
  exact d_embed x v

/-- `d_retract` expressed as an equality of continuous linear maps `Ambient X →L[ℝ] Ambient X`. -/
theorem differential_retract_eq_tangentProjection [Nonempty X] (x : X) :
    differential (retract (X := X)) (embed x) = tangentProjection x := by
  ext v
  exact d_retract x v

/-- The ambient embedding `embed : X → Ambient X` is an immersion at every point. -/
theorem immersionAt_embed (x : X) : ImmersionAt (embed (X := X)) x := by
  refine ⟨SmoothAt.smooth_embed x, ?_⟩
  intro v hv hdv
  rw [d_embed, tangentSpace_eq.mp hv] at hdv
  exact hdv

/-- The ambient retraction `retract : Ambient X → X` has surjective differential at `embed x`. -/
theorem surjectiveDifferential_retract [Nonempty X] (x : X) :
    SurjectiveDifferential (retract (X := X)) (embed x) := by
  intro w hw
  rw [SmoothRetract.retract_embed] at hw
  refine ⟨w, ?_⟩
  rw [d_retract, tangentSpace_eq.mp hw]

/-- `retract` is a `LeftInverseGerm` for `embed` at every point `x : X`. -/
theorem leftInverseGerm_embed_retract [Nonempty X] (x : X) :
    LeftInverseGerm (embed (X := X)) retract x :=
  ⟨SmoothAt.smooth_embed x, SmoothAt.smooth_retract x,
    Eventually.of_forall SmoothRetract.retract_embed⟩

/-- The ambient embedding `embed : X → Ambient X` is an `EmbeddingOn` the entire space `X`. -/
theorem embeddingOn_embed_univ : EmbeddingOn (embed (X := X)) Set.univ :=
  ⟨fun x _ ↦ immersionAt_embed x, SmoothRetract.isEmbedding.injective.injOn⟩

/-- At `x : X`, the differential of `retract ∘ embed` is `tangentProjection x`. -/
theorem differential_retract_comp_embed [Nonempty X] (x : X) (v : Ambient X) :
    differential (retract (X := X)) (embed x) (differential (embed (X := X)) x v) =
      tangentProjection x v := by
  rw [d_embed, d_retract, tangentProjection_tangentProjection]

/-- For a continuous linear equivalence `M : E ≃L[ℝ] F`, the differential agrees with `M`
via `Calculus.differential_iso`, and its tangent map is bijective. -/
theorem tangentMap_cle_val (M : E ≃L[ℝ] F) (u : E) (v : tangentSpace u) :
    ((SmoothAt.iso M u).tangentMap v).val = M v.val := by
  change differential M u v.val = M v.val
  rw [differential_iso]
  rfl

/-- Product stability of `InjectiveDifferential`. -/
theorem injectiveDifferential_prodMap {f : X → Y} {h : W → Z} {x : X} {w : W}
    (hf : SmoothAt f x) (hh : SmoothAt h w)
    (hinj₁ : InjectiveDifferential f x) (hinj₂ : InjectiveDifferential h w) :
    InjectiveDifferential (Prod.map f h) (x, w) := by
  intro v hv hdv
  rw [tangentSpace_split] at hv
  rw [differential_split hf hh] at hdv
  have h1 : differential f x v.1 = 0 := congrArg Prod.fst hdv
  have h2 : differential h w v.2 = 0 := congrArg Prod.snd hdv
  exact Prod.ext (hinj₁ v.1 hv.1 h1) (hinj₂ v.2 hv.2 h2)

/-- Product stability of `SurjectiveDifferential`. -/
theorem surjectiveDifferential_prodMap {f : X → Y} {h : W → Z} {x : X} {w : W}
    (hf : SmoothAt f x) (hh : SmoothAt h w)
    (hsurj₁ : SurjectiveDifferential f x) (hsurj₂ : SurjectiveDifferential h w) :
    SurjectiveDifferential (Prod.map f h) (x, w) := by
  intro v hv
  rw [tangentSpace_split] at hv
  obtain ⟨u₁, hu₁⟩ := hsurj₁ v.1 hv.1
  obtain ⟨u₂, hu₂⟩ := hsurj₂ v.2 hv.2
  refine ⟨(u₁, u₂), ?_⟩
  rw [differential_split hf hh]
  exact Prod.ext hu₁ hu₂

/-- Rank preservation for an immersion: `finrank (range df) = localDim x`. -/
theorem finrank_range_tangentMap_of_injective {f : X → Y} {x : X}
    (hf : SmoothAt f x) (hinj : InjectiveDifferential f x) :
    Module.finrank ℝ (LinearMap.range hf.tangentMap) = localDim x :=
  LinearMap.finrank_range_of_inj (hf.injective_tangentMap_iff.mp hinj)

/-- Rank preservation for a submersion: `finrank (range df) = localDim (f x)`. -/
theorem finrank_range_tangentMap_of_surjective {f : X → Y} {x : X}
    (hf : SmoothAt f x) (hsurj : SurjectiveDifferential f x) :
    Module.finrank ℝ (LinearMap.range hf.tangentMap) = localDim (f x) := by
  rw [LinearMap.range_eq_top.mpr (hf.surjective_tangentMap_iff.mp hsurj), finrank_top]
  rfl

/-- Rank-nullity identity for a submersion:
`finrank (ker df) + localDim (f x) = localDim x`. -/
theorem finrank_ker_add_target_of_surjective {f : X → Y} {x : X}
    (hf : SmoothAt f x) (hsurj : SurjectiveDifferential f x) :
    Module.finrank ℝ (LinearMap.ker hf.tangentMap) + localDim (f x) = localDim x := by
  have h := LinearMap.finrank_range_add_finrank_ker hf.tangentMap
  rw [finrank_range_tangentMap_of_surjective hf hsurj, add_comm] at h
  exact h

/-- Explicit tangent-space linear equivalence induced by `LocalDiffeoAt`. -/
def tangentEquivOfLocalDiffeo {f : X → Y} {x : X} (a : LocalDiffeoAt f x) :
    tangentSpace x ≃ₗ[ℝ] tangentSpace (f x) :=
  LinearEquiv.ofBijective a.smoothAt.tangentMap
    ⟨a.smoothAt.injective_tangentMap_iff.mp a.injectiveDifferential,
     a.smoothAt.surjective_tangentMap_iff.mp a.surjectiveDifferential⟩

/-- Continuous linear equivalence on tangent spaces induced by `LocalDiffeoAt`. -/
def tangentCLEOfLocalDiffeo {f : X → Y} {x : X} (a : LocalDiffeoAt f x) :
    tangentSpace x ≃L[ℝ] tangentSpace (f x) :=
  (tangentEquivOfLocalDiffeo a).toContinuousLinearEquiv

@[simp]
theorem tangentEquivOfLocalDiffeo_apply {f : X → Y} {x : X} (a : LocalDiffeoAt f x)
    (v : tangentSpace x) :
    (tangentEquivOfLocalDiffeo a v).val = differential f x v.val := rfl

/-- `tangentEquivOfLocalDiffeo` sends `LocalDiffeoAt.id` to `LinearEquiv.refl`. -/
@[simp]
theorem tangentEquivOfLocalDiffeo_id (x : X) :
    tangentEquivOfLocalDiffeo (LocalDiffeoAt.id x) = LinearEquiv.refl ℝ (tangentSpace x) := by
  ext v
  exact tangentSpace_eq.mp v.property

/-- Functoriality of `tangentEquivOfLocalDiffeo` under composition (`LocalDiffeoAt.join`). -/
theorem tangentEquivOfLocalDiffeo_join {f : X → Y} {g : Y → Z} {x : X}
    (a : LocalDiffeoAt f x) (b : LocalDiffeoAt g (f x)) :
    tangentEquivOfLocalDiffeo (a.join b) =
      (tangentEquivOfLocalDiffeo a).trans (tangentEquivOfLocalDiffeo b) := by
  ext v
  exact differential_apply_comp a.smoothAt b.smoothAt v.val

/-- Functoriality of `tangentEquivOfLocalDiffeo` under products (`LocalDiffeoAt.prodMap`). -/
theorem tangentEquivOfLocalDiffeo_prodMap {f : X → Y} {h : W → Z} {x : X} {w : W}
    (a : LocalDiffeoAt f x) (b : LocalDiffeoAt h w) (v : tangentSpace (x, w)) :
    tangentPair (f x) (h w) (tangentEquivOfLocalDiffeo (a.prodMap b) v) =
      (tangentEquivOfLocalDiffeo a (tangentPair x w v).1,
       tangentEquivOfLocalDiffeo b (tangentPair x w v).2) :=
  tangentMap_prodMap_comm a.smoothAt b.smoothAt v

/-- The inverse of `tangentEquivOfLocalDiffeo` for an `InverseGerms` pair is the tangent
equivalence of the inverse germ. -/
theorem tangentEquivOfLocalDiffeo_symm_eq {f : X → Y} {g : Y → X} {x : X}
    (a : InverseGerms f g x) (w : tangentSpace (f x)) :
    ((tangentEquivOfLocalDiffeo a.localDiffeoAt).symm w).val =
      differential g (f x) w.val := by
  set u := (tangentEquivOfLocalDiffeo a.localDiffeoAt).symm w
  have hu : differential f x u.val = w.val :=
    congrArg Subtype.val ((tangentEquivOfLocalDiffeo a.localDiffeoAt).apply_symm_apply w)
  have hcomp := a.toLeftInverseGerm.differential_comp_eq u.val
  rw [hu, tangentSpace_eq.mp u.property] at hcomp
  exact hcomp.symm

/-- For a submersion `f : X → Y` at `x`, `SurjectiveDifferential.split` yields an explicit
direct-sum splitting `tangentSpace x ≃ₗ[ℝ] ker(df) × tangentSpace (f x)`. -/
theorem exists_tangentSpace_split_of_surjective {f : X → Y} {x : X}
    (hf : SmoothAt f x) (hsurj : SurjectiveDifferential f x) :
    ∃ (sec : tangentSpace (f x) →L[ℝ] tangentSpace x),
      (∀ w, hf.tangentMap (sec w) = w) ∧
      Nonempty (tangentSpace x ≃ₗ[ℝ] LinearMap.ker hf.tangentMap × tangentSpace (f x)) := by
  obtain ⟨M, hM⟩ := hsurj.split hf
  let sec : tangentSpace (f x) →L[ℝ] tangentSpace x :=
    (projectTangent x).comp (M.comp (tangentSpace (f x)).subtypeL)
  have hsec : ∀ w : tangentSpace (f x), hf.tangentMap (sec w) = w := by
    intro w
    apply Subtype.ext
    change differential f x (tangentProjection x (M w.val)) = w.val
    rw [hf.differential_project, hM w.val, tangentSpace_eq.mp w.property]
  let e : tangentSpace x ≃ₗ[ℝ] LinearMap.ker hf.tangentMap × tangentSpace (f x) :=
    { toFun := fun v ↦
        (⟨v - sec (hf.tangentMap v), by
          rw [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩,
         hf.tangentMap v)
      invFun := fun p ↦ p.1.val + sec p.2
      left_inv := fun v ↦ by
        change (v - sec (hf.tangentMap v)) + sec (hf.tangentMap v) = v
        abel
      right_inv := fun p ↦ by
        have hker : hf.tangentMap p.1.val = 0 := LinearMap.mem_ker.mp p.1.property
        have hsum : hf.tangentMap (p.1.val + sec p.2) = p.2 := by
          rw [map_add, hker, zero_add, hsec]
        ext
        · change (p.1.val + sec p.2 - sec (hf.tangentMap (p.1.val + sec p.2))).val = p.1.val.val
          rw [hsum, add_sub_cancel_right]
        · exact congrArg Subtype.val hsum
      map_add' := fun u v ↦ by
        ext
        · change (u + v - sec (hf.tangentMap (u + v))).val =
            (u - sec (hf.tangentMap u)).val + (v - sec (hf.tangentMap v)).val
          simp only [map_add, Submodule.coe_add, Submodule.coe_sub]
          abel
        · simp [map_add]
      map_smul' := fun r v ↦ by
        ext
        · change (r • v - sec (hf.tangentMap (r • v))).val =
            r • (v - sec (hf.tangentMap v)).val
          simp only [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_sub, smul_sub]
        · simp [map_smul] }
  exact ⟨sec, hsec, ⟨e⟩⟩

/-- For an immersion `f : X → Y` at `x`, `InjectiveDifferential.split` yields an explicit
tangent-space left inverse `ret : tangentSpace (f x) →L[ℝ] tangentSpace x` and a direct-sum
splitting `tangentSpace (f x) ≃ₗ[ℝ] tangentSpace x × ker(ret)`. -/
theorem exists_tangentSpace_split_of_injective {f : X → Y} {x : X}
    (hf : SmoothAt f x) (hinj : InjectiveDifferential f x) :
    ∃ (ret : tangentSpace (f x) →L[ℝ] tangentSpace x),
      (∀ v, ret (hf.tangentMap v) = v) ∧
      IsCompl (LinearMap.range hf.tangentMap) (LinearMap.ker ret.toLinearMap) ∧
      Nonempty (tangentSpace (f x) ≃ₗ[ℝ] tangentSpace x × LinearMap.ker ret.toLinearMap) := by
  obtain ⟨M, hM⟩ := hinj.split hf
  let ret : tangentSpace (f x) →L[ℝ] tangentSpace x :=
    (projectTangent x).comp (M.comp (tangentSpace (f x)).subtypeL)
  have hret : ∀ v : tangentSpace x, ret (hf.tangentMap v) = v := by
    intro v
    apply Subtype.ext
    change tangentProjection x (M (differential f x v.val)) = v.val
    rw [hM v.val, tangentProjection_tangentProjection, tangentSpace_eq.mp v.property]
  have hcompl : IsCompl (LinearMap.range hf.tangentMap) (LinearMap.ker ret.toLinearMap) := by
    constructor
    · rw [disjoint_iff]
      ext w
      simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨v, rfl⟩, h0⟩
        have hv : v = 0 := by simpa [hret] using h0
        rw [hv, map_zero]
      · rintro rfl
        exact ⟨⟨0, map_zero _⟩, map_zero _⟩
    · rw [codisjoint_iff]
      ext w
      simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
      refine ⟨hf.tangentMap (ret w), ⟨ret w, rfl⟩, w - hf.tangentMap (ret w), ?_, by abel⟩
      rw [LinearMap.mem_ker]
      change ret (w - hf.tangentMap (ret w)) = 0
      rw [map_sub, hret, sub_self]
  let e : tangentSpace (f x) ≃ₗ[ℝ] tangentSpace x × LinearMap.ker ret.toLinearMap :=
    { toFun := fun w ↦
        (ret w, ⟨w - hf.tangentMap (ret w), by
          rw [LinearMap.mem_ker]
          change ret (w - hf.tangentMap (ret w)) = 0
          rw [map_sub, hret, sub_self]⟩)
      invFun := fun p ↦ hf.tangentMap p.1 + p.2.val
      left_inv := fun w ↦ by
        change hf.tangentMap (ret w) + (w - hf.tangentMap (ret w)) = w
        abel
      right_inv := fun p ↦ by
        have hker : ret p.2.val = 0 := LinearMap.mem_ker.mp p.2.property
        have hsum : ret (hf.tangentMap p.1 + p.2.val) = p.1 := by
          rw [map_add, hret, hker, add_zero]
        ext
        · exact congrArg Subtype.val hsum
        · change (hf.tangentMap p.1 + p.2.val -
            hf.tangentMap (ret (hf.tangentMap p.1 + p.2.val))).val = p.2.val.val
          rw [hsum, add_sub_cancel_left]
      map_add' := fun u v ↦ by
        ext
        · simp [map_add]
        · change (u + v - hf.tangentMap (ret (u + v))).val =
            (u - hf.tangentMap (ret u)).val + (v - hf.tangentMap (ret v)).val
          simp only [map_add, Submodule.coe_add, Submodule.coe_sub]
          abel
      map_smul' := fun r w ↦ by
        ext
        · simp [map_smul]
        · change (r • w - hf.tangentMap (ret (r • w))).val =
            r • (w - hf.tangentMap (ret w)).val
          simp only [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_sub, smul_sub] }
  exact ⟨ret, hret, hcompl, ⟨e⟩⟩

/-- Bundled tangent-space and ambient-splitting package for a `SmoothRetract` at a point `x : X`. -/
structure RetractDifferentialPackage (X : Type) [TopologicalSpace X] [SmoothRetract X]
    (x : X) where
  /-- The continuous linear equivalence `Ambient X ≃L[ℝ] tangentSpace x × normalSpace x`. -/
  ambientSplit : Ambient X ≃L[ℝ] tangentSpace x × normalSpace x
  /-- Direct-sum complementarity of `tangentSpace x` and `normalSpace x`. -/
  isCompl : IsCompl (tangentSpace x) (normalSpace x)
  /-- Exact finrank sum `localDim x + finrank (normalSpace x) = finrank (Ambient X)`. -/
  finrank_split : localDim x + Module.finrank ℝ (normalSpace x) = Module.finrank ℝ (Ambient X)
  /-- `d_embed` equals `tangentProjection x`. -/
  d_embed_eq : differential (embed (X := X)) x = tangentProjection x
  /-- `d_retract` equals `tangentProjection x` (witnessed by `Nonempty X := ⟨x⟩`). -/
  d_retract_eq : differential (@retract X _ _ ⟨x⟩) (embed x) = tangentProjection x
  /-- `embed` is an immersion at `x`. -/
  embed_immersion : ImmersionAt (embed (X := X)) x
  /-- `retract` is a submersion at `embed x`. -/
  retract_submersion : SurjectiveDifferential (@retract X _ _ ⟨x⟩) (embed x)

namespace RetractDifferentialPackage

/-- Canonical constructor of `RetractDifferentialPackage` at any point `x : X`. -/
def mkAt (x : X) : RetractDifferentialPackage X x := by
  haveI : Nonempty X := ⟨x⟩
  exact
    { ambientSplit := ambientSplitCLE x
      isCompl := isCompl_tangentSpace_normalSpace x
      finrank_split := finrank_tangentSpace_add_normalSpace x
      d_embed_eq := differential_embed_eq_tangentProjection x
      d_retract_eq := differential_retract_eq_tangentProjection x
      embed_immersion := immersionAt_embed x
      retract_submersion := surjectiveDifferential_retract x }

/-- Product compatibility of `RetractDifferentialPackage`: combines `x : X` and `y : Y` into
`(x, y) : X × Y`, with additive local and normal dimensions. -/
theorem prod_dim_split (_P : RetractDifferentialPackage X x)
    (_Q : RetractDifferentialPackage Y y) :
    localDim (x, y) = localDim x + localDim y ∧
    Module.finrank ℝ (normalSpace (x, y)) =
      Module.finrank ℝ (normalSpace x) + Module.finrank ℝ (normalSpace y) :=
  ⟨localDim_split (x, y), finrank_normalSpace_split (x, y)⟩

end RetractDifferentialPackage

/-- Bundled functorial differential package for a smooth map `f : X → Y` at `x : X`, carrying
source/target `RetractDifferentialPackage`s together with the restricted tangent map. -/
structure SmoothMapDifferentialPackage (f : X → Y) (x : X) where
  /-- Smoothness of `f` at `x`. -/
  smoothAt : SmoothAt f x
  /-- Source retract differential package at `x`. -/
  sourcePkg : RetractDifferentialPackage X x
  /-- Target retract differential package at `f x`. -/
  targetPkg : RetractDifferentialPackage Y (f x)
  /-- The restricted tangent linear map `tangentSpace x →ₗ[ℝ] tangentSpace (f x)`. -/
  tangentMap : tangentSpace x →ₗ[ℝ] tangentSpace (f x)
  /-- `tangentMap` agrees with `smoothAt.tangentMap`. -/
  tangentMap_eq : tangentMap = smoothAt.tangentMap

namespace SmoothMapDifferentialPackage

/-- Construct a `SmoothMapDifferentialPackage` from `SmoothAt f x`. -/
def ofSmoothAt {f : X → Y} {x : X} (hf : SmoothAt f x) :
    SmoothMapDifferentialPackage f x where
  smoothAt := hf
  sourcePkg := RetractDifferentialPackage.mkAt x
  targetPkg := RetractDifferentialPackage.mkAt (f x)
  tangentMap := hf.tangentMap
  tangentMap_eq := rfl

/-- Identity morphism package at `x : X`. -/
def id (x : X) : SmoothMapDifferentialPackage (fun u : X ↦ u) x :=
  ofSmoothAt (SmoothAt.id x)

/-- Composition of `SmoothMapDifferentialPackage`s. -/
def comp {f : X → Y} {g : Y → Z} {x : X}
    (P : SmoothMapDifferentialPackage f x)
    (Q : SmoothMapDifferentialPackage g (f x)) :
    SmoothMapDifferentialPackage (g ∘ f) x :=
  ofSmoothAt (P.smoothAt.thenComp Q.smoothAt)

/-- Product of `SmoothMapDifferentialPackage`s. -/
def prod {f : X → Y} {h : W → Z} {x : X} {w : W}
    (P : SmoothMapDifferentialPackage f x)
    (Q : SmoothMapDifferentialPackage h w) :
    SmoothMapDifferentialPackage (Prod.map f h) (x, w) :=
  ofSmoothAt (P.smoothAt.split Q.smoothAt)

/-- Functoriality on compositions. -/
theorem comp_tangentMap {f : X → Y} {g : Y → Z} {x : X}
    (P : SmoothMapDifferentialPackage f x)
    (Q : SmoothMapDifferentialPackage g (f x)) :
    (P.comp Q).tangentMap = Q.tangentMap.comp P.tangentMap := by
  rw [P.tangentMap_eq, Q.tangentMap_eq]
  exact tangentMap_comp P.smoothAt Q.smoothAt

/-- Functoriality on products intertwined by `tangentPair`. -/
theorem prod_tangentMap_comm {f : X → Y} {h : W → Z} {x : X} {w : W}
    (P : SmoothMapDifferentialPackage f x)
    (Q : SmoothMapDifferentialPackage h w) (v : tangentSpace (x, w)) :
    tangentPair (f x) (h w) ((P.prod Q).tangentMap v) =
      (P.tangentMap (tangentPair x w v).1, Q.tangentMap (tangentPair x w v).2) := by
  rw [P.tangentMap_eq, Q.tangentMap_eq]
  exact tangentMap_prodMap_comm P.smoothAt Q.smoothAt v

/-- Package for a continuous linear equivalence `M : E ≃L[ℝ] F` via `Calculus.differential_iso`. -/
def ofCLE (M : E ≃L[ℝ] F) (u : E) : SmoothMapDifferentialPackage (⇑M) u :=
  ofSmoothAt (SmoothAt.iso M u)

/-- For a continuous linear equivalence `M : E ≃L[ℝ] F`, the package tangent map agrees with `M`
and preserves finrank. -/
theorem ofCLE_rank_eq (M : E ≃L[ℝ] F) (u : E) :
    (∀ v : tangentSpace u, ((ofCLE M u).tangentMap v).val = M v.val) ∧
    Module.finrank ℝ (LinearMap.range (ofCLE M u).tangentMap) = Module.finrank ℝ E := by
  refine ⟨fun v ↦ tangentMap_cle_val M u v, ?_⟩
  have hld : LocalDiffeoAt (⇑M) u := LocalDiffeoAt.lin M u
  have hrank := finrank_range_tangentMap_of_injective hld.smoothAt hld.injectiveDifferential
  rw [localDim_eq_finrank] at hrank
  exact hrank

end SmoothMapDifferentialPackage

end RetractDifferential

/-!
## Section 3: Track Immersion, Embedding & Compact-Open Germ Extension
-/

section EmbeddingTrackAndCompactOpen

open OAI.GeometricTopology.SmoothEmbedding
open OAI.DifferentialTopology

variable {X Y Z W V E : Type}

/-- The track of the second projection is the identity on `Z × X`. -/
@[simp]
theorem track_snd : track (fun w : Z × X ↦ w.2) = id := rfl

/-- Composition law for tracks of parameterized maps:
`track (fun (z, x) ↦ h (z, g (z, x))) = track h ∘ track g`. -/
theorem track_comp (g : Z × X → Y) (h : Z × Y → W) :
    track (fun w : Z × X ↦ h (w.1, g w)) = track h ∘ track g := rfl

/-- The track of a parameter-independent map `f : X → Y` equals `Prod.map id f`. -/
theorem track_const_param (f : X → Y) :
    track (fun w : Z × X ↦ f w.2) = Prod.map (id : Z → Z) f := rfl

variable
  [TopologicalSpace X] [SmoothRetract X]
  [TopologicalSpace Y] [SmoothRetract Y]
  [TopologicalSpace Z] [SmoothRetract Z]
  [TopologicalSpace W] [SmoothRetract W]
  [TopologicalSpace V] [SmoothRetract V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bridging `LocalDiffeoAt.prodMap` and `LocalDiffeoAt.track`: taking the product of a
track local diffeomorphism with an independent local diffeomorphism preserves `LocalDiffeoAt`. -/
theorem localDiffeoAt_track_prodMap {g : Z × X → Y} {f : W → V} {z : Z} {x : X} {w : W}
    (hg_slice : LocalDiffeoAt (fun u ↦ g (z, u)) x) (hg : SmoothAt g (z, x))
    (hf : LocalDiffeoAt f w) :
    LocalDiffeoAt (Prod.map (track g) f) ((z, x), w) :=
  (hg_slice.track hg).prodMap hf

/-- Bridging `LocalDiffeoAt.prodMap` and `LocalDiffeoAt.track` on parameter-independent families. -/
theorem localDiffeoAt_track_of_const_param {f : X → Y} {z : Z} {x : X}
    (hf : LocalDiffeoAt f x) :
    LocalDiffeoAt (track (fun w : Z × X ↦ f w.2)) (z, x) := by
  rw [track_const_param]
  exact (LocalDiffeoAt.id z).prodMap hf

/-- Parameterized immersion track theorem: if `g : Z × X → Y` is smooth at `(z, x)` and the
slice `u ↦ g (z, u)` is an immersion at `x`, then there exists a parameterized map
`h : Z × Y → X` such that `track h` is a `LeftInverseGerm` of `track g` at `(z, x)` and the
slice `y ↦ h (z, y)` is a `LeftInverseGerm` of `u ↦ g (z, u)` at `x`. -/
theorem exists_track_leftInverseGerm {g : Z × X → Y} {z : Z} {x : X}
    (hslice : ImmersionAt (fun u ↦ g (z, u)) x) (hsmooth : SmoothAt g (z, x)) :
    ∃ h : Z × Y → X,
      SmoothAt h (z, g (z, x)) ∧
      LeftInverseGerm (track g) (track h) (z, x) ∧
      LeftInverseGerm (fun u ↦ g (z, u)) (fun y ↦ h (z, y)) x := by
  obtain ⟨k, hk⟩ := (hslice.track hsmooth).exists_leftInverseGerm
  let h : Z × Y → X := Prod.snd ∘ k
  have hh : SmoothAt h (z, g (z, x)) := hk.inverseSmoothAt.thenComp (SmoothAt.snd _)
  have htrack_left : LeftInverseGerm (track g) (track h) (z, x) := by
    refine ⟨hsmooth.track, hh.track, ?_⟩
    filter_upwards [hk.leftInverseNear] with w hw
    have hsnd : (k (track g w)).2 = w.2 := congrArg Prod.snd hw
    exact Prod.ext rfl hsnd
  have hslice_left : LeftInverseGerm (fun u ↦ g (z, u)) (fun y ↦ h (z, y)) x := by
    refine ⟨hsmooth.right, hh.right, ?_⟩
    have htend : Tendsto (fun u : X ↦ (z, u)) (𝓝 x) (𝓝 (z, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [htend.eventually hk.leftInverseNear] with u hu
    exact congrArg Prod.snd hu
  exact ⟨h, hh, htrack_left, hslice_left⟩

/-- Parameterized local-diffeomorphism track theorem: if `g : Z × X → Y` is smooth at `(z, x)`
and the slice `u ↦ g (z, u)` is a local diffeomorphism at `x`, then there exists a parameterized
map `h : Z × Y → X` whose track `track h` is a two-sided `InverseGerms` of `track g` at `(z, x)`,
and whose slice `y ↦ h (z, y)` is an `InverseGerms` of `u ↦ g (z, u)` at `x`. -/
theorem exists_track_inverseGerms {g : Z × X → Y} {z : Z} {x : X}
    (hslice : LocalDiffeoAt (fun u ↦ g (z, u)) x) (hsmooth : SmoothAt g (z, x)) :
    ∃ h : Z × Y → X,
      SmoothAt h (z, g (z, x)) ∧
      InverseGerms (track g) (track h) (z, x) ∧
      InverseGerms (fun u ↦ g (z, u)) (fun y ↦ h (z, y)) x := by
  obtain ⟨k, hk⟩ := (hslice.track hsmooth).inverseGerms
  let h : Z × Y → X := Prod.snd ∘ k
  have hh : SmoothAt h (z, g (z, x)) := hk.inverseSmoothAt.thenComp (SmoothAt.snd _)
  have htrack_eq : track h =ᶠ[𝓝 (z, g (z, x))] k := by
    filter_upwards [hk.rightInverseNear] with q hq
    have hfst : (k q).1 = q.1 := congrArg Prod.fst hq
    exact Prod.ext hfst.symm rfl
  have htrack_inv : InverseGerms (track g) (track h) (z, x) :=
    hk.congrNear EventuallyEq.rfl htrack_eq
  have hslice_inv : InverseGerms (fun u ↦ g (z, u)) (fun y ↦ h (z, y)) x := by
    refine ⟨⟨hsmooth.right, hh.right, ?_⟩, ?_⟩
    · have htend : Tendsto (fun u : X ↦ (z, u)) (𝓝 x) (𝓝 (z, x)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [htend.eventually hk.leftInverseNear] with u hu
      exact congrArg Prod.snd hu
    · have htend : Tendsto (fun y : Y ↦ (z, y)) (𝓝 (g (z, x))) (𝓝 (z, g (z, x))) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [htend.eventually hk.rightInverseNear] with y hy
      have hfst : (k (z, y)).1 = z := congrArg Prod.fst hy
      have hsnd : g (k (z, y)) = y := congrArg Prod.snd hy
      have hpair : (z, (k (z, y)).2) = k (z, y) := Prod.ext hfst.symm rfl
      change g (z, (k (z, y)).2) = y
      rw [hpair]
      exact hsnd
  exact ⟨h, hh, htrack_inv, hslice_inv⟩

omit [SmoothRetract X] [SmoothRetract Y] [SmoothRetract Z] in
/-- Continuity of a parameterized family `g : Z × X → Y` at `{z₀} ×ˢ K` yields convergence of
the slices `z ↦ g (z, ·)` to `g (z₀, ·)` in `compactOpenNhds K`. -/
theorem tendsto_compactOpenNhds_of_continuousAt {g : Z × X → Y} {K : Set X} {z₀ : Z}
    (hg : ∀ x ∈ K, ContinuousAt g (z₀, x)) :
    Tendsto (fun z ↦ fun x ↦ g (z, x)) (𝓝 z₀) (compactOpenNhds K (fun x ↦ g (z₀, x))) := by
  refine reach_compactOpenNhds (fun x hx ↦ ?_)
  have hle : 𝓝 z₀ ×ˢ 𝓝[K] x ≤ 𝓝 (z₀, x) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
  exact (hg x hx).tendsto.mono_left hle

/-- Uniform graph-neighborhood stability for smooth families via `compactOpenNhds_uniform`:
any open/neighborhood predicate `u : X × Y → Prop` holding near the graph of `g (z₀, ·)` over a
compact set `K` holds uniformly for all slices `g (z, ·)` with `z` sufficiently close to `z₀`. -/
theorem eventually_uniform_on_compact_of_smooth_family {g : Z × X → Y} {K : Set X} {z₀ : Z}
    {u : X × Y → Prop} (hK : IsCompact K) (hg : ∀ x ∈ K, SmoothAt g (z₀, x))
    (hu : ∀ x ∈ K, ∀ᶠ p in 𝓝 (x, g (z₀, x)), u p) :
    ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K, u (x, g (z, x)) := by
  have hcont : ContinuousOn (fun x ↦ g (z₀, x)) K :=
    fun x hx ↦ (hg x hx).right.continuousAt.continuousWithinAt
  have hunif := compactOpenNhds_uniform hK hcont hu
  have htend := tendsto_compactOpenNhds_of_continuousAt (fun x hx ↦ (hg x hx).continuousAt)
  exact htend.eventually hunif

/-- Stability of a smooth family of embeddings over a compact parameter set `I` and compact
domain `K`: the track extends to an open neighborhood `W ⊇ I ×ˢ K` on which it is an
`EmbeddingOn`, and around every `z₀ ∈ I` there exist an open neighborhood `V ∈ 𝓝 z₀` and a
compact neighborhood `L ∈ 𝓝ˢ K` on which every slice `g (z, ·)` (`z ∈ V`) is an `EmbeddingOn`. -/
theorem embeddingOn_track_open_stability {I : Set Z} {K : Set X} {g : Z × X → Y}
    (hI : IsCompact I) (hK : IsCompact K)
    (hslice : ∀ z ∈ I, EmbeddingOn (fun x ↦ g (z, x)) K)
    (hsmooth : ∀ w ∈ I ×ˢ K, SmoothAt g w) :
    ∃ W : Set (Z × X),
      IsOpen W ∧
      I ×ˢ K ⊆ W ∧
      EmbeddingOn (track g) W ∧
      ∀ z₀ ∈ I, ∃ (V : Set Z) (L : Set X),
        IsOpen V ∧ z₀ ∈ V ∧ IsCompact L ∧ L ∈ 𝓝ˢ K ∧
        V ×ˢ L ⊆ W ∧
        ∀ z ∈ V, EmbeddingOn (fun x ↦ g (z, x)) L := by
  have htrack : EmbeddingOn (track g) (I ×ˢ K) := EmbeddingOn.track hslice hsmooth
  obtain ⟨W, hWopen, hWsub, hWemb⟩ := htrack.extends_to_open (hI.prod hK)
  refine ⟨W, hWopen, hWsub, hWemb, fun z₀ hz₀ ↦ ?_⟩
  have hmem : W ∈ 𝓝 z₀ ×ˢ 𝓝ˢ K := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq hK]
    exact hWopen.mem_nhdsSet.mpr ((prod_mono (singleton_subset_iff.mpr hz₀) Subset.rfl).trans hWsub)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hmem
  obtain ⟨L, hLcomp, hLnhds, hLB⟩ :=
    exists_compact_nhdsSet_forall hK (p := fun x ↦ x ∈ B) (mem_nhdsSet_iff_forall.mp hB)
  have hVL : interior A ×ˢ L ⊆ W :=
    (prod_mono interior_subset hLB).trans hAB
  refine ⟨interior A, L, isOpen_interior, mem_interior_iff_mem_nhds.mpr hA, hLcomp, hLnhds,
    hVL, fun z hz ↦ (hWemb.mono hVL).of_track z hz⟩

/-- Global parameterized left-inverse germ theorem for an embedding track over compact
`I ×ˢ K`: bridging `EmbeddingOn.track` and `SmoothOn.EmbeddingOn.exists_leftInverseGerms`
to construct a single smooth parameterized left-inverse `h : Z × Y → X` whose track and every
individual slice give `LeftInverseGerm`s across `I ×ˢ K`. -/
theorem exists_track_leftInverseGerms_of_embeddingOn [Nonempty Z] [Nonempty X]
    {I : Set Z} {K : Set X} {g : Z × X → Y}
    (hI : IsCompact I) (hK : IsCompact K)
    (hslice : ∀ z ∈ I, EmbeddingOn (fun x ↦ g (z, x)) K)
    (hsmooth : ∀ w ∈ I ×ˢ K, SmoothAt g w) :
    ∃ h : Z × Y → X,
      (∀ w ∈ I ×ˢ K, SmoothAt h (w.1, g w)) ∧
      (∀ w ∈ I ×ˢ K, LeftInverseGerm (track g) (track h) w) ∧
      (∀ z ∈ I, ∀ x ∈ K, LeftInverseGerm (fun u ↦ g (z, u)) (fun y ↦ h (z, y)) x) := by
  have htrack : EmbeddingOn (track g) (I ×ˢ K) := EmbeddingOn.track hslice hsmooth
  obtain ⟨k, hk⟩ := htrack.exists_leftInverseGerms (hI.prod hK)
  let h : Z × Y → X := Prod.snd ∘ k
  have hh : ∀ w ∈ I ×ˢ K, SmoothAt h (w.1, g w) :=
    fun w hw ↦ (hk w hw).inverseSmoothAt.thenComp (SmoothAt.snd _)
  refine ⟨h, hh, fun w hw ↦ ?_, fun z hz x hx ↦ ?_⟩
  · refine ⟨(hsmooth w hw).track, (hh w hw).track, ?_⟩
    filter_upwards [(hk w hw).leftInverseNear] with q hq
    have hsnd : (k (track g q)).2 = q.2 := congrArg Prod.snd hq
    exact Prod.ext rfl hsnd
  · have hw : (z, x) ∈ I ×ˢ K := ⟨hz, hx⟩
    refine ⟨(hsmooth (z, x) hw).right, (hh (z, x) hw).right, ?_⟩
    have htend : Tendsto (fun u : X ↦ (z, u)) (𝓝 x) (𝓝 (z, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [htend.eventually (hk (z, x) hw).leftInverseNear] with u hu
    exact congrArg Prod.snd hu

/-- For a smooth family of diffeomorphisms (`DiffeoOn`) over compact `I ×ˢ K`, the track
extends to an `OpenPartialHomeomorph (Z × X) (Z × Y)` that is a `DiffeoOn` on its open source
and whose inverse is a `DiffeoOn` on its open target. -/
theorem exists_track_partialHomeomorph_of_diffeoOn [Nonempty Z] [Nonempty X]
    {I : Set Z} {K : Set X} {g : Z × X → Y}
    (hI : IsCompact I) (hK : IsCompact K)
    (hslice : ∀ z ∈ I, DiffeoOn (fun x ↦ g (z, x)) K)
    (hsmooth : ∀ w ∈ I ×ˢ K, SmoothAt g w) :
    ∃ e : OpenPartialHomeomorph (Z × X) (Z × Y),
      I ×ˢ K ⊆ e.source ∧
      DiffeoOn (⇑e) e.source ∧
      DiffeoOn (⇑e.symm) e.target ∧
      (⇑e) = track g := by
  have htrack : DiffeoOn (track g) (I ×ˢ K) := DiffeoOn.track hslice hsmooth
  obtain ⟨e, hsub, hdiffeo, he⟩ := htrack.extends_to_partialHomeomorph (hI.prod hK)
  exact ⟨e, hsub, hdiffeo, hdiffeo.symm, he⟩

/-- Bundled parameterized embedding-track stability and left-inverse-germ package over
compact `I ⊆ Z` and `K ⊆ X`. -/
structure EmbeddingTrackPackage (I : Set Z) (K : Set X) (g : Z × X → Y) where
  /-- Compactness of the parameter set `I`. -/
  isCompact_param : IsCompact I
  /-- Compactness of the domain `K`. -/
  isCompact_domain : IsCompact K
  /-- Smoothness of `g` along `I ×ˢ K`. -/
  smoothOn_prod : ∀ w ∈ I ×ˢ K, SmoothAt g w
  /-- Each slice `g (z, ·)` (`z ∈ I`) is an embedding on `K`. -/
  slice_embeddingOn : ∀ z ∈ I, EmbeddingOn (fun x ↦ g (z, x)) K
  /-- The track `track g` is an embedding on `I ×ˢ K`. -/
  track_embeddingOn : EmbeddingOn (track g) (I ×ˢ K)
  /-- Open neighborhood `openExt ⊇ I ×ˢ K` on which `track g` remains an embedding. -/
  openExt : Set (Z × X)
  /-- Openness of `openExt`. -/
  isOpen_openExt : IsOpen openExt
  /-- `I ×ˢ K` is contained in `openExt`. -/
  subset_openExt : I ×ˢ K ⊆ openExt
  /-- `track g` is an `EmbeddingOn` on `openExt`. -/
  openExt_embeddingOn : EmbeddingOn (track g) openExt
  /-- Parameterized smooth left-inverse map `h : Z × Y → X`. -/
  leftInverse : Z × Y → X
  /-- Smoothness of `leftInverse` along the image of `track g` over `I ×ˢ K`. -/
  leftInverse_smoothAt : ∀ w ∈ I ×ˢ K, SmoothAt leftInverse (w.1, g w)
  /-- Track-level `LeftInverseGerm` at every point of `I ×ˢ K`. -/
  track_leftInverseGerm : ∀ w ∈ I ×ˢ K, LeftInverseGerm (track g) (track leftInverse) w
  /-- Slice-level `LeftInverseGerm` for every `z ∈ I` and `x ∈ K`. -/
  slice_leftInverseGerm :
    ∀ z ∈ I, ∀ x ∈ K, LeftInverseGerm (fun u ↦ g (z, u)) (fun y ↦ leftInverse (z, y)) x

namespace EmbeddingTrackPackage

variable {I : Set Z} {K : Set X} {g : Z × X → Y}

/-- Compact-open convergence of slices `z ↦ g (z, ·)` at every parameter `z₀ ∈ I`. -/
theorem tendsto_compactOpenNhds (P : EmbeddingTrackPackage I K g) {z₀ : Z} (hz₀ : z₀ ∈ I) :
    Tendsto (fun z ↦ fun x ↦ g (z, x)) (𝓝 z₀) (compactOpenNhds K (fun x ↦ g (z₀, x))) :=
  tendsto_compactOpenNhds_of_continuousAt
    (fun x hx ↦ (P.smoothOn_prod (z₀, x) ⟨hz₀, hx⟩).continuousAt)

/-- Uniform compact-open stability around every slice `z₀ ∈ I`. -/
theorem eventually_uniform (P : EmbeddingTrackPackage I K g) {z₀ : Z} (hz₀ : z₀ ∈ I)
    {u : X × Y → Prop} (hu : ∀ x ∈ K, ∀ᶠ p in 𝓝 (x, g (z₀, x)), u p) :
    ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K, u (x, g (z, x)) :=
  eventually_uniform_on_compact_of_smooth_family P.isCompact_domain
    (fun x hx ↦ P.smoothOn_prod (z₀, x) ⟨hz₀, hx⟩) hu

/-- Local slice-embedding stability on a compact neighborhood `L ∈ 𝓝ˢ K` for all parameters
near any `z₀ ∈ I`. -/
theorem exists_nhds_slice_embeddingOn (P : EmbeddingTrackPackage I K g) {z₀ : Z} (hz₀ : z₀ ∈ I) :
    ∃ (V : Set Z) (L : Set X),
      IsOpen V ∧ z₀ ∈ V ∧ IsCompact L ∧ L ∈ 𝓝ˢ K ∧
      ∀ z ∈ V, EmbeddingOn (fun x ↦ g (z, x)) L := by
  have hmem : P.openExt ∈ 𝓝 z₀ ×ˢ 𝓝ˢ K := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq P.isCompact_domain]
    exact P.isOpen_openExt.mem_nhdsSet.mpr
      ((prod_mono (singleton_subset_iff.mpr hz₀) Subset.rfl).trans P.subset_openExt)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hmem
  obtain ⟨L, hLcomp, hLnhds, hLB⟩ :=
    exists_compact_nhdsSet_forall P.isCompact_domain (p := fun x ↦ x ∈ B)
      (mem_nhdsSet_iff_forall.mp hB)
  have hVL : interior A ×ˢ L ⊆ P.openExt :=
    (prod_mono interior_subset hLB).trans hAB
  exact ⟨interior A, L, isOpen_interior, mem_interior_iff_mem_nhds.mpr hA, hLcomp, hLnhds,
    fun z hz ↦ (P.openExt_embeddingOn.mono hVL).of_track z hz⟩

/-- Relative smooth selection & pullback extension along the embedding track:
any locally realizable convex-valued section family on `I ×ˢ K` extending a prescribed smooth
germ `φ₀` on a compact subset `M ⊆ I ×ˢ K` lifts via `track P.leftInverse` to a map
`Ψ : Z × Y → E` smooth along `track g (I ×ˢ K)` whose composition with `track g` stays in `P_set`
and preserves the germ of `φ₀` on `𝓝ˢ M`. -/
theorem exists_relative_germ_extension (P : EmbeddingTrackPackage I K g)
    {M : Set (Z × X)} {Q : Z × X → Set E} {φ₀ : Z × X → E}
    (hM : IsCompact M) (hMIK : M ⊆ I ×ˢ K)
    (hconv : ∀ w ∈ I ×ˢ K, Convex ℝ (Q w))
    (hloc : ∀ w ∈ I ×ˢ K, ∃ φ, SmoothAt φ w ∧ ∀ᶠ q in 𝓝[I ×ˢ K] w, φ q ∈ Q q)
    (hφ₀ : ∀ w ∈ M, SmoothAt φ₀ w ∧ ∀ᶠ q in 𝓝[I ×ˢ K] w, φ₀ q ∈ Q q) :
    ∃ (φ : Z × X → E) (Ψ : Z × Y → E),
      (∀ w, SmoothAt φ w) ∧
      (∀ w ∈ I ×ˢ K, φ w ∈ Q w) ∧
      φ =ᶠ[𝓝ˢ M] φ₀ ∧
      (∀ w ∈ I ×ˢ K, SmoothAt Ψ (track g w)) ∧
      (∀ w ∈ I ×ˢ K, (Ψ ∘ track g) =ᶠ[𝓝 w] φ) ∧
      (∀ w ∈ I ×ˢ K, Ψ (track g w) ∈ Q w) ∧
      (Ψ ∘ track g) =ᶠ[𝓝ˢ M] φ₀ := by
  obtain ⟨φ, hφ_smooth, hφ_mem, hφ_germ⟩ :=
    exists_relative_smooth_selection (P.isCompact_param.prod P.isCompact_domain)
      hconv hloc hM hφ₀
  let Ψ : Z × Y → E := φ ∘ track P.leftInverse
  have hΨ_smooth : ∀ w ∈ I ×ˢ K, SmoothAt Ψ (track g w) := by
    intro w hw
    exact (P.track_leftInverseGerm w hw).inverseSmoothAt.thenComp (hφ_smooth _)
  have hΨ_comp : ∀ w ∈ I ×ˢ K, (Ψ ∘ track g) =ᶠ[𝓝 w] φ := by
    intro w hw
    filter_upwards [(P.track_leftInverseGerm w hw).leftInverseNear] with q hq
    change φ (track P.leftInverse (track g q)) = φ q
    exact congrArg φ hq
  have hΨ_mem : ∀ w ∈ I ×ˢ K, Ψ (track g w) ∈ Q w := by
    intro w hw
    have heq : Ψ (track g w) = φ w := (hΨ_comp w hw).eq_of_nhds
    rw [heq]
    exact hφ_mem w hw
  have hΨ_germ : (Ψ ∘ track g) =ᶠ[𝓝ˢ M] φ₀ := by
    refine eventually_nhdsSet_iff_forall.mpr fun w hw ↦ ?_
    have hφw : φ =ᶠ[𝓝 w] φ₀ := eventually_nhdsSet_iff_forall.mp hφ_germ w hw
    exact (hΨ_comp w (hMIK hw)).trans hφw
  exact ⟨φ, Ψ, hφ_smooth, hφ_mem, hφ_germ, hΨ_smooth, hΨ_comp, hΨ_mem, hΨ_germ⟩

/-- Gluing two smooth germs on compact subsets `M₁, M₂ ⊆ I ×ˢ K` that agree near `M₁ ∩ M₂`
produces a smooth map along `M₁ ∪ M₂` extending both germs (bridging `CompactOpen.glue_germs`
and `SmoothOn.extend_relative_smooth_germ`). -/
theorem exists_glued_smooth_on_union (_P : EmbeddingTrackPackage I K g)
    {M₁ M₂ : Set (Z × X)} {φ₁ φ₂ : Z × X → W}
    (hM₁ : IsCompact M₁) (hM₂ : IsCompact M₂)
    (hφ₁ : ∀ w ∈ M₁, SmoothAt φ₁ w) (hφ₂ : ∀ w ∈ M₂, SmoothAt φ₂ w)
    (hagree : ∀ w ∈ M₁ ∩ M₂, φ₁ =ᶠ[𝓝 w] φ₂) :
    ∃ ψ : Z × X → W,
      (∀ w ∈ M₁ ∪ M₂, SmoothAt ψ w) ∧
      EqOn ψ φ₁ M₁ ∧
      EqOn ψ φ₂ M₂ := by
  obtain ⟨h, hh₁, hh₂⟩ := glue_germs hM₁ hM₂ hagree
  have hlocal : ∀ w ∈ M₁ ∪ M₂, ∃ φ, SmoothAt φ w ∧ φ =ᶠ[𝓝[M₁ ∪ M₂] w] h := by
    intro w hw
    rcases hw with hw₁ | hw₂
    · refine ⟨φ₁, hφ₁ w hw₁, ?_⟩
      have h1 : h =ᶠ[𝓝 w] φ₁ := eventually_nhdsSet_iff_forall.mp hh₁ w hw₁
      exact h1.symm.filter_mono nhdsWithin_le_nhds
    · refine ⟨φ₂, hφ₂ w hw₂, ?_⟩
      have h2 : h =ᶠ[𝓝 w] φ₂ := eventually_nhdsSet_iff_forall.mp hh₂ w hw₂
      exact h2.symm.filter_mono nhdsWithin_le_nhds
  obtain ⟨ψ, hψ_smooth, hψ_eq⟩ := extend_relative_smooth_germ (hM₁.union hM₂) hlocal
  refine ⟨ψ, hψ_smooth, ?_, ?_⟩
  · intro w hw₁
    exact (hψ_eq (Or.inl hw₁)).trans (hh₁.self_of_nhdsSet hw₁)
  · intro w hw₂
    exact (hψ_eq (Or.inr hw₂)).trans (hh₂.self_of_nhdsSet hw₂)

end EmbeddingTrackPackage

/-- **Track Immersion, Embedding & Compact-Open Germ Extension Master Theorem**:
Constructs the full `EmbeddingTrackPackage` for any smooth parameterized family `g : Z × X → Y`
of embeddings on a compact domain `K` over a compact parameter set `I`, uniting
`EmbeddingOn.track`, `EmbeddingOn.extends_to_open`, `compactOpenNhds_uniform`, and
`SmoothOn.EmbeddingOn.exists_leftInverseGerms`. -/
theorem embedding_track_leftInverseGerms [Nonempty Z] [Nonempty X]
    {I : Set Z} {K : Set X} {g : Z × X → Y}
    (hI : IsCompact I) (hK : IsCompact K)
    (hslice : ∀ z ∈ I, EmbeddingOn (fun x ↦ g (z, x)) K)
    (hsmooth : ∀ w ∈ I ×ˢ K, SmoothAt g w) :
    Nonempty (EmbeddingTrackPackage I K g) := by
  have htrack : EmbeddingOn (track g) (I ×ˢ K) := EmbeddingOn.track hslice hsmooth
  obtain ⟨W, hWopen, hWsub, hWemb, _⟩ := embeddingOn_track_open_stability hI hK hslice hsmooth
  obtain ⟨h, hh_smooth, htrack_li, hslice_li⟩ :=
    exists_track_leftInverseGerms_of_embeddingOn hI hK hslice hsmooth
  exact ⟨
    { isCompact_param := hI
      isCompact_domain := hK
      smoothOn_prod := hsmooth
      slice_embeddingOn := hslice
      track_embeddingOn := htrack
      openExt := W
      isOpen_openExt := hWopen
      subset_openExt := hWsub
      openExt_embeddingOn := hWemb
      leftInverse := h
      leftInverse_smoothAt := hh_smooth
      track_leftInverseGerm := htrack_li
      slice_leftInverseGerm := hslice_li }⟩

end EmbeddingTrackAndCompactOpen

/-!
## Section 4: Compact Manifold Neighborhood-Retract Master Package
-/

section ManifoldRetractAssembly

open OAI.GeometricTopology.SmoothEmbedding
open OAI.DifferentialTopology

variable {E F H H' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']

/-- Every `SmoothRetract X` (on a nonempty space) furnishes a `RetractionGerm embed retract x`
at every point `x : X`. -/
theorem retractionGerm_of_smoothRetract {X : Type} [TopologicalSpace X] [SmoothRetract X]
    [Nonempty X] (x : X) :
    RetractionGerm (embed (X := X)) retract x :=
  ⟨Eventually.of_forall SmoothRetract.retract_embed,
    smoothAt_iff.mpr (SmoothRetract.smoothProjection x)⟩

/-- Twisting a `RetractionGerm p r x` by an ambient `SmoothHomeomorph E` yields a
`RetractionGerm (a ∘ p) (r ∘ a.inverse) x`. -/
theorem retractionGerm_comp_smoothHomeomorph {X : Type} [TopologicalSpace X]
    {p : X → E} {r : E → X} {x : X} (h : RetractionGerm p r x) (a : SmoothHomeomorph E) :
    RetractionGerm ((⇑a) ∘ p) (r ∘ (⇑a.inverse)) x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.retractsNear] with y hy
    change r (a.inverse (a (p y))) = y
    rw [smoothHomeomorph_inverse_apply_apply]
    exact hy
  · have hinv : SmoothAt (⇑a.inverse) (a (p x)) :=
      SmoothAt.of_contDiff (a.inverse.cont le_rfl)
    have hpr : SmoothAt (p ∘ r) (a.inverse (a (p x))) := by
      rw [smoothHomeomorph_inverse_apply_apply]
      exact h.smoothProjection
    have ha : SmoothAt (⇑a) ((p ∘ r) (a.inverse (a (p x)))) :=
      SmoothAt.of_contDiff (a.cont le_rfl)
    exact (hinv.thenComp hpr).thenComp ha

/-- Bundled compatible-atlas retract package on a compact Hausdorff space `X`, uniting
`RetractionGerms` and `ChartCompatibleRetracts`. -/
structure CompatibleAtlasPackage (X : Type) [TopologicalSpace X] where
  /-- The covering family of smooth charts. -/
  atlas : Set (SmoothChart X)
  /-- Every point of `X` lies in the domain of some chart in `atlas`. -/
  covers : ∀ x : X, ∃ a ∈ atlas, x ∈ a.domain
  /-- Pairwise chart compatibility across `atlas`. -/
  compatible : ∀ a ∈ atlas, ∀ b ∈ atlas, a.Compatible b
  /-- The constructed `SmoothRetract X` structure. -/
  retractInst : SmoothRetract X
  /-- Every chart in `atlas` is smooth with respect to `retractInst`. -/
  all_isSmooth : ∀ a ∈ atlas, @SmoothChart.IsSmooth X _ a retractInst

namespace CompatibleAtlasPackage

/-- Build a `CompatibleAtlasPackage` on any compact Hausdorff space from a covering family of
pairwise compatible charts via `ChartCompatibleRetracts.exists_compatible_retract`. -/
theorem exists_of_atlas {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : Set (SmoothChart X)) (hcov : ∀ x : X, ∃ a ∈ A, x ∈ a.domain)
    (hcomp : ∀ a ∈ A, ∀ b ∈ A, a.Compatible b) :
    Nonempty (CompatibleAtlasPackage X) := by
  obtain ⟨g, hg⟩ := SmoothChart.exists_compatible_retract A hcov hcomp
  exact ⟨⟨A, hcov, hcomp, g, hg⟩⟩

/-- Build a `CompatibleAtlasPackage` from a compatible embedding `p : X → E` and a compatible
covering atlas via `RetractionGerms.exists_retract_of_compatible_embedding`. -/
theorem exists_of_compatible_embedding {X : Type} [TopologicalSpace X] [CompactSpace X]
    (A : Set (SmoothChart X)) (hcov : ∀ x : X, ∃ a ∈ A, x ∈ a.domain)
    (hcomp : ∀ a ∈ A, ∀ b ∈ A, a.Compatible b)
    {p : X → E} (hp : IsEmbedding p)
    (himm : ∀ a ∈ A, ∀ x ∈ a.domain, SmoothChart.ImmersionChart p a x) :
    Nonempty (CompatibleAtlasPackage X) := by
  obtain ⟨g, hg⟩ := SmoothChart.exists_retract_of_compatible_embedding A hcov hp himm
  exact ⟨⟨A, hcov, hcomp, g, hg⟩⟩

/-- Transition maps between any two charts of a `CompatibleAtlasPackage` form `InverseGerms`
at every point of their overlap. -/
theorem transition_inverseGerms {X : Type} [TopologicalSpace X]
    (P : CompatibleAtlasPackage X) {a b : SmoothChart X}
    (ha : a ∈ P.atlas) (hb : b ∈ P.atlas) {x : X} (hx : x ∈ a.domain ∩ b.domain) :
    InverseGerms (b.chartMap ∘ a.inverseChart) (a.chartMap ∘ b.inverseChart) (a.chartMap x) :=
  SmoothChart.Compatible.inverseGerms (P.compatible a ha b hb) (P.compatible b hb a ha) hx

end CompatibleAtlasPackage

/-- Complete neighborhood-retract package for a compact Hausdorff boundaryless smooth manifold
`(X, I)` modeled on `E`, unifying `ManifoldRetracts.exists_retract_of_manifold`,
`ChartCompatibleRetracts.exists_compatible_retract`, and
`RetractionGerms.exists_retract_of_compatible_embedding`. -/
structure ManifoldSmoothRetractPackage (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X] where
  /-- The smooth neighborhood-retract structure on `X`. -/
  retractInst : SmoothRetract X
  /-- Exact local dimension equals `finrank ℝ E` everywhere on `X`. -/
  hasDimension : @HasDimension X _ retractInst (Module.finrank ℝ E)
  /-- Every extended chart `extendedChart I x` is smooth (`IsSmooth`) for `retractInst`. -/
  extendedChart_isSmooth : ∀ x : X, @SmoothChart.IsSmooth X _ (extendedChart I x) retractInst

namespace ManifoldSmoothRetractPackage

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The ambient finite-dimensional Euclidean space of `P`. -/
abbrev ambient (P : ManifoldSmoothRetractPackage I X) : Type :=
  @Ambient X _ P.retractInst

/-- The ambient embedding `X → P.ambient`. -/
def embedMap (P : ManifoldSmoothRetractPackage I X) : X → P.ambient :=
  @embed X _ P.retractInst

/-- The smooth neighborhood retraction `P.ambient → X`. -/
def retractMap (P : ManifoldSmoothRetractPackage I X) [Nonempty X] : P.ambient → X :=
  @retract X _ P.retractInst _

/-- Local dimension at every point `x : X` equals `Module.finrank ℝ E`. -/
theorem localDim_eq (P : ManifoldSmoothRetractPackage I X) (x : X) :
    @localDim X _ P.retractInst x = Module.finrank ℝ E :=
  P.hasDimension x

/-- On a compact manifold, the ambient embedding `P.embedMap` is a closed embedding. -/
theorem isClosedEmbedding_embed [CompactSpace X] (P : ManifoldSmoothRetractPackage I X) :
    IsClosedEmbedding P.embedMap := by
  let _ : SmoothRetract X := P.retractInst
  exact (continuous_embed X).isClosedEmbedding SmoothRetract.isEmbedding.injective

/-- The ambient embedding `P.embedMap` is an `EmbeddingOn` all of `X`. -/
theorem embeddingOn_embed (P : ManifoldSmoothRetractPackage I X) :
    @EmbeddingOn X P.ambient _ P.retractInst _ _ P.embedMap Set.univ := by
  let _ : SmoothRetract X := P.retractInst
  exact embeddingOn_embed_univ

/-- At every point `x : X`, `P.retractMap` is a `RetractionGerm` for `P.embedMap`. -/
theorem retractionGerm_embed [Nonempty X] (P : ManifoldSmoothRetractPackage I X) (x : X) :
    RetractionGerm P.embedMap P.retractMap x := by
  let _ : SmoothRetract X := P.retractInst
  exact retractionGerm_of_smoothRetract x

/-- At every point `x : X`, `P.retractMap` is a `LeftInverseGerm` for `P.embedMap`. -/
theorem leftInverseGerm_embed [Nonempty X] (P : ManifoldSmoothRetractPackage I X) (x : X) :
    @LeftInverseGerm X P.ambient _ P.retractInst _ _ P.embedMap P.retractMap x := by
  let _ : SmoothRetract X := P.retractInst
  exact leftInverseGerm_embed_retract x

/-- Every extended chart map is a `LocalDiffeoAt` at every point of its domain. -/
theorem chart_localDiffeoAt (P : ManifoldSmoothRetractPackage I X) (x y : X)
    (hy : y ∈ (extendedChart I x).domain) :
    @LocalDiffeoAt X E _ P.retractInst _ _ (extendedChart I x).chartMap y := by
  let _ : SmoothRetract X := P.retractInst
  exact (P.extendedChart_isSmooth x y hy).localDiffeoAt

/-- Explicit tangent-space isomorphism `tangentSpace y ≃ₗ[ℝ] E` induced by any extended chart
containing `y`. -/
def chartTangentEquiv (P : ManifoldSmoothRetractPackage I X) (x y : X)
    (hy : y ∈ (extendedChart I x).domain) :
    @tangentSpace X _ P.retractInst y ≃ₗ[ℝ] E := by
  letI : SmoothRetract X := P.retractInst
  exact (tangentEquivOfLocalDiffeo (P.chart_localDiffeoAt x y hy)).trans
    (LinearEquiv.ofTop (tangentSpace (X := E) ((extendedChart I x).chartMap y))
      (tangentSpace_vector (E := E) ((extendedChart I x).chartMap y)))

/-- Continuous linear equivalence `tangentSpace y ≃L[ℝ] E` induced by any extended chart
containing `y`. -/
def chartTangentCLE (P : ManifoldSmoothRetractPackage I X) (x y : X)
    (hy : y ∈ (extendedChart I x).domain) :
    @tangentSpace X _ P.retractInst y ≃L[ℝ] E := by
  letI : SmoothRetract X := P.retractInst
  exact (P.chartTangentEquiv x y hy).toContinuousLinearEquiv

/-- Retract differential package (ambient splitting, `d_embed`, `d_retract`) at every `x : X`. -/
def differentialPackage (P : ManifoldSmoothRetractPackage I X) (x : X) :
    @RetractDifferentialPackage X _ P.retractInst x := by
  letI : SmoothRetract X := P.retractInst
  exact RetractDifferentialPackage.mkAt x

/-- Exact normal-space codimension identity
`finrank ℝ E + finrank ℝ (normalSpace x) = finrank ℝ P.ambient`. -/
theorem finrank_add_normalSpace (P : ManifoldSmoothRetractPackage I X) (x : X) :
    Module.finrank ℝ E + Module.finrank ℝ (@normalSpace X _ P.retractInst x) =
      Module.finrank ℝ P.ambient := by
  let _ : SmoothRetract X := P.retractInst
  have h := finrank_tangentSpace_add_normalSpace x
  rwa [P.hasDimension x] at h

/-- If `0 < finrank ℝ E` and `X` is nonempty, the ambient space `P.ambient` is nontrivial. -/
theorem nontrivial_ambient [Nonempty X] (P : ManifoldSmoothRetractPackage I X)
    (hdim : 0 < Module.finrank ℝ E) :
    Nontrivial P.ambient := by
  let _ : SmoothRetract X := P.retractInst
  obtain ⟨x⟩ := ‹Nonempty X›
  exact nontrivial_ambient_of_localDim_pos x (by rwa [P.hasDimension x])

/-- Global left-inverse-germ retraction for any `EmbeddingOn f Set.univ` out of a compact
manifold equipped with `P`. -/
theorem exists_leftInverseGerms_of_embeddingOn [CompactSpace X] [Nonempty X]
    (P : ManifoldSmoothRetractPackage I X)
    {Y : Type} [TopologicalSpace Y] [SmoothRetract Y] {f : X → Y}
    (hf : @EmbeddingOn X Y _ P.retractInst _ _ f Set.univ) :
    ∃ g : Y → X, ∀ x : X, @LeftInverseGerm X Y _ P.retractInst _ _ f g x := by
  let _ : SmoothRetract X := P.retractInst
  obtain ⟨g, hg⟩ := hf.exists_leftInverseGerms isCompact_univ
  exact ⟨g, fun x ↦ hg x (mem_univ x)⟩

/-- Equal-dimension `EmbeddingOn f Set.univ` out of a compact manifold extends to an
`OpenPartialHomeomorph X Y` defined on all of `X` whose inverse is a `DiffeoOn` on its target. -/
theorem exists_diffeo_partialHomeomorph_of_embeddingOn [Nonempty X]
    (P : ManifoldSmoothRetractPackage I X)
    {Y : Type} [TopologicalSpace Y] [SmoothRetract Y] {f : X → Y}
    (hf : @EmbeddingOn X Y _ P.retractInst _ _ f Set.univ)
    (hdim : ∀ x : X, localDim (f x) = Module.finrank ℝ E) :
    ∃ e : OpenPartialHomeomorph X Y,
      e.source = Set.univ ∧
      @DiffeoOn X Y _ P.retractInst _ _ (⇑e) Set.univ ∧
      @DiffeoOn Y X _ _ _ P.retractInst (⇑e.symm) e.target ∧
      (⇑e) = f := by
  let _ : SmoothRetract X := P.retractInst
  have hd : DiffeoOn f Set.univ :=
    hf.diffeoOn_of_dim_eq (fun x _ ↦ (P.hasDimension x).trans (hdim x).symm)
  obtain ⟨e, hsrc, he⟩ := hd.exists_partialHomeomorph isOpen_univ
  have hde : DiffeoOn (⇑e) e.source := by
    rw [he, hsrc]
    exact hd
  exact ⟨e, hsrc, hsrc ▸ hde, hde.symm, he⟩

/-- Product of two `ManifoldSmoothRetractPackage`s inherits a product `SmoothRetract (X × Y)`
with additive dimension `finrank ℝ E + finrank ℝ F` and product tangent splitting. -/
theorem prod_dimension_and_splitting
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
    (P : ManifoldSmoothRetractPackage I X) (Q : ManifoldSmoothRetractPackage J Y) :
    letI : SmoothRetract X := P.retractInst
    letI : SmoothRetract Y := Q.retractInst
    HasDimension (X × Y) (Module.finrank ℝ E + Module.finrank ℝ F) ∧
    ∀ p : X × Y,
      Nonempty (tangentSpace p ≃ₗ[ℝ] E × F) ∧
      Module.finrank ℝ (normalSpace p) =
        Module.finrank ℝ (normalSpace p.1) + Module.finrank ℝ (normalSpace p.2) := by
  let _ : SmoothRetract X := P.retractInst
  let _ : SmoothRetract Y := Q.retractInst
  refine ⟨P.hasDimension.prod Q.hasDimension, fun p ↦ ⟨?_, finrank_normalSpace_split p⟩⟩
  have e₁ : tangentSpace p.1 ≃ₗ[ℝ] E :=
    P.chartTangentEquiv p.1 p.1 (mem_extChartAt_source (I := I) p.1)
  have e₂ : tangentSpace p.2 ≃ₗ[ℝ] F :=
    Q.chartTangentEquiv p.2 p.2 (mem_extChartAt_source (I := J) p.2)
  exact ⟨(tangentPair p.1 p.2).trans (e₁.prodCongr e₂)⟩

end ManifoldSmoothRetractPackage

/-- Canonical `ManifoldSmoothRetractPackage I X` for any compact Hausdorff boundaryless smooth
manifold `(X, I)` modeled on `E`. -/
def compactManifoldSmoothRetractPackage (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [T2Space X]
    [IsManifold I ∞ X] :
    ManifoldSmoothRetractPackage I X := by
  have hex := exists_retract_of_manifold (I := I) (X := X)
  let g := Classical.choose hex
  have hg := Classical.choose_spec hex
  exact
    { retractInst := g
      hasDimension := hg.1
      extendedChart_isSmooth := hg.2 }

/-- **Compact Manifold Neighborhood-Retract Master Theorem**:
Every compact Hausdorff boundaryless smooth manifold `(X, I)` modeled on `E` admits a full
`ManifoldSmoothRetractPackage I X` with `HasDimension X (finrank ℝ E)`, smooth extended charts,
ambient tangent-projection splitting, and global left-inverse-germ API. -/
theorem compact_manifold_smoothRetract_package (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [T2Space X]
    [IsManifold I ∞ X] :
    Nonempty (ManifoldSmoothRetractPackage I X) :=
  ⟨compactManifoldSmoothRetractPackage I X⟩

/-- Existential form of `compact_manifold_smoothRetract_package`, exposing the `SmoothRetract X`
instance directly together with dimension, chart smoothness, ambient splitting, and global
embedding left-inverse germs. -/
theorem exists_compact_manifold_smoothRetract_package (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X] [T2Space X]
    [IsManifold I ∞ X] :
    ∃ (_inst : SmoothRetract X),
      HasDimension X (Module.finrank ℝ E) ∧
      (∀ x : X, (extendedChart I x).IsSmooth) ∧
      (∀ x : X, IsCompl (tangentSpace x) (normalSpace x)) ∧
      (∀ x : X, Module.finrank ℝ E + Module.finrank ℝ (normalSpace x) =
        Module.finrank ℝ (Ambient X)) := by
  let P := compactManifoldSmoothRetractPackage I X
  let _ : SmoothRetract X := P.retractInst
  exact ⟨P.retractInst, P.hasDimension, P.extendedChart_isSmooth,
    fun x ↦ isCompl_tangentSpace_normalSpace x,
    fun x ↦ P.finrank_add_normalSpace x⟩

end ManifoldRetractAssembly

/-!
## Section 5: Top-Level Master Unifying Assembly Theorems
-/

section MasterAssembly

open OAI.GeometricTopology.SmoothEmbedding
open OAI.DifferentialTopology

variable {E F G H H' H'' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']

/-- Helper: given a `SmoothRetract X` on a compact nonempty manifold and a smooth compactly
supported vector field `V` on `Ambient X` supported in `U`, the 1-parameter ambient deformation
`Φ(t, x) = embed x + t • V (embed x)` forms a smooth `EmbeddingTrackPackage` over a positive
interval `[-r, r]`, with compactly supported `SmoothHomeomorph` realizations and twisted
`RetractionGerm`s at every `t ∈ [-r, r]`. -/
theorem smoothRetract_ambient_isotopy_core {X : Type} [TopologicalSpace X] [SmoothRetract X]
    [CompactSpace X] [Nonempty X] [Nontrivial (Ambient X)]
    {U : Set (Ambient X)} {V : Ambient X → Ambient X}
    (hV : ContDiff ℝ ∞ V) (hsupp : HasCompactSupport V) (hU : tsupport V ⊆ U) :
    ∃ (r : ℝ), 0 < r ∧
      (∀ t ∈ Icc (-r) r,
        ∃ (b : SmoothHomeomorph (Ambient X)),
          b.SupportedIn U ∧
          (∀ u, b u = u + t • V u) ∧
          (∀ x : X, RetractionGerm (fun y ↦ embed y + t • V (embed y))
            (retract ∘ (⇑b.inverse)) x) ∧
          EqOn (fun y ↦ embed y + t • V (embed y)) embed (Set.univ \ embed ⁻¹' U)) ∧
      Nonempty (EmbeddingTrackPackage (Icc (-r) r) (Set.univ : Set X)
        (fun w : ℝ × X ↦ embed w.2 + w.1 • V (embed w.2))) := by
  have hpert := SmoothHomeomorph.exists_small_perturbation hV hsupp hU
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hpert
  let r : ℝ := ε / 2
  have hrpos : 0 < r := half_pos hεpos
  have hIcc_lt : ∀ t ∈ Icc (-r) r, dist t (0 : ℝ) < ε := by
    intro t ht
    rw [Real.dist_eq, sub_zero]
    have habs : |t| ≤ r := abs_le.mpr ⟨ht.1, ht.2⟩
    have hlt : r < ε := half_lt_self hεpos
    linarith
  have hslice_homeo : ∀ t ∈ Icc (-r) r,
      ∃ b : SmoothHomeomorph (Ambient X),
        b.SupportedIn U ∧ ∀ u, b u = u + t • V u :=
    fun t ht ↦ hε (hIcc_lt t ht)
  let Φ : ℝ × X → Ambient X := fun w ↦ embed w.2 + w.1 • V (embed w.2)
  have hΦ_smooth : ∀ w : ℝ × X, SmoothAt Φ w := by
    intro w
    have hfst : SmoothAt (fun q : ℝ × X ↦ q.1) w := SmoothAt.fst w
    have hsnd : SmoothAt (fun q : ℝ × X ↦ embed q.2) w :=
      (SmoothAt.snd w).thenComp (SmoothAt.smooth_embed w.2)
    have hV_comp : SmoothAt (fun q : ℝ × X ↦ V (embed q.2)) w :=
      hsnd.thenComp (SmoothAt.of_contDiff hV)
    exact hsnd.add (hfst.smul hV_comp)
  have hslice_emb : ∀ t ∈ Icc (-r) r, EmbeddingOn (fun x ↦ Φ (t, x)) Set.univ := by
    intro t ht
    obtain ⟨b, _, hb_eq⟩ := hslice_homeo t ht
    have hfun : (fun x : X ↦ Φ (t, x)) = (⇑b) ∘ embed := by
      ext x
      exact (hb_eq (embed x)).symm
    rw [hfun]
    have hb_emb : EmbeddingOn (⇑b) Set.univ :=
      (DiffeoOn.flat.mpr (b.regularEmbedding Set.univ)).embeddingOn
    exact embeddingOn_embed_univ.join hb_emb (mapsTo_univ _ _)
  have htrackPkg : Nonempty (EmbeddingTrackPackage (Icc (-r) r) (Set.univ : Set X) Φ) :=
    embedding_track_leftInverseGerms isCompact_Icc isCompact_univ hslice_emb
      (fun w _ ↦ hΦ_smooth w)
  refine ⟨r, hrpos, ?_, htrackPkg⟩
  intro t ht
  obtain ⟨b, hbU, hb_eq⟩ := hslice_homeo t ht
  refine ⟨b, hbU, hb_eq, fun x ↦ ?_, ?_⟩
  · have hret := retractionGerm_comp_smoothHomeomorph (retractionGerm_of_smoothRetract x) b
    have hfun : (⇑b) ∘ (embed (X := X)) = fun y ↦ embed y + t • V (embed y) := by
      ext y
      exact hb_eq (embed y)
    rwa [hfun] at hret
  · intro x hx
    have hnot : embed x ∉ U := hx.2
    have hfix := hbU.apply_of_notMem b hnot
    dsimp only
    rw [← hb_eq (embed x)]
    exact hfix

/-- **Top-Level Unifying Master Theorem I (Ambient Isotopy Assembly for Compact Smooth Manifolds)**:
Connects all four packages (and all fifteen leaf modules) on any compact Hausdorff boundaryless
smooth manifold `(X, I)` with `[Nonempty X]` and `0 < Module.finrank ℝ E`:
1. Equips `X` with its `ManifoldSmoothRetractPackage I X` (Section 4),
2. Supplies the ambient tangent/normal splitting `RetractDifferentialPackage` and chart tangent
   equivalences at every `x : X` (Section 2),
3. For any smooth compactly supported vector field `V` on `Ambient X` supported in `U`, produces
   a radius `r > 0` on which `u ↦ u + t • V u` is an ambient `SmoothHomeomorph` supported in `U`
   preserving `RetractionGerm`s and fixed outside `U` (Section 1),
4. Packages the 1-parameter isotopy `Φ(t, x) = embed x + t • V (embed x)` into an
   `EmbeddingTrackPackage` on `[-r, r] ×ˢ univ` carrying a smooth parameterized left-inverse
   `h : ℝ × Ambient X → X` with track and slice `LeftInverseGerm`s and compact-open stability
   (Section 3). -/
theorem compact_manifold_ambient_isotopy_assembly
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    [CompactSpace X] [T2Space X] [IsManifold I ∞ X] [Nonempty X]
    (hdim : 0 < Module.finrank ℝ E) :
    ∃ (_inst : SmoothRetract X),
      HasDimension X (Module.finrank ℝ E) ∧
      (∀ x : X, (extendedChart I x).IsSmooth) ∧
      (∀ x : X, IsCompl (tangentSpace x) (normalSpace x)) ∧
      Nontrivial (Ambient X) ∧
      ∀ {U : Set (Ambient X)} {V : Ambient X → Ambient X},
        ContDiff ℝ ∞ V → HasCompactSupport V → tsupport V ⊆ U →
        ∃ (r : ℝ), 0 < r ∧
          (∀ t ∈ Icc (-r) r,
            ∃ b : SmoothHomeomorph (Ambient X),
              b.SupportedIn U ∧
              (∀ u, b u = u + t • V u) ∧
              (∀ x : X, RetractionGerm (fun y ↦ embed y + t • V (embed y))
                (retract ∘ (⇑b.inverse)) x) ∧
              EqOn (fun y ↦ embed y + t • V (embed y)) embed (Set.univ \ embed ⁻¹' U)) ∧
          Nonempty (EmbeddingTrackPackage (Icc (-r) r) (Set.univ : Set X)
            (fun w : ℝ × X ↦ embed w.2 + w.1 • V (embed w.2))) := by
  let P := compactManifoldSmoothRetractPackage I X
  let _ : SmoothRetract X := P.retractInst
  have hnt : Nontrivial (Ambient X) := P.nontrivial_ambient hdim
  refine ⟨P.retractInst, P.hasDimension, P.extendedChart_isSmooth,
    fun x ↦ isCompl_tangentSpace_normalSpace x, hnt, ?_⟩
  intro U V hV hsupp hU
  exact smoothRetract_ambient_isotopy_core hV hsupp hU

/-- **Top-Level Unifying Master Theorem II (Local-Germ Vector Field Isotopy Assembly)**:
Strengthens `compact_manifold_ambient_isotopy_assembly` by taking ONLY local smooth germs of a
vector field `V` on a compact set `K ⊆ U ⊆ Ambient X` (`U` open), extending `V` via Section 1's
`exists_smooth_extension_supportedIn` (`ClosedSets`) to a globally smooth compactly supported
field `W` supported in `U`, and driving the complete ambient isotopy + `EmbeddingTrackPackage`
on the compact smooth manifold `X`. -/
theorem compact_manifold_local_field_isotopy_assembly
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    [CompactSpace X] [T2Space X] [IsManifold I ∞ X] [Nonempty X]
    (hdim : 0 < Module.finrank ℝ E) :
    ∃ (_inst : SmoothRetract X),
      HasDimension X (Module.finrank ℝ E) ∧
      ∀ {K U : Set (Ambient X)} {V : Ambient X → Ambient X},
        IsCompact K → IsOpen U → K ⊆ U →
        (∀ u ∈ K, ∃ W₀, SmoothNear W₀ u ∧ W₀ =ᶠ[𝓝[K] u] V) →
        ∃ (W : Ambient X → Ambient X) (r : ℝ),
          ContDiff ℝ ∞ W ∧
          EqOn W V K ∧
          HasCompactSupport W ∧
          tsupport W ⊆ U ∧
          0 < r ∧
          (∀ t ∈ Icc (-r) r,
            ∃ b : SmoothHomeomorph (Ambient X),
              b.SupportedIn U ∧
              (∀ u, b u = u + t • W u) ∧
              (∀ u ∈ K, b u = u + t • V u) ∧
              (∀ x : X, RetractionGerm (fun y ↦ embed y + t • W (embed y))
                (retract ∘ (⇑b.inverse)) x)) ∧
          Nonempty (EmbeddingTrackPackage (Icc (-r) r) (Set.univ : Set X)
            (fun w : ℝ × X ↦ embed w.2 + w.1 • W (embed w.2))) := by
  let P := compactManifoldSmoothRetractPackage I X
  let _ : SmoothRetract X := P.retractInst
  have _ : Nontrivial (Ambient X) := P.nontrivial_ambient hdim
  refine ⟨P.retractInst, P.hasDimension, ?_⟩
  intro K U V hK hU hKU hgerms
  obtain ⟨W, hW, hWEq, hWcomp, hWU⟩ :=
    exists_smooth_extension_supportedIn hK hU hKU hgerms
  obtain ⟨r, hrpos, hstep, htrack⟩ := smoothRetract_ambient_isotopy_core hW hWcomp hWU
  refine ⟨W, r, hW, hWEq, hWcomp, hWU, hrpos, ?_, htrack⟩
  intro t ht
  obtain ⟨b, hbU, hb_eq, hret, _⟩ := hstep t ht
  refine ⟨b, hbU, hb_eq, fun u hu ↦ ?_, hret⟩
  rw [hb_eq u, hWEq hu]

/-- **Top-Level Unifying Master Theorem III (Multi-Manifold Parameterized Embedding Track)**:
Given compact Hausdorff boundaryless smooth manifolds `Z`, `X`, `Y` equipped with their canonical
`ManifoldSmoothRetractPackage`s and any smooth parameterized family `g : Z × X → Y` of embeddings,
delivers the full `EmbeddingTrackPackage Set.univ Set.univ g`, rank-preserving tangent-space
splittings at every `(z, x) : Z × X`, and compact-open uniform stability across all parameters. -/
theorem compact_manifold_embedding_track_assembly
    (I_Z : ModelWithCorners ℝ G H'') [I_Z.Boundaryless]
    (I_X : ModelWithCorners ℝ E H) [I_X.Boundaryless]
    (I_Y : ModelWithCorners ℝ F H') [I_Y.Boundaryless]
    (Z : Type) [TopologicalSpace Z] [ChartedSpace H'' Z]
    [CompactSpace Z] [T2Space Z] [IsManifold I_Z ∞ Z] [Nonempty Z]
    (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    [CompactSpace X] [T2Space X] [IsManifold I_X ∞ X] [Nonempty X]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace H' Y]
    [CompactSpace Y] [T2Space Y] [IsManifold I_Y ∞ Y] :
    let P_Z := compactManifoldSmoothRetractPackage I_Z Z
    let P_X := compactManifoldSmoothRetractPackage I_X X
    let P_Y := compactManifoldSmoothRetractPackage I_Y Y
    letI : SmoothRetract Z := P_Z.retractInst
    letI : SmoothRetract X := P_X.retractInst
    letI : SmoothRetract Y := P_Y.retractInst
    HasDimension (Z × X) (Module.finrank ℝ G + Module.finrank ℝ E) ∧
    HasDimension (Z × Y) (Module.finrank ℝ G + Module.finrank ℝ F) ∧
    ∀ {g : Z × X → Y},
      (∀ z : Z, EmbeddingOn (fun x ↦ g (z, x)) Set.univ) →
      ∀ (hsmooth : ∀ w : Z × X, SmoothAt g w),
        Nonempty (EmbeddingTrackPackage (Set.univ : Set Z) (Set.univ : Set X) g) ∧
        ∀ w : Z × X,
          Module.finrank ℝ (LinearMap.range (SmoothAt.track (hsmooth w)).tangentMap) =
            Module.finrank ℝ G + Module.finrank ℝ E ∧
          Module.finrank ℝ E ≤ Module.finrank ℝ F := by
  intro P_Z P_X P_Y
  let _ : SmoothRetract Z := P_Z.retractInst
  let _ : SmoothRetract X := P_X.retractInst
  let _ : SmoothRetract Y := P_Y.retractInst
  refine ⟨P_Z.hasDimension.prod P_X.hasDimension, P_Z.hasDimension.prod P_Y.hasDimension, ?_⟩
  intro g hslice hsmooth
  refine ⟨embedding_track_leftInverseGerms isCompact_univ isCompact_univ
    (fun z _ ↦ hslice z) (fun w _ ↦ hsmooth w), ?_⟩
  intro w
  have himm_slice : ImmersionAt (fun u ↦ g (w.1, u)) w.2 :=
    (hslice w.1).immersionAt w.2 (mem_univ w.2)
  have himm_track : ImmersionAt (track g) w := himm_slice.track (hsmooth w)
  have hrank := finrank_range_tangentMap_of_injective himm_track.smoothAt
    himm_track.injectiveDifferential
  have hdim_ZX : localDim w = Module.finrank ℝ G + Module.finrank ℝ E :=
    (P_Z.hasDimension.prod P_X.hasDimension) w
  have hdim_le : localDim w.2 ≤ localDim (g w) :=
    himm_slice.injectiveDifferential.localDim_le himm_slice.smoothAt
  rw [P_X.hasDimension w.2, P_Y.hasDimension (g w)] at hdim_le
  exact ⟨hrank.trans hdim_ZX, hdim_le⟩

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.DifferentialTopologyRetractAssembly
