/-
Unified assembly of positive input centre jets, local trivializations and Serre fibration
lifting, neat boundary collars, and smooth curve corner-rounding / endpoint collar equivalences
(Paper F §1–2, F.8 / II.1a).
-/
module

public import ExoticS4.Lib.Topology.PositiveInputJetBasic
public import ExoticS4.Lib.Topology.PositiveInputJet
public import ExoticS4.Lib.Topology.PositiveInputJetFibre
public import ExoticS4.Lib.Topology.PositiveInputJetFibreLocal
public import ExoticS4.Lib.Topology.PositiveInputJetFibreLinearize
public import ExoticS4.Lib.Topology.PositiveInputJetFibreShrink
public import ExoticS4.Lib.Topology.PositiveInputJetFibreImmersion
public import ExoticS4.Lib.Topology.PositiveInputJetTrivialization
public import ExoticS4.Lib.Topology.LinearInputSections
public import ExoticS4.Lib.Topology.BallInputSections
public import ExoticS4.Lib.Topology.SerreFibrationLocal
public import ExoticS4.Lib.Topology.NeatCollar
public import ExoticS4.Lib.Topology.CurveRounding
public import ExoticS4.Lib.Topology.CurveCollar

/-!
# Positive input centre jets, local sections, neat collars, and curve collar geometry (F.8 / II.1a)

This module unifies fourteen pure differential-topology leaves in `ExoticS4.Lib.Topology` into
five interoperable geometric and homotopy-theoretic packages supporting Paper F §1–2:

1. **Positive Input Centre-Jet Weak Equivalence & Contractible Fibre Package**
   (`Section 1`, bridging `PositiveInputJetBasic`, `PositiveInputJetFibreLocal`,
   `PositiveInputJetFibreImmersion`, `PositiveInputJetFibreShrink`,
   `PositiveInputJetFibreLinearize`, `PositiveInputJetFibre`, and `PositiveInputJet`):
   * `shrinkConfiguration`: radial contraction of an entire `PositiveInputConfiguration`,
     proved to preserve the centre jet identically (`positiveInputJet_shrinkConfiguration`),
     contract ranges strictly into interior balls (`range_shrinkConfiguration_subset`), and
     deform continuously from the identity in the fibre (`continuous_shrinkConfiguration_homotopy`).
   * `BallJetRealization` and `FibreLinearizationData`: structured realization of prescribed
     frame configurations in disjoint interior charts and two-stage shrink-then-linearize
     null-homotopies of compact families in any fibre.
   * `straightLine_jet_preserving`: invariance of both centre and centre derivative along
     linearization interpolations in interior charts.
   * `pathConnectedSpace_preimage_positiveInputJet`, `PositiveInputJetPackage`, and
     `positiveInputJetPackage_of_subset_interior`: complete weak homotopy equivalence and
     path-connected / compactly null-homotopic fibre certification.

2. **Local Trivialization, Supported Sections & Serre Fibration Box-Lifting Package**
   (`Section 2`, bridging `LinearInputSections`, `BallInputSections`,
   `PositiveInputJetTrivialization`, and `SerreFibrationLocal`):
   * `composeDiffeoFin`: public finite composition of ambient diffeomorphisms with disjoint-slice
     locality (`composeDiffeoFin_eq_on_disjoint_slice`,
     `composeDiffeoFin_symm_eq_on_disjoint_slice`) and weak Whitney continuity for both forward
     maps and inverses.
   * `SupportedFrameMotionData`, `transportBallConfig`, and
     `SupportedFrameMotionData.toTrivialization`: public ambient-diffeomorphism transport on
     positive input configurations and explicit `Bundle.Trivialization` construction from
     supported linear sections.
   * `SupportedBallMotionData` and `SupportedBallMotionData.carries_positiveInputJet`:
     compatibility theorem showing every ambient diffeomorphism carrying one ball configuration
     to another simultaneously carries their centre jets.
   * `boxLowerFaces`, `boxLowerRetract`, `BoxLiftingProperty`,
     `boxLiftingProperty_of_trivialization`, `boxLiftingProperty_of_supportedFrameMotion`,
     `cubeHomotopyLifting_positiveInputJet`, `exists_pathLift_positiveInputJet`, and
     `JetFibrationSectionPackage`.

3. **Neat Boundary Collar & Outward Frame Compatibility Package**
   (`Section 3`, bridging `NeatCollar`):
   * `BoundaryChartInwardFrame` and `isOutwardPointing_iff_coord_neg_of_mem_maximalAtlas`:
     chart-constant inward fields, sign characterization of outward vectors, and convex closure
     along the boundary.
   * `IsNeatEmbedding`, `isOutwardPointing_neg_mfderiv_of_neat` (neat embeddings preserve
     inward-pointing boundary vectors), `NeatEmbeddingInwardFields`, and `NeatCollarPair`
     (intertwined smooth collars preserving normal depth coordinates).
   * `NeatCollarCompatibilityPackage` and `neatCollarCompatibilityPackage_of_neat`.

4. **Smooth Curve Corner-Rounding & Endpoint Collar Package**
   (`Section 4`, bridging `CurveRounding` and `CurveCollar`):
   * `AxisCornerClassification`, `PiecewiseSmoothCircleData`, and `RoundedCircleResult`:
     axis-direction classification via `signedPerm` and `exists_profileEquiv`, disjoint
     `VertexChart` extraction, smooth corner-rounding isotopies preserving the complement of
     vertex neighbourhoods, and straight-chart slice reduction.
   * `NormalIioRescalingFamily`: 1D collar diffeomorphism synthesis
     (`diffeomorph_normalIio_of_deriv_pos`) and global single/family lifting
     (`liftCollarSingleDiffeomorph`, `liftCollarFamilyDiffeomorph`).
   * `NeatCollarPair.toAdaptedTargetCollar`, `collarFixedSet_antitone`,
     `isWeakHomotopyEquivalence_collarFixedSet_of_pos_le` (extending the endpoint-collar weak
     homotopy equivalence from `δ = 1/2` to all `0 < δ ≤ 1/2` and nested inclusions
     `B_{δ₂} ↪ B_{δ₁}`), and `NeatCurveCollarDeformationPackage`.

5. **Master Unifying Assembly Theorems** (`Section 5`):
   * `PositiveInputJetMasterAssembly`, `NeatCollarCurveGeometryAssembly`, and
     `F8InputJetCollarMasterCertificate` (`master_positiveInputJet_collar_assembly`) uniting all
     four packages into a single Paper F §1–2 foundation theorem.
-/

@[expose] public noncomputable section

open Set Function Filter Topology Bundle Manifold TauCeti TauCeti.Manifold.Orientation
  TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Topology.PositiveInputJetCollarAssembly

/-! ### Section 1: Positive Input Centre-Jet Weak Equivalence & Contractible Fibre Package -/

section PositiveInputJetPackage

open ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
  {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin}

/-- Two positive input configurations with equal underlying ball maps are equal. -/
theorem positiveInputConfiguration_ext
    {b₁ b₂ : PositiveInputConfiguration n (U : Set N) disc ambient}
    (h : ∀ i (y : D₃), b₁.val i y = b₂.val i y) : b₁ = b₂ :=
  Subtype.ext (funext fun i ↦ ContMDiffMap.ext (h i))

/-- Two elements of a jet fibre with equal underlying ball maps are equal. -/
theorem positiveInputJet_fibre_ext
    {c : LinearInputConfiguration n (U : Set N) coordinates ambient}
    {x₁ x₂ : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}}
    (h : ∀ i (y : D₃), x₁.val.val i y = x₂.val.val i y) : x₁ = x₂ :=
  Subtype.ext (positiveInputConfiguration_ext h)

/-- Shrinking every ball of a `PositiveInputConfiguration` in an interior open region `U` by
per-ball radial parameters `(a i, b i)` produces another `PositiveInputConfiguration` with the
exact same centre jet. -/
def shrinkConfiguration [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (a b : Fin n → ℝ) (hab : ∀ i, a i = 0 ∧ b i = 0 ∨ b i ≠ 0) :
    PositiveInputConfiguration n (U : Set N) disc ambient :=
  (PositiveInputConfiguration.ofJet (disc := disc) (frame := frame) (hframe := hframe)
    (fun i ↦ (e.val i).comp (shrinkCM (a i) (b i)))
    (fun i ↦ isSmoothEmbedding_comp_shrinkMap (e.property.1 i).1
      (fun y ↦ hU ((e.property.1 i).2.1 ⟨y, rfl⟩)) (hab i))
    (fun i ↦ (range_comp_subset_range (shrinkMap (a i) (b i)) (e.val i)).trans
      (e.property.1 i).2.1)
    (fun i j hij ↦ (e.property.2 hij).mono
      (range_comp_subset_range (shrinkMap (a i) (b i)) (e.val i))
      (range_comp_subset_range (shrinkMap (a j) (b j)) (e.val j)))
    (positiveInputJet frame hframe e)
    (fun i ↦ ⟨by
        change e.val i (shrinkMap (a i) (b i) inputDiscOrigin) = _
        rw [shrinkMap_origin]
        exact (positiveInputJet_val_proj e i).symm,
      fun u ↦ by
        change mfderiv (𝓡∂ 3) I (e.val i ∘ shrinkMap (a i) (b i)) inputDiscOrigin (frame u) = _
        rw [mfderiv_comp_shrinkMap_origin (((e.val i).contMDiff _).mdifferentiableAt (by simp))]
        exact (positiveInputJet_frameEquiv e i u).symm⟩)).val

/-- Pointwise evaluation of `shrinkConfiguration`. -/
@[simp]
theorem shrinkConfiguration_apply [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (a b : Fin n → ℝ) (hab : ∀ i, a i = 0 ∧ b i = 0 ∨ b i ≠ 0) (i : Fin n) (y : D₃) :
    (shrinkConfiguration (frame := frame) (hframe := hframe) hU e a b hab).val i y =
      e.val i (shrinkMap (a i) (b i) y) :=
  rfl

/-- Radial shrinking preserves the centre jet of a positive input configuration identically. -/
theorem positiveInputJet_shrinkConfiguration [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (a b : Fin n → ℝ) (hab : ∀ i, a i = 0 ∧ b i = 0 ∨ b i ≠ 0) :
    positiveInputJet frame hframe
      (shrinkConfiguration (frame := frame) (hframe := hframe) hU e a b hab) =
      positiveInputJet frame hframe e :=
  (PositiveInputConfiguration.ofJet (disc := disc) (frame := frame) (hframe := hframe)
    (fun i ↦ (e.val i).comp (shrinkCM (a i) (b i)))
    (fun i ↦ isSmoothEmbedding_comp_shrinkMap (e.property.1 i).1
      (fun y ↦ hU ((e.property.1 i).2.1 ⟨y, rfl⟩)) (hab i))
    (fun i ↦ (range_comp_subset_range (shrinkMap (a i) (b i)) (e.val i)).trans
      (e.property.1 i).2.1)
    (fun i j hij ↦ (e.property.2 hij).mono
      (range_comp_subset_range (shrinkMap (a i) (b i)) (e.val i))
      (range_comp_subset_range (shrinkMap (a j) (b j)) (e.val j)))
    (positiveInputJet frame hframe e)
    (fun i ↦ ⟨by
        change e.val i (shrinkMap (a i) (b i) inputDiscOrigin) = _
        rw [shrinkMap_origin]
        exact (positiveInputJet_val_proj e i).symm,
      fun u ↦ by
        change mfderiv (𝓡∂ 3) I (e.val i ∘ shrinkMap (a i) (b i)) inputDiscOrigin (frame u) = _
        rw [mfderiv_comp_shrinkMap_origin (((e.val i).contMDiff _).mdifferentiableAt (by simp))]
        exact (positiveInputJet_frameEquiv e i u).symm⟩)).property

/-- Shrinking by zero parameters leaves a configuration unchanged. -/
theorem shrinkConfiguration_zero [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient) :
    shrinkConfiguration (frame := frame) (hframe := hframe) hU e 0 0
      (fun _ ↦ Or.inl ⟨rfl, rfl⟩) = e := by
  refine positiveInputConfiguration_ext fun i y ↦ ?_
  simp [shrinkConfiguration_apply, shrinkMap_zero]

/-- Each ball of a shrunk configuration has range contained in the original ball's range. -/
theorem range_shrinkConfiguration_subset [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (a b : Fin n → ℝ) (hab : ∀ i, a i = 0 ∧ b i = 0 ∨ b i ≠ 0) (i : Fin n) :
    range ((shrinkConfiguration (frame := frame) (hframe := hframe) hU e a b hab).val i) ⊆
      range (e.val i) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨shrinkMap (a i) (b i) y, rfl⟩

/-- When the inner shrink parameter `b i` is nonzero, the shrunk ball lands inside the image of
the open unit ball `Metric.ball 0 1 ⊆ D₃`. -/
theorem shrinkConfiguration_mem_openBall_image [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (a b : Fin n → ℝ) (hab : ∀ i, a i = 0 ∧ b i = 0 ∨ b i ≠ 0)
    (i : Fin n) (hb : b i ≠ 0) (y : D₃) :
    ∃ z : D₃, ‖(z : E₃)‖ < 1 ∧
      (shrinkConfiguration (frame := frame) (hframe := hframe) hU e a b hab).val i y =
        e.val i z :=
  ⟨shrinkMap (a i) (b i) y, norm_shrinkFun_lt_one (a i) hb y, rfl⟩

/-- Scaling shrink parameters linearly by `s ∈ [0, 1]` defines a continuous homotopy of positive
input configurations that fixes every centre jet for all `s`. -/
theorem continuous_shrinkConfiguration_homotopy [T2Space N] (hU : (U : Set N) ⊆ I.interior N)
    (a b : Fin n → ℝ) (hb : ∀ i, b i ≠ 0) :
    ∃ H : C(unitInterval × PositiveInputConfiguration n (U : Set N) disc ambient,
        PositiveInputConfiguration n (U : Set N) disc ambient),
      (∀ e, H (0, e) = e) ∧
      (∀ e, H (1, e) = shrinkConfiguration (frame := frame) (hframe := hframe) hU e a b
        (fun i ↦ Or.inr (hb i))) ∧
      (∀ s e, positiveInputJet frame hframe (H (s, e)) = positiveInputJet frame hframe e) := by
  have hab (s : unitInterval) (i : Fin n) :
      (s : ℝ) * a i = 0 ∧ (s : ℝ) * b i = 0 ∨ (s : ℝ) * b i ≠ 0 := by
    rcases eq_or_ne (s : ℝ) 0 with hs | hs
    · exact Or.inl ⟨by simp [hs], by simp [hs]⟩
    · exact Or.inr (mul_ne_zero hs (hb i))
  let F : unitInterval × PositiveInputConfiguration n (U : Set N) disc ambient →
      PositiveInputConfiguration n (U : Set N) disc ambient := fun q ↦
    shrinkConfiguration (frame := frame) (hframe := hframe) hU q.2
      (fun i ↦ (q.1 : ℝ) * a i) (fun i ↦ (q.1 : ℝ) * b i) (hab q.1)
  have hF : Continuous F := by
    have hval : Continuous (fun q : unitInterval ×
        PositiveInputConfiguration n (U : Set N) disc ambient ↦ q.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (((continuous_apply i).comp hval).prodMk
        ((continuous_shrinkCM_smul (a i) (b i)).comp
          (continuous_subtypeVal.comp continuous_fst)))
  refine ⟨⟨F, hF⟩, fun e ↦ ?_, fun e ↦ ?_, fun s e ↦ ?_⟩
  · refine positiveInputConfiguration_ext fun i y ↦ ?_
    change e.val i (shrinkMap ((0 : ℝ) * a i) ((0 : ℝ) * b i) y) = e.val i y
    simp [shrinkMap_zero]
  · refine positiveInputConfiguration_ext fun i y ↦ ?_
    change e.val i (shrinkMap ((1 : ℝ) * a i) ((1 : ℝ) * b i) y) = e.val i (shrinkMap (a i) (b i) y)
    simp
  · exact positiveInputJet_shrinkConfiguration hU e _ _ (hab s)

omit [IsManifold I ∞ N] in
/-- Along the straight-line homotopy `straightLine H B t` in an interior chart `κ`, if `H 0 = 0`
and `HasFDerivAt H B 0`, then the centre and first derivative of
`(κ ∘ straightLine H B t ∘ ρ) ∘ val` are independent of `t` and equal `κ 0` and
`mfderiv κ 0 (B (frameVal frame u))`. -/
theorem straightLine_jet_preserving {κ : E₃ → N} (hκ : MDifferentiableAt 𝓘(ℝ, E₃) I κ 0)
    {H : E₃ → E₃} {B : E₃ →L[ℝ] E₃} (hH0 : H 0 = 0) (hHd : HasFDerivAt H B 0)
    {ρ : E₃ → E₃} (hρ0 : ρ 0 = 0) (hρd : HasFDerivAt ρ (ContinuousLinearMap.id ℝ E₃) 0)
    (t : ℝ) :
    ((κ ∘ straightLine H B t ∘ ρ) ∘ (Subtype.val : D₃ → E₃)) inputDiscOrigin = κ 0 ∧
      ∀ u, mfderiv (𝓡∂ 3) I ((κ ∘ straightLine H B t ∘ ρ) ∘ (Subtype.val : D₃ → E₃))
          inputDiscOrigin (frame u) = mfderiv 𝓘(ℝ, E₃) I κ 0 (B (frameVal frame u)) := by
  have hL0 : (straightLine H B t ∘ ρ) 0 = 0 := by
    simp [straightLine, hρ0, hH0]
  have hL : HasFDerivAt (straightLine H B t ∘ ρ) B 0 := by
    have h1 : HasFDerivAt H B (ρ 0) := by rwa [hρ0]
    have h2 := (hasFDerivAt_straightLine h1 B t).comp (0 : E₃) hρd
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply,
      smul_apply]
    module
  refine ⟨by simp [inputDiscOrigin, straightLine, hρ0, hH0], fun u ↦ ?_⟩
  exact mfderiv_chart_comp_val_origin hκ hL hL0 frame u

/-- Explicit realization of an interior linear frame configuration `c` by pairwise disjoint
smooth oriented balls contained inside pairwise disjoint open neighbourhoods `V i ⊆ U`. -/
structure BallJetRealization
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient) where
  /-- Separating open neighbourhoods of the centres in `U`. -/
  V : Fin n → Set N
  /-- Each separating neighbourhood is open. -/
  isOpen_V : ∀ i, IsOpen (V i)
  /-- Each centre lies in its separating neighbourhood. -/
  centre_mem_V : ∀ i, (c.val i).proj ∈ V i
  /-- Each separating neighbourhood lies inside `U`. -/
  V_subset_U : ∀ i, V i ⊆ (U : Set N)
  /-- The separating neighbourhoods are pairwise disjoint. -/
  pairwise_disjoint_V : Pairwise fun i j ↦ Disjoint (V i) (V j)
  /-- The realizing positive input ball configuration. -/
  balls : PositiveInputConfiguration n (U : Set N) disc ambient
  /-- Each ball stays inside its separating neighbourhood. -/
  range_subset_V : ∀ i, range (balls.val i) ⊆ V i
  /-- The centre jet of `balls` equals `c`. -/
  jet_eq : positiveInputJet frame hframe balls = c

/-- Every frame configuration in an open interior subset `U ⊆ I.interior N` admits a
`BallJetRealization` with prescribed separating open neighbourhoods. -/
theorem BallJetRealization.exists_of_subset_interior [T2Space N]
    (hU : (U : Set N) ⊆ I.interior N)
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient) :
    Nonempty (BallJetRealization (disc := disc) (frame := frame) (hframe := hframe) c) := by
  obtain ⟨V, hVo, hpV, hVU, hVdisj⟩ :=
    exists_pairwise_disjoint_isOpen_nhds c.property.2 U.isOpen fun i ↦ (c.property.1 i).1
  have hball (i : Fin n) := exists_ball_jet (fun x hx ↦ hU (hVU i hx))
    ((hVo i).mem_nhds (hpV i)) frame (c.val i).frameEquiv
  choose e he hrange h0 hjet using hball
  let res := PositiveInputConfiguration.ofJet (disc := disc) (hframe := hframe) e he
    (fun i ↦ (hrange i).trans (hVU i))
    (fun i j hij ↦ (hVdisj hij).mono (hrange i) (hrange j)) c fun i ↦ ⟨h0 i, hjet i⟩
  exact ⟨⟨V, hVo, hpV, hVU, hVdisj, res.val, hrange, res.property⟩⟩

/-- Two-stage linearization certificate for a compact family `f : C(X, jet ⁻¹' {c})` of positive
input configurations with fixed centre jet `c`: first radially shrink all balls by common positive
parameters `(a i, b i)`, then linearly interpolate in separating interior charts to a single
constant linear ball configuration. -/
structure FibreLinearizationData
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient)
    {X : Type*} [TopologicalSpace X]
    (f : C(X, positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c})) where
  /-- Separating open neighbourhoods of the centres inside `U`. -/
  V : Fin n → Set N
  isOpen_V : ∀ i, IsOpen (V i)
  V_subset_U : ∀ i, V i ⊆ (U : Set N)
  pairwise_disjoint_V : Pairwise fun i j ↦ Disjoint (V i) (V j)
  /-- Outer positive radial shrink parameters for each ball. -/
  a : Fin n → ℝ
  /-- Inner positive radial shrink parameters for each ball. -/
  b : Fin n → ℝ
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  /-- Target constant ball configuration in the fibre over `c`. -/
  target : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
    frame hframe ⁻¹' {c}
  /-- Stage 1: radial shrinking homotopy in the fibre. -/
  shrinkHomotopy : C(unitInterval × X,
    positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c})
  /-- Stage 2: chartwise straight-line homotopy in the fibre collapsing to `target`. -/
  linearHomotopy : C(unitInterval × X,
    positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c})
  shrink_zero : ∀ x, shrinkHomotopy (0, x) = f x
  shrink_one_eq_linear_zero : ∀ x, shrinkHomotopy (1, x) = linearHomotopy (0, x)
  linear_one : ∀ x, linearHomotopy (1, x) = target
  linear_range_subset : ∀ t x i, range ((linearHomotopy (t, x)).val.val i) ⊆ V i

/-- Any `FibreLinearizationData` concatenates its two stages to certify `f.Nullhomotopic`. -/
theorem FibreLinearizationData.nullhomotopic
    {c : LinearInputConfiguration n (U : Set N) coordinates ambient}
    {X : Type*} [TopologicalSpace X]
    {f : C(X, positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c})}
    (L : FibreLinearizationData c f) : f.Nullhomotopic := by
  let f₁ : C(X, positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}) :=
    ⟨fun x ↦ L.linearHomotopy (0, x),
      L.linearHomotopy.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h₁ : f.Homotopic f₁ := ⟨{
    toFun := L.shrinkHomotopy
    continuous_toFun := L.shrinkHomotopy.continuous
    map_zero_left := L.shrink_zero
    map_one_left := L.shrink_one_eq_linear_zero }⟩
  have h₂ : f₁.Homotopic (ContinuousMap.const X L.target) := ⟨{
    toFun := L.linearHomotopy
    continuous_toFun := L.linearHomotopy.continuous
    map_zero_left := fun _ ↦ rfl
    map_one_left := L.linear_one }⟩
  exact ⟨L.target, h₁.trans h₂⟩

/-- Every compact family in a jet fibre over an interior open region `U` admits an explicit
two-stage `FibreLinearizationData` certificate (assuming `X` is nonempty). -/
theorem FibreLinearizationData.exists_of_compact [T2Space N]
    (hU : (U : Set N) ⊆ I.interior N)
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : C(X, positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c})) :
    Nonempty (FibreLinearizationData c f) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let g (i : Fin n) (x : X) : C^∞⟮𝓡∂ 3, D₃; I, N⟯ := (f x).val.val i
  have hg (i : Fin n) : Continuous (g i) :=
    (continuous_apply i).comp f.continuous.subtypeVal.subtypeVal
  have hgp (x : X) (i : Fin n) := (f x).val.property.1 i
  have hgdisj (x : X) := (f x).val.property.2
  have hjet (x : X) := (positiveInputJet_eq_iff (f x).val c).1 (f x).property
  have hint (x : X) (i : Fin n) (y : D₃) : I.IsInteriorPoint (g i x y) :=
    hU ((hgp x i).2.1 ⟨y, rfl⟩)
  obtain ⟨V, hVo, hpV, hVU, hVdisj⟩ :=
    exists_pairwise_disjoint_isOpen_nhds c.property.2 U.isOpen fun i ↦ (c.property.1 i).1
  have hlin (i : Fin n) := exists_linearization (hVo i) (fun y hy ↦ hU (hVU i hy)) (hpV i) frame
    (c.val i).frameEquiv (g i) (hg i) (fun x ↦ (hjet x i).1) (fun x u ↦ (hjet x i).2 u)
  choose a b h ha hb hcont h0 h1 hprop using hlin
  have hab (s : unitInterval) (i : Fin n) :
      (s : ℝ) * a i = 0 ∧ (s : ℝ) * b i = 0 ∨ (s : ℝ) * b i ≠ 0 := by
    rcases eq_or_ne (s : ℝ) 0 with hs | hs
    · exact Or.inl ⟨by simp [hs], by simp [hs]⟩
    · exact Or.inr (mul_ne_zero hs (hb i).ne')
  let F₁ (q : unitInterval × X) : positiveInputJet (n := n) (U := (U : Set N))
      (ambient := ambient) (disc := disc) frame hframe ⁻¹' {c} :=
    fibreMk c (fun i ↦ (g i q.2).comp (shrinkCM (q.1 * a i) (q.1 * b i)))
      (fun i ↦ isSmoothEmbedding_comp_shrinkMap (hgp q.2 i).1 (hint q.2 i) (hab q.1 i))
      (fun i ↦ (range_comp_subset_range (shrinkMap (q.1 * a i) (q.1 * b i)) (g i q.2)).trans
        (hgp q.2 i).2.1)
      (fun i j hij ↦ (hgdisj q.2 hij).mono
        (range_comp_subset_range (shrinkMap (q.1 * a i) (q.1 * b i)) (g i q.2))
        (range_comp_subset_range (shrinkMap (q.1 * a j) (q.1 * b j)) (g j q.2)))
      fun i ↦ ⟨by
          change g i q.2 (shrinkMap _ _ inputDiscOrigin) = _
          rw [shrinkMap_origin]
          exact (hjet q.2 i).1,
        fun u ↦ by
          change mfderiv (𝓡∂ 3) I (g i q.2 ∘ shrinkMap _ _) inputDiscOrigin (frame u) = _
          rw [mfderiv_comp_shrinkMap_origin (((g i q.2).contMDiff _).mdifferentiableAt (by simp))]
          exact (hjet q.2 i).2 u⟩
  have hF₁ : Continuous F₁ :=
    ((continuous_pi fun i ↦ ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (((hg i).comp continuous_snd).prodMk ((continuous_shrinkCM_smul (a i) (b i)).comp
        (continuous_subtypeVal.comp continuous_fst)))).subtype_mk _).subtype_mk _
  let F₂ (q : unitInterval × X) : positiveInputJet (n := n) (U := (U : Set N))
      (ambient := ambient) (disc := disc) frame hframe ⁻¹' {c} :=
    fibreMk c (fun i ↦ h i q) (fun i ↦ (hprop i q.1 q.2).1)
      (fun i ↦ (hprop i q.1 q.2).2.1.trans (hVU i))
      (fun i j hij ↦ (hVdisj hij).mono (hprop i q.1 q.2).2.1 (hprop j q.1 q.2).2.1)
      fun i ↦ ⟨(hprop i q.1 q.2).2.2.1, (hprop i q.1 q.2).2.2.2⟩
  have hF₂ : Continuous F₂ :=
    ((continuous_pi fun i ↦ hcont i).subtype_mk _).subtype_mk _
  refine ⟨⟨V, hVo, hVU, hVdisj, a, b, ha, hb, F₂ (1, x₀), ⟨F₁, hF₁⟩, ⟨F₂, hF₂⟩,
    fun x ↦ positiveInputJet_fibre_ext fun i y ↦ ?_,
    fun x ↦ positiveInputJet_fibre_ext fun i y ↦ ?_,
    fun x ↦ Subtype.ext (Subtype.ext (funext fun i ↦ h1 i x x₀)),
    fun t x i ↦ (hprop i t x).2.1⟩⟩
  · change g i x (shrinkMap ((0 : ℝ) * a i) ((0 : ℝ) * b i) y) = g i x y
    simp [shrinkMap_zero]
  · change ((g i x).comp (shrinkCM ((1 : unitInterval) * a i) ((1 : unitInterval) * b i))) y =
      h i (0, x) y
    rw [h0 i x]
    simp

/-- Every fibre of the centre jet map over an open interior region `U` is path-connected. -/
theorem pathConnectedSpace_preimage_positiveInputJet [T2Space N]
    (hU : (U : Set N) ⊆ I.interior N)
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient) :
    PathConnectedSpace (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
      (ambient := ambient) frame hframe ⁻¹' {c}) := by
  obtain ⟨e₀⟩ := nonempty_preimage_positiveInputJet (disc := disc) (frame := frame)
    (hframe := hframe) hU c
  refine ⟨⟨e₀⟩, fun x y ↦ ?_⟩
  let g : C(Bool, positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
      (ambient := ambient) frame hframe ⁻¹' {c}) :=
    ⟨fun b ↦ if b then x else y, continuous_of_discreteTopology⟩
  obtain ⟨z, ⟨H⟩⟩ := nullhomotopic_of_preimage_positiveInputJet (hframe := hframe) hU c g
  have hjoin (b : Bool) : Joined (if b then x else y) z :=
    ⟨⟨⟨fun t ↦ H (t, b), by fun_prop⟩, by simp [g], by simp⟩⟩
  exact (hjoin true).trans (hjoin false).symm

/-- Unified certification package for the positive input centre-jet map over an open interior
region `U ⊆ I.interior N` (Paper F §1–2, F.8). -/
structure PositiveInputJetPackage [T2Space N]
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) : Prop where
  /-- Every interior oriented frame configuration is realized by disjoint balls. -/
  nonempty_fibre : ∀ c : LinearInputConfiguration n (U : Set N) coordinates ambient,
    Nonempty (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
      (ambient := ambient) frame hframe ⁻¹' {c})
  /-- Every jet fibre is path-connected. -/
  pathConnected_fibre : ∀ c : LinearInputConfiguration n (U : Set N) coordinates ambient,
    PathConnectedSpace (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
      (ambient := ambient) frame hframe ⁻¹' {c})
  /-- Every compact family in any jet fibre is null-homotopic within that fibre. -/
  compact_nullhomotopic : ∀ (c : LinearInputConfiguration n (U : Set N) coordinates ambient)
    (X : Type) [TopologicalSpace X] [CompactSpace X]
    (f : C(X, positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
      (ambient := ambient) frame hframe ⁻¹' {c})), f.Nullhomotopic
  /-- Every frame configuration admits a local trivialization of the centre jet map. -/
  locally_trivial : ∀ c : LinearInputConfiguration n (U : Set N) coordinates ambient,
    ∃ T : Bundle.Trivialization
        (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
          frame hframe ⁻¹' {c})
        (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
          frame hframe),
      c ∈ T.baseSet
  /-- The centre jet map is a weak homotopy equivalence. -/
  weakEquiv : (⟨positiveInputJet frame hframe, hcont⟩ :
      C(PositiveInputConfiguration n (U : Set N) disc ambient,
        LinearInputConfiguration n (U : Set N) coordinates ambient)).IsWeakHomotopyEquivalence

/-- **Package 1 assembly theorem:** for every open interior region `U ⊆ I.interior N` on which
the centre jet map is continuous, all fibre contractibility, local triviality, and weak homotopy
equivalence properties hold simultaneously. -/
theorem positiveInputJetPackage_of_subset_interior [T2Space N]
    (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) :
    PositiveInputJetPackage (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont where
  nonempty_fibre c := nonempty_preimage_positiveInputJet (hframe := hframe) hU c
  pathConnected_fibre c := pathConnectedSpace_preimage_positiveInputJet (hframe := hframe) hU c
  compact_nullhomotopic c _ _ _ f :=
    nullhomotopic_of_preimage_positiveInputJet (hframe := hframe) hU c f
  locally_trivial c := exists_trivialization_positiveInputJet (hframe := hframe) hU hcont c
  weakEquiv :=
    isWeakHomotopyEquivalence_positiveInputJet_of_subset_interior (hframe := hframe) hU hcont

/-- Path-connectedness of `PositiveInputConfiguration` is equivalent to path-connectedness of
`LinearInputConfiguration` over any interior open region `U`. -/
theorem PositiveInputJetPackage.pathConnectedSpace_iff [T2Space N]
    {hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)}
    (P : PositiveInputJetPackage (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont) :
    PathConnectedSpace (PositiveInputConfiguration n (U : Set N) disc ambient) ↔
      PathConnectedSpace (LinearInputConfiguration n (U : Set N) coordinates ambient) :=
  P.weakEquiv.pathConnectedSpace_iff

/-- Two positive input configurations are joined by a path if and only if their centre jets are
joined by a path in `LinearInputConfiguration`. -/
theorem PositiveInputJetPackage.joined_iff [T2Space N]
    {hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)}
    (P : PositiveInputJetPackage (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont)
    (b₁ b₂ : PositiveInputConfiguration n (U : Set N) disc ambient) :
    Joined (positiveInputJet frame hframe b₁) (positiveInputJet frame hframe b₂) ↔
      Joined b₁ b₂ :=
  P.weakEquiv.joined_iff

/-- The centre jet map induces a bijection on every homotopy group `π_k` at every basepoint. -/
theorem PositiveInputJetPackage.homotopyGroup_bijective [T2Space N]
    {hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)}
    (P : PositiveInputJetPackage (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont)
    (k : ℕ) (b : PositiveInputConfiguration n (U : Set N) disc ambient) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin k)
        (⟨positiveInputJet frame hframe, hcont⟩ :
          C(PositiveInputConfiguration n (U : Set N) disc ambient,
            LinearInputConfiguration n (U : Set N) coordinates ambient))
        rfl (x := b)) :=
  P.weakEquiv.bijective k b

end PositiveInputJetPackage

/-! ### Section 2: Local Trivialization, Supported Sections & Serre Fibration Lifting Package -/

section TrivializationAndSerreLifting

open ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

section DiffeoComposition

variable {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E K}

/-- Public finite composition of a `Fin m`-indexed family of smooth diffeomorphisms of `N`. -/
def composeDiffeoFin {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) : N ≃ₘ⟮I, I⟯ N :=
  match m with
  | 0 => Diffeomorph.refl I N ∞
  | _ + 1 => (f 0).trans (composeDiffeoFin (fun i ↦ f i.succ))

/-- If every factor in `composeDiffeoFin` fixes `y`, then so does the composite. -/
theorem composeDiffeoFin_apply_of_all_fixed {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) (y : N)
    (h : ∀ i, f i y = y) : composeDiffeoFin f y = y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [composeDiffeoFin, Diffeomorph.coe_trans, Function.comp_apply, h 0]
    exact ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)

/-- If every factor in `composeDiffeoFin` fixes `y`, then so does the inverse composite. -/
theorem composeDiffeoFin_symm_apply_of_all_fixed {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N) (y : N)
    (h : ∀ i, f i y = y) : (composeDiffeoFin f).symm y = y := by
  have hfix : composeDiffeoFin f y = y := composeDiffeoFin_apply_of_all_fixed f y h
  conv_lhs => rw [← hfix]
  exact (composeDiffeoFin f).symm_apply_apply y

/-- On each slice `V i` of a pairwise disjoint support family, `composeDiffeoFin` agrees
identically with the `i`-th diffeomorphism `f i`. -/
theorem composeDiffeoFin_eq_on_disjoint_slice {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N)
    (V : Fin m → Set N) (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hsupp : ∀ i, ∀ y ∉ V i, f i y = y) (i : Fin m) {y : N} (hy : y ∈ V i) :
    composeDiffeoFin f y = f i y := by
  induction m with
  | zero => exact i.elim0
  | succ k ih =>
    revert hy
    refine Fin.cases ?_ ?_ i
    · intro hy
      simp only [composeDiffeoFin, Diffeomorph.coe_trans, Function.comp_apply]
      have hfy : f 0 y ∈ V 0 := by
        by_contra hnot
        exact hnot (((f 0).injective (hsupp 0 (f 0 y) hnot)).symm ▸ hy)
      exact composeDiffeoFin_apply_of_all_fixed _ _ fun j ↦
        hsupp j.succ (f 0 y) (Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero j).symm) hfy)
    · intro j hy
      simp only [composeDiffeoFin, Diffeomorph.coe_trans, Function.comp_apply]
      have hy0 : y ∉ V 0 := Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero j)) hy
      rw [hsupp 0 y hy0]
      exact ih (fun r ↦ f r.succ) (fun r ↦ V r.succ)
        (fun a b hab ↦ hdisj ((Fin.succ_injective k).ne hab))
        (fun r ↦ hsupp r.succ) j hy

/-- On each slice `V i` of a pairwise disjoint support family, the inverse of `composeDiffeoFin`
agrees identically with `(f i).symm`. -/
theorem composeDiffeoFin_symm_eq_on_disjoint_slice {m : ℕ} (f : Fin m → N ≃ₘ⟮I, I⟯ N)
    (V : Fin m → Set N) (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hsupp : ∀ i, ∀ y ∉ V i, f i y = y) (i : Fin m) {y : N} (hy : y ∈ V i) :
    (composeDiffeoFin f).symm y = (f i).symm y := by
  have hmem : (f i).symm y ∈ V i := by
    by_contra hnot
    have hfix := hsupp i ((f i).symm y) hnot
    rw [(f i).apply_symm_apply] at hfix
    exact hnot (hfix ▸ hy)
  apply (composeDiffeoFin f).injective
  change composeDiffeoFin f ((composeDiffeoFin f).symm y) = composeDiffeoFin f ((f i).symm y)
  rw [(composeDiffeoFin f).apply_symm_apply,
    composeDiffeoFin_eq_on_disjoint_slice f V hdisj hsupp i hmem,
    (f i).apply_symm_apply]

/-- Weak Whitney continuity of `composeDiffeoFin` for continuously varying families. -/
theorem continuous_composeDiffeoFin [FiniteDimensional ℝ E] [IsManifold I ∞ N]
    {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → N ≃ₘ⟮I, I⟯ N)
    (hf : ∀ i, Continuous fun x : X ↦ (f i x).toContMDiffMap) :
    Continuous fun x : X ↦ (composeDiffeoFin fun i ↦ f i x).toContMDiffMap := by
  induction m with
  | zero =>
    simp only [composeDiffeoFin]
    exact continuous_const
  | succ k ih =>
    have hcomp : Continuous (fun p : C^∞⟮I, N; I, N⟯ × C^∞⟮I, N; I, N⟯ ↦ p.1.comp p.2) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney
    exact hcomp.comp ((ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)).prodMk (hf 0))

/-- Weak Whitney continuity of the inverse of `composeDiffeoFin`. -/
theorem continuous_composeDiffeoFin_symm [FiniteDimensional ℝ E] [IsManifold I ∞ N]
    {X : Type*} [TopologicalSpace X] {m : ℕ} (f : Fin m → X → N ≃ₘ⟮I, I⟯ N)
    (hf : ∀ i, Continuous fun x : X ↦ (f i x).symm.toContMDiffMap) :
    Continuous fun x : X ↦ (composeDiffeoFin fun i ↦ f i x).symm.toContMDiffMap := by
  induction m with
  | zero =>
    simp only [composeDiffeoFin]
    exact continuous_const
  | succ k ih =>
    have hcomp : Continuous (fun p : C^∞⟮I, N; I, N⟯ × C^∞⟮I, N; I, N⟯ ↦ p.1.comp p.2) :=
      ContMDiffMap.continuous_comp_manifoldWeakWhitney
    exact hcomp.comp ((hf 0).prodMk (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)))

end DiffeoComposition

section SupportedMotions

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
  {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin}

omit [IsManifold I ∞ N] in
/-- A diffeomorphism fixing the complement of `L ⊆ V` maps `V` into itself. -/
theorem apply_mem_of_fixes_compl {ψ : N ≃ₘ⟮I, I⟯ N} {L V : Set N}
    (hψ : ∀ y ∉ L, ψ y = y) (hLV : L ⊆ V) {x : N} (hx : x ∈ V) : ψ x ∈ V := by
  by_cases h : ψ x ∈ L
  · exact hLV h
  · have hx' : ψ x = x := ψ.injective (hψ _ h)
    rwa [hx']

omit [IsManifold I ∞ N] in
/-- The inverse of a diffeomorphism fixing `Lᶜ` also fixes `Lᶜ`. -/
theorem symm_fixes_compl {ψ : N ≃ₘ⟮I, I⟯ N} {L : Set N}
    (hψ : ∀ y ∉ L, ψ y = y) : ∀ y ∉ L, ψ.symm y = y := fun y hy ↦ by
  conv_lhs => rw [← hψ y hy]
  exact ψ.symm_apply_apply y

omit [IsManifold I ∞ N] in
/-- The derivative of the inverse of a diffeomorphism cancels its derivative. -/
theorem mfderiv_symm_cancel (ψ : N ≃ₘ⟮I, I⟯ N) (x : N) (v : E₃) :
    mfderiv I I ψ.symm (ψ x) (mfderiv I I ψ x v) = v := by
  have h := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    (ψ.symm.mdifferentiable (by simp) (ψ x)) (ψ.mdifferentiable (by simp) x)
  have hid : (ψ.symm ∘ ψ : N → N) = id := funext ψ.symm_apply_apply
  rw [hid, mfderiv_id] at h
  exact (congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v) h).symm

omit [IsManifold I ∞ N] in
/-- Derivative at the origin of a ball post-composed with an ambient diffeomorphism. -/
theorem mfderiv_diffeo_comp_origin (ψ : N ≃ₘ⟮I, I⟯ N) (f : C^∞⟮𝓡∂ 3, D₃; I, N⟯) (v : E₃) :
    mfderiv (𝓡∂ 3) I (ψ.toContMDiffMap.comp f) inputDiscOrigin v =
      mfderiv I I ψ (f inputDiscOrigin) (mfderiv (𝓡∂ 3) I f inputDiscOrigin v) :=
  congrArg (fun A ↦ A v) (mfderiv_comp (I := 𝓡∂ 3) (I' := I) (I'' := I) inputDiscOrigin
    (ψ.mdifferentiable (by simp) (f inputDiscOrigin))
    (f.contMDiff.mdifferentiable (by simp) inputDiscOrigin))

omit [IsManifold I ∞ N] in
/-- Transporting a tangent vector along an equality of base points leaves its coordinate value
unchanged. -/
theorem eq_rec_tangent_coe {x y : N} (h : x = y) (u : TangentSpace I x) :
    ((h ▸ u : TangentSpace I y) : E₃) = (u : E₃) := by
  subst h
  rfl

/-- Transport a `PositiveInputConfiguration` by an ambient diffeomorphism `ψ` supported inside
`L ⊆ U`, given the target frame configuration `c'` reached by `ψ` on the centre jets. -/
def transportBallConfig (ψ : N ≃ₘ⟮I, I⟯ N) {L : Set N} (hψ : ∀ y ∉ L, ψ y = y)
    (hLU : L ⊆ (U : Set N)) (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (c' : LinearInputConfiguration n (U : Set N) coordinates ambient)
    (hc : ∀ i, ψ (e.val i inputDiscOrigin) = (c'.val i).proj ∧
      ∀ u, mfderiv I I ψ (e.val i inputDiscOrigin)
        (mfderiv (𝓡∂ 3) I (e.val i) inputDiscOrigin (frame u)) = ((c'.val i).frameEquiv u : E₃)) :
    {b : PositiveInputConfiguration n (U : Set N) disc ambient //
      positiveInputJet frame hframe b = c'} :=
  PositiveInputConfiguration.ofJet (fun i ↦ ψ.toContMDiffMap.comp (e.val i))
    (fun i ↦ isSmoothEmbedding_diffeomorph_comp (e.property.1 i).1 ψ)
    (fun i ↦ by
      rintro _ ⟨x, rfl⟩
      exact apply_mem_of_fixes_compl hψ hLU ((e.property.1 i).2.1 ⟨x, rfl⟩))
    (fun i j hij ↦ by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Set.disjoint_left.mp (e.property.2 hij) ⟨x, rfl⟩ ⟨y, ψ.injective hy⟩)
    c' (fun i ↦ ⟨(hc i).1, fun u ↦
      (mfderiv_diffeo_comp_origin ψ (e.val i) (frame u)).trans ((hc i).2 u)⟩)

/-- Pointwise evaluation of a transported ball configuration. -/
@[simp]
theorem transportBallConfig_val_apply (ψ : N ≃ₘ⟮I, I⟯ N) {L : Set N} (hψ : ∀ y ∉ L, ψ y = y)
    (hLU : L ⊆ (U : Set N)) (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (c' : LinearInputConfiguration n (U : Set N) coordinates ambient) (hc) (i : Fin n) (x : D₃) :
    (transportBallConfig (frame := frame) (hframe := hframe) ψ hψ hLU e c' hc).val.val i x =
      ψ (e.val i x) :=
  rfl

/-- Public structure packaging a local family of compactly supported ambient isotopies carrying a
reference frame configuration `c` to nearby frame configurations `b ∈ W`. -/
structure SupportedFrameMotionData
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient) where
  /-- Open neighbourhood of `c` in `LinearInputConfiguration`. -/
  W : TopologicalSpace.Opens (LinearInputConfiguration n (U : Set N) coordinates ambient)
  /-- `c` lies in `W`. -/
  mem_W : c ∈ W
  /-- Common compact support of all ambient isotopies. -/
  L : Set N
  isCompact_L : IsCompact L
  L_subset_U : L ⊆ (U : Set N)
  /-- Isotopy family `Φ : W → I → Diff(N)`. -/
  Φ : W → unitInterval → N ≃ₘ⟮I, I⟯ N
  continuous_Φ : Continuous fun p : W × unitInterval ↦ (Φ p.1 p.2).toContMDiffMap
  continuous_Φ_symm : Continuous fun p : W × unitInterval ↦ (Φ p.1 p.2).symm.toContMDiffMap
  apply_zero : ∀ b y, Φ b 0 y = y
  apply_ref : ∀ t y, Φ ⟨c, mem_W⟩ t y = y
  apply_of_notMem : ∀ b t, ∀ y ∉ L, Φ b t y = y
  carries : ∀ b : W, ∀ i, Φ b 1 (c.val i).proj = (b.val.val i).proj ∧
    ∀ v, (mfderiv I I (Φ b 1) (c.val i).proj ((c.val i).frameEquiv v) : E₃) =
      (b.val.val i).frameEquiv v

/-- Construct `SupportedFrameMotionData` around any frame configuration `c` in an open interior
subset `U ⊆ I.interior N` from `ExoticS4.hasSupportedLinearSections_of_subset_interior`. -/
theorem SupportedFrameMotionData.exists_of_subset_interior [T2Space N]
    (hU : (U : Set N) ⊆ I.interior N)
    (c : LinearInputConfiguration n (U : Set N) coordinates ambient) :
    Nonempty (SupportedFrameMotionData (I := I) c) := by
  obtain ⟨W, hcW, L, Φ, hLc, hLU, hΦ, hΦs, h0, href, hsupp, hcar⟩ :=
    ExoticS4.hasSupportedLinearSections_of_subset_interior (m := n) (coordinates := coordinates)
      (ambient := ambient) hU c
  refine ⟨⟨W, hcW, L, hLc, hLU, Φ, hΦ, hΦs, h0, href, hsupp, fun b i ↦ ?_⟩⟩
  obtain ⟨h, hv⟩ := hcar b i
  exact ⟨h, fun v ↦ (eq_rec_tangent_coe h _).symm.trans (hv v)⟩

namespace SupportedFrameMotionData

variable {c : LinearInputConfiguration n (U : Set N) coordinates ambient}

/-- Move a ball configuration with jet `b ∈ M.W` back to the fibre over `c` via `(M.Φ b 1)⁻¹`. -/
def moveBack (M : SupportedFrameMotionData (I := I) c)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (h : positiveInputJet frame hframe e ∈ M.W) :
    positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c} :=
  let b : M.W := ⟨positiveInputJet frame hframe e, h⟩
  let hcar := M.carries b
  let hc : ∀ i, (M.Φ b 1).symm (e.val i inputDiscOrigin) = (c.val i).proj ∧
      ∀ u, mfderiv I I (M.Φ b 1).symm (e.val i inputDiscOrigin)
        (mfderiv (𝓡∂ 3) I (e.val i) inputDiscOrigin (frame u)) = ((c.val i).frameEquiv u : E₃) :=
    fun i ↦ by
      obtain ⟨h0, h1⟩ := (positiveInputJet_eq_iff (hframe := hframe) e b.val).1 rfl i
      have hx : e.val i inputDiscOrigin = M.Φ b 1 (c.val i).proj := h0.trans (hcar i).1.symm
      refine ⟨by rw [hx, (M.Φ b 1).symm_apply_apply], fun u ↦ ?_⟩
      have key : ∀ x (_ : x = M.Φ b 1 (c.val i).proj) (w : E₃)
          (_ : w = mfderiv I I (M.Φ b 1) (c.val i).proj ((c.val i).frameEquiv u)),
          mfderiv I I (M.Φ b 1).symm x w = ((c.val i).frameEquiv u : E₃) := by
        rintro _ rfl _ rfl
        exact mfderiv_symm_cancel (M.Φ b 1) _ _
      exact key _ hx _ ((h1 u).trans ((hcar i).2 u).symm)
  let res := transportBallConfig (frame := frame) (hframe := hframe) (M.Φ b 1).symm
    (symm_fixes_compl (M.apply_of_notMem b 1)) M.L_subset_U e c hc
  ⟨res.val, res.property⟩

/-- Move a ball configuration in the fibre over `c` forward to the fibre over `b ∈ M.W` via
`M.Φ b 1`. -/
def moveForth (M : SupportedFrameMotionData (I := I) c) (b : M.W)
    (g : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}) :
    {e : PositiveInputConfiguration n (U : Set N) disc ambient //
      positiveInputJet frame hframe e = b.val} :=
  let hcar := M.carries b
  let hc : ∀ i, M.Φ b 1 (g.val.val i inputDiscOrigin) = (b.val.val i).proj ∧
      ∀ u, mfderiv I I (M.Φ b 1) (g.val.val i inputDiscOrigin)
        (mfderiv (𝓡∂ 3) I (g.val.val i) inputDiscOrigin (frame u)) =
        ((b.val.val i).frameEquiv u : E₃) :=
    fun i ↦ by
      obtain ⟨h0, h1⟩ := (positiveInputJet_eq_iff g.val c).1 g.property i
      refine ⟨by rw [h0]; exact (hcar i).1, fun u ↦ ?_⟩
      have key : ∀ x (_ : x = (c.val i).proj) (w : E₃) (_ : w = (c.val i).frameEquiv u),
          mfderiv I I (M.Φ b 1) x w = ((b.val.val i).frameEquiv u : E₃) := by
        rintro _ rfl _ rfl
        exact (hcar i).2 u
      exact key _ h0 _ (h1 u)
  transportBallConfig (frame := frame) (hframe := hframe) (M.Φ b 1)
    (M.apply_of_notMem b 1) M.L_subset_U g.val b.val hc

/-- Pointwise evaluation of `moveBack`. -/
@[simp]
theorem moveBack_val_apply (M : SupportedFrameMotionData (I := I) c)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (h : positiveInputJet frame hframe e ∈ M.W) (i : Fin n) (x : D₃) :
    (M.moveBack (frame := frame) (hframe := hframe) e h).val.val i x =
      (M.Φ ⟨positiveInputJet frame hframe e, h⟩ 1).symm (e.val i x) :=
  rfl

/-- Pointwise evaluation of `moveForth`. -/
@[simp]
theorem moveForth_val_apply (M : SupportedFrameMotionData (I := I) c) (b : M.W)
    (g : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}) (i : Fin n) (x : D₃) :
    (M.moveForth (frame := frame) (hframe := hframe) b g).val.val i x =
      M.Φ b 1 (g.val.val i x) :=
  rfl

/-- `moveForth` is a left inverse to `moveBack`. -/
theorem moveForth_moveBack (M : SupportedFrameMotionData (I := I) c)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (h : positiveInputJet frame hframe e ∈ M.W) :
    (M.moveForth ⟨positiveInputJet frame hframe e, h⟩
      (M.moveBack (frame := frame) (hframe := hframe) e h)).val = e := by
  refine positiveInputConfiguration_ext fun i x ↦ ?_
  rw [moveForth_val_apply, moveBack_val_apply]
  exact (M.Φ ⟨positiveInputJet frame hframe e, h⟩ 1).apply_symm_apply (e.val i x)

/-- `moveBack` is a left inverse to `moveForth`. -/
theorem moveBack_moveForth (M : SupportedFrameMotionData (I := I) c) (b : M.W)
    (g : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}) :
    M.moveBack (frame := frame) (hframe := hframe) (M.moveForth b g).val
      (by rw [(M.moveForth b g).property]; exact b.property) = g := by
  refine positiveInputJet_fibre_ext fun i x ↦ ?_
  have hb : (⟨positiveInputJet frame hframe (M.moveForth b g).val,
      by rw [(M.moveForth b g).property]; exact b.property⟩ : M.W) = b :=
    Subtype.ext (M.moveForth b g).property
  rw [moveBack_val_apply, hb, moveForth_val_apply]
  exact (M.Φ b 1).symm_apply_apply (g.val.val i x)

/-- Continuity of `moveBack` on the preimage of `M.W`. -/
theorem continuous_moveBack (M : SupportedFrameMotionData (I := I) c)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) :
    Continuous (fun e : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
        (ambient := ambient) frame hframe ⁻¹'
          (M.W : Set (LinearInputConfiguration n (U : Set N) coordinates ambient)) ↦
      M.moveBack (frame := frame) (hframe := hframe) e.val e.property) := by
  have hval : Continuous (fun e : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc)
      (ambient := ambient) frame hframe ⁻¹'
        (M.W : Set (LinearInputConfiguration n (U : Set N) coordinates ambient)) ↦ e.val) :=
    continuous_subtypeVal
  have hΦs : Continuous fun b : M.W ↦ (M.Φ b 1).symm.toContMDiffMap :=
    M.continuous_Φ_symm.comp (continuous_id.prodMk continuous_const)
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((hΦs.comp ((hcont.comp hval).subtype_mk _)).prodMk
      ((continuous_apply i).comp (continuous_subtypeVal.comp hval)))

/-- Continuity of `moveForth` on `M.W × fibre`. -/
theorem continuous_moveForth (M : SupportedFrameMotionData (I := I) c) :
    Continuous (fun p : M.W ×
        (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
          frame hframe ⁻¹' {c}) ↦
      (M.moveForth (frame := frame) (hframe := hframe) p.1 p.2).val) := by
  have hval : Continuous (fun p : M.W ×
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe ⁻¹' {c}) ↦ p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hΦ1 : Continuous fun b : M.W ↦ (M.Φ b 1).toContMDiffMap :=
    M.continuous_Φ.comp (continuous_id.prodMk continuous_const)
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((hΦ1.comp continuous_fst).prodMk
      ((continuous_apply i).comp (continuous_subtypeVal.comp hval)))

open Classical in
/-- Explicit `Bundle.Trivialization` of `positiveInputJet` over `M.W` built directly from
`SupportedFrameMotionData`. -/
def toTrivialization (M : SupportedFrameMotionData (I := I) c)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    (g₀ : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}) :
    Bundle.Trivialization
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe ⁻¹' {c})
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe) where
  toFun e := (positiveInputJet frame hframe e,
    if h : positiveInputJet frame hframe e ∈ M.W then M.moveBack e h else g₀)
  invFun p := if h : p.1 ∈ M.W then (M.moveForth ⟨p.1, h⟩ p.2).val else p.2.val
  source := positiveInputJet frame hframe ⁻¹' M.W
  target := (M.W : Set _) ×ˢ univ
  map_source' _ he := ⟨he, trivial⟩
  map_target' := by
    rintro ⟨b, g⟩ ⟨hb, -⟩
    replace hb : b ∈ M.W := hb
    change positiveInputJet frame hframe
      (if h : b ∈ M.W then (M.moveForth ⟨b, h⟩ g).val else g.val) ∈ M.W
    rw [dite_eq_left hb, (M.moveForth ⟨b, hb⟩ g).property]
    exact hb
  left_inv' e he := by
    have he' : positiveInputJet frame hframe e ∈ M.W := he
    change (if h : positiveInputJet frame hframe e ∈ M.W then
      (M.moveForth ⟨positiveInputJet frame hframe e, h⟩
        (if h : positiveInputJet frame hframe e ∈ M.W then M.moveBack e h else g₀)).val
      else _) = e
    simp only [dite_eq_left he']
    exact M.moveForth_moveBack e he'
  right_inv' := by
    rintro ⟨b, g⟩ ⟨hb, -⟩
    replace hb : b ∈ M.W := hb
    change (positiveInputJet frame hframe
      (if h : b ∈ M.W then (M.moveForth ⟨b, h⟩ g).val else g.val), _) = (b, g)
    simp only [dite_eq_left hb]
    have hJ := (M.moveForth ⟨b, hb⟩ g).property
    have hJW : positiveInputJet frame hframe (M.moveForth ⟨b, hb⟩ g).val ∈ M.W := by
      rw [hJ]; exact hb
    rw [dite_eq_left hJW]
    exact Prod.ext hJ (M.moveBack_moveForth ⟨b, hb⟩ g)
  open_source := hcont.isOpen_preimage _ M.W.isOpen
  open_target := M.W.isOpen.prod isOpen_univ
  continuousOn_toFun := by
    refine hcont.continuousOn.prodMk ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (M.continuous_moveBack hcont).congr fun e ↦ (dite_eq_left e.property).symm
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (M.continuous_moveForth.comp
      (((continuous_fst.comp continuous_subtypeVal).subtype_mk fun p ↦ p.property.1).prodMk
        (continuous_snd.comp continuous_subtypeVal))).congr fun p ↦ ?_
    have hp : p.val.1 ∈ M.W := p.property.1
    simp only [Set.domRestrict, Function.comp_apply, dite_eq_left hp]
  baseSet := M.W
  open_baseSet := M.W.isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The reference configuration `c` lies in the base set of `M.toTrivialization`. -/
theorem mem_baseSet_toTrivialization (M : SupportedFrameMotionData (I := I) c)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    (g₀ : positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
      frame hframe ⁻¹' {c}) :
    c ∈ (M.toTrivialization hcont g₀).baseSet :=
  M.mem_W

end SupportedFrameMotionData

/-- Public structure packaging a local family of compactly supported ambient isotopies carrying a
reference positive ball configuration `e` to nearby ball configurations `e' ∈ W`
(from `BallInputSections`). -/
structure SupportedBallMotionData
    (e : PositiveInputConfiguration n (U : Set N) disc ambient) where
  /-- Open neighbourhood of `e` in `PositiveInputConfiguration`. -/
  W : TopologicalSpace.Opens (PositiveInputConfiguration n (U : Set N) disc ambient)
  mem_W : e ∈ W
  /-- Common compact support of the ambient ball isotopies inside `U`. -/
  L : Set N
  isCompact_L : IsCompact L
  L_subset_U : L ⊆ (U : Set N)
  /-- Ambient diffeomorphism isotopy family `Φ : W → I → Diff(N)`. -/
  Φ : W → unitInterval → N ≃ₘ⟮I, I⟯ N
  continuous_Φ : Continuous fun p : W × unitInterval ↦ (Φ p.1 p.2).toContMDiffMap
  continuous_Φ_symm : Continuous fun p : W × unitInterval ↦ (Φ p.1 p.2).symm.toContMDiffMap
  apply_zero : ∀ e' y, Φ e' 0 y = y
  apply_ref : ∀ t y, Φ ⟨e, mem_W⟩ t y = y
  apply_of_notMem : ∀ e' t, ∀ y ∉ L, Φ e' t y = y
  carries_balls : ∀ e' : W, ∀ i (x : D₃), Φ e' 1 (e.val i x) = e'.val.val i x

/-- Construct `SupportedBallMotionData` around any positive input configuration `e` in an open
interior subset `U ⊆ I.interior N` from `ExoticS4.hasSupportedBallSections_of_subset_interior`. -/
theorem SupportedBallMotionData.exists_of_subset_interior [T2Space N]
    (hU : (U : Set N) ⊆ I.interior N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient) :
    Nonempty (SupportedBallMotionData (I := I) e) := by
  obtain ⟨W, heW, L, Φ, hLc, hLU, hΦ, hΦs, h0, href, hsupp, hcar⟩ :=
    ExoticS4.hasSupportedBallSections_of_subset_interior (m := n) (disc := disc)
      (ambient := ambient) hU e
  exact ⟨⟨W, heW, L, hLc, hLU, Φ, hΦ, hΦs, h0, href, hsupp, hcar⟩⟩

/-- **Compatibility of ball sections with centre jets:** any ambient diffeomorphism carrying ball
configuration `e` pointwise to `e'` automatically carries the centre jet `positiveInputJet e` to
`positiveInputJet e'` (both centres and tangent frames). -/
theorem carries_positiveInputJet_of_carries_balls (ψ : N ≃ₘ⟮I, I⟯ N)
    (e e' : PositiveInputConfiguration n (U : Set N) disc ambient)
    (hcar : ∀ i (x : D₃), ψ (e.val i x) = e'.val i x) (i : Fin n) :
    ψ ((positiveInputJet (coordinates := coordinates) frame hframe e).val i).proj =
        ((positiveInputJet (coordinates := coordinates) frame hframe e').val i).proj ∧
      ∀ v, (mfderiv I I ψ
          ((positiveInputJet (coordinates := coordinates) frame hframe e).val i).proj
          (((positiveInputJet (coordinates := coordinates) frame hframe e).val i).frameEquiv v) :
            E₃) =
        ((positiveInputJet (coordinates := coordinates) frame hframe e').val i).frameEquiv v := by
  refine ⟨hcar i inputDiscOrigin, fun v ↦ ?_⟩
  have hev :
      (((positiveInputJet (coordinates := coordinates) frame hframe e).val i).frameEquiv v : E₃) =
        mfderiv (𝓡∂ 3) I (e.val i) inputDiscOrigin (frame v) :=
    positiveInputJet_frameEquiv e i v
  have hfun : ψ.toContMDiffMap.comp (e.val i) = e'.val i :=
    ContMDiffMap.ext (hcar i)
  rw [positiveInputJet_val_proj, positiveInputJet_frameEquiv]
  change mfderiv I I ψ (e.val i inputDiscOrigin)
      (((positiveInputJet (coordinates := coordinates) frame hframe e).val i).frameEquiv v : E₃) =
    mfderiv (𝓡∂ 3) I (e'.val i) inputDiscOrigin (frame v)
  rw [hev, ← hfun]
  exact (mfderiv_diffeo_comp_origin ψ (e.val i) (frame v)).symm

/-- Every `SupportedBallMotionData` automatically carries centre jets at `t = 1`. -/
theorem SupportedBallMotionData.carries_positiveInputJet
    {e : PositiveInputConfiguration n (U : Set N) disc ambient}
    (M : SupportedBallMotionData (I := I) e) (e' : M.W) (i : Fin n) :
    M.Φ e' 1 ((positiveInputJet (coordinates := coordinates) frame hframe e).val i).proj =
        ((positiveInputJet (coordinates := coordinates) frame hframe e'.val).val i).proj ∧
      ∀ v, (mfderiv I I (M.Φ e' 1)
          ((positiveInputJet (coordinates := coordinates) frame hframe e).val i).proj
          (((positiveInputJet (coordinates := coordinates) frame hframe e).val i).frameEquiv v) :
            E₃) =
        ((positiveInputJet (coordinates := coordinates) frame hframe e'.val).val i).frameEquiv
          v :=
  carries_positiveInputJet_of_carries_balls (frame := frame) (hframe := hframe)
    (M.Φ e' 1) e e'.val (M.carries_balls e') i

end SupportedMotions

section BoxLiftingInterface

variable {ι E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

/-- The union of the lower faces of the coordinate box `Icc a b` in the directions `T`. -/
def boxLowerFaces (a b : ι → ℝ) (T : Finset ι) : Set (ι → ℝ) :=
  Icc a b ∩ ⋃ i ∈ T, {x | x i = a i}

/-- Characterization of membership in `boxLowerFaces`. -/
theorem mem_boxLowerFaces {a b x : ι → ℝ} {T : Finset ι} :
    x ∈ boxLowerFaces a b T ↔ x ∈ Icc a b ∧ ∃ i ∈ T, x i = a i := by
  simp [boxLowerFaces]

/-- `boxLowerFaces` is closed in `ι → ℝ`. -/
theorem isClosed_boxLowerFaces (a b : ι → ℝ) (T : Finset ι) :
    IsClosed (boxLowerFaces a b T) :=
  isClosed_Icc.inter <| isClosed_biUnion_finset fun i _ ↦
    isClosed_eq (continuous_apply i) continuous_const

/-- Retraction of the box `Icc a b` onto its lower faces in the directions `T` by moving
diagonally down until some coordinate in `T` hits its lower bound. -/
def boxLowerRetract [DecidableEq ι] (a : ι → ℝ) {T : Finset ι} (hT : T.Nonempty)
    (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ T then x i - T.inf' hT (fun j ↦ x j - a j) else x i

/-- `boxLowerRetract` is continuous. -/
theorem continuous_boxLowerRetract [DecidableEq ι] (a : ι → ℝ) {T : Finset ι} (hT : T.Nonempty) :
    Continuous (boxLowerRetract a hT) := by
  refine continuous_pi fun i ↦ ?_
  unfold boxLowerRetract
  split_ifs
  · exact (continuous_apply i).sub
      (Continuous.finset_inf'_apply hT fun j _ ↦ (continuous_apply j).sub continuous_const)
  · exact continuous_apply i

/-- `boxLowerRetract` maps `Icc a b` into `boxLowerFaces a b T`. -/
theorem mapsTo_boxLowerRetract [DecidableEq ι] {a b : ι → ℝ} {T : Finset ι} (hT : T.Nonempty) :
    MapsTo (boxLowerRetract a hT) (Icc a b) (boxLowerFaces a b T) := by
  intro x hx
  have hle : ∀ j ∈ T, T.inf' hT (fun j ↦ x j - a j) ≤ x j - a j :=
    fun j hj ↦ Finset.inf'_le _ hj
  have h0 : 0 ≤ T.inf' hT (fun j ↦ x j - a j) :=
    (Finset.le_inf'_iff hT _).2 fun j _ ↦ sub_nonneg.2 (hx.1 j)
  obtain ⟨k, hk, hkm⟩ := Finset.exists_mem_eq_inf' hT (fun j ↦ x j - a j)
  refine mem_boxLowerFaces.2 ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, k, hk, ?_⟩
  · by_cases hi : i ∈ T
    · simp only [boxLowerRetract, hi, ↓reduceIte]
      linarith [hle i hi]
    · simpa [boxLowerRetract, hi] using hx.1 i
  · by_cases hi : i ∈ T
    · simpa [boxLowerRetract, hi] using (sub_le_self _ h0).trans (hx.2 i)
    · simpa [boxLowerRetract, hi] using hx.2 i
  · simp [boxLowerRetract, hk, hkm]

/-- `boxLowerRetract` is the identity on `boxLowerFaces a b T`. -/
theorem boxLowerRetract_eq_self [DecidableEq ι] {a b x : ι → ℝ} {T : Finset ι} (hT : T.Nonempty)
    (hx : x ∈ boxLowerFaces a b T) : boxLowerRetract a hT x = x := by
  obtain ⟨hx, k, hk, hka⟩ := mem_boxLowerFaces.1 hx
  have h0 : T.inf' hT (fun j ↦ x j - a j) = 0 :=
    le_antisymm ((Finset.inf'_le _ hk).trans (by simp [hka]))
      ((Finset.le_inf'_iff hT _).2 fun j _ ↦ sub_nonneg.2 (hx.1 j))
  funext i
  simp [boxLowerRetract, h0]

/-- Public box-lifting property: every continuous lift of `H` over `boxLowerFaces a b T` extends
to a continuous lift of `H` over the entire box `Icc a b`. -/
def BoxLiftingProperty (p : E → B) (H : (ι → ℝ) → B) (a b : ι → ℝ) (T : Finset ι) : Prop :=
  ∀ g : (ι → ℝ) → E, ContinuousOn g (boxLowerFaces a b T) →
    (∀ x ∈ boxLowerFaces a b T, p (g x) = H x) →
    ∃ G : (ι → ℝ) → E, ContinuousOn G (Icc a b) ∧ (∀ x ∈ Icc a b, p (G x) = H x) ∧
      ∀ x ∈ boxLowerFaces a b T, G x = g x

/-- Any box mapped into the base set of a `Bundle.Trivialization` satisfies
`BoxLiftingProperty` relative to any nonempty set of lower faces. -/
theorem boxLiftingProperty_of_trivialization {p : E → B} (e : Bundle.Trivialization F p)
    {H : (ι → ℝ) → B} (hH : Continuous H) {a b : ι → ℝ} {T : Finset ι} (hT : T.Nonempty)
    (hab : MapsTo H (Icc a b) e.baseSet) :
    BoxLiftingProperty p H a b T := by
  classical
  intro g hg hgH
  have hr := mapsTo_boxLowerRetract (b := b) (a := a) hT
  have hsrc : MapsTo (fun x ↦ g (boxLowerRetract a hT x)) (Icc a b) e.source := fun x hx ↦ by
    rw [e.mem_source, hgH _ (hr hx)]
    exact hab (mem_boxLowerFaces.1 (hr hx)).1
  refine ⟨fun x ↦ e.lift (g (boxLowerRetract a hT x)) (H x), ?_,
    fun x hx ↦ e.proj_lift (hab hx), fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp <| e.liftCM.continuous.comp <|
      ((hg.comp (continuous_boxLowerRetract a hT).continuousOn hr).mapsToRestrict hsrc).prodMk
        (hH.continuousOn.mapsToRestrict hab)
  · have hpx : p (g x) ∈ e.baseSet := by
      rw [hgH x hx]
      exact hab (mem_boxLowerFaces.1 hx).1
    simp only [boxLowerRetract_eq_self hT hx, ← hgH x hx]
    exact e.lift_self hpx

end BoxLiftingInterface

section JetSerreFibration

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
  {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin}

/-- Any box mapped into the domain `M.W` of a `SupportedFrameMotionData` satisfies
`BoxLiftingProperty` for `positiveInputJet`. -/
theorem boxLiftingProperty_of_supportedFrameMotion
    (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    {c : LinearInputConfiguration n (U : Set N) coordinates ambient}
    (M : SupportedFrameMotionData (I := I) c)
    {ι : Type*} {H : (ι → ℝ) → LinearInputConfiguration n (U : Set N) coordinates ambient}
    (hH : Continuous H) {a b : ι → ℝ} {T : Finset ι} (hT : T.Nonempty)
    (hab : MapsTo H (Icc a b) (M.W : Set _)) :
    BoxLiftingProperty (positiveInputJet (disc := disc) (ambient := ambient) frame hframe)
      H a b T := by
  obtain ⟨g₀⟩ := nonempty_preimage_positiveInputJet (disc := disc) (frame := frame)
    (hframe := hframe) hU c
  exact boxLiftingProperty_of_trivialization (M.toTrivialization hcont g₀) hH hT hab

/-- The centre jet map over an open interior region `U` has the homotopy lifting property for
every finite-dimensional cube `κ → I`. -/
theorem cubeHomotopyLifting_positiveInputJet (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    (κ : Type*) [Finite κ] :
    HasHomotopyLiftingProperty
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe) (κ → unitInterval) :=
  ExoticS4.hasHomotopyLiftingProperty_cube_of_forall_exists_trivialization
    (fun c ↦ by
      obtain ⟨T, hT⟩ := exists_trivialization_positiveInputJet (hframe := hframe) hU hcont c
      exact ⟨_, _, T, hT⟩) κ

/-- The centre jet map over an open interior region `U` is a Serre fibration in `TopCat`. -/
theorem serreFibration_positiveInputJet (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom
        (⟨positiveInputJet frame hframe, hcont⟩ :
          C(PositiveInputConfiguration n (U : Set N) disc ambient,
            LinearInputConfiguration n (U : Set N) coordinates ambient))) :=
  ExoticS4.TopCat.mem_serreFibrations_of_forall_exists_trivialization fun c ↦ by
    obtain ⟨T, hT⟩ := exists_trivialization_positiveInputJet (hframe := hframe) hU hcont c
    exact ⟨_, _, T, hT⟩

/-- Path lifting for `positiveInputJet`: every continuous path of frame configurations starting at
the jet of `e₀` lifts to a continuous path of positive input ball configurations starting at
`e₀`. -/
theorem exists_pathLift_positiveInputJet (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    (e₀ : PositiveInputConfiguration n (U : Set N) disc ambient)
    (γ : C(unitInterval, LinearInputConfiguration n (U : Set N) coordinates ambient))
    (hγ0 : γ 0 = positiveInputJet frame hframe e₀) :
    ∃ γLift : C(unitInterval, PositiveInputConfiguration n (U : Set N) disc ambient),
      γLift 0 = e₀ ∧ ∀ t, positiveInputJet frame hframe (γLift t) = γ t := by
  have hhlp := cubeHomotopyLifting_positiveInputJet (hframe := hframe) hU hcont (Fin 0)
  let f : C(Fin 0 → unitInterval, PositiveInputConfiguration n (U : Set N) disc ambient) :=
    ContinuousMap.const _ e₀
  let H : C(unitInterval × (Fin 0 → unitInterval),
      LinearInputConfiguration n (U : Set N) coordinates ambient) :=
    ⟨fun q ↦ γ q.1, γ.continuous.comp continuous_fst⟩
  obtain ⟨G, hGp, hG0⟩ := hhlp f H (fun _ ↦ hγ0)
  let x₀ : Fin 0 → unitInterval := Fin.elim0
  refine ⟨⟨fun t ↦ G (t, x₀), G.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    hG0 x₀, fun t ↦ congrFun hGp (t, x₀)⟩

/-- Unified certification package for local sections, trivializations, and Serre fibration
lifting of `positiveInputJet` over an open interior region `U ⊆ I.interior N`. -/
structure JetFibrationSectionPackage
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) : Prop where
  /-- Supported local isotopy sections for interior linear frame configurations. -/
  linearSections : HasSupportedLinearSections (IN := I) n U coordinates ambient
  /-- Supported local isotopy sections for interior positive ball configurations. -/
  ballSections : HasSupportedBallSections (IN := I) n U disc ambient
  /-- Local trivialization of the centre jet map around every frame configuration. -/
  exists_trivialization : ∀ c : LinearInputConfiguration n (U : Set N) coordinates ambient,
    ∃ T : Bundle.Trivialization
        (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
          frame hframe ⁻¹' {c})
        (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
          frame hframe),
      c ∈ T.baseSet
  /-- Cube homotopy lifting property in every dimension `k`. -/
  cubeLifting : ∀ k : ℕ,
    HasHomotopyLiftingProperty
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe) (Fin k → unitInterval)
  /-- Serre fibration membership in `TopCat`. -/
  serreFibration : TauCeti.TopCat.serreFibrations
    (TopCat.ofHom
      (⟨positiveInputJet frame hframe, hcont⟩ :
        C(PositiveInputConfiguration n (U : Set N) disc ambient,
          LinearInputConfiguration n (U : Set N) coordinates ambient)))

/-- **Package 2 assembly theorem:** over any open interior region `U ⊆ I.interior N`, the
supported linear and ball sections yield local trivializations, cube homotopy lifting, and a
Serre fibration structure for `positiveInputJet`. -/
theorem jetFibrationSectionPackage_of_subset_interior (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) :
    JetFibrationSectionPackage (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont where
  linearSections := ExoticS4.hasSupportedLinearSections_of_subset_interior hU
  ballSections := ExoticS4.hasSupportedBallSections_of_subset_interior hU
  exists_trivialization c := exists_trivialization_positiveInputJet (hframe := hframe) hU hcont c
  cubeLifting k := cubeHomotopyLifting_positiveInputJet (hframe := hframe) hU hcont (Fin k)
  serreFibration := serreFibration_positiveInputJet (hframe := hframe) hU hcont

end JetSerreFibration

end TrivializationAndSerreLifting

/-! ### Section 3: Neat Boundary Collar & Outward Frame Compatibility Package -/

section NeatBoundaryCollar

section BoundaryChartFields

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- In any chart of the maximal atlas around a boundary point `q`, a tangent vector `v` points
outward if and only if its zeroth chart coordinate is strictly negative. -/
theorem isOutwardPointing_iff_coord_neg_of_mem_maximalAtlas
    {ψ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ M) {q : M} (hqψ : q ∈ ψ.source)
    (hq : q ∈ (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) q) :
    IsOutwardPointing q v ↔
      EuclideanSpace.proj (0 : Fin (n + 1))
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (ψ.extend (𝓡∂ (n + 1))) q v) < 0 := by
  have h1 := ExoticS4.isOutwardPointing_neg_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hqψ hq (-v)
  rw [neg_neg, map_neg] at h1
  have h2 : EuclideanSpace.proj (0 : Fin (n + 1))
      (-(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (ψ.extend (𝓡∂ (n + 1))) q v)) =
      -EuclideanSpace.proj (0 : Fin (n + 1))
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (ψ.extend (𝓡∂ (n + 1))) q v) :=
    map_neg (EuclideanSpace.proj (0 : Fin (n + 1))) _
  rw [h2, neg_pos] at h1
  exact h1

/-- A chart-constant inward frame package on a boundary chart `ψ` with strictly positive zeroth
model coordinate `w₀ 0 > 0`. -/
structure BoundaryChartInwardFrame (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] where
  /-- A chart of the smooth maximal atlas. -/
  ψ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))
  mem_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ M
  /-- Constant model vector with positive inward normal coordinate. -/
  w₀ : EuclideanSpace ℝ (Fin (n + 1))
  normal_pos : 0 < w₀ 0

namespace BoundaryChartInwardFrame

/-- The smooth chart-constant vector field determined by `F`. -/
def field (F : BoundaryChartInwardFrame n M) (y : M) : TangentSpace (𝓡∂ (n + 1)) y :=
  ExoticS4.chartField F.ψ F.w₀ y

/-- The chart-constant inward field is smooth on `F.ψ.source`. -/
theorem contMDiffOn_field (F : BoundaryChartInwardFrame n M) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y ↦ (⟨y, F.field y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) F.ψ.source :=
  ExoticS4.contMDiffOn_chartField F.mem_atlas F.w₀

/-- In the chart `F.ψ`, the field reads constantly as `F.w₀`. -/
theorem mfderiv_extend_field (F : BoundaryChartInwardFrame n M) {y : M} (hy : y ∈ F.ψ.source) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (F.ψ.extend (𝓡∂ (n + 1))) y
      (F.field y) = F.w₀ :=
  ExoticS4.mfderiv_extend_chartField F.mem_atlas F.w₀ hy

/-- Along `F.ψ.source ∩ ∂M`, `F.field` points strictly inward (its negation points outward). -/
theorem isOutwardPointing_neg_field (F : BoundaryChartInwardFrame n M) {y : M}
    (hy : y ∈ F.ψ.source) (hby : y ∈ (𝓡∂ (n + 1)).boundary M) :
    IsOutwardPointing y (-F.field y) :=
  ExoticS4.isOutwardPointing_neg_chartField F.mem_atlas F.w₀ F.normal_pos hy hby

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Positive convex combinations of two inward boundary vectors remain inward. -/
theorem isOutwardPointing_neg_convex {q : M} {v₁ v₂ : TangentSpace (𝓡∂ (n + 1)) q}
    (h₁ : IsOutwardPointing q (-v₁)) (h₂ : IsOutwardPointing q (-v₂))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsOutwardPointing q (-(a • v₁ + b • v₂)) := by
  have h := IsOutwardPointing.convex (n := n) q h₁ h₂ ha hb hab
  simpa only [neg_add, smul_neg, Set.mem_ofPred_eq] using h

end BoundaryChartInwardFrame

end BoundaryChartFields

section NeatEmbeddings

variable {k m : ℕ} {S W : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) S] [IsManifold (𝓡∂ (k + 1)) ∞ S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- A smooth embedding `e : S → W` of manifolds with boundary is **neat** if it carries boundary
points of `S` exactly to boundary points of `W`. -/
structure IsNeatEmbedding (e : S → W) : Prop where
  /-- `e` is a smooth embedding. -/
  smoothEmbedding : IsSmoothEmbedding (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) ∞ e
  /-- `e` carries `∂S` exactly to `∂W`. -/
  boundary_iff : ∀ x, e x ∈ (𝓡∂ (m + 1)).boundary W ↔ x ∈ (𝓡∂ (k + 1)).boundary S

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- **Outward/inward frame transport under a neat embedding:** at every boundary point `x ∈ ∂S`,
the differential `mfderiv e x` preserves inward-pointing tangent vectors (and reflects them on
the image). -/
theorem IsNeatEmbedding.isOutwardPointing_neg_mfderiv_iff {e : S → W}
    (he : IsNeatEmbedding (k := k) (m := m) e) {x : S} (hx : x ∈ (𝓡∂ (k + 1)).boundary S)
    (v : TangentSpace (𝓡∂ (k + 1)) x) :
    IsOutwardPointing (e x) (-(mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x v)) ↔
      IsOutwardPointing x (-v) := by
  set h := he.smoothEmbedding.isImmersion.isImmersionOfComplement_complement.isImmersionAt x
  have hψ1 : h.codChart ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
  have hφ1 : h.domChart ∈ IsManifold.maximalAtlas (𝓡∂ (k + 1)) 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas
  obtain ⟨c, hc, hcL⟩ := ExoticS4.exists_pos_equiv_inl_apply_zero h he.boundary_iff hx
  rw [ExoticS4.isOutwardPointing_neg_iff_of_mem_maximalAtlas hψ1 h.mem_codChart_source
        ((he.boundary_iff x).2 hx),
      ExoticS4.isOutwardPointing_neg_iff_of_mem_maximalAtlas hφ1 h.mem_domChart_source hx]
  have hcomp := DFunLike.congr_fun
    (ExoticS4.mfderiv_codChart_extend_comp_mfderiv h (by simp) h.mem_domChart_source) v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hcomp
  let u : EuclideanSpace ℝ (Fin (k + 1)) :=
    mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (h.domChart.extend (𝓡∂ (k + 1))) x v
  rw [hcomp]
  change 0 < (h.equiv (u, 0)) 0 ↔ 0 < u 0
  rw [hcL]
  exact mul_pos_iff_of_pos_left hc

/-- Matched smooth inward vector fields `(u, v)` on `S` and `W` intertwined by a neat embedding
`e : S → W`. -/
structure NeatEmbeddingInwardFields (e : S → W) where
  /-- Smooth inward field on the source `S`. -/
  u : (x : S) → TangentSpace (𝓡∂ (k + 1)) x
  /-- Smooth inward field on the target `W`. -/
  v : (y : W) → TangentSpace (𝓡∂ (m + 1)) y
  smooth_u : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)).tangent ∞
    (fun x ↦ (⟨x, u x⟩ : TangentBundle (𝓡∂ (k + 1)) S))
  smooth_v : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
    (fun y ↦ (⟨y, v y⟩ : TangentBundle (𝓡∂ (m + 1)) W))
  inward_u : ∀ x ∈ (𝓡∂ (k + 1)).boundary S, IsOutwardPointing x (-u x)
  inward_v : ∀ y ∈ (𝓡∂ (m + 1)).boundary W, IsOutwardPointing y (-v y)
  intertwines : ∀ x, mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x (u x) = v (e x)

/-- Every neat embedding of a compact manifold with boundary into a Hausdorff, σ-compact manifold
with boundary admits matched smooth inward vector fields `(u, v)`. -/
theorem NeatEmbeddingInwardFields.exists_of_neat [CompactSpace S] [T2Space W]
    [SigmaCompactSpace W] {e : S → W} (he : IsNeatEmbedding (k := k) (m := m) e) :
    Nonempty (NeatEmbeddingInwardFields (k := k) (m := m) e) := by
  obtain ⟨v, hv, hvin, hvtan⟩ :=
    ExoticS4.exists_inward_field_tangent he.smoothEmbedding he.boundary_iff
  obtain ⟨u, hu, hue, huin⟩ :=
    ExoticS4.exists_pullback_inward_field he.smoothEmbedding he.boundary_iff hv hvin hvtan
  exact ⟨⟨u, v, hu, hv, huin, hvin, hue⟩⟩

/-- For compact `S`, the forward flow-out of the matched source field `F.u` is a local
diffeomorphism at every point of `∂S × [0, ∞)`. -/
theorem NeatEmbeddingInwardFields.isLocalDiffeomorphAt_source_flowOut
    [T2Space S] [CompactSpace S] {e : S → W} (F : NeatEmbeddingInwardFields (k := k) (m := m) e)
    (p : ↥((𝓡∂ (k + 1)).boundary S) × EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ (k + 1)) ∞
      (fun q : ↥((𝓡∂ (k + 1)).boundary S) × EuclideanHalfSpace 1 ↦
        forwardIntegralCurve F.u q.1 (q.2.val 0)) p :=
  ExoticS4.isLocalDiffeomorphAt_forwardFlowOut F.smooth_u F.inward_u p

/-- A pair of smooth collars `(cs, cw)` of `S` and `W` intertwined fibre-by-fibre by a neat
embedding `e : S → W`. -/
structure NeatCollarPair {e : S → W} (he : IsNeatEmbedding (k := k) (m := m) e) where
  /-- Smooth collar of the source manifold `S`. -/
  cs : SmoothCollar k ∞ S
  /-- Smooth collar of the target manifold `W`. -/
  cw : SmoothCollar m ∞ W
  /-- `e` carries every source collar ray to the corresponding target collar ray at equal depth. -/
  intertwines : ∀ (x : ↥((𝓡∂ (k + 1)).boundary S)) (t : normalIioOpens 1),
    e (cs (x, t)) = cw (⟨e x, (he.boundary_iff x).2 x.property⟩, t)

namespace NeatCollarPair

variable {e : S → W} {he : IsNeatEmbedding (k := k) (m := m) e}

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- The image of the source collar under `e` lies inside the target collar range. -/
theorem image_range_subset (P : NeatCollarPair he) :
    e '' range P.cs ⊆ range P.cw := by
  rintro _ ⟨_, ⟨⟨x, t⟩, rfl⟩, rfl⟩
  exact ⟨(⟨e x, (he.boundary_iff x).2 x.property⟩, t), (P.intertwines x t).symm⟩

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- Every point `e (P.cs (x, t))` lies in `P.cw.opensRange`. -/
theorem apply_mem_target_opensRange (P : NeatCollarPair he)
    (x : ↥((𝓡∂ (k + 1)).boundary S)) (t : normalIioOpens 1) :
    e (P.cs (x, t)) ∈ P.cw.opensRange := by
  rw [P.intertwines x t]
  exact P.cw.apply_mem_opensRange _

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- Reading `e (P.cs (x, t))` back in the target collar coordinates recovers `(e x, t)` exactly,
preserving normal depth. -/
theorem target_collar_coords (P : NeatCollarPair he)
    (x : ↥((𝓡∂ (k + 1)).boundary S)) (t : normalIioOpens 1) :
    P.cw.diffeomorphOpensRange.symm ⟨e (P.cs (x, t)), P.apply_mem_target_opensRange x t⟩ =
      (⟨e x, (he.boundary_iff x).2 x.property⟩, t) :=
  P.cw.diffeomorphOpensRange.symm_apply_eq.2
    (Subtype.ext ((P.intertwines x t).trans (P.cw.coe_diffeomorphOpensRange_apply _).symm))

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- The target collar normal depth of `e (P.cs (x, t))` equals `t`. -/
theorem target_depth_eq (P : NeatCollarPair he)
    (x : ↥((𝓡∂ (k + 1)).boundary S)) (t : normalIioOpens 1) :
    (P.cw.diffeomorphOpensRange.symm
      ⟨e (P.cs (x, t)), P.apply_mem_target_opensRange x t⟩).2 = t := by
  rw [P.target_collar_coords x t]

omit [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- The composition `e ∘ P.cs` is injective on `∂S × [0, 1)`. -/
theorem injective_comp_source (P : NeatCollarPair he) : Injective (e ∘ P.cs) :=
  he.smoothEmbedding.isEmbedding.injective.comp P.cs.injective

/-- Every neat embedding of a compact Hausdorff manifold with boundary into a Hausdorff,
σ-compact manifold with boundary admits a `NeatCollarPair`. -/
theorem exists_of_neat [T2Space S] [CompactSpace S] [T2Space W] [SigmaCompactSpace W]
    (he : IsNeatEmbedding (k := k) (m := m) e) :
    Nonempty (NeatCollarPair he) := by
  obtain ⟨cs, cw, hcomp⟩ :=
    ExoticS4.exists_smoothCollar_comp_eq he.smoothEmbedding he.boundary_iff
  exact ⟨⟨cs, cw, hcomp⟩⟩

end NeatCollarPair

/-- Unified compatibility package for a neat embedding `e : S → W` of manifolds with boundary. -/
structure NeatCollarCompatibilityPackage {e : S → W}
    (he : IsNeatEmbedding (k := k) (m := m) e) : Prop where
  /-- `mfderiv e` preserves and reflects inward-pointing vectors along `∂S`. -/
  inward_transport : ∀ (x : S), x ∈ (𝓡∂ (k + 1)).boundary S →
    ∀ v : TangentSpace (𝓡∂ (k + 1)) x,
      IsOutwardPointing (e x) (-(mfderiv (𝓡∂ (k + 1)) (𝓡∂ (m + 1)) e x v)) ↔
        IsOutwardPointing x (-v)
  /-- Existence of matched smooth inward vector fields `(u, v)`. -/
  exists_inward_fields : Nonempty (NeatEmbeddingInwardFields (k := k) (m := m) e)
  /-- Existence of intertwined smooth boundary collars `(cs, cw)`. -/
  exists_collar_pair : Nonempty (NeatCollarPair he)

/-- **Package 3 assembly theorem:** every neat embedding of a compact Hausdorff manifold with
boundary into a Hausdorff σ-compact manifold with boundary satisfies the full
`NeatCollarCompatibilityPackage`. -/
theorem neatCollarCompatibilityPackage_of_neat [T2Space S] [CompactSpace S] [T2Space W]
    [SigmaCompactSpace W] {e : S → W} (he : IsNeatEmbedding (k := k) (m := m) e) :
    NeatCollarCompatibilityPackage he where
  inward_transport _ hx v := he.isOutwardPointing_neg_mfderiv_iff hx v
  exists_inward_fields := NeatEmbeddingInwardFields.exists_of_neat he
  exists_collar_pair := NeatCollarPair.exists_of_neat he

end NeatEmbeddings

end NeatBoundaryCollar

/-! ### Section 4: Smooth Curve Corner-Rounding & Endpoint Collar Package -/

section CurveRoundingAndCollar

section CornerRoundingPackage

open ExoticS4.CurveRound

/-- Two distinct axis directions are classified by a linear equivalence onto a standard `profile`:
either straight (`corner = false`, opposite axis rays) or a right-angle corner (`corner = true`,
orthogonal axis rays). -/
structure AxisCornerClassification (a b : ℝ × ℝ) where
  /-- Orthogonal signed permutation sending `a` to `(1, 0)` and `b` to `(0, 1)` or `(-1, 0)`. -/
  orth : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ
  orth_a : orth a = (1, 0)
  orth_b : orth b = (0, 1) ∨ orth b = (-1, 0)
  /-- Linear equivalence sending the two rays `s • a`, `s • b` (`s ≥ 0`) onto `profile corner`. -/
  profileEquiv : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ
  /-- `true` when the two rays meet at a right-angle corner, `false` when they are opposite. -/
  corner : Bool
  maps_rays : ∀ s : ℝ, 0 ≤ s →
    profileEquiv (s • a) = (s, profile corner s) ∧
    profileEquiv (s • b) = (-s, profile corner (-s))
  straight_of_first_axis : a.2 = 0 → b.2 = 0 → corner = false

/-- Every pair of distinct axis directions admits an `AxisCornerClassification`. -/
theorem AxisCornerClassification.of_distinct {a b : ℝ × ℝ}
    (ha : a ∈ axisDirs) (hb : b ∈ axisDirs) (hab : a ≠ b) :
    Nonempty (AxisCornerClassification a b) := by
  obtain ⟨A, hAa, hAb, -⟩ := exists_signedPerm ha hb hab
  obtain ⟨L, corner, hL, hstr⟩ := exists_profileEquiv ha hb hab
  exact ⟨⟨A, hAa, hAb, L, corner, hL, hstr⟩⟩

/-- Bundled geometric input for corner-rounding a piecewise-smooth embedded circle in a smooth
surface `S`. -/
structure PiecewiseSmoothCircleData (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] where
  /-- Finite index type of vertices. -/
  ι : Type
  finite_ι : Finite ι
  /-- Index type of smooth regular arcs. -/
  κ : Type
  /-- The embedded piecewise-smooth circle. -/
  c : C(Circle, S)
  isEmbedding_c : IsEmbedding c
  /-- Vertex positions on `range c`. -/
  v : ι → S
  vertices_subset : range v ⊆ range c
  /-- Smooth regular arcs covering `range c`. -/
  γ : κ → C(unitInterval, S)
  isEmbedding_γ : ∀ k, IsEmbedding (γ k)
  cover : range c = ⋃ k, range (γ k)
  endpoints : ∀ k, γ k 0 ∈ range v ∧ γ k 1 ∈ range v
  regular : ∀ k, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (edgeInteriorMap (γ k))
  immersed : ∀ k t, Injective (mfderiv 𝓘(ℝ) (𝓡 2) (edgeInteriorMap (γ k)) t)
  /-- Local crossing charts at each vertex mapping the curve into the two coordinate axes. -/
  crossing : ∀ i, ∃ f : S → Circle × Circle,
    IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ f (v i) ∧
    ∀ᶠ q in 𝓝[range c] (v i), (f q).1 = (f (v i)).1 ∨ (f q).2 = (f (v i)).2
  /-- Prescribed pairwise disjoint open neighbourhoods of the vertices. -/
  U : ι → TopologicalSpace.Opens S
  vertex_mem_U : ∀ i, v i ∈ U i
  pairwise_disjoint_U : Pairwise fun i j ↦ Disjoint (U i : Set S) (U j)

/-- Output certificate of corner-rounding a `PiecewiseSmoothCircleData D`. -/
structure RoundedCircleResult {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (D : PiecewiseSmoothCircleData S) where
  /-- The smooth embedded circle obtained by rounding the corners of `D.c`. -/
  d : C(Circle, S)
  isEmbedding_d : IsEmbedding d
  smooth_d : ContMDiff (𝓡 1) (𝓡 2) ∞ d
  immersed_d : ∀ z : Circle, Injective (mfderiv (𝓡 1) (𝓡 2) d z)
  /-- Homotopy from `D.c` to `d` through topological embeddings. -/
  homotopy : D.c.Homotopy d
  stage_embedding : ∀ t : unitInterval, IsEmbedding fun z ↦ homotopy (t, z)
  /-- Outside `⋃ i, D.U i`, the image is strictly unchanged at every stage `t`. -/
  fixed_outside : ∀ t : unitInterval,
    range (fun z ↦ homotopy (t, z)) \ (⋃ i, (D.U i : Set S)) =
      range D.c \ (⋃ i, (D.U i : Set S))

namespace PiecewiseSmoothCircleData

variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- Extract pairwise disjoint `VertexChart`s around all vertices of `D` inside `D.U i`. -/
theorem exists_vertexCharts [T2Space S] (D : PiecewiseSmoothCircleData S) :
    ∃ V : ∀ i : D.ι, VertexChart (range D.c) (D.v i) (D.U i),
      Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source := by
  have hV : ∀ i : D.ι, Nonempty (VertexChart (range D.c) (D.v i) (D.U i)) := fun i ↦ by
    obtain ⟨f, hf, hK⟩ := D.crossing i
    exact exists_vertexChart_of_cross D.isEmbedding_c (D.vertices_subset ⟨i, rfl⟩)
      hf hK (D.U i).isOpen (D.vertex_mem_U i)
  let V : ∀ i : D.ι, VertexChart (range D.c) (D.v i) (D.U i) := fun i ↦ (hV i).some
  exact ⟨V, fun i j hij ↦ (D.pairwise_disjoint_U hij).mono (V i).source_subset (V j).source_subset⟩

/-- **Corner-rounding theorem (packaged):** every `PiecewiseSmoothCircleData D` on a Hausdorff
smooth surface admits a `RoundedCircleResult D`. -/
theorem exists_rounded [T2Space S] (D : PiecewiseSmoothCircleData S) :
    Nonempty (RoundedCircleResult D) := by
  let _ : Finite D.ι := D.finite_ι
  obtain ⟨d, hd_emb, hd_sm, hd_imm, H, hH⟩ :=
    exists_round D.c D.isEmbedding_c D.v D.vertices_subset D.γ D.isEmbedding_γ D.cover
      D.endpoints D.regular D.immersed D.crossing D.U D.vertex_mem_U D.pairwise_disjoint_U
  exact ⟨⟨d, hd_emb, hd_sm, hd_imm, H, fun t ↦ (hH t).1, fun t ↦ (hH t).2⟩⟩

end PiecewiseSmoothCircleData

namespace RoundedCircleResult

variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {D : PiecewiseSmoothCircleData S}

/-- At the endpoint `t = 1`, the rounded circle `R.d` agrees setwise with `D.c` outside the
union of the vertex neighbourhoods `⋃ i, D.U i`. -/
theorem range_diff_eq (R : RoundedCircleResult D) :
    range R.d \ (⋃ i, (D.U i : Set S)) = range D.c \ (⋃ i, (D.U i : Set S)) := by
  have h1 := R.fixed_outside 1
  have hfun : (fun z ↦ R.homotopy (1, z)) = R.d := funext R.homotopy.map_one_left
  rwa [hfun] at h1

omit [IsManifold (𝓡 2) ∞ S] in
/-- Any non-corner `VertexChart` converts directly to a `StraightChart` and hence a slice chart
of the curve. -/
theorem straight_vertexChart_isSliceChart {K : Set S} {p : S} {O : Set S}
    (W : VertexChart K p O) (hW : W.corner = false) :
    IsSliceChart (W.toStraight hW).ψ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) K :=
  TauCeti.isSliceChart_iff.2 fun z hz ↦ by
    rw [(W.toStraight hW).mem_iff z hz]
    simp [mem_prod]

end RoundedCircleResult

end CornerRoundingPackage

section EndpointCollarPackage

open ExoticS4.CurveCollar

/-- A continuous `P`-parameter family of strictly increasing smooth 1D collar reparametrizations
on `normalIioOpens 1` for each endpoint `x ∈ ∂M`, fixing `0` and equal to `id` on `[7/8, 1)`. -/
structure NormalIioRescalingFamily (M P : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M] [TopologicalSpace P] where
  /-- The collar rescaling functions. -/
  ϕ : ↥((𝓡∂ 1).boundary M) → P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯
  /-- Their derivatives. -/
  ϕ' : ↥((𝓡∂ 1).boundary M) → P → C^∞⟮𝓡∂ 1, normalIioOpens 1; 𝓘(ℝ), ℝ⟯
  continuous_ϕ : ∀ x, Continuous (ϕ x)
  apply_zero : ∀ x p, ϕ x p (normalIioOpensZero one_pos) = 0
  hasDeriv : ∀ x p (t : normalIioOpens 1),
    HasDerivWithinAt (realOfNormalIio one_pos (ϕ x p)) (ϕ' x p t) (Ico 0 1) (t.val.val 0)
  deriv_pos : ∀ x p (t : normalIioOpens 1), 0 < ϕ' x p t
  eq_id_outer : ∀ x p (t : normalIioOpens 1), 7 / 8 ≤ (t.val.val 0 : ℝ) → ϕ x p t = t.val.val 0

namespace NormalIioRescalingFamily

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [TopologicalSpace P]

/-- At each `(x, p)`, `F.ϕ x p` lies in `[0, 1)` and induces a smooth diffeomorphism of
`normalIioOpens 1`. -/
theorem pointwise_diffeomorph (F : NormalIioRescalingFamily M P)
    (x : ↥((𝓡∂ 1).boundary M)) (p : P) :
    (∀ t : normalIioOpens 1, 0 ≤ F.ϕ x p t ∧ F.ϕ x p t < 1) ∧
    ∃ e : normalIioOpens 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ normalIioOpens 1,
      ∀ (t : normalIioOpens 1) (hlt : F.ϕ x p t < 1), e t = mkNormalIio (F.ϕ x p t) hlt :=
  diffeomorph_normalIio_of_deriv_pos (F.apply_zero x p) (F.hasDeriv x p)
    (F.deriv_pos x p) (F.eq_id_outer x p)

/-- At any fixed parameter `p : P`, the per-endpoint 1D diffeomorphisms lift to a single global
diffeomorphism of `M` fixing the complement of `c(∂M × [0, 7/8])`. -/
theorem liftSingle [CompactSpace M] [T2Space M] (F : NormalIioRescalingFamily M P)
    (c : SmoothCollar 0 ∞ M) (p : P) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M,
      (∀ x (t : normalIioOpens 1),
        ∃ hlt : F.ϕ x p t < 1, Φ (c (x, t)) = c (x, mkNormalIio (F.ϕ x p t) hlt)) ∧
      (∀ y : M, y ∉ c '' {q : ↥((𝓡∂ 1).boundary M) × normalIioOpens 1 | q.2.val.val 0 ≤ 7 / 8} →
        Φ y = y) := by
  have h1d (x : ↥((𝓡∂ 1).boundary M)) := F.pointwise_diffeomorph x p
  let e1d (x : ↥((𝓡∂ 1).boundary M)) :
      normalIioOpens 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ normalIioOpens 1 :=
    Classical.choose (h1d x).2
  have he1d_apply (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1) (hlt : F.ϕ x p t < 1) :
      e1d x t = mkNormalIio (F.ϕ x p t) hlt :=
    Classical.choose_spec (h1d x).2 t hlt
  have he1d_id (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1)
      (ht : 7 / 8 ≤ (t.val.val 0 : ℝ)) : e1d x t = t := by
    have hlt : F.ϕ x p t < 1 := ((h1d x).1 t).2
    rw [he1d_apply x t hlt]
    exact mkNormalIio_eq_of_coord (F.eq_id_outer x p t ht)
  obtain ⟨Φ, hΦc, hΦout⟩ := liftCollarSingleDiffeomorph c e1d he1d_id
  refine ⟨Φ, fun x t ↦ ⟨((h1d x).1 t).2, ?_⟩, hΦout⟩
  rw [hΦc x t, he1d_apply x t ((h1d x).1 t).2]

/-- The entire `P`-family lifts continuously to global boundary-fixing diffeomorphisms of `M`. -/
theorem liftFamily [CompactSpace M] [T2Space M] (F : NormalIioRescalingFamily M P)
    (c : SmoothCollar 0 ∞ M) :
    ∃ Φ : P → M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M,
      Continuous (fun p ↦ (Φ p).toContMDiffMap) ∧
      (∀ p x (t : normalIioOpens 1),
        ∃ hlt : F.ϕ x p t < 1, Φ p (c (x, t)) = c (x, mkNormalIio (F.ϕ x p t) hlt)) ∧
      (∀ p (x : ↥((𝓡∂ 1).boundary M)), Φ p x = x) ∧
      (∀ p, (∀ x (t : normalIioOpens 1), F.ϕ x p t = t.val.val 0) → ∀ y : M, Φ p y = y) :=
  liftCollarFamilyDiffeomorph c F.ϕ F.ϕ' F.continuous_ϕ F.apply_zero F.hasDeriv
    F.deriv_pos F.eq_id_outer

end NormalIioRescalingFamily

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] in
/-- Any `NeatCurve M N` satisfies `IsNeatEmbedding` (bridging `NeatCollar` and `CurveCollar`). -/
theorem isNeatEmbedding_of_neatCurve (ref : NeatCurve M N) :
    IsNeatEmbedding (k := 0) (m := 2) ref.val where
  smoothEmbedding := ref.property.1
  boundary_iff := ref.property.2.1

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] in
/-- Any `NeatCollarPair` for `ref.val` (from `NeatCollar.exists_smoothCollar_comp_eq`) immediately
provides the adapted target-collar matching condition required by `CurveCollar`. -/
theorem NeatCollarPair.toAdaptedTargetCollar {ref : NeatCurve M N}
    (P : NeatCollarPair (k := 0) (m := 2) (isNeatEmbedding_of_neatCurve ref)) :
    ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (P.cs (x, t)) = P.cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t) :=
  fun x t _ ↦ P.intertwines x t

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] in
/-- The reference curve `ref` itself belongs to `collarFixedSet ref c δ` for every `δ`. -/
theorem ref_mem_collarFixedSet (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (δ : ℝ) :
    (⟨ref, fun _ _ ↦ rfl⟩ : ref.FixedEnds) ∈ collarFixedSet ref c δ :=
  fun _ _ _ ↦ rfl

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] in
/-- `collarFixedSet ref c δ` is antitone in the collar depth `δ`. -/
theorem collarFixedSet_antitone (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    collarFixedSet ref c δ₂ ⊆ collarFixedSet ref c δ₁ :=
  fun _ hf x t ht ↦ hf x t (ht.trans h)

/-- **Endpoint-collar weak homotopy equivalence at arbitrary depth `0 < δ ≤ 1/2`:** combining
`isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty` (at `δ = 1/2`) with
`homotopyEquiv_collarFixedSet` (`B_{1/2} ≃ₕ B_δ`) via two-out-of-three right cancellation
(`IsWeakHomotopyEquivalence.of_precomp`), the inclusion `collarFixedSet ref c δ ↪ ref.FixedEnds`
is a weak homotopy equivalence for EVERY `0 < δ ≤ 1/2`. -/
theorem isWeakHomotopyEquivalence_collarFixedSet_of_pos_le [CompactSpace N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (ContinuousMap.subtypeVal (collarFixedSet ref c δ)).IsWeakHomotopyEquivalence := by
  obtain ⟨e, he⟩ := homotopyEquiv_collarFixedSet ref c hδ hδ2
  have hcomp :
      (ContinuousMap.subtypeVal (collarFixedSet ref c δ)).comp e.toFun =
        ContinuousMap.subtypeVal (collarFixedSet ref c (1 / 2)) :=
    ContinuousMap.ext fun f ↦ he f
  have hhalf := isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty ref c
  rw [← hcomp] at hhalf
  exact e.isWeakHomotopyEquivalence.of_precomp hhalf

/-- **Nested collar-depth inclusions are weak homotopy equivalences:** for all
`0 < δ₁ ≤ δ₂ ≤ 1/2`, the inclusion `collarFixedSet ref c δ₂ ↪ collarFixedSet ref c δ₁` is a
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_collarFixedSet_inclusion [CompactSpace N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1 / 2) :
    (⟨Set.inclusion (collarFixedSet_antitone ref c h12),
      continuous_inclusion (collarFixedSet_antitone ref c h12)⟩ :
      C(collarFixedSet ref c δ₂, collarFixedSet ref c δ₁)).IsWeakHomotopyEquivalence := by
  have h₁ := isWeakHomotopyEquivalence_collarFixedSet_of_pos_le ref c hδ₁ (h12.trans hδ₂)
  have h₂ := isWeakHomotopyEquivalence_collarFixedSet_of_pos_le ref c (hδ₁.trans_le h12) hδ₂
  have hcomp :
      (ContinuousMap.subtypeVal (collarFixedSet ref c δ₁)).comp
        ⟨Set.inclusion (collarFixedSet_antitone ref c h12),
          continuous_inclusion (collarFixedSet_antitone ref c h12)⟩ =
        ContinuousMap.subtypeVal (collarFixedSet ref c δ₂) := rfl
  rw [← hcomp] at h₂
  exact h₁.of_postcomp h₂

/-- Unified endpoint-collar deformation and weak-equivalence package for a compact neat curve
`ref : NeatCurve M N` with smooth source collar `c`. -/
structure NeatCurveCollarDeformationPackage [CompactSpace N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) : Prop where
  /-- Existence of an adapted global target collar `cw` matching `c` along `ref` on `[0, 3/4]`. -/
  exists_adapted_collar : ∃ cw : SmoothCollar 2 ∞ N,
    ∀ (x : ↥((𝓡∂ 1).boundary M)) (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 3 / 4 →
      ref.val (c (x, t)) = cw (⟨ref.val x, (ref.property.2.1 x).2 x.property⟩, t)
  /-- Step B1 + B2 combined compact-family deformation into `collarFixedSet ref c δ`, stationary
  on `collarFixedSet ref c (1/2)`. -/
  compact_family_deform : ∀ (P : Type) [TopologicalSpace P] [CompactSpace P]
    (F : C(P, ref.FixedEnds)),
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1 / 2) (H : C(unitInterval × P, ref.FixedEnds)),
      (∀ p, H (0, p) = F p) ∧
      (∀ p, H (1, p) ∈ collarFixedSet ref c δ) ∧
      (∀ τ p, F p ∈ collarFixedSet ref c (1 / 2) → H (τ, p) = F p)
  /-- Homotopy equivalence `B_{1/2} ≃ₕ B_δ` for every `0 < δ ≤ 1/2`. -/
  homotopyEquiv_depth : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
    ∃ e : ContinuousMap.HomotopyEquiv (collarFixedSet ref c (1 / 2)) (collarFixedSet ref c δ),
      ∀ f : collarFixedSet ref c (1 / 2), (e f : ref.FixedEnds) = (f : ref.FixedEnds)
  /-- Weak homotopy equivalence `B_δ ↪ ref.FixedEnds` for every `0 < δ ≤ 1/2`. -/
  weakEquiv_depth : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
    (ContinuousMap.subtypeVal (collarFixedSet ref c δ)).IsWeakHomotopyEquivalence
  /-- Weak homotopy equivalence of nested depth inclusions `B_{δ₂} ↪ B_{δ₁}`. -/
  weakEquiv_nested : ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → (h12 : δ₁ ≤ δ₂) → δ₂ ≤ 1 / 2 →
    (⟨Set.inclusion (collarFixedSet_antitone ref c h12),
      continuous_inclusion (collarFixedSet_antitone ref c h12)⟩ :
      C(collarFixedSet ref c δ₂, collarFixedSet ref c δ₁)).IsWeakHomotopyEquivalence

/-- **Package 4 (endpoint collar) assembly theorem:** every compact neat curve `ref : NeatCurve M N`
in a compact Hausdorff 3-manifold with boundary `N` and every smooth source collar `c` satisfy
the complete `NeatCurveCollarDeformationPackage`. -/
theorem neatCurveCollarDeformationPackage_of_neatCurve [CompactSpace N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) :
    NeatCurveCollarDeformationPackage ref c where
  exists_adapted_collar := exists_adaptedTargetCollar ref c
  compact_family_deform _ _ _ F := by
    obtain ⟨cw, hcw⟩ := exists_adaptedTargetCollar ref c
    exact exists_compactFamily_collarDeformation ref c cw hcw F
  homotopyEquiv_depth hδ hδ2 := homotopyEquiv_collarFixedSet ref c hδ hδ2
  weakEquiv_depth hδ hδ2 := isWeakHomotopyEquivalence_collarFixedSet_of_pos_le ref c hδ hδ2
  weakEquiv_nested hδ₁ h12 hδ₂ :=
    isWeakHomotopyEquivalence_collarFixedSet_inclusion ref c hδ₁ h12 hδ₂

/-- Explicit two-step decomposition of the collar deformation on any compact family `F`,
exposing both `stepB1_depthNormalization` and `stepB2_horizontalStraightening`. -/
theorem exists_twoStage_collarDeformation [CompactSpace N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (F : C(P, ref.FixedEnds)) :
    ∃ (cw : SmoothCollar 2 ∞ N) (δ₁ δ : ℝ),
      0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∃ (H₁ H₂ : C(unitInterval × P, ref.FixedEnds)),
        (∀ p, H₁ (0, p) = F p) ∧
        (∀ p, H₂ (0, p) = H₁ (1, p)) ∧
        (∀ p x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ δ₁ →
          ∃ hmem : (H₁ (1, p)).val.val (c (x, t)) ∈ cw.opensRange,
            (cw.diffeomorphOpensRange.symm ⟨(H₁ (1, p)).val.val (c (x, t)), hmem⟩).2.val.val 0 =
              t.val.val 0) ∧
        (∀ p, H₂ (1, p) ∈ collarFixedSet ref c δ) ∧
        (∀ τ p, F p ∈ collarFixedSet ref c (1 / 2) →
          H₁ (τ, p) = F p ∧ H₂ (τ, p) = F p) := by
  obtain ⟨cw, hcw⟩ := exists_adaptedTargetCollar ref c
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, H₁, hH₁_0, hH₁_depth, hH₁_fix⟩ :=
    stepB1_depthNormalization ref c cw hcw F
  let G : C(P, ref.FixedEnds) :=
    ⟨fun p ↦ H₁ (1, p), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨δ, hδ_pos, hδ_half, H₂, hH₂_0, hH₂_1, hH₂_fix⟩ :=
    stepB2_horizontalStraightening ref c cw hcw hδ₁_pos hδ₁_half G hH₁_depth
  refine ⟨cw, δ₁, δ, hδ₁_pos, hδ₁_half, hδ_pos, hδ_half, H₁, H₂,
    hH₁_0, hH₂_0, hH₁_depth, hH₂_1, fun τ p hp ↦ ?_⟩
  have hGp : G p = F p := hH₁_fix 1 p hp
  exact ⟨hH₁_fix τ p hp, (hH₂_fix τ p (hGp.symm ▸ hp)).trans hGp⟩

end EndpointCollarPackage

end CurveRoundingAndCollar

/-! ### Section 5: Master Unifying Assembly Theorems (Paper F §1–2, F.8 / II.1a) -/

section MasterAssembly

open ExoticS4.Annular ExoticS4.CurveCollar

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

/-- Master assembly combining Package 1 (centre-jet weak homotopy equivalence and contractible
fibres) and Package 2 (supported linear & ball sections, local trivializations, and Serre
fibration lifting) over an interior open region `U ⊆ I.interior N`. -/
structure PositiveInputJetMasterAssembly
    {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]
    {n : ℕ} {U : TopologicalSpace.Opens N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
    {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin}
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) : Prop where
  /-- Package 1: weak homotopy equivalence and contractible/path-connected fibres. -/
  jetPackage : PositiveInputJetPackage (U := U) (disc := disc) (ambient := ambient)
    (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont
  /-- Package 2: supported linear & ball sections, local trivializations, and Serre fibration. -/
  fibrationPackage : JetFibrationSectionPackage (U := U) (disc := disc) (ambient := ambient)
    (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont

/-- **Master Positive-Input Jet Theorem:** over any open interior region `U ⊆ I.interior N` where
`positiveInputJet` is continuous, both the centre-jet weak homotopy equivalence package and the
supported-section / Serre-fibration package hold simultaneously. -/
theorem positiveInputJetMasterAssembly_of_subset_interior
    {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]
    {n : ℕ} {U : TopologicalSpace.Opens N} (hU : (U : Set N) ⊆ I.interior N)
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
    {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin}
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe)) :
    PositiveInputJetMasterAssembly (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont where
  jetPackage := positiveInputJetPackage_of_subset_interior (hframe := hframe) hU hcont
  fibrationPackage := jetFibrationSectionPackage_of_subset_interior (hframe := hframe) hU hcont

/-- Master assembly combining Package 3 (neat boundary collars & outward frame transport) and
Package 4 (smooth curve corner-rounding and endpoint-collar weak homotopy equivalence). -/
structure NeatCollarCurveGeometryAssembly
    {M N S : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    (D : PiecewiseSmoothCircleData S) : Prop where
  /-- Package 3: neat collar pair, inward vector fields, and inward tangent transport for `ref`. -/
  neatCollar : NeatCollarCompatibilityPackage (k := 0) (m := 2) (isNeatEmbedding_of_neatCurve ref)
  /-- Package 4a: smooth corner-rounding isotopy and immersed circle for `D`. -/
  curveRounding : Nonempty (RoundedCircleResult D)
  /-- Package 4b: endpoint-collar deformation and weak homotopy equivalences `B_δ ↪ ref.FixedEnds`
  for all `0 < δ ≤ 1/2`. -/
  endpointCollar : NeatCurveCollarDeformationPackage ref c

/-- **Master Neat-Collar & Curve-Geometry Theorem:** unifies `NeatCollar`, `CurveRounding`, and
`CurveCollar` into a single geometric certificate. -/
theorem neatCollarCurveGeometryAssembly_of_data
    {M N S : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    (D : PiecewiseSmoothCircleData S) :
    NeatCollarCurveGeometryAssembly ref c D where
  neatCollar := neatCollarCompatibilityPackage_of_neat (isNeatEmbedding_of_neatCurve ref)
  curveRounding := D.exists_rounded
  endpointCollar := neatCurveCollarDeformationPackage_of_neatCurve ref c

/-- **Grand F.8 / II.1a Master Certificate:** simultaneously certifies all four geometric and
homotopy-theoretic pillars on a compact Hausdorff smooth 3-manifold with boundary `N`, an open
interior region `U ⊆ (𝓡∂ 3).interior N`, a compact neat curve `ref : NeatCurve M N` with smooth
collar `c`, and a piecewise-smooth embedded circle `D` on a smooth surface `S`. -/
structure F8InputJetCollarMasterCertificate
    {M N S : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {n : ℕ} {U : TopologicalSpace.Opens N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation (𝓡∂ 3) N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
    {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin}
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    (D : PiecewiseSmoothCircleData S) : Prop where
  /-- Packages 1 & 2: centre-jet weak equivalence, contractible fibres, supported linear & ball
  sections, local trivializations, and Serre fibration lifting on `U ⊆ (𝓡∂ 3).interior N`. -/
  inputJet : PositiveInputJetMasterAssembly (I := 𝓡∂ 3) (U := U) (disc := disc)
    (ambient := ambient) (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont
  /-- Packages 3 & 4: neat collar compatibility, smooth corner rounding, and endpoint-collar
  weak homotopy equivalences for `ref`, `c`, and `D`. -/
  collarAndCurve : NeatCollarCurveGeometryAssembly ref c D

/-- **Top-level Master Unifying Assembly Theorem (Paper F §1–2, F.8 / II.1a):** constructs the
complete `F8InputJetCollarMasterCertificate` uniting all fourteen `ExoticS4.Lib.Topology` leaves. -/
theorem master_positiveInputJet_collar_assembly
    {M N S : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {n : ℕ} {U : TopologicalSpace.Opens N} (hU : (U : Set N) ⊆ (𝓡∂ 3).interior N)
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation (𝓡∂ 3) N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
    {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin}
    (hcont : Continuous
      (positiveInputJet (n := n) (U := (U : Set N)) (disc := disc) (ambient := ambient)
        frame hframe))
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    (D : PiecewiseSmoothCircleData S) :
    F8InputJetCollarMasterCertificate (U := U) (disc := disc) (ambient := ambient)
      (coordinates := coordinates) (frame := frame) (hframe := hframe) hcont ref c D where
  inputJet := positiveInputJetMasterAssembly_of_subset_interior (hframe := hframe) hU hcont
  collarAndCurve := neatCollarCurveGeometryAssembly_of_data ref c D

end MasterAssembly

end ExoticS4.Topology.PositiveInputJetCollarAssembly
