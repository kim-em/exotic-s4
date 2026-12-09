/-
Tubular neighbourhoods of compact neat surfaces via smooth doubling.
-/
module

public import ExoticS4.Lib.Topology.NeatCollar
public import ExoticS4.Paper.Manifold.OpenGlue
public import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Invariant
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Invariant
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Tubular neighbourhoods of compact neat surfaces

Let `e : S → W` be a neat smooth embedding of a compact surface `S` into a four-manifold `W` with
boundary, and let `τ` be a smooth trivialization of its intrinsic normal bundle sending the zero
section to `x ↦ (x, 0)`. This file constructs an open neighbourhood `O ⊆ W` and a smooth
diffeomorphism `Φ : S × ℝ² ≃ₘ O` with `Φ (x, 0) = e x` (`ExoticS4.exists_neatSurfaceTube_aux`).
-/

@[expose] public noncomputable section

open Set Function Filter Topology Bundle Manifold TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold

namespace ExoticS4.NeatTube

/-! ### Helper lemmas -/

/-- If `f` is a `C^∞` local diffeomorphism at `g a`, `g` is continuous at `a`, and `f ∘ g` is
`C^∞` at `a`, then `g` is `C^∞` at `a`. -/
theorem contMDiffAt_of_isLocalDiffeomorphAt_comp {EX E₁ E₂ HX H₁ H₂ X M₁ M₂ : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace HX] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {IX : ModelWithCorners ℝ EX HX} {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace X] [ChartedSpace HX X]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f : M₁ → M₂} {g : X → M₁} {a : X}
    (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f (g a)) (hg : ContinuousAt g a)
    (hfg : ContMDiffAt IX I₂ ∞ (f ∘ g) a) : ContMDiffAt IX I₁ ∞ g a := by
  refine (hf.contMDiffAt_localInverse.comp a hfg).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually
    (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)] with y hy
  exact (hf.localInverse_left_inv hy).symm

/-- Injectivity of the left factor when the right factor is invertible. -/
theorem injective_of_comp_isInvertible {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃]
    {A : E₂ →L[ℝ] E₃} {B : E₁ →L[ℝ] E₂}
    (hAB : Injective (A.comp B)) (hB : B.IsInvertible) : Injective A := by
  obtain ⟨eB, h2⟩ := hB
  intro u v huv
  have h1 : A (B (eB.symm u)) = A (B (eB.symm v)) := by
    have hu : B (eB.symm u) = u := by rw [← h2]; exact eB.apply_symm_apply u
    have hv : B (eB.symm v) = v := by rw [← h2]; exact eB.apply_symm_apply v
    rwa [hu, hv]
  exact eB.symm.injective (hAB h1)

/-- Cancellation of an invertible right factor from an invertible composite linear map. -/
theorem isInvertible_of_comp_right {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃]
    {A : E₂ →L[ℝ] E₃} {B : E₁ →L[ℝ] E₂}
    (hAB : (A.comp B).IsInvertible) (hB : B.IsInvertible) : A.IsInvertible := by
  obtain ⟨eAB, h1⟩ := hAB
  obtain ⟨eB, h2⟩ := hB
  refine ⟨eB.symm.trans eAB, ?_⟩
  ext v
  have hv1 : eAB (eB.symm v) = A (B (eB.symm v)) := congrFun (congrArg DFunLike.coe h1) (eB.symm v)
  have hv2 : B (eB.symm v) = v := by
    rw [← h2]
    exact eB.apply_symm_apply v
  simpa [hv2] using hv1

/-- Cancellation of an invertible left factor from an invertible composite linear map. -/
theorem isInvertible_of_comp_left {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃]
    {A : E₂ →L[ℝ] E₃} {B : E₁ →L[ℝ] E₂}
    (hAB : (A.comp B).IsInvertible) (hA : A.IsInvertible) : B.IsInvertible := by
  obtain ⟨eAB, h1⟩ := hAB
  obtain ⟨eA, h2⟩ := hA
  refine ⟨eAB.trans eA.symm, ?_⟩
  ext v
  have hv1 : eAB v = A (B v) := congrFun (congrArg DFunLike.coe h1) v
  change eA.symm (eAB v) = B v
  rw [hv1, ← h2]
  exact eA.symm_apply_apply (B v)

/-- Product of two invertible continuous linear maps is invertible. -/
theorem isInvertible_prodMap {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    {A : E₁ →L[ℝ] F₁} {B : E₂ →L[ℝ] F₂}
    (hA : A.IsInvertible) (hB : B.IsInvertible) : (A.prodMap B).IsInvertible := by
  obtain ⟨eA, h1⟩ := hA
  obtain ⟨eB, h2⟩ := hB
  refine ⟨eA.prodCongr eB, ?_⟩
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  simp [← h1, ← h2]

/-- Every neighbourhood of `0` in `normalIioOpens 1` contains all points with coordinate `< ε`. -/
theorem exists_pos_mem_of_mem_nhds_normalIioOpensZero {T : Set (normalIioOpens 1)}
    (hT : T ∈ 𝓝 (normalIioOpensZero one_pos)) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : normalIioOpens 1, (s : EuclideanHalfSpace 1).val 0 < ε → s ∈ T := by
  obtain ⟨T₀, hT₀T, hT₀open, h0T₀⟩ := mem_nhds_iff.1 hT
  let φ : ℝ → normalIioOpens 1 := fun r ↦
    ⟨normalRay (min (max r 0) (1 / 2)), mem_normalIioOpens.2 (by
      rw [normalRay_coe_apply]
      have h : min (max r 0) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      exact max_lt h one_pos)⟩
  have hφ_cont : ContinuousAt φ 0 :=
    IsInducing.subtypeVal.continuousAt_iff.2 <|
      continuous_normalRay.continuousAt.comp
        ((continuous_id.max continuous_const).min continuous_const).continuousAt
  have hφ0 : φ 0 = normalIioOpensZero one_pos := by
    apply Subtype.ext; apply Subtype.ext; ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [φ, coe_normalIioOpensZero, val_zero_apply]
  have hpre : φ ⁻¹' T₀ ∈ 𝓝 (0 : ℝ) := hφ_cont (hφ0.symm ▸ hT₀open.mem_nhds h0T₀)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδpos) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun s hs ↦ ?_⟩
  have h0 : 0 ≤ (s : EuclideanHalfSpace 1).val 0 := s.val.property
  have hltδ : (s : EuclideanHalfSpace 1).val 0 < δ :=
    lt_of_lt_of_le hs ((min_le_left _ _).trans (by linarith))
  have hle_half : (s : EuclideanHalfSpace 1).val 0 ≤ 1 / 2 :=
    le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
  have hmem : φ ((s : EuclideanHalfSpace 1).val 0) ∈ T₀ :=
    hδ (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg h0] using hltδ)
  have heq : φ ((s : EuclideanHalfSpace 1).val 0) = s := by
    apply Subtype.ext; apply Subtype.ext; ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    dsimp only [φ]
    rw [normalRay_coe_apply, max_eq_left h0, min_eq_left hle_half, max_eq_left h0]
  exact hT₀T (heq ▸ hmem)

/-! ### Section 1: The smooth double of a collared manifold -/

section DoubleModel

/-- The open interval `(-1, 1)` inside `EuclideanSpace ℝ (Fin 1)`. -/
def doubleInterval : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{t | t 0 ∈ Ioo (-1 : ℝ) 1},
    isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))⟩

@[simp]
theorem mem_doubleInterval {t : EuclideanSpace ℝ (Fin 1)} :
    t ∈ doubleInterval ↔ t 0 ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

/-- Zero as an element of `doubleInterval`. -/
def doubleIntervalZero : doubleInterval :=
  ⟨0, by simp⟩

@[simp]
theorem coe_doubleIntervalZero : (doubleIntervalZero : EuclideanSpace ℝ (Fin 1)) = 0 := rfl

/-- Negation on `doubleInterval`. -/
def doubleIntervalNeg (t : doubleInterval) : doubleInterval :=
  ⟨-t.val, by
    have ht := mem_doubleInterval.1 t.property
    simp only [mem_doubleInterval, PiLp.neg_apply, mem_Ioo]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

@[simp]
theorem coe_doubleIntervalNeg (t : doubleInterval) :
    (doubleIntervalNeg t : EuclideanSpace ℝ (Fin 1)) = -t.val := rfl

@[simp]
theorem doubleIntervalNeg_involutive (t : doubleInterval) :
    doubleIntervalNeg (doubleIntervalNeg t) = t := by
  ext; simp

theorem contMDiff_doubleIntervalNeg :
    ContMDiff (𝓡 1) (𝓡 1) ∞ doubleIntervalNeg :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff doubleInterval doubleIntervalNeg).1 <|
    (contMDiff_subtypeVal (I := 𝓡 1) (n := ∞)).neg

/-- The diffeomorphism `ModelProd ℝᵏ ℝ¹ ≃ₘ ℝᵏ⁺¹` induced by `collarAmbientEquiv`. -/
def collarModelDiffeomorph (k : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin 1)) ≃ₘ⟮(𝓡 k).prod (𝓡 1),
      𝓡 (k + 1)⟯ EuclideanSpace ℝ (Fin (k + 1)) where
  toEquiv := (collarAmbientEquiv k).toEquiv
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod]
    exact (collarAmbientEquiv k).contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod]
    exact (collarAmbientEquiv k).symm.contDiff.contMDiff

@[simp]
theorem coe_collarModelDiffeomorph_apply (k : ℕ)
    (p : ModelProd (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin 1))) :
    collarModelDiffeomorph k p = collarAmbientEquiv k p := rfl

@[simp]
theorem coe_collarModelDiffeomorph_symm_apply (k : ℕ)
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    (collarModelDiffeomorph k).symm v = (collarAmbientEquiv k).symm v := rfl

/-- Inclusion of `[0, 1)` (`normalIioOpens 1`) into `(-1, 1)` (`doubleInterval`). -/
def halfToDoubleInterval (t : normalIioOpens 1) : doubleInterval :=
  ⟨t.val.val, by
    have h0 : 0 ≤ t.val.val 0 := t.val.property
    have h1 : t.val.val 0 < 1 := mem_normalIioOpens.1 t.property
    exact ⟨by linarith, h1⟩⟩

@[simp]
theorem coe_halfToDoubleInterval (t : normalIioOpens 1) :
    (halfToDoubleInterval t : EuclideanSpace ℝ (Fin 1)) = t.val.val := rfl

theorem halfToDoubleInterval_injective : Injective halfToDoubleInterval := by
  intro t₁ t₂ h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun u : doubleInterval ↦ u.val) h

theorem contMDiff_halfToDoubleInterval :
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞ halfToDoubleInterval :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff doubleInterval halfToDoubleInterval).1 <|
    (𝓡∂ 1).contMDiff.comp (contMDiff_subtypeVal (I := 𝓡∂ 1) (n := ∞))

theorem isInvertible_mfderiv_halfToDoubleInterval (t : normalIioOpens 1) :
    (mfderiv (𝓡∂ 1) (𝓡 1) halfToDoubleInterval t).IsInvertible := by
  have hsub : (mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
      (halfToDoubleInterval t)).IsInvertible :=
    (isLocalDiffeomorph_subtype_val (I := 𝓡 1) (n := ∞) (U := doubleInterval)
      (halfToDoubleInterval t)).isInvertible_mfderiv (by simp)
  have hcomp : (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1)) ∘ halfToDoubleInterval =
      (𝓡∂ 1) ∘ (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1) := rfl
  have h1 : MDifferentiableAt (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
      (halfToDoubleInterval t) :=
    (contMDiff_subtypeVal (I := 𝓡 1) (n := ∞)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡∂ 1) (𝓡 1) halfToDoubleInterval t :=
    contMDiff_halfToDoubleInterval.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡∂ 1) (𝓡 1) (𝓡∂ 1) t.val :=
    ((𝓡∂ 1).contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1) t :=
    (contMDiff_subtypeVal (I := 𝓡∂ 1) (n := ∞)).mdifferentiableAt (by simp)
  have heq : (mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
        (halfToDoubleInterval t)).comp (mfderiv (𝓡∂ 1) (𝓡 1) halfToDoubleInterval t) =
      (mfderiv (𝓡∂ 1) (𝓡 1) (𝓡∂ 1) t.val).comp
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1) t) := by
    rw [← mfderiv_comp t h1 h2, ← mfderiv_comp t h3 h4, hcomp]
  have hI : (mfderiv (𝓡∂ 1) (𝓡 1) (𝓡∂ 1) t.val).IsInvertible := by
    let eCast : TangentSpace (𝓡∂ 1) t.val ≃L[ℝ] TangentSpace (𝓡 1) ((𝓡∂ 1) t.val) :=
      (tangentSpaceCastModel (𝓡∂ 1) t.val).trans (tangentSpaceCastModel (𝓡 1) ((𝓡∂ 1) t.val)).symm
    have hhas : HasMFDerivAt (𝓡∂ 1) (𝓡 1) (𝓡∂ 1) t.val eCast.toContinuousLinearMap := by
      refine ⟨(𝓡∂ 1).continuous.continuousAt, ?_⟩
      have hlin : (tangentSpaceCastModel (𝓡 1) ((𝓡∂ 1) t.val)).toContinuousLinearMap.comp
          (eCast.toContinuousLinearMap.comp
            (tangentSpaceCastModel (𝓡∂ 1) t.val).symm.toContinuousLinearMap) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        apply ContinuousLinearMap.ext
        intro v
        change (tangentSpaceCastModel (𝓡 1) ((𝓡∂ 1) t.val))
          (eCast ((tangentSpaceCastModel (𝓡∂ 1) t.val).symm v)) = v
        dsimp only [eCast]
        rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [hlin]
      exact (hasFDerivWithinAt_id ((extChartAt (𝓡∂ 1) t.val) t.val) (range (𝓡∂ 1))).congr
        (fun v hv ↦ by simpa [writtenInExtChartAt, mfld_simps] using (𝓡∂ 1).right_inv hv)
        (by simp [writtenInExtChartAt, mfld_simps])
    rw [hhas.mfderiv]
    exact ⟨eCast, rfl⟩
  have hval : (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1) t).IsInvertible :=
    (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 1) (n := ∞) (U := normalIioOpens 1) t)
      |>.isInvertible_mfderiv (by simp)
  have hAB : ((mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
      (halfToDoubleInterval t)).comp
      (mfderiv (𝓡∂ 1) (𝓡 1) halfToDoubleInterval t)).IsInvertible := by
    rw [heq]
    exact hI.comp hval
  exact isInvertible_of_comp_left hAB hsub

/-- Smoothness into `normalIioOpens 1` is reflected by `halfToDoubleInterval`. -/
theorem contMDiffAt_of_comp_halfToDoubleInterval {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {f : X → normalIioOpens 1} {x : X}
    (hf : ContMDiffAt IX (𝓡 1) ∞ (halfToDoubleInterval ∘ f) x) :
    ContMDiffAt IX (𝓡∂ 1) ∞ f x := by
  have h1 : ContMDiffAt IX (𝓡 1) ∞ (fun y ↦ (f y : EuclideanHalfSpace 1).val) x :=
    (contMDiff_subtypeVal (I := 𝓡 1) (n := ∞)).contMDiffAt.comp x hf
  have h2 : ContMDiffAt IX (𝓡∂ 1) ∞ (fun y ↦ (f y : EuclideanHalfSpace 1)) x := by
    have hsymm : ContMDiffWithinAt (𝓡 1) (𝓡∂ 1) ∞ (𝓡∂ 1).symm (range (𝓡∂ 1))
        ((f x : EuclideanHalfSpace 1).val) :=
      (𝓡∂ 1).contMDiffOn_symm _ (mem_range_self (f x : EuclideanHalfSpace 1))
    have hcomp : ContMDiffAt IX (𝓡∂ 1) ∞
        ((𝓡∂ 1).symm ∘ fun y ↦ (f y : EuclideanHalfSpace 1).val) x :=
      contMDiffWithinAt_univ.1 <|
        hsymm.comp x h1.contMDiffWithinAt (fun y _ ↦ mem_range_self _)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ((𝓡∂ 1).left_inv _).symm)
  exact (TauCeti.ContMDiffAt.subtypeVal_comp_iff (normalIioOpens 1) f x).1 h2

/-- The positive half `(0, 1)` of `doubleInterval`, sent into `normalIioOpens 1`. -/
def posToNormalIio {t : doubleInterval} (ht : 0 < t.val 0) : normalIioOpens 1 :=
  ⟨⟨t.val, le_of_lt ht⟩, mem_normalIioOpens.2 (mem_doubleInterval.1 t.property).2⟩

/-- The negative half `(-1, 0)` of `doubleInterval`, reflected into `normalIioOpens 1`. -/
def negToNormalIio {t : doubleInterval} (ht : t.val 0 < 0) : normalIioOpens 1 :=
  ⟨⟨-t.val, by simp [le_of_lt (neg_pos.2 ht)]⟩, mem_normalIioOpens.2 (by
    have h := (mem_doubleInterval.1 t.property).1
    simp only [PiLp.neg_apply]
    linarith)⟩

end DoubleModel

section DoubleSpace

universe u

variable {k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

/-- The open boundary cylinder `∂M × (-1, 1)` of `M`, carrying charts in `ℝᵏ⁺¹` via
`collarModelDiffeomorph k`. -/
def DoubleCyl (k : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] : Type u :=
  ↥((𝓡∂ (k + 1)).boundary M) × doubleInterval

namespace DoubleCyl

instance : TopologicalSpace (DoubleCyl k M) :=
  inferInstanceAs (TopologicalSpace (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval))

instance [T2Space M] : T2Space (DoubleCyl k M) :=
  inferInstanceAs (T2Space (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval))

instance [SecondCountableTopology M] : SecondCountableTopology (DoubleCyl k M) :=
  inferInstanceAs (SecondCountableTopology (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval))

/-- Charts on `DoubleCyl k M` modelled on `EuclideanSpace ℝ (Fin (k + 1))`. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (DoubleCyl k M) :=
  (collarModelDiffeomorph k).toHomeomorph.chartedSpaceComp
    (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval)

/-- `DoubleCyl k M` is a smooth manifold modelled on `𝓡 (k + 1)`. -/
instance [IsManifold (𝓡∂ (k + 1)) ∞ M] : IsManifold (𝓡 (k + 1)) ∞ (DoubleCyl k M) := by
  let := isManifold_boundary (n := k) (k := ∞) M
  exact (collarModelDiffeomorph k).isManifold_chartedSpaceComp
    (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval)

/-- Identification of `DoubleCyl k M` (`𝓡 (k + 1)`) with the product manifold
`∂M × doubleInterval` (`(𝓡 k).prod (𝓡 1)`). -/
def toProdDiffeomorph :
    DoubleCyl k M ≃ₘ⟮𝓡 (k + 1), (𝓡 k).prod (𝓡 1)⟯
      (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval) :=
  (collarModelDiffeomorph k).chartedSpaceCompDiffeomorph
    (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval)

@[simp]
theorem coe_toProdDiffeomorph_apply (p : DoubleCyl k M) :
    toProdDiffeomorph p = p :=
  congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph (collarModelDiffeomorph k)
    (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval)) p

@[simp]
theorem coe_toProdDiffeomorph_symm_apply (p : ↥((𝓡∂ (k + 1)).boundary M) × doubleInterval) :
    toProdDiffeomorph.symm p = p :=
  congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm (collarModelDiffeomorph k)
    (↥((𝓡∂ (k + 1)).boundary M) × doubleInterval)) p

/-- Continuous depth coordinate `p ↦ p.2.val 0` on `DoubleCyl k M`. -/
theorem continuous_depth : Continuous (fun p : DoubleCyl k M ↦ p.2.val 0) :=
  (continuous_apply 0).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd))

/-- The punctured cylinder `∂M × ((-1, 1) \ {0})`. -/
def puncturedSet : Set (DoubleCyl k M) :=
  {p | p.2.val 0 ≠ 0}

theorem isOpen_puncturedSet : IsOpen (puncturedSet (k := k) (M := M)) :=
  isOpen_ne.preimage continuous_depth

/-- The positive half `∂M × (0, 1)` of the cylinder. -/
def posSet : Set (DoubleCyl k M) :=
  {p | 0 < p.2.val 0}

theorem isOpen_posSet : IsOpen (posSet (k := k) (M := M)) :=
  isOpen_lt continuous_const continuous_depth

/-- The negative half `∂M × (-1, 0)` of the cylinder. -/
def negSet : Set (DoubleCyl k M) :=
  {p | p.2.val 0 < 0}

theorem isOpen_negSet : IsOpen (negSet (k := k) (M := M)) :=
  isOpen_lt continuous_depth continuous_const

/-- Reflection `(b, t) ↦ (b, -t)` on `DoubleCyl k M`. -/
def reflect (p : DoubleCyl k M) : DoubleCyl k M :=
  (p.1, doubleIntervalNeg p.2)

@[simp]
theorem reflect_involutive (p : DoubleCyl k M) : reflect (reflect p) = p :=
  Prod.ext rfl (doubleIntervalNeg_involutive p.2)

theorem contMDiff_reflect [IsManifold (𝓡∂ (k + 1)) ∞ M] :
    ContMDiff (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (reflect (k := k) (M := M)) := by
  let := isManifold_boundary (n := k) (k := ∞) M
  have hprod : ContMDiff ((𝓡 k).prod (𝓡 1)) ((𝓡 k).prod (𝓡 1)) ∞
      (Prod.map (id : ↥((𝓡∂ (k + 1)).boundary M) → _) doubleIntervalNeg) :=
    contMDiff_id.prodMap contMDiff_doubleIntervalNeg
  refine ((toProdDiffeomorph.symm.contMDiff.comp hprod).comp toProdDiffeomorph.contMDiff).congr
    fun p ↦ ?_
  change reflect p = toProdDiffeomorph.symm (Prod.map id doubleIntervalNeg (toProdDiffeomorph p))
  rw [coe_toProdDiffeomorph_apply, coe_toProdDiffeomorph_symm_apply]
  rfl

/-- `reflect` packaged as a `C^∞` diffeomorphism. -/
def reflectDiffeomorph [IsManifold (𝓡∂ (k + 1)) ∞ M] :
    DoubleCyl k M ≃ₘ⟮𝓡 (k + 1), 𝓡 (k + 1)⟯ DoubleCyl k M where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involutive
  right_inv := reflect_involutive
  contMDiff_toFun := contMDiff_reflect
  contMDiff_invFun := contMDiff_reflect

end DoubleCyl

/-- The disjoint union of two copies of the interior of `M`. -/
abbrev DoubleInt (k : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] : Type u :=
  ↥((𝓡∂ (k + 1)).interior M) ⊕ ↥((𝓡∂ (k + 1)).interior M)

variable [IsManifold (𝓡∂ (k + 1)) ∞ M] (c : SmoothCollar k ∞ M)

/-- Helper default depth `1 / 2` in `normalIioOpens 1`. -/
def halfDepth : normalIioOpens 1 :=
  ⟨normalRay (1 / 2), mem_normalIioOpens.2 (by rw [normalRay_coe_apply]; norm_num)⟩

theorem halfDepth_apply_zero_ne : (halfDepth : EuclideanHalfSpace 1).val 0 ≠ 0 := by
  change (normalRay (1 / 2)).val 0 ≠ 0
  rw [normalRay_coe_apply]
  norm_num

/-- The gluing map from the punctured cylinder into `M_int ⊕ M_int`, sending `t > 0` to the left
copy and `t < 0` to the right copy via `c`. -/
def cylToInt (p : DoubleCyl k M) : DoubleInt k M :=
  if hpos : 0 < p.2.val 0 then
    Sum.inl ⟨c (p.1, posToNormalIio hpos),
      (c.apply_mem_interior_iff _).2 (ne_of_gt hpos)⟩
  else if hneg : p.2.val 0 < 0 then
    Sum.inr ⟨c (p.1, negToNormalIio hneg),
      (c.apply_mem_interior_iff _).2 (by
        change (-p.2.val) 0 ≠ 0
        simp [ne_of_lt hneg])⟩
  else
    Sum.inl ⟨c (p.1, halfDepth), (c.apply_mem_interior_iff _).2 halfDepth_apply_zero_ne⟩

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
theorem cylToInt_of_pos {p : DoubleCyl k M} (hpos : 0 < p.2.val 0) :
    cylToInt c p = Sum.inl ⟨c (p.1, posToNormalIio hpos),
      (c.apply_mem_interior_iff _).2 (ne_of_gt hpos)⟩ := by
  unfold cylToInt
  rw [dite_eq_left hpos]

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
theorem cylToInt_of_neg {p : DoubleCyl k M} (hneg : p.2.val 0 < 0) :
    cylToInt c p = Sum.inr ⟨c (p.1, negToNormalIio hneg),
      (c.apply_mem_interior_iff _).2 (by
        change (-p.2.val) 0 ≠ 0
        simp [ne_of_lt hneg])⟩ := by
  have hnot : ¬ 0 < p.2.val 0 := not_lt.2 (le_of_lt hneg)
  unfold cylToInt
  rw [dite_eq_right hnot, dite_eq_left hneg]

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
theorem cylToInt_reflect {p : DoubleCyl k M} (hp : p ∈ DoubleCyl.puncturedSet) :
    cylToInt c (DoubleCyl.reflect p) = Sum.swap (cylToInt c p) := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hpos' : 0 < (DoubleCyl.reflect p).2.val 0 := by
      change 0 < (-p.2.val) 0; simp [hneg]
    rw [cylToInt_of_pos c hpos', cylToInt_of_neg c hneg, Sum.swap_inr]
    rfl
  · have hneg' : (DoubleCyl.reflect p).2.val 0 < 0 := by
      change (-p.2.val) 0 < 0; simp [hpos]
    rw [cylToInt_of_neg c hneg', cylToInt_of_pos c hpos, Sum.swap_inl]
    congr 1
    apply Subtype.ext
    congr 1
    have ht : negToNormalIio hneg' = posToNormalIio hpos := by
      apply Subtype.ext; apply Subtype.ext
      simp [negToNormalIio, posToNormalIio, DoubleCyl.reflect]
    exact Subtype.ext (congrArg (fun u ↦ c (p.1, u)) ht)

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
theorem injOn_cylToInt : InjOn (cylToInt c) DoubleCyl.puncturedSet := by
  intro p hp q hq heq
  rcases lt_or_gt_of_ne hp with hpneg | hppos <;> rcases lt_or_gt_of_ne hq with hqneg | hqpos
  · rw [cylToInt_of_neg c hpneg, cylToInt_of_neg c hqneg] at heq
    have hc := c.injective (congrArg Subtype.val (Sum.inr.inj heq))
    have hb := (Prod.mk.inj hc).1
    have ht := congrArg (fun u : normalIioOpens 1 ↦ u.val.val) (Prod.mk.inj hc).2
    exact Prod.ext hb (Subtype.ext (neg_injective ht))
  · rw [cylToInt_of_neg c hpneg, cylToInt_of_pos c hqpos] at heq
    cases heq
  · rw [cylToInt_of_pos c hppos, cylToInt_of_neg c hqneg] at heq
    cases heq
  · rw [cylToInt_of_pos c hppos, cylToInt_of_pos c hqpos] at heq
    have hc := c.injective (congrArg Subtype.val (Sum.inl.inj heq))
    have hb := (Prod.mk.inj hc).1
    have ht := congrArg (fun u : normalIioOpens 1 ↦ u.val.val) (Prod.mk.inj hc).2
    exact Prod.ext hb (Subtype.ext ht)

/-- On the positive open half `∂M × (0, 1)`, `cylToInt c` is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_cylToInt_pos {p : DoubleCyl k M} (hpos : 0 < p.2.val 0) :
    IsLocalDiffeomorphAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (cylToInt c) p := by
  let := isManifold_boundary (n := k) (k := ∞) M
  let posMap : doubleInterval → normalIioOpens 1 :=
    fun t ↦ if h : 0 < t.val 0 then posToNormalIio h else normalIioOpensZero one_pos
  have htoHalf : IsLocalDiffeomorphAt (𝓡 1) (𝓡∂ 1) ∞ posMap p.2 := by
    let U : Set doubleInterval := {t | 0 < t.val 0}
    have hUopen : IsOpen U := isOpen_lt continuous_const
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))
    let V : Set (normalIioOpens 1) := {s | 0 < s.val.val 0}
    have hVopen : IsOpen V := isOpen_lt continuous_const
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtypeVal.comp continuous_subtypeVal)))
    let Ψ : PartialDiffeomorph (𝓡 1) (𝓡∂ 1) doubleInterval (normalIioOpens 1) ∞ :=
      { toFun := posMap
        invFun := halfToDoubleInterval
        source := U
        target := V
        map_source' := fun t ht ↦ by
          have ht' : 0 < t.val 0 := ht
          change 0 < (posMap t).val.val 0
          dsimp only [posMap]
          rw [dite_eq_left ht']
          exact ht'
        map_target' := fun s hs ↦ hs
        left_inv' := fun t ht ↦ by
          have ht' : 0 < t.val 0 := ht
          apply Subtype.ext
          change (posMap t).val.val = t.val
          dsimp only [posMap]
          rw [dite_eq_left ht']
          rfl
        right_inv' := fun s hs ↦ by
          have hs' : 0 < (halfToDoubleInterval s).val 0 := hs
          apply Subtype.ext; apply Subtype.ext
          dsimp only [posMap]
          rw [dite_eq_left hs']
          rfl
        open_source := hUopen
        open_target := hVopen
        contMDiffOn_toFun := fun t ht ↦ by
          have ht' : 0 < t.val 0 := ht
          refine (contMDiffAt_of_comp_halfToDoubleInterval ?_).contMDiffWithinAt
          refine contMDiffAt_id.congr_of_eventuallyEq ?_
          filter_upwards [hUopen.mem_nhds ht'] with s hs
          have hs' : 0 < s.val 0 := hs
          apply Subtype.ext
          change (posMap s).val.val = s.val
          dsimp only [posMap]
          rw [dite_eq_left hs']
          rfl
        contMDiffOn_invFun := contMDiff_halfToDoubleInterval.contMDiffOn }
    exact Ψ.isLocalDiffeomorphAt (𝓡 1) (𝓡∂ 1) ∞ hpos
  let p' : ↥((𝓡∂ (k + 1)).boundary M) × doubleInterval := p
  have hprod : IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 1)) ((𝓡 k).prod (𝓡∂ 1)) ∞
      (Prod.map (id : ↥((𝓡∂ (k + 1)).boundary M) → _) posMap) p' :=
    ((Diffeomorph.refl (𝓡 k) _ ∞).isLocalDiffeomorph p'.1).prodMap htoHalf
  have hc_ld : IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 1)) (𝓡∂ (k + 1)) ∞
      (c ∘ Prod.map id posMap) p' :=
    IsLocalDiffeomorphAt.comp (hf := hprod) (hg := c.isLocalDiffeomorph _)
  have hmem : c (p'.1, posToNormalIio hpos) ∈ (𝓡∂ (k + 1)).interior M :=
    (c.apply_mem_interior_iff _).2 (ne_of_gt hpos)
  let lift : ↥((𝓡∂ (k + 1)).boundary M) × doubleInterval → (𝓡∂ (k + 1)).interior M :=
    fun q ↦ if h : 0 < q.2.val 0 then
      ⟨c (q.1, posToNormalIio h), (c.apply_mem_interior_iff _).2 (ne_of_gt h)⟩
    else ⟨c (p'.1, posToNormalIio hpos), hmem⟩
  have hopen_pos : IsOpen ({q : ↥((𝓡∂ (k + 1)).boundary M) × doubleInterval | 0 < q.2.val 0}) :=
    DoubleCyl.isOpen_posSet (k := k) (M := M)
  have hcomp_eq : (Subtype.val : (𝓡∂ (k + 1)).interior M → M) ∘ lift =ᶠ[𝓝 p']
      (c ∘ Prod.map id posMap) := by
    filter_upwards [hopen_pos.mem_nhds hpos] with q hq
    have hq' : 0 < q.2.val 0 := hq
    change (lift q : M) = c (q.1, posMap q.2)
    dsimp only [lift, posMap]
    rw [dite_eq_left hq', dite_eq_left hq']
  have hcont : ContinuousAt lift p' :=
    IsInducing.subtypeVal.continuousAt_iff.2 (hc_ld.contMDiffAt.continuousAt.congr hcomp_eq.symm)
  have hlift : IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞ lift p' :=
    (hc_ld.congr_of_eventuallyEq hcomp_eq).of_comp_left
      ((𝓡∂ (k + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := M) (lift p')) hcont
  have hstep1 : IsLocalDiffeomorphAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
      (lift ∘ DoubleCyl.toProdDiffeomorph) p :=
    IsLocalDiffeomorphAt.comp (hf := DoubleCyl.toProdDiffeomorph.isLocalDiffeomorph p)
      (hg := by simpa [DoubleCyl.coe_toProdDiffeomorph_apply] using hlift)
  have hsum : IsLocalDiffeomorphAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
      ((Sum.inl : (𝓡∂ (k + 1)).interior M → DoubleInt k M) ∘
        (lift ∘ DoubleCyl.toProdDiffeomorph)) p :=
    IsLocalDiffeomorphAt.comp (hf := hstep1)
      (hg := TauCeti.isLocalDiffeomorph_sumInl (I := 𝓡 (k + 1)) (n := ∞) _)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(DoubleCyl.isOpen_posSet (k := k) (M := M)).mem_nhds hpos] with q hq
  have hq' : 0 < q.2.val 0 := hq
  change cylToInt c q = Sum.inl (lift (DoubleCyl.toProdDiffeomorph q))
  rw [DoubleCyl.coe_toProdDiffeomorph_apply]
  change cylToInt c q = Sum.inl (if h : 0 < q.2.val 0 then
    ⟨c (q.1, posToNormalIio h), (c.apply_mem_interior_iff _).2 (ne_of_gt h)⟩
    else ⟨c (p'.1, posToNormalIio hpos), hmem⟩)
  rw [dite_eq_left hq', cylToInt_of_pos c hq']

theorem isLocalDiffeomorphOn_cylToInt :
    IsLocalDiffeomorphOn (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (cylToInt c) DoubleCyl.puncturedSet := by
  intro ⟨p, hp⟩
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hpos' : 0 < (DoubleCyl.reflect p).2.val 0 := by
      change 0 < (-p.2.val) 0; simp [hneg]
    have href : IsLocalDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
        (DoubleCyl.reflect (k := k) (M := M)) :=
      (DoubleCyl.reflectDiffeomorph (k := k) (M := M)).isLocalDiffeomorph
    have hswap : IsLocalDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
        (Sum.swap : DoubleInt k M → DoubleInt k M) :=
      (Diffeomorph.mk (Equiv.sumComm _ _)
        (ContMDiff.inr.sumElim ContMDiff.inl)
        (ContMDiff.inr.sumElim ContMDiff.inl)).isLocalDiffeomorph
    have hstep1 := IsLocalDiffeomorphAt.comp (hf := href p)
      (hg := isLocalDiffeomorphAt_cylToInt_pos c hpos')
    have hcomp := IsLocalDiffeomorphAt.comp (hf := hstep1) (hg := hswap _)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(DoubleCyl.isOpen_negSet (k := k) (M := M)).mem_nhds hneg] with q hq
    simp only [Function.comp_apply]
    rw [cylToInt_reflect c (ne_of_lt hq), Sum.swap_swap]
  · exact isLocalDiffeomorphAt_cylToInt_pos c hpos

section Glue

variable [Nonempty (↥((𝓡∂ (k + 1)).boundary M))]

instance : Nonempty (DoubleCyl k M) :=
  let ⟨b⟩ := ‹Nonempty (↥((𝓡∂ (k + 1)).boundary M))›
  ⟨(b, doubleIntervalZero)⟩

/-- `cylToInt c` as a partial diffeomorphism from the punctured cylinder to `M_int ⊕ M_int`. -/
def cylPD : PartialDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) (DoubleCyl k M) (DoubleInt k M) ∞ :=
  (isLocalDiffeomorphOn_cylToInt c).partialDiffeomorphOfInjOn
    DoubleCyl.isOpen_puncturedSet (injOn_cylToInt c)

/-- The open partial homeomorphism gluing `M_int ⊕ M_int` to `DoubleCyl k M`. -/
def doubleGlueMap : OpenPartialHomeomorph (DoubleInt k M) (DoubleCyl k M) :=
  (cylPD c).toOpenPartialHomeomorph.symm

/-- The smooth double of a collared manifold `M` with nonempty boundary. -/
abbrev SmoothDouble : Type u := OpenGlue (doubleGlueMap c)

theorem mem_doubleGlue_graph_iff {a : DoubleInt k M} {q : DoubleCyl k M} :
    (a, q) ∈ OpenGlue.graph (doubleGlueMap c) ↔
      q ∈ DoubleCyl.puncturedSet ∧ cylToInt c q = a := by
  have hinj := injOn_cylToInt c
  have hs : (doubleGlueMap c).source = cylToInt c '' DoubleCyl.puncturedSet :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  have ha : doubleGlueMap c a = invFunOn (cylToInt c) DoubleCyl.puncturedSet a :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_symm_apply _ _ _ _
  change a ∈ (doubleGlueMap c).source ∧ doubleGlueMap c a = q ↔ _
  rw [hs, ha]
  constructor
  · rintro ⟨⟨q₀, hq₀, rfl⟩, rfl⟩
    rw [hinj.leftInvOn_invFunOn hq₀]
    exact ⟨hq₀, rfl⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨mem_image_of_mem _ hq, hinj.leftInvOn_invFunOn hq⟩

theorem inl_cylToInt {q : DoubleCyl k M} (hq : q ∈ DoubleCyl.puncturedSet) :
    OpenGlue.inl (doubleGlueMap c) (cylToInt c q) = OpenGlue.inr (doubleGlueMap c) q :=
  OpenGlue.inl_eq_inr_iff.2 ((mem_doubleGlue_graph_iff c).2 ⟨hq, rfl⟩)

/-- The graph of the doubling gluing map is closed whenever `M` is Hausdorff. -/
theorem isClosed_doubleGlue_graph [T2Space M] :
    IsClosed (OpenGlue.graph (doubleGlueMap c)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨a, q⟩ haq
  rw [mem_compl_iff, mem_doubleGlue_graph_iff] at haq
  by_cases hq : q ∈ DoubleCyl.puncturedSet
  · have hne : a ≠ cylToInt c q := fun h ↦ haq ⟨hq, h.symm⟩
    obtain ⟨u, v, hu, hv, hau, hgv, huv⟩ := t2_separation hne
    have hcont : ContinuousOn (cylToInt c) DoubleCyl.puncturedSet := fun z hz ↦
      (isLocalDiffeomorphOn_cylToInt c ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
    have hW := hcont.isOpen_inter_preimage DoubleCyl.isOpen_puncturedSet hv
    filter_upwards [prod_mem_nhds (hu.mem_nhds hau) (hW.mem_nhds ⟨hq, hgv⟩)]
    rintro ⟨a', q'⟩ ⟨ha', -, hq'v⟩ hg
    rw [mem_doubleGlue_graph_iff] at hg
    obtain ⟨-, rfl⟩ := hg
    exact disjoint_left.1 huv ha' hq'v
  · have hq0 : q.2.val 0 = 0 := not_not.1 hq
    let x : (𝓡∂ (k + 1)).interior M := Sum.elim id id a
    have hne : (x : M) ≠ (q.1 : M) := by
      intro heq
      have hb : (x : M) ∈ (𝓡∂ (k + 1)).boundary M := heq ▸ q.1.property
      have hi : (x : M) ∈ ((𝓡∂ (k + 1)).boundary M)ᶜ := by
        rw [ModelWithCorners.compl_boundary]
        exact x.property
      exact hi hb
    obtain ⟨U, V, hU, hV, hxU, hqV, hUV⟩ := t2_separation hne
    have hc_mem : c ⁻¹' V ∈ 𝓝 (q.1, normalIioOpensZero one_pos) :=
      c.continuous.continuousAt (by simpa [c.apply_zero] using hV.mem_nhds hqV)
    obtain ⟨B, hB, T, hT, hBT⟩ := mem_nhds_prod_iff.1 hc_mem
    obtain ⟨B₀, hB₀B, hB₀open, hq1B₀⟩ := mem_nhds_iff.1 hB
    obtain ⟨ε, hεpos, _, hεT⟩ := exists_pos_mem_of_mem_nhds_normalIioOpensZero hT
    let U' : Set (DoubleInt k M) :=
      (Sum.elim (Subtype.val : (𝓡∂ (k + 1)).interior M → M)
        (Subtype.val : (𝓡∂ (k + 1)).interior M → M)) ⁻¹' U
    have hU'open : IsOpen U' :=
      hU.preimage (continuous_subtypeVal.sumElim continuous_subtypeVal)
    have haU' : a ∈ U' := by
      rcases a with y | y <;> exact hxU
    let W' : Set (DoubleCyl k M) := B₀ ×ˢ {t : doubleInterval | |t.val 0| < ε}
    have hW'open : IsOpen W' :=
      hB₀open.prod (isOpen_lt ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).abs continuous_const)
    have hqW' : q ∈ W' := ⟨hq1B₀, by simpa [hq0] using hεpos⟩
    filter_upwards [prod_mem_nhds (hU'open.mem_nhds haU') (hW'open.mem_nhds hqW')]
    rintro ⟨a', q'⟩ ⟨ha', hq'B, hq't⟩ hg
    rw [mem_doubleGlue_graph_iff] at hg
    obtain ⟨hq'p, rfl⟩ := hg
    have hmemV : Sum.elim (Subtype.val : (𝓡∂ (k + 1)).interior M → M)
        (Subtype.val : (𝓡∂ (k + 1)).interior M → M) (cylToInt c q') ∈ V := by
      rcases lt_or_gt_of_ne hq'p with hneg | hpos
      · rw [cylToInt_of_neg c hneg]
        apply hBT
        refine ⟨hB₀B hq'B, hεT (negToNormalIio hneg) ?_⟩
        change (-q'.2.val) 0 < ε
        simpa [abs_of_neg hneg] using hq't
      · rw [cylToInt_of_pos c hpos]
        apply hBT
        refine ⟨hB₀B hq'B, hεT (posToNormalIio hpos) ?_⟩
        change q'.2.val 0 < ε
        simpa [abs_of_pos hpos] using hq't
    exact disjoint_left.1 hUV ha' hmemV

instance [T2Space M] : T2Space (SmoothDouble c) :=
  OpenGlue.t2Space (isClosed_doubleGlue_graph c)

instance [SecondCountableTopology M] : SecondCountableTopology (SmoothDouble c) := by
  obtain ⟨B₁, hB₁c, _, hB₁b⟩ := TopologicalSpace.exists_countable_basis (DoubleInt k M)
  obtain ⟨B₂, hB₂c, _, hB₂b⟩ := TopologicalSpace.exists_countable_basis (DoubleCyl k M)
  let B : Set (Set (SmoothDouble c)) :=
    (fun s ↦ OpenGlue.inl (doubleGlueMap c) '' s) '' B₁ ∪
    (fun s ↦ OpenGlue.inr (doubleGlueMap c) '' s) '' B₂
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact (OpenGlue.isOpenEmbedding_inl (e := doubleGlueMap c)).isOpenMap s (hB₁b.isOpen hs)
      · exact (OpenGlue.isOpenEmbedding_inr (e := doubleGlueMap c)).isOpenMap s (hB₂b.isOpen hs)
    · intro x U hx hU
      obtain ⟨a | q, rfl⟩ := OpenGlue.mk_surjective x
      · have hpre : IsOpen (OpenGlue.inl (doubleGlueMap c) ⁻¹' U) :=
          hU.preimage OpenGlue.continuous_inl
        obtain ⟨s, hsB, has, hsU⟩ := hB₁b.exists_subset_of_mem_open hx hpre
        exact ⟨_, Or.inl (mem_image_of_mem _ hsB), mem_image_of_mem _ has, image_subset_iff.2 hsU⟩
      · have hpre : IsOpen (OpenGlue.inr (doubleGlueMap c) ⁻¹' U) :=
          hU.preimage OpenGlue.continuous_inr
        obtain ⟨s, hsB, hqs, hsU⟩ := hB₂b.exists_subset_of_mem_open hx hpre
        exact ⟨_, Or.inr (mem_image_of_mem _ hsB), mem_image_of_mem _ hqs, image_subset_iff.2 hsU⟩
  exact ⟨⟨B, (hB₁c.image _).union (hB₂c.image _), hB.eq_generateFrom⟩⟩

theorem contMDiffOn_doubleGlueMap :
    ContMDiffOn (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (doubleGlueMap c) (doubleGlueMap c).source :=
  (cylPD c).contMDiffOn_invFun

theorem contMDiffOn_doubleGlueMap_symm :
    ContMDiffOn (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (doubleGlueMap c).symm (doubleGlueMap c).target :=
  (cylPD c).contMDiffOn_toFun

instance : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (SmoothDouble c) :=
  OpenGlue.chartedSpace (doubleGlueMap c)

instance : IsManifold (𝓡 (k + 1)) ∞ (SmoothDouble c) :=
  OpenGlue.isManifold (contMDiffOn_doubleGlueMap c) (contMDiffOn_doubleGlueMap_symm c)

theorem isLocalDiffeomorph_doubleInl :
    IsLocalDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (OpenGlue.inl (doubleGlueMap c)) :=
  OpenGlue.isLocalDiffeomorph_inl (contMDiffOn_doubleGlueMap c) (contMDiffOn_doubleGlueMap_symm c)

theorem isLocalDiffeomorph_doubleInr :
    IsLocalDiffeomorph (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (OpenGlue.inr (doubleGlueMap c)) :=
  OpenGlue.isLocalDiffeomorph_inr (contMDiffOn_doubleGlueMap c) (contMDiffOn_doubleGlueMap_symm c)

/-- The canonical smooth involution swapping the two halves of `SmoothDouble c`. -/
def doubleSwapFun : SmoothDouble c → SmoothDouble c :=
  Quotient.lift
    (Sum.elim
      (fun a : DoubleInt k M ↦ OpenGlue.inl (doubleGlueMap c) (Sum.swap a))
      (fun q : DoubleCyl k M ↦ OpenGlue.inr (doubleGlueMap c) (DoubleCyl.reflect q)))
    (by
      rintro (a | q) (a' | q') h
      · change a = a' at h
        subst h; rfl
      · change (a, q') ∈ OpenGlue.graph (doubleGlueMap c) at h
        rw [mem_doubleGlue_graph_iff] at h
        obtain ⟨hq', rfl⟩ := h
        have hq'ref : DoubleCyl.reflect q' ∈ DoubleCyl.puncturedSet := by
          change (-q'.2.val) 0 ≠ 0
          have hne : q'.2.val 0 ≠ 0 := hq'
          simpa using hne
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← cylToInt_reflect c hq']
        exact inl_cylToInt c hq'ref
      · change (a', q) ∈ OpenGlue.graph (doubleGlueMap c) at h
        rw [mem_doubleGlue_graph_iff] at h
        obtain ⟨hq, rfl⟩ := h
        have hqref : DoubleCyl.reflect q ∈ DoubleCyl.puncturedSet := by
          change (-q.2.val) 0 ≠ 0
          have hne : q.2.val 0 ≠ 0 := hq
          simpa using hne
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← cylToInt_reflect c hq]
        exact (inl_cylToInt c hqref).symm
      · change q = q' at h
        subst h; rfl)

@[simp]
theorem doubleSwapFun_inl (a : DoubleInt k M) :
    doubleSwapFun c (OpenGlue.inl (doubleGlueMap c) a) =
      OpenGlue.inl (doubleGlueMap c) (Sum.swap a) := rfl

@[simp]
theorem doubleSwapFun_inr (q : DoubleCyl k M) :
    doubleSwapFun c (OpenGlue.inr (doubleGlueMap c) q) =
      OpenGlue.inr (doubleGlueMap c) (DoubleCyl.reflect q) := rfl

theorem doubleSwapFun_involutive : Involutive (doubleSwapFun c) := by
  intro x
  obtain ⟨a | q, rfl⟩ := OpenGlue.mk_surjective x
  · change doubleSwapFun c (doubleSwapFun c (OpenGlue.inl (doubleGlueMap c) a)) =
      OpenGlue.inl (doubleGlueMap c) a
    rw [doubleSwapFun_inl, doubleSwapFun_inl, Sum.swap_swap]
  · change doubleSwapFun c (doubleSwapFun c (OpenGlue.inr (doubleGlueMap c) q)) =
      OpenGlue.inr (doubleGlueMap c) q
    rw [doubleSwapFun_inr, doubleSwapFun_inr, DoubleCyl.reflect_involutive]

theorem contMDiff_doubleSwapFun :
    ContMDiff (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (doubleSwapFun c) := by
  intro x
  obtain ⟨a | q, rfl⟩ := OpenGlue.mk_surjective x
  · have hcomp : ContMDiffAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
        (doubleSwapFun c ∘ OpenGlue.inl (doubleGlueMap c)) a :=
      ((isLocalDiffeomorph_doubleInl c).contMDiff.comp
        (ContMDiff.inr.sumElim ContMDiff.inl)).contMDiffAt
    exact ((isLocalDiffeomorph_doubleInl c a).contMDiffAt_comp_iff le_rfl).1 hcomp
  · have hcomp : ContMDiffAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
        (doubleSwapFun c ∘ OpenGlue.inr (doubleGlueMap c)) q :=
      ((isLocalDiffeomorph_doubleInr c).contMDiff.comp DoubleCyl.contMDiff_reflect).contMDiffAt
    exact ((isLocalDiffeomorph_doubleInr c q).contMDiffAt_comp_iff le_rfl).1 hcomp

/-- `doubleSwapFun c` packaged as a `C^∞` diffeomorphism. -/
def doubleSwap : SmoothDouble c ≃ₘ⟮𝓡 (k + 1), 𝓡 (k + 1)⟯ SmoothDouble c where
  toFun := doubleSwapFun c
  invFun := doubleSwapFun c
  left_inv := doubleSwapFun_involutive c
  right_inv := doubleSwapFun_involutive c
  contMDiff_toFun := contMDiff_doubleSwapFun c
  contMDiff_invFun := contMDiff_doubleSwapFun c

@[simp]
theorem coe_doubleSwap : ⇑(doubleSwap c) = doubleSwapFun c := rfl

/-- The fixed points of `doubleSwap c` are precisely `inr (b, 0)`. -/
theorem doubleSwap_eq_self_iff {z : SmoothDouble c} :
    doubleSwapFun c z = z ↔ ∃ b : (𝓡∂ (k + 1)).boundary M,
      z = OpenGlue.inr (doubleGlueMap c) ((b, doubleIntervalZero) : DoubleCyl k M) := by
  constructor
  · intro hz
    obtain ⟨(x | x) | ⟨b, t⟩, rfl⟩ := OpenGlue.mk_surjective z
    · have := OpenGlue.inl_injective hz
      cases this
    · have := OpenGlue.inl_injective hz
      cases this
    · have hq := OpenGlue.inr_injective hz
      have ht : doubleIntervalNeg t = t := (Prod.mk.inj hq).2
      have ht0 : t = doubleIntervalZero := by
        apply Subtype.ext; ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h := congrArg (fun u : doubleInterval ↦ u.val 0) ht
        simp only [coe_doubleIntervalNeg, PiLp.neg_apply] at h
        change t.val 0 = 0
        linarith
      exact ⟨b, congrArg (OpenGlue.inr (doubleGlueMap c)) (Prod.ext rfl ht0)⟩
  · rintro ⟨b, rfl⟩
    let q0 : DoubleCyl k M := (b, doubleIntervalZero)
    change doubleSwapFun c (OpenGlue.inr (doubleGlueMap c) q0) = OpenGlue.inr (doubleGlueMap c) q0
    rw [doubleSwapFun_inr]
    congr 1
    change (b, doubleIntervalNeg doubleIntervalZero) = (b, doubleIntervalZero)
    exact Prod.ext rfl (Subtype.ext (by simp))

/-- The positive interior half `M⁺_int` inside `SmoothDouble c`. -/
def posHalfInt : Set (SmoothDouble c) :=
  OpenGlue.inl (doubleGlueMap c) '' range Sum.inl

/-- The negative interior half `M⁻_int` inside `SmoothDouble c`. -/
def negHalfInt : Set (SmoothDouble c) :=
  OpenGlue.inl (doubleGlueMap c) '' range Sum.inr

theorem isOpen_posHalfInt : IsOpen (posHalfInt c) :=
  OpenGlue.isOpenEmbedding_inl.isOpenMap _ isOpen_range_inl

theorem isOpen_negHalfInt : IsOpen (negHalfInt c) :=
  OpenGlue.isOpenEmbedding_inl.isOpenMap _ isOpen_range_inr

theorem disjoint_posHalfInt_negHalfInt : Disjoint (posHalfInt c) (negHalfInt c) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, h⟩
  have := OpenGlue.inl_injective h
  cases this

theorem doubleSwap_mem_posHalfInt_iff {z : SmoothDouble c} :
    doubleSwapFun c z ∈ posHalfInt c ↔ z ∈ negHalfInt c := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    have hz : z = OpenGlue.inl (doubleGlueMap c) (Sum.inr x) := by
      rw [← doubleSwapFun_involutive c z, ← hx]
      simp
    exact ⟨_, ⟨x, rfl⟩, hz.symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, by simp⟩

theorem doubleSwap_mem_negHalfInt_iff {z : SmoothDouble c} :
    doubleSwapFun c z ∈ negHalfInt c ↔ z ∈ posHalfInt c := by
  rw [← doubleSwap_mem_posHalfInt_iff c, doubleSwapFun_involutive]

/-- The canonical inclusion `embed : M → SmoothDouble c` of the positive half `M`. -/
def doubleEmbed (x : M) : SmoothDouble c := by
  classical
  exact if hx : x ∈ (𝓡∂ (k + 1)).interior M then
    OpenGlue.inl (doubleGlueMap c) (Sum.inl ⟨x, hx⟩)
  else
    OpenGlue.inr (doubleGlueMap c)
      (⟨x, by rwa [← ModelWithCorners.compl_interior]⟩, doubleIntervalZero)

theorem doubleEmbed_of_interior {x : M} (hx : x ∈ (𝓡∂ (k + 1)).interior M) :
    doubleEmbed c x = OpenGlue.inl (doubleGlueMap c) (Sum.inl ⟨x, hx⟩) := by
  classical
  unfold doubleEmbed
  rw [dite_eq_left hx]

theorem doubleEmbed_of_boundary {x : M} (hx : x ∈ (𝓡∂ (k + 1)).boundary M) :
    doubleEmbed c x = OpenGlue.inr (doubleGlueMap c) (⟨x, hx⟩, doubleIntervalZero) := by
  classical
  have hni : x ∉ (𝓡∂ (k + 1)).interior M := by
    rw [← ModelWithCorners.compl_boundary]
    exact fun h ↦ h hx
  unfold doubleEmbed
  rw [dite_eq_right hni]

theorem doubleEmbed_collar (b : (𝓡∂ (k + 1)).boundary M) (t : normalIioOpens 1) :
    doubleEmbed c (c (b, t)) = OpenGlue.inr (doubleGlueMap c) (b, halfToDoubleInterval t) := by
  by_cases ht0 : (t : EuclideanHalfSpace 1).val 0 = 0
  · have ht : t = normalIioOpensZero one_pos := by
      apply Subtype.ext; apply Subtype.ext; ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simpa [coe_normalIioOpensZero, val_zero_apply] using ht0
    subst ht
    rw [c.apply_zero, doubleEmbed_of_boundary c b.property]
    have h0 : doubleIntervalZero = halfToDoubleInterval (normalIioOpensZero one_pos) := by
      apply Subtype.ext; ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [halfToDoubleInterval, coe_normalIioOpensZero, val_zero_apply]
    exact congrArg (OpenGlue.inr (doubleGlueMap c)) (Prod.ext rfl h0)
  · have hpos : 0 < (t : EuclideanHalfSpace 1).val 0 :=
      lt_of_le_of_ne t.val.property (Ne.symm ht0)
    have hint : c (b, t) ∈ (𝓡∂ (k + 1)).interior M := (c.apply_mem_interior_iff _).2 ht0
    rw [doubleEmbed_of_interior c hint]
    let q : DoubleCyl k M := (b, halfToDoubleInterval t)
    have hqpos : 0 < q.2.val 0 := hpos
    have hqp : q ∈ DoubleCyl.puncturedSet := ne_of_gt hqpos
    have h1 := inl_cylToInt c hqp
    rw [cylToInt_of_pos c hqpos] at h1
    exact h1

theorem doubleEmbed_injective : Injective (doubleEmbed c) := by
  intro x y hxy
  by_cases hx : x ∈ (𝓡∂ (k + 1)).interior M <;> by_cases hy : y ∈ (𝓡∂ (k + 1)).interior M
  · rw [doubleEmbed_of_interior c hx, doubleEmbed_of_interior c hy] at hxy
    exact congrArg Subtype.val (Sum.inl.inj (OpenGlue.inl_injective hxy))
  · have hyb : y ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
    rw [doubleEmbed_of_interior c hx, doubleEmbed_of_boundary c hyb] at hxy
    have hg := (mem_doubleGlue_graph_iff c).1 (OpenGlue.inl_eq_inr_iff.1 hxy)
    exact (hg.1 (by simp)).elim
  · have hxb : x ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
    rw [doubleEmbed_of_boundary c hxb, doubleEmbed_of_interior c hy] at hxy
    have hg := (mem_doubleGlue_graph_iff c).1 (OpenGlue.inl_eq_inr_iff.1 hxy.symm)
    exact (hg.1 (by simp)).elim
  · have hxb : x ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
    have hyb : y ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
    rw [doubleEmbed_of_boundary c hxb, doubleEmbed_of_boundary c hyb] at hxy
    exact congrArg Subtype.val (Prod.mk.inj (OpenGlue.inr_injective hxy)).1

theorem range_doubleEmbed_eq_compl_negHalfInt :
    range (doubleEmbed c) = (negHalfInt c)ᶜ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩ hneg
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hneg
    by_cases hx : x ∈ (𝓡∂ (k + 1)).interior M
    · rw [doubleEmbed_of_interior c hx] at hy
      have := OpenGlue.inl_injective hy
      cases this
    · have hxb : x ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
      rw [doubleEmbed_of_boundary c hxb] at hy
      have hg := (mem_doubleGlue_graph_iff c).1 (OpenGlue.inl_eq_inr_iff.1 hy)
      exact hg.1 (by simp)
  · intro hz
    obtain ⟨(x | x) | ⟨b, t⟩, rfl⟩ := OpenGlue.mk_surjective z
    · exact ⟨x.val, doubleEmbed_of_interior c x.property⟩
    · exact (hz ⟨_, ⟨x, rfl⟩, rfl⟩).elim
    · by_cases ht : t.val 0 < 0
      · let q : DoubleCyl k M := (b, t)
        have hqneg : q.2.val 0 < 0 := ht
        have hqp : q ∈ DoubleCyl.puncturedSet := ne_of_lt hqneg
        have heq := (inl_cylToInt c hqp).symm
        rw [cylToInt_of_neg c hqneg] at heq
        exact (hz ⟨_, ⟨_, rfl⟩, heq.symm⟩).elim
      · have ht0 : 0 ≤ t.val 0 := not_lt.1 ht
        let s : normalIioOpens 1 :=
          ⟨⟨t.val, ht0⟩, mem_normalIioOpens.2 (mem_doubleInterval.1 t.property).2⟩
        refine ⟨c (b, s), ?_⟩
        rw [doubleEmbed_collar c b s]
        rfl

theorem isClosed_range_doubleEmbed : IsClosed (range (doubleEmbed c)) := by
  rw [range_doubleEmbed_eq_compl_negHalfInt]
  exact (isOpen_negHalfInt c).isClosed_compl

theorem mem_posHalfInt_union_negHalfInt_of_swap_ne {z : SmoothDouble c}
    (hz : doubleSwapFun c z ≠ z) :
    z ∈ posHalfInt c ∨ z ∈ negHalfInt c := by
  by_cases hneg : z ∈ negHalfInt c
  · exact Or.inr hneg
  · have hmem : z ∈ range (doubleEmbed c) := by
      rw [range_doubleEmbed_eq_compl_negHalfInt]; exact hneg
    obtain ⟨x, rfl⟩ := hmem
    by_cases hx : x ∈ (𝓡∂ (k + 1)).interior M
    · exact Or.inl ⟨_, ⟨⟨x, hx⟩, rfl⟩, (doubleEmbed_of_interior c hx).symm⟩
    · exfalso
      apply hz
      have hxb : x ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
      rw [doubleEmbed_of_boundary c hxb]
      exact (doubleSwap_eq_self_iff c).2 ⟨_, rfl⟩

theorem contMDiff_doubleEmbed :
    ContMDiff (𝓡∂ (k + 1)) (𝓡 (k + 1)) ∞ (doubleEmbed c) := by
  let := isManifold_boundary (n := k) (k := ∞) M
  refine c.contMDiff_of_comp le_rfl ?_ ?_
  · have h : doubleEmbed c ∘ (Subtype.val : (𝓡∂ (k + 1)).interior M → M) =
        OpenGlue.inl (doubleGlueMap c) ∘ Sum.inl :=
      funext fun x ↦ doubleEmbed_of_interior c x.property
    rw [h]
    exact (isLocalDiffeomorph_doubleInl c).contMDiff.comp ContMDiff.inl
  · have h : doubleEmbed c ∘ c =
        OpenGlue.inr (doubleGlueMap c) ∘ DoubleCyl.toProdDiffeomorph.symm ∘
          Prod.map id halfToDoubleInterval := by
      funext ⟨b, t⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq,
        DoubleCyl.coe_toProdDiffeomorph_symm_apply]
      exact doubleEmbed_collar c b t
    rw [h]
    exact (isLocalDiffeomorph_doubleInr c).contMDiff.comp
      (DoubleCyl.toProdDiffeomorph.symm.contMDiff.comp
        (contMDiff_id.prodMap contMDiff_halfToDoubleInterval))

theorem isInvertible_mfderiv_doubleEmbed (x : M) :
    (mfderiv (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) x).IsInvertible := by
  let := isManifold_boundary (n := k) (k := ∞) M
  by_cases hx : x ∈ (𝓡∂ (k + 1)).interior M
  · let xi : (𝓡∂ (k + 1)).interior M := ⟨x, hx⟩
    have hcomp : doubleEmbed c ∘ (Subtype.val : (𝓡∂ (k + 1)).interior M → M) =
        OpenGlue.inl (doubleGlueMap c) ∘ (Sum.inl : (𝓡∂ (k + 1)).interior M → DoubleInt k M) :=
      funext fun y ↦ doubleEmbed_of_interior c y.property
    have hld1 : IsLocalDiffeomorphAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
        (OpenGlue.inl (doubleGlueMap c) ∘ (Sum.inl : (𝓡∂ (k + 1)).interior M → DoubleInt k M))
        xi :=
      IsLocalDiffeomorphAt.comp
        (hf := TauCeti.isLocalDiffeomorph_sumInl (I := 𝓡 (k + 1)) (n := ∞) xi)
        (hg := isLocalDiffeomorph_doubleInl c (Sum.inl xi))
    have hld2 := (𝓡∂ (k + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := M) xi
    have hmd1 : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) (xi : M) :=
      (contMDiff_doubleEmbed c).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt (𝓡 (k + 1)) (𝓡∂ (k + 1))
        (Subtype.val : (𝓡∂ (k + 1)).interior M → M) xi :=
      hld2.contMDiffAt.mdifferentiableAt (by simp)
    have heq : (mfderiv (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) (xi : M)).comp
        (mfderiv (𝓡 (k + 1)) (𝓡∂ (k + 1))
          (Subtype.val : (𝓡∂ (k + 1)).interior M → M) xi) =
        mfderiv (𝓡 (k + 1)) (𝓡 (k + 1))
          (OpenGlue.inl (doubleGlueMap c) ∘
            (Sum.inl : (𝓡∂ (k + 1)).interior M → DoubleInt k M)) xi := by
      rw [← mfderiv_comp xi hmd1 hmd2, hcomp]
    have hAB : ((mfderiv (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) (xi : M)).comp
        (mfderiv (𝓡 (k + 1)) (𝓡∂ (k + 1))
          (Subtype.val : (𝓡∂ (k + 1)).interior M → M) xi)).IsInvertible := by
      rw [heq]
      exact hld1.isInvertible_mfderiv (by simp)
    exact isInvertible_of_comp_right hAB (hld2.isInvertible_mfderiv (by simp))
  · have hxb : x ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
    let b : (𝓡∂ (k + 1)).boundary M := ⟨x, hxb⟩
    let p0 : (𝓡∂ (k + 1)).boundary M × normalIioOpens 1 := (b, normalIioOpensZero one_pos)
    have hcp0 : c p0 = x := c.apply_zero b
    have hcomp : doubleEmbed c ∘ c =
        (OpenGlue.inr (doubleGlueMap c) ∘ DoubleCyl.toProdDiffeomorph.symm) ∘
          Prod.map id halfToDoubleInterval := by
      funext ⟨b', t'⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq,
        DoubleCyl.coe_toProdDiffeomorph_symm_apply]
      exact doubleEmbed_collar c b' t'
    have hld_c := c.isLocalDiffeomorph p0
    have hld_inr : IsLocalDiffeomorphAt ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1)) ∞
        (OpenGlue.inr (doubleGlueMap c) ∘ DoubleCyl.toProdDiffeomorph.symm)
        (b, halfToDoubleInterval (normalIioOpensZero one_pos)) :=
      IsLocalDiffeomorphAt.comp
        (hf := DoubleCyl.toProdDiffeomorph.symm.isLocalDiffeomorph _)
        (hg := isLocalDiffeomorph_doubleInr c _)
    have hmd_e : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) (c p0) :=
      (contMDiff_doubleEmbed c).mdifferentiableAt (by simp)
    have hmd_c : MDifferentiableAt ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ (k + 1)) c p0 :=
      hld_c.contMDiffAt.mdifferentiableAt (by simp)
    have hmd_inr : MDifferentiableAt ((𝓡 k).prod (𝓡 1)) (𝓡 (k + 1))
        (OpenGlue.inr (doubleGlueMap c) ∘ DoubleCyl.toProdDiffeomorph.symm)
        (Prod.map (id : (𝓡∂ (k + 1)).boundary M → _) halfToDoubleInterval p0) :=
      hld_inr.contMDiffAt.mdifferentiableAt (by simp)
    have hmd_prod : MDifferentiableAt ((𝓡 k).prod (𝓡∂ 1)) ((𝓡 k).prod (𝓡 1))
        (Prod.map (id : (𝓡∂ (k + 1)).boundary M → _) halfToDoubleInterval) p0 :=
      (contMDiff_id.prodMap contMDiff_halfToDoubleInterval).mdifferentiableAt (by simp)
    have hinv_prod : (mfderiv ((𝓡 k).prod (𝓡∂ 1)) ((𝓡 k).prod (𝓡 1))
        (Prod.map (id : (𝓡∂ (k + 1)).boundary M → _) halfToDoubleInterval) p0).IsInvertible := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        (contMDiff_halfToDoubleInterval.mdifferentiableAt (by simp)), mfderiv_id]
      exact isInvertible_prodMap ContinuousLinearMap.isInvertible_id
        (isInvertible_mfderiv_halfToDoubleInterval (normalIioOpensZero one_pos))
    have hinv_comp : (mfderiv ((𝓡 k).prod (𝓡∂ 1)) (𝓡 (k + 1))
        ((OpenGlue.inr (doubleGlueMap c) ∘ DoubleCyl.toProdDiffeomorph.symm) ∘
          Prod.map (id : (𝓡∂ (k + 1)).boundary M → _) halfToDoubleInterval) p0).IsInvertible := by
      rw [mfderiv_comp p0 hmd_inr hmd_prod]
      exact (hld_inr.isInvertible_mfderiv (by simp)).comp hinv_prod
    have hinv_lhs : ((mfderiv (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) (c p0)).comp
        (mfderiv ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ (k + 1)) c p0)).IsInvertible := by
      rw [← mfderiv_comp p0 hmd_e hmd_c, hcomp]
      exact hinv_comp
    have hinv_e : (mfderiv (𝓡∂ (k + 1)) (𝓡 (k + 1)) (doubleEmbed c) (c p0)).IsInvertible :=
      isInvertible_of_comp_right hinv_lhs (hld_c.isInvertible_mfderiv (by simp))
    rwa [hcp0] at hinv_e

/-- `doubleEmbed c` is a topological embedding. -/
theorem isEmbedding_doubleEmbed : IsEmbedding (doubleEmbed c) := by
  refine IsEmbedding.mk (isInducing_iff_nhds.2 fun x ↦ ?_) (doubleEmbed_injective c)
  apply le_antisymm
  · exact (contMDiff_doubleEmbed c).continuous.continuousAt.tendsto.le_comap
  · intro s hs
    by_cases hx : x ∈ (𝓡∂ (k + 1)).interior M
    · obtain ⟨s₀, hs₀s, hs₀open, hxs₀⟩ := mem_nhds_iff.1 hs
      let U₀ : Set (SmoothDouble c) :=
        OpenGlue.inl (doubleGlueMap c) ''
          (Sum.inl '' ((Subtype.val : (𝓡∂ (k + 1)).interior M → M) ⁻¹' s₀))
      have hU₀open : IsOpen U₀ :=
        OpenGlue.isOpenEmbedding_inl.isOpenMap _
          (isOpenMap_inl _ (hs₀open.preimage continuous_subtypeVal))
      have hxU₀ : doubleEmbed c x ∈ U₀ := by
        rw [doubleEmbed_of_interior c hx]
        exact ⟨_, ⟨⟨x, hx⟩, hxs₀, rfl⟩, rfl⟩
      refine mem_comap.2 ⟨U₀, hU₀open.mem_nhds hxU₀, ?_⟩
      intro y hy
      obtain ⟨_, ⟨⟨z, hz⟩, hzs₀, rfl⟩, hzy⟩ := hy
      have heq : doubleEmbed c z = doubleEmbed c y := by
        rw [doubleEmbed_of_interior c hz]; exact hzy
      rw [← doubleEmbed_injective c heq]
      exact hs₀s hzs₀
    · have hxb : x ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
      let b : (𝓡∂ (k + 1)).boundary M := ⟨x, hxb⟩
      have hs' : c ⁻¹' s ∈ 𝓝 (b, normalIioOpensZero one_pos) :=
        c.continuous.continuousAt (by simpa [c.apply_zero] using hs)
      obtain ⟨B, hB, T, hT, hBT⟩ := mem_nhds_prod_iff.1 hs'
      obtain ⟨B₀, hB₀B, hB₀open, hbB₀⟩ := mem_nhds_iff.1 hB
      obtain ⟨ε, hεpos, _, hεT⟩ := exists_pos_mem_of_mem_nhds_normalIioOpensZero hT
      let W₀ : Set (DoubleCyl k M) := B₀ ×ˢ {t : doubleInterval | |t.val 0| < ε}
      have hW₀open : IsOpen W₀ :=
        hB₀open.prod (isOpen_lt ((continuous_apply 0).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).abs continuous_const)
      let U₀ : Set (SmoothDouble c) := OpenGlue.inr (doubleGlueMap c) '' W₀
      have hU₀open : IsOpen U₀ := OpenGlue.isOpenEmbedding_inr.isOpenMap _ hW₀open
      have hxU₀ : doubleEmbed c x ∈ U₀ := by
        rw [doubleEmbed_of_boundary c b.property]
        exact ⟨(b, doubleIntervalZero), ⟨hbB₀, by simpa using hεpos⟩, rfl⟩
      refine mem_comap.2 ⟨U₀, hU₀open.mem_nhds hxU₀, ?_⟩
      intro y hy
      obtain ⟨⟨b', t'⟩, ⟨hb'B, ht'ε⟩, hzy⟩ := hy
      have ht'0 : 0 ≤ t'.val 0 := by
        by_contra hlt
        push Not at hlt
        have hneg : OpenGlue.inr (doubleGlueMap c) (b', t') ∈ negHalfInt c := by
          let q' : DoubleCyl k M := (b', t')
          have hqneg : q'.2.val 0 < 0 := hlt
          have hqp : q' ∈ DoubleCyl.puncturedSet := ne_of_lt hqneg
          have heq := (inl_cylToInt c hqp).symm
          rw [cylToInt_of_neg c hqneg] at heq
          exact ⟨_, ⟨_, rfl⟩, heq.symm⟩
        rw [hzy] at hneg
        have : doubleEmbed c y ∈ range (doubleEmbed c) := mem_range_self y
        rw [range_doubleEmbed_eq_compl_negHalfInt] at this
        exact this hneg
      let s' : normalIioOpens 1 :=
        ⟨⟨t'.val, ht'0⟩, mem_normalIioOpens.2 (mem_doubleInterval.1 t'.property).2⟩
      have heq_y : doubleEmbed c (c (b', s')) = doubleEmbed c y := by
        rw [doubleEmbed_collar c b' s']
        exact hzy
      rw [← doubleEmbed_injective c heq_y]
      refine hBT ⟨hB₀B hb'B, hεT s' ?_⟩
      change t'.val 0 < ε
      simpa [abs_of_nonneg ht'0] using ht'ε

/-- Smoothness into `M` is reflected by `doubleEmbed c`. -/
theorem contMDiffAt_of_comp_doubleEmbed {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {f : X → M} {a : X}
    (hf : ContMDiffAt IX (𝓡 (k + 1)) ∞ (doubleEmbed c ∘ f) a) :
    ContMDiffAt IX (𝓡∂ (k + 1)) ∞ f a := by
  classical
  let := isManifold_boundary (n := k) (k := ∞) M
  have hcont : ContinuousAt f a :=
    (isEmbedding_doubleEmbed c).isInducing.continuousAt_iff.2 hf.continuousAt
  by_cases hfa : f a ∈ (𝓡∂ (k + 1)).interior M
  · have hint_nhds : f ⁻¹' (𝓡∂ (k + 1)).interior M ∈ 𝓝 a :=
      hcont (((𝓡∂ (k + 1)).isOpen_interior_of_finiteDimensional M).mem_nhds hfa)
    let g : X → DoubleInt k M := fun y ↦
      if h : f y ∈ (𝓡∂ (k + 1)).interior M then Sum.inl ⟨f y, h⟩ else Sum.inl ⟨f a, hfa⟩
    have hg_eq : OpenGlue.inl (doubleGlueMap c) ∘ g =ᶠ[𝓝 a] doubleEmbed c ∘ f := by
      filter_upwards [hint_nhds] with y hy
      have hy' : f y ∈ (𝓡∂ (k + 1)).interior M := hy
      dsimp only [Function.comp_apply, g]
      rw [dite_eq_left hy', doubleEmbed_of_interior c hy']
    have hg_cont : ContinuousAt g a :=
      (OpenGlue.isOpenEmbedding_inl (e := doubleGlueMap c)).isInducing.continuousAt_iff.2
        (hf.continuousAt.congr hg_eq.symm)
    have hg_smooth : ContMDiffAt IX (𝓡 (k + 1)) ∞ g a :=
      contMDiffAt_of_isLocalDiffeomorphAt_comp (isLocalDiffeomorph_doubleInl c (g a)) hg_cont
        (hf.congr_of_eventuallyEq hg_eq)
    have hproj : ContMDiff (𝓡 (k + 1)) (𝓡 (k + 1)) ∞
        (Sum.elim id (fun _ ↦ (⟨f a, hfa⟩ : (𝓡∂ (k + 1)).interior M)) :
          DoubleInt k M → (𝓡∂ (k + 1)).interior M) :=
      contMDiff_id.sumElim contMDiff_const
    have hf_int : ContMDiffAt IX (𝓡∂ (k + 1)) ∞
        (Subtype.val ∘ Sum.elim id (fun _ ↦ (⟨f a, hfa⟩ : (𝓡∂ (k + 1)).interior M)) ∘ g) a :=
      ((𝓡∂ (k + 1)).contMDiff_subtypeVal_interior (n := ∞) (M := M)).contMDiffAt.comp a
        (hproj.contMDiffAt.comp a hg_smooth)
    refine hf_int.congr_of_eventuallyEq ?_
    filter_upwards [hint_nhds] with y hy
    have hy' : f y ∈ (𝓡∂ (k + 1)).interior M := hy
    dsimp only [Function.comp_apply, g]
    rw [dite_eq_left hy']
    rfl
  · have hfb : f a ∈ (𝓡∂ (k + 1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
    have hmem : f a ∈ c.opensRange := c.mem_opensRange.2 (c.boundary_subset_range hfb)
    have hcol_nhds : f ⁻¹' (c.opensRange : Set M) ∈ 𝓝 a :=
      hcont (c.opensRange.isOpen.mem_nhds hmem)
    let p_a := c.diffeomorphOpensRange.symm ⟨f a, hmem⟩
    let q : X → (𝓡∂ (k + 1)).boundary M × normalIioOpens 1 := fun y ↦
      if h : f y ∈ c.opensRange then c.diffeomorphOpensRange.symm ⟨f y, h⟩ else p_a
    have hq_collar : ∀ᶠ y in 𝓝 a, c (q y) = f y := by
      filter_upwards [hcol_nhds] with y hy
      have hy' : f y ∈ c.opensRange := hy
      dsimp only [q]
      rw [dite_eq_left hy']
      have h := congrArg Subtype.val (c.diffeomorphOpensRange.apply_symm_apply ⟨f y, hy'⟩)
      simpa only [SmoothCollar.coe_diffeomorphOpensRange_apply] using h
    let r : X → DoubleCyl k M := fun y ↦ ((q y).1, halfToDoubleInterval (q y).2)
    have hr_eq : OpenGlue.inr (doubleGlueMap c) ∘ r =ᶠ[𝓝 a] doubleEmbed c ∘ f := by
      filter_upwards [hq_collar] with y hy
      change OpenGlue.inr (doubleGlueMap c) ((q y).1, halfToDoubleInterval (q y).2) =
        doubleEmbed c (f y)
      rw [← hy, doubleEmbed_collar]
    have hr_cont : ContinuousAt r a :=
      (OpenGlue.isOpenEmbedding_inr (e := doubleGlueMap c)).isInducing.continuousAt_iff.2
        (hf.continuousAt.congr hr_eq.symm)
    have hr_smooth : ContMDiffAt IX (𝓡 (k + 1)) ∞ r a :=
      contMDiffAt_of_isLocalDiffeomorphAt_comp (isLocalDiffeomorph_doubleInr c (r a)) hr_cont
        (hf.congr_of_eventuallyEq hr_eq)
    have hr_prod : ContMDiffAt IX ((𝓡 k).prod (𝓡 1)) ∞
        (DoubleCyl.toProdDiffeomorph ∘ r) a :=
      DoubleCyl.toProdDiffeomorph.contMDiff.contMDiffAt.comp a hr_smooth
    have hq1 : ContMDiffAt IX (𝓡 k) ∞ (fun y ↦ (q y).1) a :=
      (contMDiffAt_fst.comp a hr_prod).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          change (q y).1 = (DoubleCyl.toProdDiffeomorph (r y)).1
          rw [DoubleCyl.coe_toProdDiffeomorph_apply])
    have hq2 : ContMDiffAt IX (𝓡∂ 1) ∞ (fun y ↦ (q y).2) a :=
      contMDiffAt_of_comp_halfToDoubleInterval <|
        (contMDiffAt_snd.comp a hr_prod).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by
            change halfToDoubleInterval (q y).2 = (DoubleCyl.toProdDiffeomorph (r y)).2
            rw [DoubleCyl.coe_toProdDiffeomorph_apply])
    have hq_smooth : ContMDiffAt IX ((𝓡 k).prod (𝓡∂ 1)) ∞ q a := hq1.prodMk hq2
    exact (c.contMDiff.contMDiffAt.comp a hq_smooth).congr_of_eventuallyEq
      (hq_collar.mono fun _ h ↦ h.symm)

/-- The smooth double of a compact manifold with boundary is compact. -/
instance compactSpace_smoothDouble [CompactSpace M] : CompactSpace (SmoothDouble c) := by
  let Sopen : Set M :=
    c '' (univ ×ˢ {t : normalIioOpens 1 | (t : EuclideanHalfSpace 1).val 0 < 1 / 2})
  have hSopen : IsOpen Sopen := by
    refine c.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod ?_)
    exact isOpen_lt ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtypeVal.comp continuous_subtypeVal))) continuous_const
  have hSB : (𝓡∂ (k + 1)).boundary M ⊆ Sopen := fun b hb ↦
    ⟨(⟨b, hb⟩, normalIioOpensZero one_pos), ⟨mem_univ _, by
      change ((normalIioOpensZero one_pos : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 < 1 / 2
      rw [coe_normalIioOpensZero]; norm_num [val_zero_apply]⟩,
      c.apply_zero _⟩
  let K0 : Set ((𝓡∂ (k + 1)).interior M) := Subtype.val ⁻¹' Sopenᶜ
  have hK0 : IsCompact K0 := by
    rw [Subtype.isCompact_iff]
    convert hSopen.isClosed_compl.isCompact using 1
    ext x
    refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hx ↦ ⟨⟨x, ?_⟩, hx, rfl⟩⟩
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb ↦ hx (hSB hb)
  let K : Set (DoubleInt k M) := Sum.inl '' K0 ∪ Sum.inr '' K0
  have hK : IsCompact K := (hK0.image continuous_inl).union (hK0.image continuous_inr)
  have hB : IsCompact (univ : Set ((𝓡∂ (k + 1)).boundary M)) := by
    have : CompactSpace ((𝓡∂ (k + 1)).boundary M) := isCompact_iff_compactSpace.1
      ((𝓡∂ (k + 1)).isClosed_boundary (M := M) (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact
    exact isCompact_univ
  let T : Set doubleInterval := {t | t.val 0 ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)}
  have hT : IsCompact T := by
    rw [Subtype.isCompact_iff]
    let e1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)
    have he1_cont : Continuous e1 :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
    convert (isCompact_Icc (a := -(3 / 4 : ℝ)) (b := 3 / 4)).image he1_cont using 1
    ext v
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.val 0, ht, ?_⟩
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      have hmem : e1 r ∈ doubleInterval := by
        rw [mem_doubleInterval]
        change r ∈ Ioo (-1 : ℝ) 1
        exact ⟨by linarith, by linarith⟩
      exact ⟨⟨e1 r, hmem⟩, ⟨hr1, hr2⟩, rfl⟩
  let L : Set (DoubleCyl k M) := univ ×ˢ T
  have hL : IsCompact L := hB.prod hT
  refine OpenGlue.compactSpace hK hL (eq_univ_of_forall fun z ↦ ?_)
  obtain ⟨(p | p) | ⟨b, t⟩, rfl⟩ := OpenGlue.mk_surjective z
  · by_cases hp : (p : M) ∈ Sopen
    · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, hcp⟩ := hp
      have hs' : (s : EuclideanHalfSpace 1).val 0 < 1 / 2 := hs
      have hspos : 0 < (s : EuclideanHalfSpace 1).val 0 := by
        have hne : (s : EuclideanHalfSpace 1).val 0 ≠ 0 :=
          (c.apply_mem_interior_iff _).1 (hcp ▸ p.property)
        exact lt_of_le_of_ne s.val.property (Ne.symm hne)
      let q : DoubleCyl k M := (b, halfToDoubleInterval s)
      have hqpos : 0 < q.2.val 0 := hspos
      have hqp : q ∈ DoubleCyl.puncturedSet := ne_of_gt hqpos
      have heq : OpenGlue.inl (doubleGlueMap c) (Sum.inl p) = OpenGlue.inr (doubleGlueMap c) q := by
        have h1 := inl_cylToInt c hqp
        rw [cylToInt_of_pos c hqpos] at h1
        have hp_eq : (⟨c (q.1, posToNormalIio hqpos),
            (c.apply_mem_interior_iff _).2 (ne_of_gt hqpos)⟩ : (𝓡∂ (k + 1)).interior M) = p :=
          Subtype.ext hcp
        simpa [hp_eq] using h1
      refine Or.inr ⟨q, ⟨mem_univ _, ?_⟩, heq.symm⟩
      change (s : EuclideanHalfSpace 1).val 0 ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, rfl⟩
  · by_cases hp : (p : M) ∈ Sopen
    · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, hcp⟩ := hp
      have hs' : (s : EuclideanHalfSpace 1).val 0 < 1 / 2 := hs
      have hspos : 0 < (s : EuclideanHalfSpace 1).val 0 := by
        have hne : (s : EuclideanHalfSpace 1).val 0 ≠ 0 :=
          (c.apply_mem_interior_iff _).1 (hcp ▸ p.property)
        exact lt_of_le_of_ne s.val.property (Ne.symm hne)
      let q : DoubleCyl k M := (b, doubleIntervalNeg (halfToDoubleInterval s))
      have hqneg : q.2.val 0 < 0 := by
        change (-(s : EuclideanHalfSpace 1).val) 0 < 0
        simp [hspos]
      have hqp : q ∈ DoubleCyl.puncturedSet := ne_of_lt hqneg
      have heq : OpenGlue.inl (doubleGlueMap c) (Sum.inr p) = OpenGlue.inr (doubleGlueMap c) q := by
        have h1 := inl_cylToInt c hqp
        rw [cylToInt_of_neg c hqneg] at h1
        have hneg_eq : negToNormalIio hqneg = s := by
          apply Subtype.ext; apply Subtype.ext
          simp [negToNormalIio, q]
        have hp_eq : (⟨c (q.1, negToNormalIio hqneg),
            (c.apply_mem_interior_iff _).2 (by
              change (-q.2.val) 0 ≠ 0; simp [ne_of_lt hqneg])⟩ :
            (𝓡∂ (k + 1)).interior M) = p := by
          apply Subtype.ext
          change c (b, negToNormalIio hqneg) = p
          rw [hneg_eq, hcp]
        simpa [hp_eq] using h1
      refine Or.inr ⟨q, ⟨mem_univ _, ?_⟩, heq.symm⟩
      change (-(s : EuclideanHalfSpace 1).val) 0 ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)
      simp only [PiLp.neg_apply, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨Sum.inr p, Or.inr ⟨p, hp, rfl⟩, rfl⟩
  · by_cases ht : t.val 0 ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)
    · exact Or.inr ⟨(b, t), ⟨mem_univ _, ht⟩, rfl⟩
    · have hne : t.val 0 ≠ 0 := fun h0 ↦ ht (by rw [h0]; constructor <;> norm_num)
      let q : DoubleCyl k M := (b, t)
      have hqp : q ∈ DoubleCyl.puncturedSet := hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hlt : t.val 0 < -(3 / 4 : ℝ) := by
          by_contra hge
          push Not at hge
          exact ht ⟨hge, by linarith⟩
        have h1 := inl_cylToInt c hqp
        rw [cylToInt_of_neg c hneg] at h1
        refine Or.inl ⟨_, Or.inr ⟨⟨c (b, negToNormalIio hneg), _⟩, ?_, rfl⟩, h1⟩
        rintro ⟨⟨b', s'⟩, ⟨-, hs'⟩, hcc⟩
        have hs'' : (s' : EuclideanHalfSpace 1).val 0 < 1 / 2 := hs'
        have hs_eq := (Prod.mk.inj (c.injective hcc)).2
        have hcoord : (s' : EuclideanHalfSpace 1).val 0 = (-t.val) 0 :=
          congrArg (fun u : normalIioOpens 1 ↦ u.val.val 0) hs_eq
        simp only [PiLp.neg_apply] at hcoord
        linarith
      · have hgt : (3 / 4 : ℝ) < t.val 0 := by
          by_contra hle
          push Not at hle
          exact ht ⟨by linarith, hle⟩
        have h1 := inl_cylToInt c hqp
        rw [cylToInt_of_pos c hpos] at h1
        refine Or.inl ⟨_, Or.inl ⟨⟨c (b, posToNormalIio hpos), _⟩, ?_, rfl⟩, h1⟩
        rintro ⟨⟨b', s'⟩, ⟨-, hs'⟩, hcc⟩
        have hs'' : (s' : EuclideanHalfSpace 1).val 0 < 1 / 2 := hs'
        have hs_eq := (Prod.mk.inj (c.injective hcc)).2
        have hcoord : (s' : EuclideanHalfSpace 1).val 0 = t.val 0 :=
          congrArg (fun u : normalIioOpens 1 ↦ u.val.val 0) hs_eq
        linarith

end Glue

end DoubleSpace

/-! ### Section 2: Doubling a neat smooth embedding -/

section DoubleEmbedding

universe u v

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
  (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
  (cs : SmoothCollar 1 ∞ S) (cw : SmoothCollar 3 ∞ W)
  (hcomp : ∀ (x : ↥((𝓡∂ 2).boundary S)) (t : normalIioOpens 1),
    e (cs (x, t)) = cw (⟨e x, (hb x).2 x.property⟩, t))

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 4) ∞ W] in
include e hb in
/-- Nonemptiness of `∂W` induced by nonemptiness of `∂S` under `e`. -/
theorem nonemptyBoundaryW [Nonempty (↥((𝓡∂ 2).boundary S))] :
    Nonempty (↥((𝓡∂ 4).boundary W)) :=
  let ⟨x⟩ := ‹Nonempty (↥((𝓡∂ 2).boundary S))›
  ⟨⟨e x, (hb x).2 x.property⟩⟩

/-- Restriction of `e` to the interior `S_int → W_int`. -/
def interiorMap (x : (𝓡∂ 2).interior S) : (𝓡∂ 4).interior W :=
  ⟨e x, by
    rw [← ModelWithCorners.compl_boundary]
    intro hbw
    have hbs : (𝓡∂ 2).IsBoundaryPoint (x : S) := (hb x).1 hbw
    have hns : (x : S) ∈ ((𝓡∂ 2).boundary S)ᶜ := by
      rw [ModelWithCorners.compl_boundary]; exact x.property
    exact hns hbs⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem contMDiff_interiorMap : ContMDiff (𝓡 2) (𝓡 4) ∞ (interiorMap e hb) := by
  intro x
  have hval : ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞
      ((Subtype.val : (𝓡∂ 4).interior W → W) ∘ interiorMap e hb) x :=
    e.contMDiff.contMDiffAt.comp x
      ((𝓡∂ 2).contMDiff_subtypeVal_interior (n := ∞) (M := S)).contMDiffAt
  have hcont : ContinuousAt (interiorMap e hb) x :=
    IsInducing.subtypeVal.continuousAt_iff.2 hval.continuousAt
  exact contMDiffAt_of_isLocalDiffeomorphAt_comp
    ((𝓡∂ 4).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := W) (interiorMap e hb x))
    hcont hval

theorem injective_mfderiv_interiorMap (x : (𝓡∂ 2).interior S) :
    Injective (mfderiv (𝓡 2) (𝓡 4) (interiorMap e hb) x) := by
  have hcomp_eq : (Subtype.val : (𝓡∂ 4).interior W → W) ∘ interiorMap e hb =
      e ∘ (Subtype.val : (𝓡∂ 2).interior S → S) := rfl
  have h1 : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (Subtype.val : (𝓡∂ 4).interior W → W)
      (interiorMap e hb x) :=
    ((𝓡∂ 4).contMDiff_subtypeVal_interior (n := ∞) (M := W)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 4) (interiorMap e hb) x :=
    (contMDiff_interiorMap e hb).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 4) e x := e.contMDiff.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).interior S → S) x :=
    ((𝓡∂ 2).contMDiff_subtypeVal_interior (n := ∞) (M := S)).mdifferentiableAt (by simp)
  have heq : (mfderiv (𝓡 4) (𝓡∂ 4) (Subtype.val : (𝓡∂ 4).interior W → W)
      (interiorMap e hb x)).comp (mfderiv (𝓡 2) (𝓡 4) (interiorMap e hb) x) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 4) e x).comp
        (mfderiv (𝓡 2) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).interior S → S) x) := by
    rw [← mfderiv_comp x h1 h2, ← mfderiv_comp x h3 h4, hcomp_eq]
  have hrhs : Injective ((mfderiv (𝓡∂ 2) (𝓡∂ 4) e x).comp
      (mfderiv (𝓡 2) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).interior S → S) x)) := by
    have hinj_e := e.isImmersion.mfderiv_injective (by simp) (x : S)
    have ⟨eS, heS⟩ := ((𝓡∂ 2).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := S) x)
      |>.isInvertible_mfderiv (by simp)
    have hinj_S : Injective (mfderiv (𝓡 2) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).interior S → S) x) := by
      rw [← heS]; exact eS.injective
    exact hinj_e.comp hinj_S
  rw [← heq] at hrhs
  exact Injective.of_comp hrhs

/-- Restriction of `e` to the boundary `∂S → ∂W`. -/
def boundaryMap (x : (𝓡∂ 2).boundary S) : (𝓡∂ 4).boundary W :=
  ⟨e x, (hb x).2 x.property⟩

include cs cw hcomp in
theorem contMDiff_boundaryMap :
    let := isManifold_boundary (n := 1) (k := ∞) S
    let := isManifold_boundary (n := 3) (k := ∞) W
    ContMDiff (𝓡 1) (𝓡 3) ∞ (boundaryMap e hb) := by
  let := isManifold_boundary (n := 1) (k := ∞) S
  let := isManifold_boundary (n := 3) (k := ∞) W
  -- `boundaryMap e hb x = (cw.diffeomorphOpensRange.symm ⟨e (cs (x, 0)), _⟩).1`.
  have hcol : ContMDiff (𝓡 1) (𝓡∂ 4) ∞
      (fun x : (𝓡∂ 2).boundary S ↦ e (cs (x, normalIioOpensZero one_pos))) :=
    e.contMDiff.comp (cs.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hmem : ∀ x : (𝓡∂ 2).boundary S, e (cs (x, normalIioOpensZero one_pos)) ∈ cw.opensRange :=
    fun x ↦ cw.mem_opensRange.2 ⟨(boundaryMap e hb x, normalIioOpensZero one_pos),
      (hcomp x (normalIioOpensZero one_pos)).symm⟩
  have hopen : ContMDiff (𝓡 1) (𝓡∂ 4) ∞
      (fun x : (𝓡∂ 2).boundary S ↦
        (⟨e (cs (x, normalIioOpensZero one_pos)), hmem x⟩ : cw.opensRange)) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff cw.opensRange _).1 hcol
  have hfst : ContMDiff (𝓡 1) (𝓡 3) ∞
      (fun x : (𝓡∂ 2).boundary S ↦
        (cw.diffeomorphOpensRange.symm ⟨e (cs (x, normalIioOpensZero one_pos)), hmem x⟩).1) :=
    contMDiff_fst.comp (cw.diffeomorphOpensRange.symm.contMDiff.comp hopen)
  refine hfst.congr fun x ↦ ?_
  have heq : (⟨e (cs (x, normalIioOpensZero one_pos)), hmem x⟩ : cw.opensRange) =
      cw.diffeomorphOpensRange (boundaryMap e hb x, normalIioOpensZero one_pos) :=
    Subtype.ext (by
      simpa only [SmoothCollar.coe_diffeomorphOpensRange_apply, boundaryMap] using
        hcomp x (normalIioOpensZero one_pos))
  rw [heq, Diffeomorph.symm_apply_apply]

include cs cw hcomp in
theorem injective_mfderiv_boundaryMap (x : (𝓡∂ 2).boundary S) :
    let := isManifold_boundary (n := 1) (k := ∞) S
    let := isManifold_boundary (n := 3) (k := ∞) W
    Injective (mfderiv (𝓡 1) (𝓡 3) (boundaryMap e hb) x) := by
  let := isManifold_boundary (n := 1) (k := ∞) S
  let := isManifold_boundary (n := 3) (k := ∞) W
  have hcomp_eq : (Subtype.val : (𝓡∂ 4).boundary W → W) ∘ boundaryMap e hb =
      e ∘ (Subtype.val : (𝓡∂ 2).boundary S → S) := rfl
  have h1 : MDifferentiableAt (𝓡 3) (𝓡∂ 4) (Subtype.val : (𝓡∂ 4).boundary W → W)
      (boundaryMap e hb x) := cw.contMDiff_subtypeVal_boundary.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 1) (𝓡 3) (boundaryMap e hb) x :=
    (contMDiff_boundaryMap e hb cs cw hcomp).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 4) e x := e.contMDiff.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) x :=
    cs.contMDiff_subtypeVal_boundary.mdifferentiableAt (by simp)
  have heq : (mfderiv (𝓡 3) (𝓡∂ 4) (Subtype.val : (𝓡∂ 4).boundary W → W)
      (boundaryMap e hb x)).comp (mfderiv (𝓡 1) (𝓡 3) (boundaryMap e hb) x) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 4) e x).comp
        (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) x) := by
    rw [← mfderiv_comp x h1 h2, ← mfderiv_comp x h3 h4, hcomp_eq]
  -- `Subtype.val_∂S = cs ∘ (·, 0)` has injective differential since `cs` is a local diffeomorphism.
  have hinj_bS : Injective (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) x) := by
    have hcs_eq : (Subtype.val : (𝓡∂ 2).boundary S → S) =
        cs ∘ fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos) :=
      funext fun b ↦ (cs.apply_zero b).symm
    have hmd_cs : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) cs
        (x, normalIioOpensZero one_pos) := cs.contMDiff.mdifferentiableAt (by simp)
    have hmd_i0 : MDifferentiableAt (𝓡 1) ((𝓡 1).prod (𝓡∂ 1))
        (fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos)) x :=
      ((contMDiff_id (n := ∞)).prodMk (contMDiff_const (n := ∞))).mdifferentiableAt (by simp)
    rw [hcs_eq, mfderiv_comp x hmd_cs hmd_i0]
    have ⟨ecs, hecs⟩ := (cs.isLocalDiffeomorph (x, normalIioOpensZero one_pos)).isInvertible_mfderiv
      (by simp)
    have hinj_cs : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) cs
        (x, normalIioOpensZero one_pos)) := by
      rw [← hecs]; exact ecs.injective
    have hinj_i0 : Injective (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1))
        (fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos)) x) := by
      have hfst : Prod.fst ∘ (fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos)) = id :=
        rfl
      have hmd_fst : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) Prod.fst
          (x, normalIioOpensZero one_pos) := (contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)
      have hcomp_id : (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) Prod.fst
          (x, normalIioOpensZero one_pos)).comp
          (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1))
            (fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos)) x) =
          ContinuousLinearMap.id ℝ _ := by
        rw [← mfderiv_comp x hmd_fst hmd_i0, hfst, mfderiv_id]
      intro u v huv
      have := congrArg (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) Prod.fst
        (x, normalIioOpensZero one_pos)) huv
      have h1' : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) Prod.fst (x, normalIioOpensZero one_pos)
          (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1))
            (fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos)) x u) = u :=
        congrFun (congrArg DFunLike.coe hcomp_id) u
      have h2' : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) Prod.fst (x, normalIioOpensZero one_pos)
          (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1))
            (fun b : (𝓡∂ 2).boundary S ↦ (b, normalIioOpensZero one_pos)) x v) = v :=
        congrFun (congrArg DFunLike.coe hcomp_id) v
      rwa [h1', h2'] at this
    exact hinj_cs.comp hinj_i0
  have hrhs : Injective ((mfderiv (𝓡∂ 2) (𝓡∂ 4) e x).comp
      (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) x)) :=
    (e.isImmersion.mfderiv_injective (by simp) (x : S)).comp hinj_bS
  rw [← heq] at hrhs
  exact Injective.of_comp hrhs

/-- Map on `DoubleCyl` induced by `e` on `∂S` and `id` on `(-1, 1)`. -/
def doubleCylMap (q : DoubleCyl 1 S) : DoubleCyl 3 W :=
  (boundaryMap e hb q.1, q.2)

include cs cw hcomp in
theorem contMDiff_doubleCylMap :
    ContMDiff (𝓡 2) (𝓡 4) ∞ (doubleCylMap e hb) := by
  let := isManifold_boundary (n := 1) (k := ∞) S
  let := isManifold_boundary (n := 3) (k := ∞) W
  have hprod : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
      (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) :=
    (contMDiff_boundaryMap e hb cs cw hcomp).prodMap contMDiff_id
  refine ((DoubleCyl.toProdDiffeomorph.symm.contMDiff.comp hprod).comp
    DoubleCyl.toProdDiffeomorph.contMDiff).congr fun q ↦ ?_
  change doubleCylMap e hb q = DoubleCyl.toProdDiffeomorph.symm
    (Prod.map (boundaryMap e hb) id (DoubleCyl.toProdDiffeomorph q))
  rw [DoubleCyl.coe_toProdDiffeomorph_apply, DoubleCyl.coe_toProdDiffeomorph_symm_apply]
  rfl

include cs cw hcomp in
theorem injective_mfderiv_doubleCylMap (q : DoubleCyl 1 S) :
    Injective (mfderiv (𝓡 2) (𝓡 4) (doubleCylMap e hb) q) := by
  let := isManifold_boundary (n := 1) (k := ∞) S
  let := isManifold_boundary (n := 3) (k := ∞) W
  have hprod : DoubleCyl.toProdDiffeomorph ∘ doubleCylMap e hb ∘ DoubleCyl.toProdDiffeomorph.symm =
      Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval) := by
    funext ⟨b, t⟩
    change DoubleCyl.toProdDiffeomorph
        (doubleCylMap e hb (DoubleCyl.toProdDiffeomorph.symm (b, t))) =
      (boundaryMap e hb b, t)
    rw [DoubleCyl.coe_toProdDiffeomorph_symm_apply, DoubleCyl.coe_toProdDiffeomorph_apply]
    rfl
  let q' : ↥((𝓡∂ 2).boundary S) × doubleInterval := DoubleCyl.toProdDiffeomorph q
  have h1 : MDifferentiableAt (𝓡 4) ((𝓡 3).prod (𝓡 1)) DoubleCyl.toProdDiffeomorph
      (doubleCylMap e hb (DoubleCyl.toProdDiffeomorph.symm q')) :=
    DoubleCyl.toProdDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 4) (doubleCylMap e hb)
      (DoubleCyl.toProdDiffeomorph.symm q') :=
    (contMDiff_doubleCylMap e hb cs cw hcomp).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) DoubleCyl.toProdDiffeomorph.symm q' :=
    DoubleCyl.toProdDiffeomorph.symm.contMDiff.mdifferentiableAt (by simp)
  have hcomp_mf : mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
      (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) q' =
      (mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) DoubleCyl.toProdDiffeomorph
        (doubleCylMap e hb (DoubleCyl.toProdDiffeomorph.symm q'))).comp
        ((mfderiv (𝓡 2) (𝓡 4) (doubleCylMap e hb) (DoubleCyl.toProdDiffeomorph.symm q')).comp
          (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) DoubleCyl.toProdDiffeomorph.symm q')) := by
    rw [← hprod, mfderiv_comp q' h1 (h2.comp q' h3), mfderiv_comp q' h2 h3]
    rfl
  have hinj_prod : Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
      (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) q') := by
    rw [mfderiv_prodMap
      ((contMDiff_boundaryMap e hb cs cw hcomp).mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ huv
    have hfst : mfderiv (𝓡 1) (𝓡 3) (boundaryMap e hb) q'.1 u₁ =
        mfderiv (𝓡 1) (𝓡 3) (boundaryMap e hb) q'.1 v₁ := congrArg Prod.fst huv
    have hsnd : u₂ = v₂ := congrArg Prod.snd huv
    exact Prod.ext (injective_mfderiv_boundaryMap e hb cs cw hcomp q'.1 hfst) hsnd
  rw [hcomp_mf] at hinj_prod
  have hqeq : DoubleCyl.toProdDiffeomorph.symm q' = q :=
    DoubleCyl.toProdDiffeomorph.symm_apply_apply q
  have hinv3 := (DoubleCyl.toProdDiffeomorph.symm.isLocalDiffeomorph q').isInvertible_mfderiv
    (by simp)
  have hinj_mid : Injective (mfderiv (𝓡 2) (𝓡 4) (doubleCylMap e hb)
      (DoubleCyl.toProdDiffeomorph.symm q')) :=
    injective_of_comp_isInvertible (Injective.of_comp hinj_prod) hinv3
  rwa [hqeq] at hinj_mid

section WithNonemptyBoundary

variable [Nonempty (↥((𝓡∂ 2).boundary S))]

/-- The doubled map `SmoothDouble cs → SmoothDouble cw`. -/
def doubleMapFun :
    letI := nonemptyBoundaryW e hb
    SmoothDouble cs → SmoothDouble cw :=
  letI := nonemptyBoundaryW e hb
  Quotient.lift
    (Sum.elim
      (fun a : DoubleInt 1 S ↦ OpenGlue.inl (doubleGlueMap cw)
        (Sum.map (interiorMap e hb) (interiorMap e hb) a))
      (fun q : DoubleCyl 1 S ↦ OpenGlue.inr (doubleGlueMap cw) (doubleCylMap e hb q)))
    (by
      have hcomm_cyl : ∀ q ∈ DoubleCyl.puncturedSet,
          Sum.map (interiorMap e hb) (interiorMap e hb) (cylToInt cs q) =
            cylToInt cw (doubleCylMap e hb q) := by
        intro q hq
        rcases lt_or_gt_of_ne hq with hneg | hpos
        · have hneg' : (doubleCylMap e hb q).2.val 0 < 0 := hneg
          rw [cylToInt_of_neg cs hneg, cylToInt_of_neg cw hneg', Sum.map_inr]
          congr 1; apply Subtype.ext
          exact hcomp q.1 (negToNormalIio hneg)
        · have hpos' : 0 < (doubleCylMap e hb q).2.val 0 := hpos
          rw [cylToInt_of_pos cs hpos, cylToInt_of_pos cw hpos', Sum.map_inl]
          congr 1; apply Subtype.ext
          exact hcomp q.1 (posToNormalIio hpos)
      rintro (a | q) (a' | q') h
      · change a = a' at h; subst h; rfl
      · change (a, q') ∈ OpenGlue.graph (doubleGlueMap cs) at h
        rw [mem_doubleGlue_graph_iff] at h
        obtain ⟨hq', rfl⟩ := h
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hcomm_cyl q' hq']
        exact inl_cylToInt cw hq'
      · change (a', q) ∈ OpenGlue.graph (doubleGlueMap cs) at h
        rw [mem_doubleGlue_graph_iff] at h
        obtain ⟨hq, rfl⟩ := h
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hcomm_cyl q hq]
        exact (inl_cylToInt cw hq).symm
      · change q = q' at h; subst h; rfl)

@[simp]
theorem doubleMapFun_inl (a : DoubleInt 1 S) :
    letI := nonemptyBoundaryW e hb
    doubleMapFun e hb cs cw hcomp (OpenGlue.inl (doubleGlueMap cs) a) =
      OpenGlue.inl (doubleGlueMap cw) (Sum.map (interiorMap e hb) (interiorMap e hb) a) := rfl

@[simp]
theorem doubleMapFun_inr (q : DoubleCyl 1 S) :
    letI := nonemptyBoundaryW e hb
    doubleMapFun e hb cs cw hcomp (OpenGlue.inr (doubleGlueMap cs) q) =
      OpenGlue.inr (doubleGlueMap cw) (doubleCylMap e hb q) := rfl

theorem doubleMapFun_comp_doubleEmbed (x : S) :
    letI := nonemptyBoundaryW e hb
    doubleMapFun e hb cs cw hcomp (doubleEmbed cs x) = doubleEmbed cw (e x) := by
  let := nonemptyBoundaryW e hb
  by_cases hx : x ∈ (𝓡∂ 2).interior S
  · have hex : e x ∈ (𝓡∂ 4).interior W := (interiorMap e hb ⟨x, hx⟩).property
    rw [doubleEmbed_of_interior cs hx, doubleMapFun_inl, doubleEmbed_of_interior cw hex]
    rfl
  · have hxb : x ∈ (𝓡∂ 2).boundary S := by rwa [← ModelWithCorners.compl_interior]
    have hexb : e x ∈ (𝓡∂ 4).boundary W := (hb x).2 hxb
    rw [doubleEmbed_of_boundary cs hxb, doubleEmbed_of_boundary cw hexb]
    rfl

theorem doubleMapFun_comp_doubleSwap (z : SmoothDouble cs) :
    letI := nonemptyBoundaryW e hb
    doubleMapFun e hb cs cw hcomp (doubleSwapFun cs z) =
      doubleSwapFun cw (doubleMapFun e hb cs cw hcomp z) := by
  let := nonemptyBoundaryW e hb
  obtain ⟨(x | x) | ⟨b, t⟩, rfl⟩ := OpenGlue.mk_surjective z <;> rfl

theorem doubleMapFun_injective :
    letI := nonemptyBoundaryW e hb
    Injective (doubleMapFun e hb cs cw hcomp) := by
  let := nonemptyBoundaryW e hb
  intro z₁ z₂ heq
  obtain ⟨a₁ | q₁, rfl⟩ := OpenGlue.mk_surjective z₁ <;>
  obtain ⟨a₂ | q₂, rfl⟩ := OpenGlue.mk_surjective z₂
  · have h := OpenGlue.inl_injective heq
    rcases a₁ with x₁ | x₁ <;> rcases a₂ with x₂ | x₂
    · exact congrArg (fun x ↦ OpenGlue.inl (doubleGlueMap cs) (Sum.inl x))
        (Subtype.ext (e.isEmbedding.injective (congrArg Subtype.val (Sum.inl.inj h))))
    · cases h
    · cases h
    · exact congrArg (fun x ↦ OpenGlue.inl (doubleGlueMap cs) (Sum.inr x))
        (Subtype.ext (e.isEmbedding.injective (congrArg Subtype.val (Sum.inr.inj h))))
  · have hg := (mem_doubleGlue_graph_iff cw).1 (OpenGlue.inl_eq_inr_iff.1 heq)
    obtain ⟨hq₂p, hcyl⟩ := hg
    have h1 := inl_cylToInt cs hq₂p
    change OpenGlue.inl (doubleGlueMap cs) a₁ = OpenGlue.inr (doubleGlueMap cs) q₂
    rw [← h1]
    congr 1
    rcases lt_or_gt_of_ne hq₂p with hneg | hpos
    · rw [cylToInt_of_neg cw hneg] at hcyl
      rw [cylToInt_of_neg cs hneg]
      rcases a₁ with x₁ | x₁
      · cases hcyl
      · congr 1; apply Subtype.ext
        have hval := congrArg Subtype.val (Sum.inr.inj hcyl)
        have hcw := hcomp q₂.1 (negToNormalIio hneg)
        exact e.isEmbedding.injective (hval.symm.trans hcw.symm)
    · rw [cylToInt_of_pos cw hpos] at hcyl
      rw [cylToInt_of_pos cs hpos]
      rcases a₁ with x₁ | x₁
      · congr 1; apply Subtype.ext
        have hval := congrArg Subtype.val (Sum.inl.inj hcyl)
        have hcw := hcomp q₂.1 (posToNormalIio hpos)
        exact e.isEmbedding.injective (hval.symm.trans hcw.symm)
      · cases hcyl
  · have hg := (mem_doubleGlue_graph_iff cw).1 (OpenGlue.inl_eq_inr_iff.1 heq.symm)
    obtain ⟨hq₁p, hcyl⟩ := hg
    have h1 := inl_cylToInt cs hq₁p
    change OpenGlue.inr (doubleGlueMap cs) q₁ = OpenGlue.inl (doubleGlueMap cs) a₂
    rw [← h1]
    congr 1
    rcases lt_or_gt_of_ne hq₁p with hneg | hpos
    · rw [cylToInt_of_neg cw hneg] at hcyl
      rw [cylToInt_of_neg cs hneg]
      rcases a₂ with x₂ | x₂
      · cases hcyl
      · congr 1; apply Subtype.ext
        have hval := congrArg Subtype.val (Sum.inr.inj hcyl)
        have hcw := hcomp q₁.1 (negToNormalIio hneg)
        exact e.isEmbedding.injective (hcw.trans hval)
    · rw [cylToInt_of_pos cw hpos] at hcyl
      rw [cylToInt_of_pos cs hpos]
      rcases a₂ with x₂ | x₂
      · congr 1; apply Subtype.ext
        have hval := congrArg Subtype.val (Sum.inl.inj hcyl)
        have hcw := hcomp q₁.1 (posToNormalIio hpos)
        exact e.isEmbedding.injective (hcw.trans hval)
      · cases hcyl
  · have h := OpenGlue.inr_injective heq
    have hb_eq : q₁.1 = q₂.1 :=
      Subtype.ext (e.isEmbedding.injective (congrArg Subtype.val (Prod.mk.inj h).1))
    have ht_eq : q₁.2 = q₂.2 := (Prod.mk.inj h).2
    exact congrArg (OpenGlue.inr (doubleGlueMap cs)) (Prod.ext hb_eq ht_eq)

theorem contMDiff_doubleMapFun :
    letI := nonemptyBoundaryW e hb
    ContMDiff (𝓡 2) (𝓡 4) ∞ (doubleMapFun e hb cs cw hcomp) := by
  let := nonemptyBoundaryW e hb
  intro z
  obtain ⟨a | q, rfl⟩ := OpenGlue.mk_surjective z
  · have hsum : ContMDiff (𝓡 2) (𝓡 4) ∞
        (Sum.map (interiorMap e hb) (interiorMap e hb)) :=
      (ContMDiff.inl.comp (contMDiff_interiorMap e hb)).sumElim
        (ContMDiff.inr.comp (contMDiff_interiorMap e hb))
    have hcomp_s : ContMDiffAt (𝓡 2) (𝓡 4) ∞
        (doubleMapFun e hb cs cw hcomp ∘ OpenGlue.inl (doubleGlueMap cs)) a :=
      ((isLocalDiffeomorph_doubleInl cw).contMDiff.comp hsum).contMDiffAt
    exact ((isLocalDiffeomorph_doubleInl cs a).contMDiffAt_comp_iff le_rfl).1 hcomp_s
  · have hcomp_s : ContMDiffAt (𝓡 2) (𝓡 4) ∞
        (doubleMapFun e hb cs cw hcomp ∘ OpenGlue.inr (doubleGlueMap cs)) q :=
      ((isLocalDiffeomorph_doubleInr cw).contMDiff.comp
        (contMDiff_doubleCylMap e hb cs cw hcomp)).contMDiffAt
    exact ((isLocalDiffeomorph_doubleInr cs q).contMDiffAt_comp_iff le_rfl).1 hcomp_s

theorem injective_mfderiv_doubleMapFun :
    letI := nonemptyBoundaryW e hb
    ∀ z : SmoothDouble cs, Injective (mfderiv (𝓡 2) (𝓡 4) (doubleMapFun e hb cs cw hcomp) z) := by
  let := nonemptyBoundaryW e hb
  intro z
  obtain ⟨a | q, rfl⟩ := OpenGlue.mk_surjective z
  · have hsum_inj : Injective (mfderiv (𝓡 2) (𝓡 4)
        (Sum.map (interiorMap e hb) (interiorMap e hb)) a) := by
      rcases a with x | x
      · have hcomp_eq : Sum.map (interiorMap e hb) (interiorMap e hb) ∘
            (Sum.inl : (𝓡∂ 2).interior S → DoubleInt 1 S) =
            (Sum.inl : (𝓡∂ 4).interior W → DoubleInt 3 W) ∘ interiorMap e hb := rfl
        have hmd_map : MDifferentiableAt (𝓡 2) (𝓡 4)
            (Sum.map (interiorMap e hb) (interiorMap e hb)) (Sum.inl x) :=
          ((ContMDiff.inl.comp (contMDiff_interiorMap e hb)).sumElim
            (ContMDiff.inr.comp (contMDiff_interiorMap e hb))).mdifferentiableAt (by simp)
        have hmd_inlS : MDifferentiableAt (𝓡 2) (𝓡 2)
            (Sum.inl : (𝓡∂ 2).interior S → DoubleInt 1 S) x :=
          (ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)
        have hmd_inlW : MDifferentiableAt (𝓡 4) (𝓡 4)
            (Sum.inl : (𝓡∂ 4).interior W → DoubleInt 3 W) (interiorMap e hb x) :=
          (ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)
        have hmd_int : MDifferentiableAt (𝓡 2) (𝓡 4) (interiorMap e hb) x :=
          (contMDiff_interiorMap e hb).mdifferentiableAt (by simp)
        have heq : (mfderiv (𝓡 2) (𝓡 4) (Sum.map (interiorMap e hb) (interiorMap e hb))
            (Sum.inl x)).comp (mfderiv (𝓡 2) (𝓡 2)
              (Sum.inl : (𝓡∂ 2).interior S → DoubleInt 1 S) x) =
            (mfderiv (𝓡 4) (𝓡 4) (Sum.inl : (𝓡∂ 4).interior W → DoubleInt 3 W)
              (interiorMap e hb x)).comp (mfderiv (𝓡 2) (𝓡 4) (interiorMap e hb) x) := by
          rw [← mfderiv_comp x hmd_map hmd_inlS, ← mfderiv_comp x hmd_inlW hmd_int, hcomp_eq]
        have hinvS := (TauCeti.isLocalDiffeomorph_sumInl (I := 𝓡 2)
          (M := (𝓡∂ 2).interior S) (M' := (𝓡∂ 2).interior S) (n := ∞) x)
          |>.isInvertible_mfderiv (by simp)
        have ⟨eW, heW⟩ := (TauCeti.isLocalDiffeomorph_sumInl (I := 𝓡 4)
          (M := (𝓡∂ 4).interior W) (M' := (𝓡∂ 4).interior W) (n := ∞)
          (interiorMap e hb x)).isInvertible_mfderiv (by simp)
        have hinj_rhs : Injective ((mfderiv (𝓡 4) (𝓡 4)
            (Sum.inl : (𝓡∂ 4).interior W → DoubleInt 3 W) (interiorMap e hb x)).comp
            (mfderiv (𝓡 2) (𝓡 4) (interiorMap e hb) x)) := by
          rw [← heW]
          exact eW.injective.comp (injective_mfderiv_interiorMap e hb x)
        exact injective_of_comp_isInvertible (heq.symm ▸ hinj_rhs) hinvS
      · have hcomp_eq : Sum.map (interiorMap e hb) (interiorMap e hb) ∘
            (Sum.inr : (𝓡∂ 2).interior S → DoubleInt 1 S) =
            (Sum.inr : (𝓡∂ 4).interior W → DoubleInt 3 W) ∘ interiorMap e hb := rfl
        have hmd_map : MDifferentiableAt (𝓡 2) (𝓡 4)
            (Sum.map (interiorMap e hb) (interiorMap e hb)) (Sum.inr x) :=
          ((ContMDiff.inl.comp (contMDiff_interiorMap e hb)).sumElim
            (ContMDiff.inr.comp (contMDiff_interiorMap e hb))).mdifferentiableAt (by simp)
        have hmd_inrS : MDifferentiableAt (𝓡 2) (𝓡 2)
            (Sum.inr : (𝓡∂ 2).interior S → DoubleInt 1 S) x :=
          (ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)
        have hmd_inrW : MDifferentiableAt (𝓡 4) (𝓡 4)
            (Sum.inr : (𝓡∂ 4).interior W → DoubleInt 3 W) (interiorMap e hb x) :=
          (ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)
        have hmd_int : MDifferentiableAt (𝓡 2) (𝓡 4) (interiorMap e hb) x :=
          (contMDiff_interiorMap e hb).mdifferentiableAt (by simp)
        have heq : (mfderiv (𝓡 2) (𝓡 4) (Sum.map (interiorMap e hb) (interiorMap e hb))
            (Sum.inr x)).comp (mfderiv (𝓡 2) (𝓡 2)
              (Sum.inr : (𝓡∂ 2).interior S → DoubleInt 1 S) x) =
            (mfderiv (𝓡 4) (𝓡 4) (Sum.inr : (𝓡∂ 4).interior W → DoubleInt 3 W)
              (interiorMap e hb x)).comp (mfderiv (𝓡 2) (𝓡 4) (interiorMap e hb) x) := by
          rw [← mfderiv_comp x hmd_map hmd_inrS, ← mfderiv_comp x hmd_inrW hmd_int, hcomp_eq]
        have hinvS := (TauCeti.isLocalDiffeomorph_sumInr (I := 𝓡 2)
          (M := (𝓡∂ 2).interior S) (M' := (𝓡∂ 2).interior S) (n := ∞) x)
          |>.isInvertible_mfderiv (by simp)
        have ⟨eW, heW⟩ := (TauCeti.isLocalDiffeomorph_sumInr (I := 𝓡 4)
          (M := (𝓡∂ 4).interior W) (M' := (𝓡∂ 4).interior W) (n := ∞)
          (interiorMap e hb x)).isInvertible_mfderiv (by simp)
        have hinj_rhs : Injective ((mfderiv (𝓡 4) (𝓡 4)
            (Sum.inr : (𝓡∂ 4).interior W → DoubleInt 3 W) (interiorMap e hb x)).comp
            (mfderiv (𝓡 2) (𝓡 4) (interiorMap e hb) x)) := by
          rw [← heW]
          exact eW.injective.comp (injective_mfderiv_interiorMap e hb x)
        exact injective_of_comp_isInvertible (heq.symm ▸ hinj_rhs) hinvS
    have hcomp_eq : doubleMapFun e hb cs cw hcomp ∘ OpenGlue.inl (doubleGlueMap cs) =
        OpenGlue.inl (doubleGlueMap cw) ∘ Sum.map (interiorMap e hb) (interiorMap e hb) := rfl
    have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 4) (doubleMapFun e hb cs cw hcomp)
        (OpenGlue.inl (doubleGlueMap cs) a) :=
      (contMDiff_doubleMapFun e hb cs cw hcomp).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) (OpenGlue.inl (doubleGlueMap cs)) a :=
      (isLocalDiffeomorph_doubleInl cs).contMDiff.mdifferentiableAt (by simp)
    have hmd3 : MDifferentiableAt (𝓡 4) (𝓡 4) (OpenGlue.inl (doubleGlueMap cw))
        (Sum.map (interiorMap e hb) (interiorMap e hb) a) :=
      (isLocalDiffeomorph_doubleInl cw).contMDiff.mdifferentiableAt (by simp)
    have hmd4 : MDifferentiableAt (𝓡 2) (𝓡 4)
        (Sum.map (interiorMap e hb) (interiorMap e hb)) a :=
      ((ContMDiff.inl.comp (contMDiff_interiorMap e hb)).sumElim
        (ContMDiff.inr.comp (contMDiff_interiorMap e hb))).mdifferentiableAt (by simp)
    have heq : (mfderiv (𝓡 2) (𝓡 4) (doubleMapFun e hb cs cw hcomp)
        (OpenGlue.inl (doubleGlueMap cs) a)).comp
        (mfderiv (𝓡 2) (𝓡 2) (OpenGlue.inl (doubleGlueMap cs)) a) =
        (mfderiv (𝓡 4) (𝓡 4) (OpenGlue.inl (doubleGlueMap cw))
          (Sum.map (interiorMap e hb) (interiorMap e hb) a)).comp
        (mfderiv (𝓡 2) (𝓡 4) (Sum.map (interiorMap e hb) (interiorMap e hb)) a) := by
      rw [← mfderiv_comp a hmd1 hmd2, ← mfderiv_comp a hmd3 hmd4, hcomp_eq]
    have hinvS := (isLocalDiffeomorph_doubleInl cs a).isInvertible_mfderiv (by simp)
    have ⟨eW, heW⟩ := (isLocalDiffeomorph_doubleInl cw
      (Sum.map (interiorMap e hb) (interiorMap e hb) a)).isInvertible_mfderiv (by simp)
    have hinj_rhs : Injective ((mfderiv (𝓡 4) (𝓡 4) (OpenGlue.inl (doubleGlueMap cw))
        (Sum.map (interiorMap e hb) (interiorMap e hb) a)).comp
        (mfderiv (𝓡 2) (𝓡 4) (Sum.map (interiorMap e hb) (interiorMap e hb)) a)) := by
      rw [← heW]; exact eW.injective.comp hsum_inj
    exact injective_of_comp_isInvertible (heq.symm ▸ hinj_rhs) hinvS
  · have hcomp_eq : doubleMapFun e hb cs cw hcomp ∘ OpenGlue.inr (doubleGlueMap cs) =
        OpenGlue.inr (doubleGlueMap cw) ∘ doubleCylMap e hb := rfl
    have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 4) (doubleMapFun e hb cs cw hcomp)
        (OpenGlue.inr (doubleGlueMap cs) q) :=
      (contMDiff_doubleMapFun e hb cs cw hcomp).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) (OpenGlue.inr (doubleGlueMap cs)) q :=
      (isLocalDiffeomorph_doubleInr cs).contMDiff.mdifferentiableAt (by simp)
    have hmd3 : MDifferentiableAt (𝓡 4) (𝓡 4) (OpenGlue.inr (doubleGlueMap cw))
        (doubleCylMap e hb q) :=
      (isLocalDiffeomorph_doubleInr cw).contMDiff.mdifferentiableAt (by simp)
    have hmd4 : MDifferentiableAt (𝓡 2) (𝓡 4) (doubleCylMap e hb) q :=
      (contMDiff_doubleCylMap e hb cs cw hcomp).mdifferentiableAt (by simp)
    have heq : (mfderiv (𝓡 2) (𝓡 4) (doubleMapFun e hb cs cw hcomp)
        (OpenGlue.inr (doubleGlueMap cs) q)).comp
        (mfderiv (𝓡 2) (𝓡 2) (OpenGlue.inr (doubleGlueMap cs)) q) =
        (mfderiv (𝓡 4) (𝓡 4) (OpenGlue.inr (doubleGlueMap cw)) (doubleCylMap e hb q)).comp
        (mfderiv (𝓡 2) (𝓡 4) (doubleCylMap e hb) q) := by
      rw [← mfderiv_comp q hmd1 hmd2, ← mfderiv_comp q hmd3 hmd4, hcomp_eq]
    have hinvS := (isLocalDiffeomorph_doubleInr cs q).isInvertible_mfderiv (by simp)
    have ⟨eW, heW⟩ := (isLocalDiffeomorph_doubleInr cw (doubleCylMap e hb q)).isInvertible_mfderiv
      (by simp)
    have hinj_rhs : Injective ((mfderiv (𝓡 4) (𝓡 4) (OpenGlue.inr (doubleGlueMap cw))
        (doubleCylMap e hb q)).comp (mfderiv (𝓡 2) (𝓡 4) (doubleCylMap e hb) q)) := by
      rw [← heW]; exact eW.injective.comp (injective_mfderiv_doubleCylMap e hb cs cw hcomp q)
    exact injective_of_comp_isInvertible (heq.symm ▸ hinj_rhs) hinvS

/-- The doubled neat surface embedding as a bundled `SmoothEmbedding` between boundaryless
manifolds. -/
def doubleSmoothEmbedding [CompactSpace S] [T2Space W] :
    letI := nonemptyBoundaryW e hb
    SmoothEmbedding (𝓡 2) (𝓡 4) ∞ (SmoothDouble cs) (SmoothDouble cw) :=
  letI := nonemptyBoundaryW e hb
  { toContMDiffMap := ⟨doubleMapFun e hb cs cw hcomp, contMDiff_doubleMapFun e hb cs cw hcomp⟩
    isSmoothEmbedding_toFun :=
      ⟨(contMDiff_doubleMapFun e hb cs cw hcomp).isImmersion_of_injective_mfderiv (by simp)
          (injective_mfderiv_doubleMapFun e hb cs cw hcomp),
        ((contMDiff_doubleMapFun e hb cs cw hcomp).continuous.isClosedEmbedding
          (doubleMapFun_injective e hb cs cw hcomp)).isEmbedding⟩ }

end WithNonemptyBoundary

end DoubleEmbedding

/-! ### Section 3: `ℤˣ`-equivariant tubular neighbourhood and half-space preservation -/

section EquivariantTube

universe u v

/-- A smooth involution defines a `MulAction ℤˣ` on `SmoothDouble c`. -/
@[instance_reducible]
def doubleMulAction {k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
    (c : SmoothCollar k ∞ M) [Nonempty (↥((𝓡∂ (k + 1)).boundary M))] :
    MulAction ℤˣ (SmoothDouble c) where
  smul u z := if u = 1 then z else doubleSwapFun c z
  one_smul z := by
    change (if (1 : ℤˣ) = 1 then z else doubleSwapFun c z) = z
    simp
  mul_smul u v z := by
    change (if u * v = 1 then z else doubleSwapFun c z) =
      if u = 1 then (if v = 1 then z else doubleSwapFun c z)
      else doubleSwapFun c (if v = 1 then z else doubleSwapFun c z)
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · simpa using (doubleSwapFun_involutive c z).symm

/-- The `ℤˣ`-action on `SmoothDouble c` is smooth in the manifold variable. -/
theorem doubleContMDiffConstSMul {k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
    (c : SmoothCollar k ∞ M) [Nonempty (↥((𝓡∂ (k + 1)).boundary M))] :
    letI := doubleMulAction c
    ContMDiffConstSMul (𝓡 (k + 1)) ∞ ℤˣ (SmoothDouble c) :=
  letI := doubleMulAction c
  ⟨fun u ↦ by
    change ContMDiff (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (fun z : SmoothDouble c ↦
      if u = 1 then z else doubleSwapFun c z)
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [↓reduceIte]
      exact contMDiff_id (I := 𝓡 (k + 1)) (n := ∞) (M := SmoothDouble c)
    · simpa using contMDiff_doubleSwapFun c⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]
  (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
  (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
  (cs : SmoothCollar 1 ∞ S) (cw : SmoothCollar 3 ∞ W)
  (hcomp : ∀ (x : ↥((𝓡∂ 2).boundary S)) (t : normalIioOpens 1),
    e (cs (x, t)) = cw (⟨e x, (hb x).2 x.property⟩, t))
  [Nonempty (↥((𝓡∂ 2).boundary S))]

private lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

omit [T2Space S] [SecondCountableTopology W] in
/-- Along the boundary `∂S × {0}`, the involution `doubleSwap` acts trivially on the intrinsic
normal fibres of `doubleSmoothEmbedding`: its differential negates only the collar normal
direction, which is tangent to `SmoothDouble cs`. -/
private theorem normalBundleMap_doubleSwap_fix_on_boundary (b : (𝓡∂ 2).boundary S) :
    letI := nonemptyBoundaryW e hb
    let ê := doubleSmoothEmbedding e hb cs cw hcomp
    let z : SmoothDouble cs :=
      OpenGlue.inr (doubleGlueMap cs) ((b, doubleIntervalZero) : DoubleCyl 1 S)
    ∀ (ξ : ê.isImmersion.NormalSpace z infty_ne_zero),
      ê.normalBundleMap (K := EuclideanSpace ℝ (Fin 2)) (K' := EuclideanSpace ℝ (Fin 2))
        ê infty_ne_zero infty_ne_zero (u := doubleSwapFun cs) (v := doubleSwapFun cw)
        (funext fun w ↦ (doubleMapFun_comp_doubleSwap e hb cs cw hcomp w).symm)
        ⟨z, ξ⟩ = ⟨z, ξ⟩ := by
  intro ê z ξ
  have := nonemptyBoundaryW e hb
  let := isManifold_boundary (n := 1) (k := ∞) S
  let := isManifold_boundary (n := 3) (k := ∞) W
  let qS : ↥((𝓡∂ 2).boundary S) × doubleInterval := (b, doubleIntervalZero)
  let qW : ↥((𝓡∂ 4).boundary W) × doubleInterval := (boundaryMap e hb b, doubleIntervalZero)
  have hz_eq : OpenGlue.inr (doubleGlueMap cs) (DoubleCyl.toProdDiffeomorph.symm qS) = z := by
    rw [DoubleCyl.coe_toProdDiffeomorph_symm_apply]
  have hswap_z : doubleSwapFun cs z = z := (doubleSwap_eq_self_iff cs).2 ⟨b, rfl⟩
  have hswap_ez : doubleSwapFun cw (ê z) = ê z := by
    change doubleSwapFun cw (doubleMapFun e hb cs cw hcomp z) = doubleMapFun e hb cs cw hcomp z
    rw [← doubleMapFun_comp_doubleSwap e hb cs cw hcomp, hswap_z]
  let σS : (↥((𝓡∂ 2).boundary S) × doubleInterval) → SmoothDouble cs :=
    OpenGlue.inr (doubleGlueMap cs) ∘ DoubleCyl.toProdDiffeomorph.symm
  let σW : (↥((𝓡∂ 4).boundary W) × doubleInterval) → SmoothDouble cw :=
    OpenGlue.inr (doubleGlueMap cw) ∘ DoubleCyl.toProdDiffeomorph.symm
  have hσS_qS : σS qS = z := hz_eq
  have hσW_qW : σW qW = ê z := by
    let pS : DoubleCyl 1 S := (b, doubleIntervalZero)
    have hpS : z = OpenGlue.inr (doubleGlueMap cs) pS := rfl
    change OpenGlue.inr (doubleGlueMap cw) (DoubleCyl.toProdDiffeomorph.symm qW) =
      doubleMapFun e hb cs cw hcomp z
    rw [hpS, doubleMapFun_inr, DoubleCyl.coe_toProdDiffeomorph_symm_apply]
    rfl
  have hld_σW : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ σW qW :=
    IsLocalDiffeomorphAt.comp
      (hf := DoubleCyl.toProdDiffeomorph.symm.isLocalDiffeomorph qW)
      (hg := isLocalDiffeomorph_doubleInr cw _)
  have hmd_σS : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) σS qS :=
    ((isLocalDiffeomorph_doubleInr cs).contMDiff.comp
      DoubleCyl.toProdDiffeomorph.symm.contMDiff).mdifferentiableAt infty_ne_zero
  have hmd_σW : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW :=
    hld_σW.contMDiffAt.mdifferentiableAt infty_ne_zero
  have hmd_swapW : MDifferentiableAt (𝓡 4) (𝓡 4) (doubleSwapFun cw) (σW qW) :=
    (contMDiff_doubleSwapFun cw).mdifferentiableAt infty_ne_zero
  have hmd_ê : MDifferentiableAt (𝓡 2) (𝓡 4) ê (σS qS) :=
    ê.contMDiff.mdifferentiableAt infty_ne_zero
  have hswap_σW : doubleSwapFun cw ∘ σW =
      σW ∘ Prod.map (id : ↥((𝓡∂ 4).boundary W) → _) doubleIntervalNeg := by
    funext ⟨b', t'⟩
    dsimp only [Function.comp_apply, σW, Prod.map]
    rw [doubleSwapFun_inr]
    congr 1
    rw [DoubleCyl.coe_toProdDiffeomorph_symm_apply, DoubleCyl.coe_toProdDiffeomorph_symm_apply]
    rfl
  have hê_σS : ê ∘ σS =
      σW ∘ Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval) := by
    funext ⟨b', t'⟩
    change doubleMapFun e hb cs cw hcomp
        (OpenGlue.inr (doubleGlueMap cs) (DoubleCyl.toProdDiffeomorph.symm (b', t'))) =
      OpenGlue.inr (doubleGlueMap cw) (DoubleCyl.toProdDiffeomorph.symm (boundaryMap e hb b', t'))
    rw [doubleMapFun_inr]
    congr 1
    rw [DoubleCyl.coe_toProdDiffeomorph_symm_apply, DoubleCyl.coe_toProdDiffeomorph_symm_apply]
    rfl
  have hneg0 : doubleIntervalNeg doubleIntervalZero = doubleIntervalZero := by
    apply Subtype.ext; simp
  have hneg_mf : ∀ v : TangentSpace (𝓡 1) doubleIntervalZero,
      tangentSpaceCast (𝓡 1) (doubleIntervalNeg doubleIntervalZero) doubleIntervalZero
        (mfderiv (𝓡 1) (𝓡 1) doubleIntervalNeg doubleIntervalZero v) = -v := by
    intro v
    have hval_comp : (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1)) ∘ doubleIntervalNeg =
        Neg.neg ∘ (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1)) := by
      funext t; rfl
    have h1 : MDifferentiableAt (𝓡 1) (𝓡 1)
        (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
        (doubleIntervalNeg doubleIntervalZero) :=
      (contMDiff_subtypeVal (I := 𝓡 1) (n := ∞)).mdifferentiableAt infty_ne_zero
    have h2 : MDifferentiableAt (𝓡 1) (𝓡 1) doubleIntervalNeg doubleIntervalZero :=
      contMDiff_doubleIntervalNeg.mdifferentiableAt infty_ne_zero
    have h3 : MDifferentiableAt (𝓡 1) (𝓡 1) (Neg.neg : EuclideanSpace ℝ (Fin 1) → _)
        (doubleIntervalZero : EuclideanSpace ℝ (Fin 1)) :=
      (contMDiff_id (I := 𝓡 1) (n := ∞)).neg.mdifferentiableAt infty_ne_zero
    have h4 : MDifferentiableAt (𝓡 1) (𝓡 1)
        (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
        doubleIntervalZero :=
      (contMDiff_subtypeVal (I := 𝓡 1) (n := ∞)).mdifferentiableAt infty_ne_zero
    have hneg_id : ∀ x : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡 1) (𝓡 1) (Neg.neg : EuclideanSpace ℝ (Fin 1) → _)
          (doubleIntervalZero : EuclideanSpace ℝ (Fin 1)) x = -x := by
      intro x
      have hhas : HasMFDerivAt (𝓡 1) (𝓡 1) (Neg.neg : EuclideanSpace ℝ (Fin 1) → _)
          (doubleIntervalZero : EuclideanSpace ℝ (Fin 1))
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
        (hasFDerivAt_id (doubleIntervalZero : EuclideanSpace ℝ (Fin 1))).neg.hasMFDerivAt
      rw [hhas.mfderiv]
      rfl
    have hval_cast : ∀ {t₁ t₂ : doubleInterval} (_ : t₁ = t₂) (u : TangentSpace (𝓡 1) t₁),
        mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1)) t₁ u =
          mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1)) t₂
            (tangentSpaceCast (𝓡 1) t₁ t₂ u) := by
      rintro t _ rfl u; rfl
    have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp doubleIntervalZero h1 h2)) v
    have hc2 := congrFun (congrArg DFunLike.coe (mfderiv_comp doubleIntervalZero h3 h4)) v
    simp only [ContinuousLinearMap.comp_apply] at hc hc2
    rw [hval_comp] at hc
    have heq_mf : mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
        doubleIntervalZero
        (tangentSpaceCast (𝓡 1) (doubleIntervalNeg doubleIntervalZero) doubleIntervalZero
          (mfderiv (𝓡 1) (𝓡 1) doubleIntervalNeg doubleIntervalZero v)) =
        -(mfderiv (𝓡 1) (𝓡 1) (Subtype.val : doubleInterval → EuclideanSpace ℝ (Fin 1))
          doubleIntervalZero v) := by
      rw [← hval_cast hneg0 _, ← hc, hc2]
      exact hneg_id _
    have ⟨eV, heV⟩ := (isLocalDiffeomorph_subtype_val (I := 𝓡 1) (n := ∞) (U := doubleInterval)
      doubleIntervalZero).isInvertible_mfderiv infty_ne_zero
    rw [← heV] at heq_mf
    exact eV.injective (heq_mf.trans (map_neg eV v).symm)
  have key : ∀ w : TangentSpace (𝓡 4) (ê z),
      ê.isImmersion.normalClass z infty_ne_zero
        (tangentSpaceCast (𝓡 4) (doubleSwapFun cw (ê z)) (ê z)
          (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) (ê z) w)) =
        ê.isImmersion.normalClass z infty_ne_zero w := by
    intro w
    obtain ⟨eW, heW⟩ := hld_σW.isInvertible_mfderiv infty_ne_zero
    let uv : TangentSpace ((𝓡 3).prod (𝓡 1)) qW :=
      eW.symm (tangentSpaceCast (𝓡 4) (ê z) (σW qW) w)
    have hcast_inv : ∀ (x y : SmoothDouble cw) (v : TangentSpace (𝓡 4) x),
        tangentSpaceCast (𝓡 4) y x (tangentSpaceCast (𝓡 4) x y v) = v := fun _ _ _ ↦ rfl
    have hw : w = tangentSpaceCast (𝓡 4) (σW qW) (ê z)
        (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW uv) := by
      have h1 : mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW uv =
          tangentSpaceCast (𝓡 4) (ê z) (σW qW) w := by
        rw [← heW]; exact eW.apply_symm_apply _
      rw [h1, hcast_inv]
    have hmd_ref : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
        (Prod.map (id : ↥((𝓡∂ 4).boundary W) → _) doubleIntervalNeg) qW :=
      ((contMDiff_id (n := ∞)).prodMap contMDiff_doubleIntervalNeg).mdifferentiableAt infty_ne_zero
    have hqW_ref : Prod.map (id : ↥((𝓡∂ 4).boundary W) → _) doubleIntervalNeg qW = qW := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext; simp [qW]
    have hcomp_eq : ∀ {f g : (↥((𝓡∂ 4).boundary W) × doubleInterval) → SmoothDouble cw}
        (_ : f = g) (v : TangentSpace ((𝓡 3).prod (𝓡 1)) qW),
        tangentSpaceCast (𝓡 4) (f qW) (g qW) (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) f qW v) =
          mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) g qW v := by
      rintro f _ rfl v; rfl
    have hmf_at_eq : ∀ {p₁ p₂ : ↥((𝓡∂ 4).boundary W) × doubleInterval} (_ : p₁ = p₂)
        (v : TangentSpace ((𝓡 3).prod (𝓡 1)) p₁),
        tangentSpaceCast (𝓡 4) (σW p₁) (σW p₂) (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW p₁ v) =
          mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW p₂
            (tangentSpaceCast ((𝓡 3).prod (𝓡 1)) p₁ p₂ v) := by
      rintro p _ rfl v; rfl
    have hmf_ê : (mfderiv (𝓡 2) (𝓡 4) ê (σS qS)).comp
        (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) σS qS) =
        (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW).comp
          (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
            (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) qS) := by
      have hmd_b : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
          (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) qS :=
        ((contMDiff_boundaryMap e hb cs cw hcomp).prodMap (contMDiff_id (n := ∞))).mdifferentiableAt
          infty_ne_zero
      have hL := mfderiv_comp qS hmd_ê hmd_σS
      have hR := mfderiv_comp qS hmd_σW hmd_b
      rw [hê_σS] at hL
      rw [← hL, hR]
      rfl
    let u : EuclideanSpace ℝ (Fin 3) := uv.1
    let v : EuclideanSpace ℝ (Fin 1) := uv.2
    let v_ref : TangentSpace ((𝓡 3).prod (𝓡 1)) qW := (u, -v)
    let v_diffW : TangentSpace ((𝓡 3).prod (𝓡 1)) qW := (0, -(2 : ℝ) • v)
    let v_diffS : TangentSpace ((𝓡 1).prod (𝓡 1)) qS := (0, -(2 : ℝ) • v)
    have hdiff_eq : tangentSpaceCast (𝓡 4) (doubleSwapFun cw (σW qW)) (σW qW)
          (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) (σW qW)
            (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW uv)) -
        mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW uv =
        tangentSpaceCast (𝓡 4) (ê (σS qS)) (σW qW)
          (mfderiv (𝓡 2) (𝓡 4) ê (σS qS)
            (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) σS qS v_diffS)) := by
      have h1 : tangentSpaceCast (𝓡 4) (doubleSwapFun cw (σW qW)) (σW qW)
            (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) (σW qW)
              (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW uv)) =
          mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW v_ref := by
        have hL := congrFun (congrArg DFunLike.coe (mfderiv_comp qW hmd_swapW hmd_σW)) uv
        have hR := congrFun (congrArg DFunLike.coe
          (mfderiv_comp qW (hqW_ref.symm ▸ hmd_σW) hmd_ref)) uv
        simp only [ContinuousLinearMap.comp_apply] at hL hR
        calc
          tangentSpaceCast (𝓡 4) (doubleSwapFun cw (σW qW)) (σW qW)
              (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) (σW qW)
                (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW uv))
              = tangentSpaceCast (𝓡 4) ((doubleSwapFun cw ∘ σW) qW) (σW qW)
                  (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) (doubleSwapFun cw ∘ σW) qW uv) := by
                rw [← hL]; rfl
          _ = tangentSpaceCast (𝓡 4) ((σW ∘ Prod.map id doubleIntervalNeg) qW) (σW qW)
                  (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4)
                    (σW ∘ Prod.map id doubleIntervalNeg) qW uv) := by
                rw [← hcomp_eq hswap_σW uv]; rfl
          _ = tangentSpaceCast (𝓡 4) (σW (Prod.map id doubleIntervalNeg qW)) (σW qW)
                  (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW (Prod.map id doubleIntervalNeg qW)
                    (mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
                      (Prod.map id doubleIntervalNeg) qW uv)) := by
                rw [hR]; rfl
          _ = mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW
                  (tangentSpaceCast ((𝓡 3).prod (𝓡 1)) (Prod.map id doubleIntervalNeg qW) qW
                    (mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
                      (Prod.map id doubleIntervalNeg) qW uv)) :=
                hmf_at_eq hqW_ref _
          _ = mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW v_ref := by
                congr 1
                rw [mfderiv_prodMap mdifferentiableAt_id
                  (contMDiff_doubleIntervalNeg.mdifferentiableAt infty_ne_zero), mfderiv_id]
                apply Prod.ext
                · rfl
                · exact hneg_mf v
      have h2 : tangentSpaceCast (𝓡 4) (ê (σS qS)) (σW qW)
            (mfderiv (𝓡 2) (𝓡 4) ê (σS qS)
              (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) σS qS v_diffS)) =
          mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW v_diffW := by
        have hv := congrFun (congrArg DFunLike.coe hmf_ê) v_diffS
        simp only [ContinuousLinearMap.comp_apply] at hv
        rw [hv]
        change tangentSpaceCast (𝓡 4) (ê (σS qS)) (σW qW)
            (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW
              (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
                (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) qS
                v_diffS)) =
          mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) σW qW v_diffW
        have hpm : mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1))
            (Prod.map (boundaryMap e hb) (id : doubleInterval → doubleInterval)) qS
            v_diffS = v_diffW := by
          rw [mfderiv_prodMap
            ((contMDiff_boundaryMap e hb cs cw hcomp).mdifferentiableAt infty_ne_zero)
            mdifferentiableAt_id, mfderiv_id]
          apply Prod.ext
          · exact map_zero (mfderiv (𝓡 1) (𝓡 3) (boundaryMap e hb) qS.1)
          · rfl
        rw [hpm]
        rfl
      rw [h1, h2, ← map_sub]
      congr 1
      apply Prod.ext
      · change u - u = 0; exact sub_self u
      · change -v - v = (-2 : ℝ) • v
        rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
    have hmem_range : tangentSpaceCast (𝓡 4) (doubleSwapFun cw (ê z)) (ê z)
          (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) (ê z) w) - w ∈
        ê.isImmersion.tangentRange z infty_ne_zero := by
      rw [ê.isImmersion.mem_tangentRange_iff z infty_ne_zero]
      refine ⟨mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) σS qS v_diffS, ?_⟩
      have h_eq : tangentSpaceCast (𝓡 4) (doubleSwapFun cw (ê z)) (ê z)
            (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) (ê z) w) - w =
          mfderiv (𝓡 2) (𝓡 4) ê z
            (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) σS qS v_diffS) := by
        have hgen : ∀ {x₁ x₂ : SmoothDouble cw} (_ : x₁ = x₂)
            {y₁ y₂ : SmoothDouble cs} (_ : y₁ = y₂)
            (a : TangentSpace (𝓡 4) x₁) (b : TangentSpace (𝓡 2) y₁),
            tangentSpaceCast (𝓡 4) (doubleSwapFun cw x₁) x₁
                (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) x₁ a) - a =
              tangentSpaceCast (𝓡 4) (ê y₁) x₁ (mfderiv (𝓡 2) (𝓡 4) ê y₁ b) →
            ê y₂ = x₂ →
            tangentSpaceCast (𝓡 4) (doubleSwapFun cw x₂) x₂
                (mfderiv (𝓡 4) (𝓡 4) (doubleSwapFun cw) x₂ (tangentSpaceCast (𝓡 4) x₁ x₂ a)) -
              tangentSpaceCast (𝓡 4) x₁ x₂ a =
              mfderiv (𝓡 2) (𝓡 4) ê y₂ (tangentSpaceCast (𝓡 2) y₁ y₂ b) := by
          rintro x _ rfl y _ rfl a b h hêx
          cases hêx
          exact h
        rw [hw]
        exact hgen hσW_qW hσS_qS _ _ hdiff_eq rfl
      exact h_eq.symm
    rw [← sub_eq_zero, ← map_sub]
    exact (ê.isImmersion.normalClass_eq_zero_iff z infty_ne_zero _).2 hmem_range
  obtain ⟨w, rfl⟩ := ê.isImmersion.normalClass_surjective z infty_ne_zero ξ
  rw [SmoothEmbedding.normalBundleMap_apply,
    ê.normalMap_normalClass ê infty_ne_zero infty_ne_zero (u := doubleSwapFun cs)
      (v := doubleSwapFun cw)
      (EventuallyEq.of_eq
        (funext fun w ↦ (doubleMapFun_comp_doubleSwap e hb cs cw hcomp w).symm)) w]
  apply Bundle.TotalSpace.ext hswap_z
  have hnc_heq : ∀ {z₁ z₂ : SmoothDouble cs} (_ : z₁ = z₂)
      (u : TangentSpace (𝓡 4) (ê z₁)) (v : TangentSpace (𝓡 4) (ê z₂)),
      ê.isImmersion.normalClass z₂ infty_ne_zero (tangentSpaceCast (𝓡 4) (ê z₁) (ê z₂) u) =
        ê.isImmersion.normalClass z₂ infty_ne_zero v →
      ê.isImmersion.normalClass z₁ infty_ne_zero u ≍
        ê.isImmersion.normalClass z₂ infty_ne_zero v := by
    rintro z₁ _ rfl u v h; exact heq_of_eq h
  exact hnc_heq hswap_z _ w (key w)

end EquivariantTube

/-! ### Section 4: Main theorem `exists_neatSurfaceTube_aux` -/

section MainTheorem

universe u v

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]

omit [T2Space S] [CompactSpace S] in
/-- Boundaryless case (`∂S = ∅`): `S` is a closed surface embedded inside `(𝓡∂ 4).interior W`. -/
private theorem exists_neatSurfaceTube_of_isEmpty_boundary
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
    (hempty : IsEmpty (↥((𝓡∂ 2).boundary S))) :
    let := e.instTopologicalSpaceNormalBundle (K := E₂) infty_ne_zero
    let := e.normalSpaceFiberBundle (P := E₂) infty_ne_zero (by simp)
    ∀ (τ : Bundle.TotalSpace E₂ (fun x ↦ e.isImmersion.NormalSpace x infty_ne_zero) ≃ₘ⟮
        (𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 2).prod 𝓘(ℝ, E₂)⟯ (S × E₂)),
      (∀ x, τ (Bundle.zeroSection E₂ (fun x ↦ e.isImmersion.NormalSpace x infty_ne_zero) x) =
        (x, 0)) →
      ∃ (O : TopologicalSpace.Opens W)
        (Φ : (S × E₂) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 4)⟯ O),
        ∀ x, (Φ (x, 0) : W) = e x := by
  intro _ _ τ hτ0
  have hS_int : ∀ x : S, x ∈ (𝓡∂ 2).interior S := fun x ↦ by
    rw [← ModelWithCorners.compl_boundary]
    exact fun h ↦ hempty.false ⟨x, h⟩
  have hbijS : Bijective (Subtype.val : (𝓡∂ 2).interior S → S) :=
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, hS_int x⟩, rfl⟩⟩
  let ψS : (𝓡∂ 2).interior S ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ S :=
    ((𝓡∂ 2).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := S)).diffeomorphOfBijective hbijS
  let eInt : SmoothEmbedding (𝓡 2) (𝓡 4) ∞ ((𝓡∂ 2).interior S) ((𝓡∂ 4).interior W) :=
    { toContMDiffMap := ⟨interiorMap e hb, contMDiff_interiorMap e hb⟩
      isSmoothEmbedding_toFun :=
        ⟨(contMDiff_interiorMap e hb).isImmersion_of_injective_mfderiv (by simp)
            (injective_mfderiv_interiorMap e hb),
          IsEmbedding.of_comp (f := interiorMap e hb)
            (g := (Subtype.val : (𝓡∂ 4).interior W → W))
            (contMDiff_interiorMap e hb).continuous continuous_subtypeVal
            (e.isEmbedding.comp IsEmbedding.subtypeVal)⟩ }
  have hdim : Module.finrank ℝ E₂ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) -
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  let := eInt.instTopologicalSpaceNormalBundle (K := E₂) (by simp)
  let := eInt.normalSpaceFiberBundle (P := E₂) (by simp) hdim
  let := eInt.normalSpaceVectorBundle (P := E₂) (by simp) hdim
  obtain ⟨U, -, Θ, hΘ0⟩ :=
    eInt.exists_diffeomorph_normalBundle_subset (P := E₂) hdim isOpen_univ (subset_univ _)
  have hsq : (Subtype.val : (𝓡∂ 4).interior W → W) ∘ eInt = e ∘ ψS := by
    funext x
    change e x.val = e (ψS x)
    rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  have hval_inv : ∀ x : (𝓡∂ 2).interior S,
      (mfderiv (𝓡 4) (𝓡∂ 4) (Subtype.val : (𝓡∂ 4).interior W → W) (eInt x)).IsInvertible :=
    fun x ↦ ((𝓡∂ 4).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := W) (eInt x))
      |>.isInvertible_mfderiv (by simp)
  have hψS_surj : ∀ x : (𝓡∂ 2).interior S, Surjective (mfderiv (𝓡 2) (𝓡∂ 2) ψS x) := fun x ↦ by
    obtain ⟨eψ, heψ⟩ := (ψS.isLocalDiffeomorph x).isInvertible_mfderiv (by simp)
    rw [← heψ]; exact eψ.surjective
  let := e.normalSpaceVectorBundle (P := E₂) infty_ne_zero hdim
  have := e.normalSpaceContMDiffVectorBundle (P := E₂) (m := ∞) infty_ne_zero (by simp) hdim
  let ψS_cm : C^∞⟮𝓡 2, (𝓡∂ 2).interior S; 𝓡∂ 2, S⟯ := ψS.toContMDiffMap
  have := ContMDiffVectorBundle.pullbackContinuousMap (F := E₂)
    (E := fun x : S ↦ e.isImmersion.NormalSpace x infty_ne_zero) ψS_cm
  let fibEquiv : ∀ x : (𝓡∂ 2).interior S,
      eInt.isImmersion.NormalSpace x infty_ne_zero ≃L[ℝ]
        (ContinuousMap.ofClass ψS_cm *ᵖ fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero) x :=
    fun x ↦ eInt.normalSpaceEquiv e (u := ψS) (v := Subtype.val) infty_ne_zero infty_ne_zero
      (hval_inv x) (hψS_surj x) (EventuallyEq.of_eq hsq)
  have hfib_smooth : ContMDiff ((𝓡 2).prod 𝓘(ℝ, E₂)) ((𝓡 2).prod 𝓘(ℝ, E₂)) ∞
      (fun p : Bundle.TotalSpace E₂ (fun x ↦ eInt.isImmersion.NormalSpace x infty_ne_zero) ↦
        Bundle.TotalSpace.mk' E₂
          (E := ContinuousMap.ofClass ψS_cm *ᵖ
            fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero)
          p.proj (fibEquiv p.proj p.snd)) := by
    rw [Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass ψS_cm) ψS.contMDiff]
    refine ⟨Bundle.contMDiff_proj _, ?_⟩
    have hmap := eInt.contMDiff_normalBundleMap (P := E₂) (P' := E₂) e infty_ne_zero infty_ne_zero
      (r := ∞) (by simp) (by simp) hdim hdim
      ((𝓡∂ 4).contMDiff_subtypeVal_interior (n := ∞) (M := W)) hsq
    refine hmap.congr fun p ↦ ?_
    rw [SmoothEmbedding.normalBundleMap_apply]
    apply Bundle.TotalSpace.ext
    · rfl
    · have h1 := congrFun (congrArg DFunLike.coe
        (eInt.normalSpaceEquiv_toContinuousLinearMap e (u := ψS) (v := Subtype.val)
          infty_ne_zero infty_ne_zero (hval_inv p.proj) (hψS_surj p.proj)
          (EventuallyEq.of_eq hsq))) p.snd
      exact heq_of_eq h1
  let α : Bundle.TotalSpace E₂ (fun x ↦ eInt.isImmersion.NormalSpace x infty_ne_zero) ≃ₘ⟮
      (𝓡 2).prod 𝓘(ℝ, E₂), (𝓡 2).prod 𝓘(ℝ, E₂)⟯
      Bundle.TotalSpace E₂
        (ContinuousMap.ofClass ψS_cm *ᵖ
          fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero) :=
    TauCeti.bundleDiffeomorph fibEquiv hfib_smooth
  let liftDiffeo : Bundle.TotalSpace E₂
      (ContinuousMap.ofClass ψS_cm *ᵖ fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero) ≃ₘ⟮
      (𝓡 2).prod 𝓘(ℝ, E₂), (𝓡∂ 2).prod 𝓘(ℝ, E₂)⟯
      Bundle.TotalSpace E₂ (fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero) :=
    { toFun := Bundle.Pullback.lift (ContinuousMap.ofClass ψS_cm)
      invFun := fun q ↦ ⟨ψS.symm q.proj,
        cast (congrArg (fun y ↦ e.isImmersion.NormalSpace y infty_ne_zero)
          (ψS.apply_symm_apply q.proj).symm) q.snd⟩
      left_inv := fun p ↦ by
        apply Bundle.TotalSpace.ext (ψS.symm_apply_apply p.proj)
        exact cast_heq _ _
      right_inv := fun q ↦ by
        apply Bundle.TotalSpace.ext (ψS.apply_symm_apply q.proj)
        exact cast_heq _ _
      contMDiff_toFun := Bundle.Pullback.contMDiff_lift (ContinuousMap.ofClass ψS_cm) ψS.contMDiff
      contMDiff_invFun := by
        rw [Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass ψS_cm) ψS.contMDiff]
        refine ⟨ψS.symm.contMDiff.comp (Bundle.contMDiff_proj _), ?_⟩
        refine contMDiff_id.congr fun q ↦ ?_
        apply Bundle.TotalSpace.ext (ψS.apply_symm_apply q.proj)
        exact cast_heq _ _ }
  let O : TopologicalSpace.Opens W :=
    ⟨(Subtype.val : (𝓡∂ 4).interior W → W) '' (U : Set ((𝓡∂ 4).interior W)),
      ((𝓡∂ 4).isOpen_interior_of_finiteDimensional W).isOpenEmbedding_subtypeVal.isOpenMap _
        U.isOpen⟩
  let uToO : U ≃ₘ⟮𝓡 4, 𝓡∂ 4⟯ O :=
    { toFun := fun u ↦ ⟨u.val.val, ⟨u.val, u.property, rfl⟩⟩
      invFun := fun w ↦
        have hw : ∃ z ∈ U, (z : W) = w.val := w.property
        ⟨⟨w.val, hw.choose_spec.2 ▸ hw.choose.property⟩,
          by
            have h1 : (⟨w.val, hw.choose_spec.2 ▸ hw.choose.property⟩ : (𝓡∂ 4).interior W) =
                hw.choose := Subtype.ext hw.choose_spec.2.symm
            exact h1.symm ▸ hw.choose_spec.1⟩
      left_inv := fun u ↦ by ext; rfl
      right_inv := fun w ↦ by ext; rfl
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff O _).1 <|
        ((𝓡∂ 4).contMDiff_subtypeVal_interior (n := ∞) (M := W)).comp
          (contMDiff_subtypeVal (I := 𝓡 4) (n := ∞))
      contMDiff_invFun := by
        refine (TauCeti.ContMDiff.subtypeVal_comp_iff U _).1 ?_
        intro w
        have hval : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞
            ((Subtype.val : (𝓡∂ 4).interior W → W) ∘ fun w' : O ↦
              (⟨w'.val, w'.property.choose_spec.2 ▸ w'.property.choose.property⟩ :
                (𝓡∂ 4).interior W)) w :=
          (contMDiff_subtypeVal (I := 𝓡∂ 4) (n := ∞)).contMDiffAt
        have hcont : ContinuousAt (fun w' : O ↦
            (⟨w'.val, w'.property.choose_spec.2 ▸ w'.property.choose.property⟩ :
              (𝓡∂ 4).interior W)) w :=
          IsInducing.subtypeVal.continuousAt_iff.2 hval.continuousAt
        exact contMDiffAt_of_isLocalDiffeomorphAt_comp
          ((𝓡∂ 4).isLocalDiffeomorph_subtypeVal_interior (n := ∞) (M := W) _) hcont hval }
  let Φ : (S × E₂) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 4)⟯ O :=
    ((τ.symm.trans liftDiffeo.symm).trans α.symm).trans (Θ.trans uToO)
  refine ⟨O, Φ, fun x ↦ ?_⟩
  have hτinv : τ.symm (x, 0) =
      Bundle.zeroSection E₂ (fun y ↦ e.isImmersion.NormalSpace y (by simp)) x :=
    τ.symm_apply_eq.2 (hτ0 x).symm
  have hliftinv : liftDiffeo.symm
      (Bundle.zeroSection E₂ (fun y ↦ e.isImmersion.NormalSpace y infty_ne_zero) x) =
      Bundle.zeroSection E₂
        (ContinuousMap.ofClass ψS_cm *ᵖ fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero)
        (ψS.symm x) := by
    apply Bundle.TotalSpace.ext
    · rfl
    · have hzero_heq : ∀ {y₁ y₂ : S} (_ : y₁ = y₂),
          (0 : e.isImmersion.NormalSpace y₁ infty_ne_zero) ≍
            (0 : e.isImmersion.NormalSpace y₂ infty_ne_zero) := by
        rintro y _ rfl; rfl
      exact (cast_heq _ _).trans (hzero_heq (ψS.apply_symm_apply x).symm)
  have hαinv : α.symm (Bundle.zeroSection E₂
      (ContinuousMap.ofClass ψS_cm *ᵖ fun y : S ↦ e.isImmersion.NormalSpace y infty_ne_zero)
      (ψS.symm x)) =
      Bundle.zeroSection E₂ (fun y ↦ eInt.isImmersion.NormalSpace y infty_ne_zero) (ψS.symm x) := by
    rw [TauCeti.bundleDiffeomorph_symm_apply]
    apply Bundle.TotalSpace.ext
    · rfl
    · exact heq_of_eq (map_zero _)
  change (uToO (Θ (α.symm (liftDiffeo.symm (τ.symm (x, 0))))) : W) = e x
  rw [hτinv, hliftinv, hαinv]
  change ((Θ (Bundle.zeroSection E₂ (fun y ↦ eInt.isImmersion.NormalSpace y infty_ne_zero)
    (ψS.symm x)) : (𝓡∂ 4).interior W) : W) = e x
  rw [hΘ0 (ψS.symm x)]
  exact (congrFun hsq (ψS.symm x)).trans (by dsimp; rw [ψS.apply_symm_apply])

set_option maxHeartbeats 800000 in
-- Elaborating the equivariant normal exponential, pullback bundle, and radial contraction together
-- requires additional heartbeats for typeclass synthesis on the doubled normal bundle.
set_option synthInstance.maxHeartbeats 80000 in
/-- Main theorem discharging `ExoticS4.External.DiffTop.exists_neatSurfaceTube`. -/
theorem exists_neatSurfaceTube_aux (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x) :
    let := e.instTopologicalSpaceNormalBundle (K := E₂) (by simp)
    let := e.normalSpaceFiberBundle (P := E₂) (by simp) (by simp)
    ∀ (τ : Bundle.TotalSpace E₂ (fun x ↦ e.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
        (𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 2).prod 𝓘(ℝ, E₂)⟯ (S × E₂)),
      (∀ x, τ (Bundle.zeroSection E₂ (fun x ↦ e.isImmersion.NormalSpace x (by simp)) x) =
        (x, 0)) →
      ∃ (O : TopologicalSpace.Opens W)
        (Φ : (S × E₂) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 4)⟯ O),
        ∀ x, (Φ (x, 0) : W) = e x := by
  classical
  by_cases hneB : Nonempty (↥((𝓡∂ 2).boundary S))
  swap
  · exact exists_neatSurfaceTube_of_isEmpty_boundary e hb (not_nonempty_iff.1 hneB)
  have : Nonempty (↥((𝓡∂ 2).boundary S)) := hneB
  have : Nonempty (↥((𝓡∂ 4).boundary W)) := nonemptyBoundaryW e hb
  have : Nonempty S := let ⟨b⟩ := hneB; ⟨b.val⟩
  intro _ _ τ hτ0
  have : LocallyCompactSpace (EuclideanHalfSpace 4) := (𝓡∂ 4).locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) W
  obtain ⟨cs, cw, hcomp⟩ := exists_smoothCollar_comp_eq (k := 1) (m := 3)
    e.isSmoothEmbedding_toFun hb
  let DS := SmoothDouble cs
  let DW := SmoothDouble cw
  have : Nonempty DS := ⟨doubleEmbed cs (Classical.arbitrary S)⟩
  set ê : SmoothEmbedding (𝓡 2) (𝓡 4) ∞ DS DW := doubleSmoothEmbedding e hb cs cw hcomp
  let : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  have : CompactSpace ℤˣ := Finite.compactSpace
  let : MulAction ℤˣ DS := doubleMulAction cs
  let : MulAction ℤˣ DW := doubleMulAction cw
  have : ContMDiffConstSMul (𝓡 2) ∞ ℤˣ DS := doubleContMDiffConstSMul cs
  have : ContMDiffConstSMul (𝓡 4) ∞ ℤˣ DW := doubleContMDiffConstSMul cw
  have : ContinuousConstSMul ℤˣ DS :=
    ⟨fun u ↦ (contMDiff_const_smul (I := 𝓡 2) (n := ∞) u).continuous⟩
  have : ContinuousSMul ℤˣ DS :=
    ⟨continuous_prod_of_discrete_left.2 fun u ↦
      (contMDiff_const_smul (I := 𝓡 2) (n := ∞) u).continuous⟩
  have : LocallyCompactSpace (EuclideanSpace ℝ (Fin 4)) := (𝓡 4).locallyCompactSpace
  have : LocallyCompactSpace DW := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) DW
  obtain ⟨g₀⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 4) (n := ⊤)
    (F := EuclideanSpace ℝ (Fin 4)) (E := fun y : DW ↦ TangentSpace (𝓡 4) y)
  let g := TauCeti.averageRiemannianMetric (n := ∞) ℤˣ g₀
  let : RiemannianBundle (fun y : DW ↦ TangentSpace (𝓡 4) y) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun y : DW ↦ TangentSpace (𝓡 4) y) := Bundle.instIsContMDiffRiemannianBundle g
  have hneg1_S : ∀ z : DS, (-1 : ℤˣ) • z = doubleSwapFun cs z := fun z ↦ by
    change (if (-1 : ℤˣ) = 1 then z else doubleSwapFun cs z) = doubleSwapFun cs z
    simp
  have hneg1_W : ∀ y : DW, (-1 : ℤˣ) • y = doubleSwapFun cw y := fun y ↦ by
    change (if (-1 : ℤˣ) = 1 then y else doubleSwapFun cw y) = doubleSwapFun cw y
    simp
  have hê_equiv : ∀ (k : ℤˣ) (z : DS), k • ê z = ê (k • z) := by
    intro k z
    rcases Int.units_eq_one_or k with rfl | rfl
    · simp only [one_smul]
    · rw [hneg1_S, hneg1_W]
      exact (doubleMapFun_comp_doubleSwap e hb cs cw hcomp z).symm
  have hg_inv : ∀ (k : ℤˣ) (y : DW) (u w : TangentSpace (𝓡 4) y),
      inner ℝ (mfderiv (𝓡 4) (𝓡 4) (k • ·) y u) (mfderiv (𝓡 4) (𝓡 4) (k • ·) y w) =
        inner ℝ u w := fun k y u w ↦
    TauCeti.averageRiemannianMetric_inner_mfderiv ℤˣ g₀ k y u w
  have hdim : Module.finrank ℝ E₂ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) -
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  let := ê.instTopologicalSpaceNormalBundle (K := E₂) (by simp)
  let := ê.normalSpaceFiberBundle (P := E₂) (by simp) hdim
  let := ê.normalSpaceVectorBundle (P := E₂) (by simp) hdim
  have := ê.normalSpaceContMDiffVectorBundle (P := E₂) (m := ∞) (by simp) (by simp) hdim
  let νD : DS → Type _ := fun z ↦ ê.isImmersion.NormalSpace z (by simp)
  let : RiemannianBundle νD := ⟨ê.normalRiemannianMetric (by simp)⟩
  obtain ⟨Ψ, r, hΨexp, hrc, hrpos, hrK, hΨsource, -, hρ_source, hsmul_target, hΨ_equiv, _⟩ :=
    ê.exists_partialDiffeomorph_normalExp_normalBundleMap_smul (P := E₂) hê_equiv hg_inv hdim
      isOpen_univ (subset_univ _)
  let ρ : Bundle.TotalSpace E₂ νD → Bundle.TotalSpace E₂ νD :=
    ê.normalBundleMap ê (by simp) (by simp)
      (u := fun z : DS ↦ (-1 : ℤˣ) • z) (v := fun y : DW ↦ (-1 : ℤˣ) • y)
      (funext (hê_equiv (-1)))
  have hρ_fix : ∀ p : Bundle.TotalSpace E₂ νD, doubleSwapFun cs p.proj = p.proj → ρ p = p := by
    intro p hp
    obtain ⟨b, hb_eq⟩ := (doubleSwap_eq_self_iff cs).1 hp
    rcases p with ⟨z, ξ⟩
    dsimp only at hb_eq
    subst hb_eq
    have hu : (fun z : DS ↦ (-1 : ℤˣ) • z) = doubleSwapFun cs := funext hneg1_S
    have hv : (fun y : DW ↦ (-1 : ℤˣ) • y) = doubleSwapFun cw := funext hneg1_W
    have hρ_eq : ρ ⟨OpenGlue.inr (doubleGlueMap cs) ((b, doubleIntervalZero) : DoubleCyl 1 S), ξ⟩ =
        ê.normalBundleMap (K := E₂) (K' := E₂) ê (by simp) (by simp)
          (u := doubleSwapFun cs) (v := doubleSwapFun cw)
          (funext fun w ↦ (doubleMapFun_comp_doubleSwap e hb cs cw hcomp w).symm)
          ⟨OpenGlue.inr (doubleGlueMap cs) ((b, doubleIntervalZero) : DoubleCyl 1 S), ξ⟩ := by
      change ê.normalBundleMap (K := E₂) (K' := E₂) ê (by simp) (by simp)
          (u := fun z : DS ↦ (-1 : ℤˣ) • z) (v := fun y : DW ↦ (-1 : ℤˣ) • y)
          (funext (hê_equiv (-1))) _ = _
      cases hu; cases hv; rfl
    rw [hρ_eq]
    exact normalBundleMap_doubleSwap_fix_on_boundary e hb cs cw hcomp b ξ
  have hΨ_bdry : ∀ p ∈ Ψ.source,
      doubleSwapFun cw (Ψ p) = Ψ p ↔ doubleSwapFun cs p.proj = p.proj := by
    intro p hp
    constructor
    · intro hfix
      have h1 : Ψ (ρ p) = Ψ p := by
        rw [hΨ_equiv (-1) p, hneg1_W, hfix]
      have hρp : ρ p ∈ Ψ.source := (hρ_source (-1) p).2 hp
      have heq := Ψ.injOn hρp hp h1
      have hproj := congrArg Bundle.TotalSpace.proj heq
      simpa [ρ, SmoothEmbedding.normalBundleMap_apply, hneg1_S] using hproj
    · intro hfix
      have h1 : (-1 : ℤˣ) • Ψ p = Ψ (ρ p) := (hΨ_equiv (-1) p).symm
      rw [hneg1_W, hρ_fix p hfix] at h1
      exact h1
  have hΨ_pos : ∀ (p : Bundle.TotalSpace E₂ νD), p ∈ Ψ.source → p.proj ∈ posHalfInt cs →
      Ψ p ∈ posHalfInt cw := by
    intro p hp hpos
    have hnorm_lt : ‖p.snd‖ < r p.proj := by rw [hΨsource] at hp; exact hp
    let γ : Icc (0 : ℝ) 1 → DW := fun s ↦ Ψ ⟨p.proj, s.val • p.snd⟩
    have hγ_src : ∀ s : Icc (0 : ℝ) 1,
        (⟨p.proj, s.val • p.snd⟩ : Bundle.TotalSpace E₂ νD) ∈ Ψ.source := by
      intro s
      rw [hΨsource]
      change ‖s.val • p.snd‖ < r p.proj
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt hnorm_lt
    have hγ_cont : Continuous γ := by
      have hray : Continuous (fun s : Icc (0 : ℝ) 1 ↦
          (⟨p.proj, s.val • p.snd⟩ : Bundle.TotalSpace E₂ νD)) :=
        continuous_subtypeVal.smul_totalSpace (continuous_const (y := p))
      exact Ψ.toOpenPartialHomeomorph.continuousOn.comp_continuous hray hγ_src
    have hnot_fix : doubleSwapFun cs p.proj ≠ p.proj := by
      intro hfix
      have hneg : doubleSwapFun cs p.proj ∈ negHalfInt cs :=
        (doubleSwap_mem_negHalfInt_iff cs).2 hpos
      rw [hfix] at hneg
      exact disjoint_left.1 (disjoint_posHalfInt_negHalfInt cs) hpos hneg
    have hγ_cover : ∀ s : Icc (0 : ℝ) 1, γ s ∈ posHalfInt cw ∨ γ s ∈ negHalfInt cw := fun s ↦
      mem_posHalfInt_union_negHalfInt_of_swap_ne cw fun hfix ↦
        hnot_fix ((hΨ_bdry ⟨p.proj, s.val • p.snd⟩ (hγ_src s)).1 hfix)
    have hclopen : IsClopen (γ ⁻¹' posHalfInt cw) := by
      refine ⟨?_, (isOpen_posHalfInt cw).preimage hγ_cont⟩
      have hcompl : (γ ⁻¹' posHalfInt cw)ᶜ = γ ⁻¹' negHalfInt cw := by
        ext s
        simp only [mem_compl_iff, mem_preimage]
        constructor
        · intro hnot
          exact (hγ_cover s).resolve_left hnot
        · intro hneg hpos'
          exact disjoint_left.1 (disjoint_posHalfInt_negHalfInt cw) hpos' hneg
      rw [← isOpen_compl_iff, hcompl]
      exact (isOpen_negHalfInt cw).preimage hγ_cont
    have h0_mem : (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ γ ⁻¹' posHalfInt cw := by
      change Ψ ⟨p.proj, (0 : ℝ) • p.snd⟩ ∈ posHalfInt cw
      rw [zero_smul]
      have h0 : Ψ (Bundle.zeroSection E₂ νD p.proj) = ê p.proj := by
        rw [congrFun hΨexp, SmoothEmbedding.normalExp_zeroSection]
      change Ψ (Bundle.zeroSection E₂ νD p.proj) ∈ posHalfInt cw
      rw [h0]
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hpos
      rw [← hx]
      exact ⟨_, ⟨interiorMap e hb x, rfl⟩,
        (doubleMapFun_inl e hb cs cw hcomp (Sum.inl x)).symm⟩
    have huniv : γ ⁻¹' posHalfInt cw = univ := hclopen.eq_univ ⟨_, h0_mem⟩
    have h1_mem : (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ γ ⁻¹' posHalfInt cw := by
      rw [huniv]; trivial
    simpa [γ] using h1_mem
  have hΨ_half : ∀ p ∈ Ψ.source,
      Ψ p ∈ range (doubleEmbed cw) ↔ p.proj ∈ range (doubleEmbed cs) := by
    intro p hp
    rw [range_doubleEmbed_eq_compl_negHalfInt, range_doubleEmbed_eq_compl_negHalfInt,
      mem_compl_iff, mem_compl_iff, not_iff_not]
    constructor
    · intro hnegW
      have hposW : doubleSwapFun cw (Ψ p) ∈ posHalfInt cw :=
        (doubleSwap_mem_posHalfInt_iff cw).2 hnegW
      by_contra hnot_negS
      by_cases hfix : doubleSwapFun cs p.proj = p.proj
      · have hfixW := (hΨ_bdry p hp).2 hfix
        rw [hfixW] at hposW
        exact disjoint_left.1 (disjoint_posHalfInt_negHalfInt cw) hposW hnegW
      · have hposS : p.proj ∈ posHalfInt cs :=
          (mem_posHalfInt_union_negHalfInt_of_swap_ne cs hfix).resolve_right hnot_negS
        exact disjoint_left.1 (disjoint_posHalfInt_negHalfInt cw) (hΨ_pos p hp hposS) hnegW
    · intro hnegS
      have hρp : ρ p ∈ Ψ.source := (hρ_source (-1) p).2 hp
      have hposS' : (ρ p).proj ∈ posHalfInt cs := by
        have hproj : (ρ p).proj = doubleSwapFun cs p.proj := by
          simp [ρ, SmoothEmbedding.normalBundleMap_apply, hneg1_S]
        rw [hproj]
        exact (doubleSwap_mem_posHalfInt_iff cs).2 hnegS
      have hposW' : Ψ (ρ p) ∈ posHalfInt cw := hΨ_pos (ρ p) hρp hposS'
      rw [hΨ_equiv (-1) p, hneg1_W] at hposW'
      exact (doubleSwap_mem_posHalfInt_iff cw).1 hposW'
  let := e.normalSpaceVectorBundle (P := E₂) (by simp) hdim
  have := e.normalSpaceContMDiffVectorBundle (P := E₂) (m := ∞) (by simp) (by simp) hdim
  let embedS_cm : C^∞⟮𝓡∂ 2, S; 𝓡 2, DS⟯ := ⟨doubleEmbed cs, contMDiff_doubleEmbed cs⟩
  have := ContMDiffVectorBundle.pullbackContinuousMap (F := E₂) (E := νD) embedS_cm
  have hsq : doubleEmbed cw ∘ e = ê ∘ doubleEmbed cs :=
    funext fun x ↦ (doubleMapFun_comp_doubleEmbed e hb cs cw hcomp x).symm
  have hsurj_embedS : ∀ x : S, Surjective (mfderiv (𝓡∂ 2) (𝓡 2) (doubleEmbed cs) x) := fun x ↦ by
    obtain ⟨eS, heS⟩ := isInvertible_mfderiv_doubleEmbed cs x
    rw [← heS]; exact eS.surjective
  let hfib_equiv : ∀ x : S,
      e.isImmersion.NormalSpace x infty_ne_zero ≃L[ℝ]
        (ContinuousMap.ofClass embedS_cm *ᵖ νD) x := fun x ↦
    e.normalSpaceEquiv ê (u := doubleEmbed cs) (v := doubleEmbed cw) infty_ne_zero infty_ne_zero
      (isInvertible_mfderiv_doubleEmbed cw (e x)) (hsurj_embedS x) (EventuallyEq.of_eq hsq)
  have hfib_smooth : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ∞
      (fun p : Bundle.TotalSpace E₂ (fun x ↦ e.isImmersion.NormalSpace x infty_ne_zero) ↦
        Bundle.TotalSpace.mk' E₂ (E := ContinuousMap.ofClass embedS_cm *ᵖ νD)
          p.proj (hfib_equiv p.proj p.snd)) := by
    rw [Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass embedS_cm) (contMDiff_doubleEmbed cs)]
    refine ⟨Bundle.contMDiff_proj _, ?_⟩
    have hmap := e.contMDiff_normalBundleMap (P := E₂) (P' := E₂) ê infty_ne_zero infty_ne_zero
      (r := ∞) (by simp) (by simp) hdim hdim (contMDiff_doubleEmbed cw) hsq
    refine hmap.congr fun p ↦ ?_
    rw [SmoothEmbedding.normalBundleMap_apply]
    apply Bundle.TotalSpace.ext
    · rfl
    · have h1 := congrFun (congrArg DFunLike.coe
        (e.normalSpaceEquiv_toContinuousLinearMap ê (u := doubleEmbed cs) (v := doubleEmbed cw)
          infty_ne_zero infty_ne_zero (isInvertible_mfderiv_doubleEmbed cw (e p.proj))
          (hsurj_embedS p.proj) (EventuallyEq.of_eq hsq))) p.snd
      exact heq_of_eq h1
  let α : Bundle.TotalSpace E₂ (fun x ↦ e.isImmersion.NormalSpace x infty_ne_zero) ≃ₘ⟮
      (𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 2).prod 𝓘(ℝ, E₂)⟯
      Bundle.TotalSpace E₂ (ContinuousMap.ofClass embedS_cm *ᵖ νD) :=
    TauCeti.bundleDiffeomorph hfib_equiv hfib_smooth
  let β : S × E₂ → Bundle.TotalSpace E₂ νD :=
    Bundle.Pullback.lift (ContinuousMap.ofClass embedS_cm) ∘ α ∘ τ.symm
  have hβ_smooth : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ((𝓡 2).prod 𝓘(ℝ, E₂)) ∞ β :=
    (Bundle.Pullback.contMDiff_lift (ContinuousMap.ofClass embedS_cm)
      (contMDiff_doubleEmbed cs)).comp (α.contMDiff.comp τ.symm.contMDiff)
  have hβ_zero : ∀ x : S, β (x, 0) = Bundle.zeroSection E₂ νD (doubleEmbed cs x) := by
    intro x
    have hτinv : τ.symm (x, 0) =
        Bundle.zeroSection E₂ (fun y ↦ e.isImmersion.NormalSpace y infty_ne_zero) x :=
      τ.symm_apply_eq.2 (hτ0 x).symm
    change Bundle.Pullback.lift (ContinuousMap.ofClass embedS_cm) (α (τ.symm (x, 0))) = _
    rw [hτinv, TauCeti.bundleDiffeomorph_apply]
    apply Bundle.TotalSpace.ext
    · rfl
    · exact heq_of_eq (map_zero _)
  have hU_open : IsOpen (β ⁻¹' Ψ.source) := Ψ.open_source.preimage hβ_smooth.continuous
  have hzero_sub : (univ : Set S) ×ˢ ({(0 : E₂)} : Set E₂) ⊆ β ⁻¹' Ψ.source := by
    rintro ⟨x, v⟩ ⟨-, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    change β (x, 0) ∈ Ψ.source
    rw [hβ_zero x, hΨsource]
    change ‖(0 : νD (doubleEmbed cs x))‖ < r (doubleEmbed cs x)
    rw [norm_zero]
    exact hrpos _
  obtain ⟨U_S, V_E, _, hVE_open, hS_sub, h0_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU_open hzero_sub
  have hVE_euc : IsOpen ((toEuclidean (E := E₂)).symm ⁻¹' V_E) :=
    hVE_open.preimage (toEuclidean (E := E₂)).symm.continuous
  have h0_euc : (0 : _) ∈ (toEuclidean (E := E₂)).symm ⁻¹' V_E := by
    simpa [map_zero] using h0_sub rfl
  obtain ⟨ε, hεpos, hball_sub⟩ := Metric.isOpen_iff.1 hVE_euc 0 h0_euc
  have hβ_src : ∀ (x : S) (v : E₂), v ∈ Euclidean.ball (0 : E₂) ε → β (x, v) ∈ Ψ.source := by
    intro x v hv
    have hv' : toEuclidean v ∈ Metric.ball (0 : _) ε := by
      simpa [Euclidean.ball_eq_preimage, Metric.mem_ball] using hv
    have hvV : v ∈ V_E := by
      have := hball_sub hv'
      simpa using this
    exact hprod_sub ⟨hS_sub (mem_univ x), hvV⟩
  have hinv_S : ∀ z : DS, z ∈ range (doubleEmbed cs) → ∃! x : S, doubleEmbed cs x = z := by
    rintro z ⟨x, rfl⟩
    exact ⟨x, rfl, fun y hy ↦ doubleEmbed_injective cs hy⟩
  let unprojS : DS → S := fun z ↦
    if h : z ∈ range (doubleEmbed cs) then (hinv_S z h).choose else Classical.arbitrary S
  have hunprojS_eq : ∀ {z : DS} (hz : z ∈ range (doubleEmbed cs)),
      doubleEmbed cs (unprojS z) = z := by
    intro z hz
    dsimp only [unprojS]
    rw [dite_eq_left hz]
    exact (hinv_S z hz).choose_spec.1
  have hunprojS_contOn : ContinuousOn unprojS (range (doubleEmbed cs)) := by
    intro z hz
    rw [(isEmbedding_doubleEmbed cs).isInducing.continuousWithinAt_iff]
    refine continuousWithinAt_id.congr (fun z' hz' ↦ hunprojS_eq hz') (hunprojS_eq hz)
  let unliftPos :
      Bundle.TotalSpace E₂ νD → Bundle.TotalSpace E₂ (ContinuousMap.ofClass embedS_cm *ᵖ νD) :=
    fun p ↦ if h : p.proj ∈ range (doubleEmbed cs) then
      ⟨unprojS p.proj, cast (congrArg νD (hunprojS_eq h).symm) p.snd⟩
    else Bundle.zeroSection E₂ (ContinuousMap.ofClass embedS_cm *ᵖ νD) (Classical.arbitrary S)
  have hunliftPos_lift : ∀ p : Bundle.TotalSpace E₂ νD, p.proj ∈ range (doubleEmbed cs) →
      Bundle.Pullback.lift (ContinuousMap.ofClass embedS_cm) (unliftPos p) = p := by
    intro p hp
    dsimp only [unliftPos]
    rw [dite_eq_left hp]
    apply Bundle.TotalSpace.ext (hunprojS_eq hp)
    exact cast_heq _ _
  have hunliftPos_β : ∀ q : S × E₂, τ (α.symm (unliftPos (β q))) = q := by
    intro q
    have hmem : (β q).proj ∈ range (doubleEmbed cs) := mem_range_self _
    have heq : unliftPos (β q) = α (τ.symm q) := by
      have h1 := hunliftPos_lift (β q) hmem
      apply Bundle.TotalSpace.ext
      · exact doubleEmbed_injective cs (congrArg Bundle.TotalSpace.proj h1)
      · exact (Bundle.TotalSpace.ext_iff.1 h1).2
    rw [heq, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
  have hunliftPos_contOn : ContinuousOn unliftPos
      {p : Bundle.TotalSpace E₂ νD | p.proj ∈ range (doubleEmbed cs)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (inducing_pullbackTotalSpaceEmbedding E₂ νD
      (ContinuousMap.ofClass embedS_cm)).continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · change Continuous (fun q : {p : Bundle.TotalSpace E₂ νD | p.proj ∈ range (doubleEmbed cs)} ↦
          (unliftPos q.val).proj)
      have hproj_eq : (fun q : {p : Bundle.TotalSpace E₂ νD | p.proj ∈ range (doubleEmbed cs)} ↦
          (unliftPos q.val).proj) =
          fun q ↦ unprojS q.val.proj := by
        funext ⟨q, hq⟩
        have hq' : q.proj ∈ range (doubleEmbed cs) := hq
        dsimp only [unliftPos]
        rw [dite_eq_left hq']
      rw [hproj_eq]
      exact hunprojS_contOn.comp_continuous
        ((FiberBundle.continuous_proj E₂ νD).comp continuous_subtypeVal) (fun q ↦ q.property)
    · change Continuous (fun q : {p : Bundle.TotalSpace E₂ νD | p.proj ∈ range (doubleEmbed cs)} ↦
          Bundle.Pullback.lift (ContinuousMap.ofClass embedS_cm) (unliftPos q.val))
      have hlift_eq : (fun q : {p : Bundle.TotalSpace E₂ νD | p.proj ∈ range (doubleEmbed cs)} ↦
          Bundle.Pullback.lift (ContinuousMap.ofClass embedS_cm) (unliftPos q.val)) =
            Subtype.val := by
        funext ⟨q, hq⟩
        exact hunliftPos_lift q hq
      rw [hlift_eq]
      exact continuous_subtypeVal
  let fNorm : Bundle.TotalSpace E₂ νD → ℝ := fun p ↦
    if p.proj ∈ range (doubleEmbed cs) then ‖toEuclidean (τ (α.symm (unliftPos p))).2‖
    else ‖toEuclidean (τ (α.symm (unliftPos (ρ p)))).2‖
  have hfNorm_pos : ∀ p : Bundle.TotalSpace E₂ νD, p.proj ∈ range (doubleEmbed cs) →
      fNorm p = ‖toEuclidean (τ (α.symm (unliftPos p))).2‖ := fun p hp ↦ by
    simp only [fNorm, ite_eq_left_iff]; exact fun h ↦ (h hp).elim
  have hfNorm_neg : ∀ p : Bundle.TotalSpace E₂ νD,
      doubleSwapFun cs p.proj ∈ range (doubleEmbed cs) →
      fNorm p = ‖toEuclidean (τ (α.symm (unliftPos (ρ p)))).2‖ := by
    intro p hp
    by_cases hp' : p.proj ∈ range (doubleEmbed cs)
    · have hfix : doubleSwapFun cs p.proj = p.proj := by
        by_contra hne
        have h1 := mem_posHalfInt_union_negHalfInt_of_swap_ne cs hne
        rw [range_doubleEmbed_eq_compl_negHalfInt] at hp hp'
        rcases h1 with hpos | hneg
        · exact hp ((doubleSwap_mem_negHalfInt_iff cs).2 hpos)
        · exact hp' hneg
      rw [hfNorm_pos p hp', hρ_fix p hfix]
    · simp only [fNorm, ite_eq_right_iff]; exact fun h ↦ (hp' h).elim
  have hfNorm_cont : Continuous fNorm := by
    let Cpos : Set (Bundle.TotalSpace E₂ νD) := {p | p.proj ∈ range (doubleEmbed cs)}
    let Cneg : Set (Bundle.TotalSpace E₂ νD) :=
      {p | doubleSwapFun cs p.proj ∈ range (doubleEmbed cs)}
    have hCpos_closed : IsClosed Cpos :=
      (isClosed_range_doubleEmbed cs).preimage (FiberBundle.continuous_proj E₂ νD)
    have hCneg_closed : IsClosed Cneg :=
      (isClosed_range_doubleEmbed cs).preimage
        ((contMDiff_doubleSwapFun cs).continuous.comp (FiberBundle.continuous_proj E₂ νD))
    have hcover : Cpos ∪ Cneg = univ := by
      ext p
      simp only [mem_union, mem_univ, iff_true, Cpos, Cneg, mem_ofPred_eq,
        range_doubleEmbed_eq_compl_negHalfInt, mem_compl_iff]
      by_cases hneg : p.proj ∈ negHalfInt cs
      · right
        have hpos : doubleSwapFun cs p.proj ∈ posHalfInt cs :=
          (doubleSwap_mem_posHalfInt_iff cs).2 hneg
        exact fun hneg' ↦ disjoint_left.1 (disjoint_posHalfInt_negHalfInt cs) hpos hneg'
      · exact Or.inl hneg
    have hcont_pos : ContinuousOn fNorm Cpos :=
      (((continuous_norm.comp (toEuclidean (E := E₂)).continuous).comp (continuous_snd.comp
        (τ.continuous.comp α.symm.continuous))).comp_continuousOn hunliftPos_contOn).congr
        fun p hp ↦ hfNorm_pos p hp
    have hρ_cont : Continuous ρ :=
      (ê.contMDiff_normalBundleMap (P := E₂) (P' := E₂) ê infty_ne_zero infty_ne_zero (r := ∞)
        (by simp) (by simp) hdim hdim (contMDiff_const_smul (I := 𝓡 4) (n := ∞) (-1 : ℤˣ))
        (funext (hê_equiv (-1)))).continuous
    have hρ_maps : MapsTo ρ Cneg Cpos := by
      intro p hp
      have hp' : doubleSwapFun cs p.proj ∈ range (doubleEmbed cs) := hp
      change (ρ p).proj ∈ range (doubleEmbed cs)
      simpa [ρ, SmoothEmbedding.normalBundleMap_apply, hneg1_S] using hp'
    have hcont_neg : ContinuousOn fNorm Cneg :=
      ((((continuous_norm.comp (toEuclidean (E := E₂)).continuous).comp (continuous_snd.comp
        (τ.continuous.comp α.symm.continuous))).comp_continuousOn hunliftPos_contOn).comp
        hρ_cont.continuousOn hρ_maps).congr fun p hp ↦ hfNorm_neg p hp
    rw [← continuousOn_univ, ← hcover]
    exact hcont_pos.union_of_isClosed hcont_neg hCpos_closed hCneg_closed
  let VD : Set (Bundle.TotalSpace E₂ νD) := Ψ.source ∩ {p | fNorm p < ε}
  have hVD_open : IsOpen VD := Ψ.open_source.inter (isOpen_lt hfNorm_cont continuous_const)
  have hOD_open : IsOpen (Ψ '' VD) :=
    Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVD_open inter_subset_left
  let O : TopologicalSpace.Opens W :=
    ⟨doubleEmbed cw ⁻¹' (Ψ '' VD), hOD_open.preimage (contMDiff_doubleEmbed cw).continuous⟩
  have hmem_O : ∀ y : W, y ∈ O ↔
      ∃ q : S × E₂, q.2 ∈ Euclidean.ball (0 : E₂) ε ∧ Ψ (β q) = doubleEmbed cw y := by
    intro y
    constructor
    · rintro ⟨p, ⟨hp_src, hp_norm⟩, hp_eq⟩
      have hp_half : p.proj ∈ range (doubleEmbed cs) :=
        (hΨ_half p hp_src).1 ⟨y, hp_eq.symm⟩
      let q : S × E₂ := τ (α.symm (unliftPos p))
      have hβq : β q = p := by
        change Bundle.Pullback.lift (ContinuousMap.ofClass embedS_cm)
          (α (τ.symm (τ (α.symm (unliftPos p))))) = p
        rw [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
        exact hunliftPos_lift p hp_half
      refine ⟨q, ?_, hβq.symm ▸ hp_eq⟩
      rw [Euclidean.ball_eq_preimage, mem_preimage, Metric.mem_ball, map_zero, dist_zero_right]
      have hfn : fNorm p = ‖toEuclidean q.2‖ := hfNorm_pos p hp_half
      simpa [hfn] using hp_norm
    · rintro ⟨q, hq_ball, hq_eq⟩
      refine ⟨β q, ⟨hβ_src q.1 q.2 hq_ball, ?_⟩, hq_eq⟩
      change fNorm (β q) < ε
      rw [hfNorm_pos (β q) (mem_range_self _), hunliftPos_β q]
      simpa [Euclidean.ball_eq_preimage, Metric.mem_ball, map_zero, dist_zero_right] using hq_ball
  let R := TauCeti.radialContractionPartialDiffeomorph (0 : E₂) (n := ∞) le_rfl hεpos
  have hR_mem : ∀ v : E₂, R v ∈ Euclidean.ball (0 : E₂) ε := fun v ↦ by
    rw [← TauCeti.radialContractionPartialDiffeomorph_target (0 : E₂) (n := ∞) le_rfl hεpos]
    exact R.map_source (by simp [R])
  have hPhi_mem : ∀ q : S × E₂, Ψ (β (q.1, R q.2)) ∈ range (doubleEmbed cw) := fun q ↦
    (hΨ_half _ (hβ_src q.1 (R q.2) (hR_mem q.2))).2 (mem_range_self _)
  have hinv_W : ∀ yD : DW, yD ∈ range (doubleEmbed cw) → ∃! y : W, doubleEmbed cw y = yD := by
    rintro yD ⟨y, rfl⟩
    exact ⟨y, rfl, fun y' hy' ↦ doubleEmbed_injective cw hy'⟩
  let Φ_toW : S × E₂ → W := fun q ↦ (hinv_W _ (hPhi_mem q)).choose
  have hΦ_toW_eq : ∀ q : S × E₂, doubleEmbed cw (Φ_toW q) = Ψ (β (q.1, R q.2)) :=
    fun q ↦ (hinv_W _ (hPhi_mem q)).choose_spec.1
  have hΦ_memO : ∀ q : S × E₂, Φ_toW q ∈ O := fun q ↦
    (hmem_O _).2 ⟨(q.1, R q.2), hR_mem q.2, (hΦ_toW_eq q).symm⟩
  have hO_target : ∀ y : O, doubleEmbed cw y.val ∈ Ψ.target := by
    intro y
    obtain ⟨q, hq_ball, hq_eq⟩ := (hmem_O y.val).1 y.property
    rw [← hq_eq]
    exact Ψ.map_source (hβ_src q.1 q.2 hq_ball)
  have hO_half : ∀ y : O, (Ψ.symm (doubleEmbed cw y.val)).proj ∈ range (doubleEmbed cs) := by
    intro y
    have hsrc : Ψ.symm (doubleEmbed cw y.val) ∈ Ψ.source := Ψ.map_target (hO_target y)
    have hright : Ψ (Ψ.symm (doubleEmbed cw y.val)) = doubleEmbed cw y.val :=
      Ψ.right_inv (hO_target y)
    exact (hΨ_half _ hsrc).1 ⟨y.val, hright.symm⟩
  let Φ_inv_ball : O → S × E₂ := fun y ↦ τ (α.symm (unliftPos (Ψ.symm (doubleEmbed cw y.val))))
  have hΦ_inv_mem_ball : ∀ y : O, (Φ_inv_ball y).2 ∈ R.target := by
    intro y
    rw [TauCeti.radialContractionPartialDiffeomorph_target]
    obtain ⟨q, hq_ball, hq_eq⟩ := (hmem_O y.val).1 y.property
    have hsymm : Ψ.symm (doubleEmbed cw y.val) = β q := by
      rw [← hq_eq]
      exact Ψ.left_inv (hβ_src q.1 q.2 hq_ball)
    have hq_eq' : Φ_inv_ball y = q := by
      dsimp only [Φ_inv_ball]
      rw [hsymm, hunliftPos_β]
    rwa [hq_eq']
  let Φ_inv : O → S × E₂ := fun y ↦ ((Φ_inv_ball y).1, R.symm (Φ_inv_ball y).2)
  have hΦ_toW_smooth : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) (𝓡∂ 4) ∞ Φ_toW := by
    intro q
    refine contMDiffAt_of_comp_doubleEmbed cw ?_
    have heq : doubleEmbed cw ∘ Φ_toW = fun q' : S × E₂ ↦ Ψ (β (q'.1, R q'.2)) :=
      funext hΦ_toW_eq
    rw [heq]
    have hR_smooth : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) ∞ R := fun v ↦
      (R.contMDiffOn_toFun v (by simp [R])).contMDiffAt
        (R.open_source.mem_nhds (by simp [R]))
    have hβR : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ((𝓡 2).prod 𝓘(ℝ, E₂)) ∞
        (fun q' : S × E₂ ↦ β (q'.1, R q'.2)) q :=
      (hβ_smooth.comp (contMDiff_fst.prodMk (hR_smooth.comp contMDiff_snd))).contMDiffAt
    exact ((Ψ.contMDiffOn_toFun _ (hβ_src q.1 (R q.2) (hR_mem q.2))).contMDiffAt
      (Ψ.open_source.mem_nhds (hβ_src q.1 (R q.2) (hR_mem q.2)))).comp q hβR
  have hΦ_inv_smooth : ContMDiff (𝓡∂ 4) ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ∞ Φ_inv := by
    have hq_smooth : ContMDiff (𝓡∂ 4) ((𝓡 2).prod 𝓘(ℝ, E₂)) ∞
        (fun y : O ↦ Ψ.symm (doubleEmbed cw y.val)) := fun y ↦
      ((Ψ.contMDiffOn_invFun _ (hO_target y)).contMDiffAt
        (Ψ.open_target.mem_nhds (hO_target y))).comp y
        ((contMDiff_doubleEmbed cw).comp (contMDiff_subtypeVal (I := 𝓡∂ 4) (n := ∞))).contMDiffAt
    have hx_smooth : ContMDiff (𝓡∂ 4) (𝓡∂ 2) ∞
        (fun y : O ↦ (unliftPos (Ψ.symm (doubleEmbed cw y.val))).proj) := by
      intro y
      refine contMDiffAt_of_comp_doubleEmbed cs ?_
      have heq : doubleEmbed cs ∘ (fun y' : O ↦ (unliftPos (Ψ.symm (doubleEmbed cw y'.val))).proj) =
          fun y' : O ↦ (Ψ.symm (doubleEmbed cw y'.val)).proj := by
        funext y'
        change doubleEmbed cs (unliftPos (Ψ.symm (doubleEmbed cw y'.val))).proj = _
        have h := hunliftPos_lift (Ψ.symm (doubleEmbed cw y'.val)) (hO_half y')
        exact congrArg Bundle.TotalSpace.proj h
      rw [heq]
      exact (Bundle.contMDiff_proj νD).contMDiffAt.comp y (hq_smooth y)
    have hunlift_smooth : ContMDiff (𝓡∂ 4) ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ∞
        (fun y : O ↦ unliftPos (Ψ.symm (doubleEmbed cw y.val))) := by
      rw [Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass embedS_cm)
        (contMDiff_doubleEmbed cs)]
      refine ⟨hx_smooth, hq_smooth.congr fun y ↦ hunliftPos_lift _ (hO_half y)⟩
    have hball_smooth : ContMDiff (𝓡∂ 4) ((𝓡∂ 2).prod 𝓘(ℝ, E₂)) ∞ Φ_inv_ball :=
      τ.contMDiff.comp (α.symm.contMDiff.comp hunlift_smooth)
    intro y
    refine (contMDiffAt_fst.comp y (hball_smooth y)).prodMk ?_
    exact ((R.contMDiffOn_invFun _ (hΦ_inv_mem_ball y)).contMDiffAt
      (R.open_target.mem_nhds (hΦ_inv_mem_ball y))).comp y
      (contMDiffAt_snd.comp y (hball_smooth y))
  let Φ : (S × E₂) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 4)⟯ O :=
    { toFun := fun q ↦ ⟨Φ_toW q, hΦ_memO q⟩
      invFun := Φ_inv
      left_inv := fun q ↦ by
        have h1 : Φ_inv_ball ⟨Φ_toW q, hΦ_memO q⟩ = (q.1, R q.2) := by
          dsimp only [Φ_inv_ball]
          have hli : Ψ.symm (Ψ (β (q.1, R q.2))) = β (q.1, R q.2) :=
            Ψ.left_inv (hβ_src q.1 (R q.2) (hR_mem q.2))
          rw [hΦ_toW_eq q, hli, hunliftPos_β]
        dsimp only [Φ_inv]
        rw [h1]
        exact Prod.ext rfl (R.left_inv (by simp [R]))
      right_inv := fun y ↦ by
        apply Subtype.ext
        apply doubleEmbed_injective cw
        rw [hΦ_toW_eq]
        have hRinv : R (R.symm (Φ_inv_ball y).2) = (Φ_inv_ball y).2 :=
          R.right_inv (hΦ_inv_mem_ball y)
        change Ψ (β ((Φ_inv_ball y).1, R (R.symm (Φ_inv_ball y).2))) = doubleEmbed cw y.val
        rw [hRinv, Prod.mk.eta]
        have hβ_inv : β (Φ_inv_ball y) = Ψ.symm (doubleEmbed cw y.val) := by
          dsimp only [β, Φ_inv_ball, Function.comp_apply]
          rw [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
          exact hunliftPos_lift _ (hO_half y)
        have hri : Ψ (Ψ.symm (doubleEmbed cw y.val)) = doubleEmbed cw y.val :=
          Ψ.right_inv (hO_target y)
        rw [hβ_inv, hri]
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff O _).1 hΦ_toW_smooth
      contMDiff_invFun := hΦ_inv_smooth }
  refine ⟨O, Φ, fun x ↦ ?_⟩
  apply doubleEmbed_injective cw
  change doubleEmbed cw (Φ_toW (x, 0)) = doubleEmbed cw (e x)
  rw [hΦ_toW_eq (x, 0)]
  have hR0 : R 0 = 0 :=
    TauCeti.radialContractionPartialDiffeomorph_self (0 : E₂) (n := ∞) le_rfl hεpos
  rw [hR0, hβ_zero x, congrFun hΨexp, SmoothEmbedding.normalExp_zeroSection]
  exact doubleMapFun_comp_doubleEmbed e hb cs cw hcomp x

end MainTheorem

end ExoticS4.NeatTube
