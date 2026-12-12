/-
Balls with prescribed jets in interior charts.
-/
module

public import ExoticS4.Lib.Topology.PositiveInputJetBasic
public import ExoticS4.Lib.Topology.PositiveInputJetFibreImmersion
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction

/-!
# Balls with prescribed jets in interior charts

An interior point `p` of `N` has arbitrarily small open neighbourhoods `O` with a diffeomorphism
`Ψ : O ≃ E₃` sending `p` to `0`. Through the chart `κ = Ψ⁻¹ : E₃ → N`, every map of `D₃` of the
form `κ ∘ L ∘ val`, for an injective local diffeomorphism `L` of `E₃`, is a smooth embedding, and
its jet at the origin is read off the derivative of `L` at `0`. With `L` linear this realizes
every frame at `p` as the jet of a ball (`ExoticS4.Annular.exists_ball_jet`).
-/

@[expose] public noncomputable section

open Set Filter Function Topology TauCeti Manifold
open scoped ContDiff Manifold

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

local instance : Fact (Module.finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩

/-- The reference frame of the disc, read in `E₃` through the inclusion. -/
def frameVal (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin) :
    (Fin 3 → ℝ) ≃L[ℝ] E₃ :=
  frame.trans (subtypeValClosedBallTangentEquiv (n := 3) inputDiscOrigin)

/-- The reference frame read in `E₃` is the derivative of the inclusion applied to the frame. -/
theorem frameVal_apply (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (u : Fin 3 → ℝ) :
    frameVal frame u =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) inputDiscOrigin (frame u) := by
  have h := congrArg (fun L : TangentSpace (𝓡∂ 3) inputDiscOrigin →L[ℝ] E₃ ↦ L (frame u))
    (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 3) inputDiscOrigin)
  rw [frameVal, ContinuousLinearEquiv.trans_apply]
  exact h

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N]

omit [IsManifold I ∞ N] in
/-- The jet at the origin of a map of `D₃` read through its ambient space. -/
theorem mfderiv_comp_val_origin {k : E₃ → N} (hk : MDifferentiableAt 𝓘(ℝ, E₃) I k 0)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin) (u : Fin 3 → ℝ) :
    mfderiv (𝓡∂ 3) I (k ∘ (Subtype.val : D₃ → E₃)) inputDiscOrigin (frame u) =
      mfderiv 𝓘(ℝ, E₃) I k 0 (frameVal frame u) := by
  have hval : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E₃) (Subtype.val : D₃ → E₃) inputDiscOrigin :=
    (isImmersion_closedBall_val.contMDiff _).mdifferentiableAt (by simp)
  rw [mfderiv_comp inputDiscOrigin hk hval, frameVal_apply]
  rfl

omit [IsManifold I ∞ N] in
/-- The inverse of a chart onto `E₃`, read in `N`, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_val_comp_symm {O : TopologicalSpace.Opens N}
    (Ψ : O ≃ₘ^∞⟮I, 𝓘(ℝ, E₃)⟯ E₃) :
    IsLocalDiffeomorph 𝓘(ℝ, E₃) I ∞ (Subtype.val ∘ Ψ.symm) := fun z ↦
  IsLocalDiffeomorphAt.comp (hf := Ψ.symm.isLocalDiffeomorph z)
    (hg := isLocalDiffeomorph_subtype_val _)

omit [IsManifold I ∞ N] in
/-- The inverse of a chart onto `E₃`, read in `N`, is injective. -/
theorem injective_val_comp_symm {O : TopologicalSpace.Opens N}
    (Ψ : O ≃ₘ^∞⟮I, 𝓘(ℝ, E₃)⟯ E₃) : Injective (Subtype.val ∘ Ψ.symm) :=
  Subtype.val_injective.comp Ψ.symm.injective

omit [IsManifold I ∞ N] in
/-- The jet at the origin of a ball `κ ∘ L ∘ val` in a chart. -/
theorem mfderiv_chart_comp_val_origin {κ : E₃ → N} (hκ : MDifferentiableAt 𝓘(ℝ, E₃) I κ 0)
    {L : E₃ → E₃} {L' : E₃ →L[ℝ] E₃} (hL : HasFDerivAt L L' 0) (hL0 : L 0 = 0)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin) (u : Fin 3 → ℝ) :
    mfderiv (𝓡∂ 3) I ((κ ∘ L) ∘ (Subtype.val : D₃ → E₃)) inputDiscOrigin (frame u) =
      mfderiv 𝓘(ℝ, E₃) I κ 0 (L' (frameVal frame u)) := by
  have hκ' : MDifferentiableAt 𝓘(ℝ, E₃) I κ (L 0) := by rw [hL0]; exact hκ
  have hL' : MDifferentiableAt 𝓘(ℝ, E₃) 𝓘(ℝ, E₃) L 0 :=
    hL.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp_val_origin (hκ'.comp 0 hL') frame u, mfderiv_comp 0 hκ' hL',
    mfderiv_eq_fderiv, hL.fderiv, hL0]
  rfl

variable [T2Space N]

/-- **Balls with a prescribed jet.** Inside every neighbourhood of an interior point `p` there is
a ball centred at `p` whose derivative at the origin carries the reference frame to a prescribed
frame `A`. -/
theorem exists_ball_jet {W : Set N} (hWint : W ⊆ I.interior N) {p : N} (hW : W ∈ 𝓝 p)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (A : (Fin 3 → ℝ) ≃L[ℝ] E₃) :
    ∃ e : C^∞⟮𝓡∂ 3, D₃; I, N⟯, IsSmoothEmbedding (𝓡∂ 3) I ∞ e ∧ range e ⊆ W ∧
      e inputDiscOrigin = p ∧ ∀ u, mfderiv (𝓡∂ 3) I e inputDiscOrigin (frame u) = A u := by
  obtain ⟨O, hpO, Ψ, hOW, hΨp⟩ :=
    exists_diffeomorph_modelSpace_of_isInteriorPoint (le_refl ∞) (hWint (mem_of_mem_nhds hW)) hW
  set κ : E₃ → N := Subtype.val ∘ Ψ.symm with hκ_def
  have hκ := isLocalDiffeomorph_val_comp_symm Ψ
  have hκ0 : κ 0 = p := by
    simp only [hκ_def, Function.comp_apply, ← hΨp, Diffeomorph.symm_apply_apply]
  let D := (hκ 0).mfderivToContinuousLinearEquiv (by simp)
  let B : E₃ ≃L[ℝ] E₃ := (frameVal frame).symm.trans (A.trans D.symm)
  have hemb : IsSmoothEmbedding (𝓡∂ 3) I ∞ ((κ ∘ B) ∘ (Subtype.val : D₃ → E₃)) :=
    isSmoothEmbedding_comp_val (fun y ↦ IsLocalDiffeomorphAt.comp
        (hf := B.toDiffeomorph.isLocalDiffeomorph _) (hg := hκ _))
      (fun y ↦ hWint (hOW (Ψ.symm (B y)).property))
      ((injective_val_comp_symm Ψ).comp B.injective).injOn
  refine ⟨⟨(κ ∘ B) ∘ Subtype.val, hemb.contMDiff⟩, hemb, ?_, ?_, fun u ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hOW (Ψ.symm (B y)).property
  · change κ (B 0) = p
    rw [map_zero, hκ0]
  · change mfderiv (𝓡∂ 3) I ((κ ∘ B) ∘ Subtype.val) inputDiscOrigin (frame u) = A u
    rw [mfderiv_chart_comp_val_origin (κ := κ) (L := B) ((hκ 0).mdifferentiableAt (by simp))
      B.hasFDerivAt (map_zero B) frame u]
    have hD : ∀ v, mfderiv 𝓘(ℝ, E₃) I κ 0 v = D v := fun v ↦ rfl
    refine (hD _).trans ?_
    simp only [B, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact D.apply_symm_apply (A u)

omit [IsManifold I ∞ N] in
/-- Separate finitely many distinct points of an open set `U` in a Hausdorff space by pairwise
disjoint open neighbourhoods contained in `U`. -/
theorem exists_pairwise_disjoint_isOpen_nhds {m : ℕ} {p : Fin m → N}
    (hp : Function.Injective p) {U : Set N} (hUo : IsOpen U) (hpU : ∀ i, p i ∈ U) :
    ∃ V : Fin m → Set N,
      (∀ i, IsOpen (V i)) ∧ (∀ i, p i ∈ V i) ∧ (∀ i, V i ⊆ U) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
  have hsep (i j : Fin m) (hij : i ≠ j) :
      ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ p i ∈ A ∧ p j ∈ B ∧ Disjoint A B :=
    t2_separation (hp.ne hij)
  let V (i : Fin m) : Set N :=
    U ∩ (⋂ (j : Fin m) (hij : i ≠ j), (hsep i j hij).choose) ∩
      (⋂ (j : Fin m) (hji : j ≠ i), (hsep j i hji).choose_spec.choose)
  refine ⟨V, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine (hUo.inter (isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun hij ↦ (hsep i j hij).choose_spec.choose_spec.1)).inter
      (isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun hji ↦ (hsep j i hji).choose_spec.choose_spec.2.1)
  · refine ⟨⟨hpU i, mem_iInter.2 fun j ↦ mem_iInter.2 fun hij ↦
        (hsep i j hij).choose_spec.choose_spec.2.2.1⟩,
      mem_iInter.2 fun j ↦ mem_iInter.2 fun hji ↦
        (hsep j i hji).choose_spec.choose_spec.2.2.2.1⟩
  · exact fun x hx ↦ hx.1.1
  · refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have h1 : x ∈ (hsep i j hij).choose := mem_iInter.1 (mem_iInter.1 hxi.1.2 j) hij
    have h2 : x ∈ (hsep i j hij).choose_spec.choose := mem_iInter.1 (mem_iInter.1 hxj.2 i) hij
    exact Set.disjoint_left.1 (hsep i j hij).choose_spec.choose_spec.2.2.2.2 h1 h2

end ExoticS4.Annular
