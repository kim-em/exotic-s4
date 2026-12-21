module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.CutMorse
import ExoticS4.Lib.Movie.DistinctHeightRealization
import TauCeti.Geometry.Manifold.Sard.Basic

/-! # Excluding additional projected sheets at Morse points -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology NNReal

local notation "Ambient" => FlagAmbientSpace
local notation "Projection" => FlagProjectionSpace
local notation "Src" => 𝓘(ℝ, FlagSourcePlane)
local notation "J" => 𝓘(ℝ, Ambient)
local notation "Q" => 𝓘(ℝ, Projection)

private def forgetDepth : Ambient →L[ℝ] Projection := ContinuousLinearMap.fst ℝ _ _
private def liftProjection : Projection →L[ℝ] Ambient := (ContinuousLinearMap.id ℝ _).prod 0
private def height : Projection →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

private theorem nullSet_collisionOffsets [IsManifold Src ∞ M] [SecondCountableTopology M]
    {f : M → Projection} (hf : ContMDiff Src Q ∞ f)
    {β : M → ℝ} (hβ : ContMDiff Src 𝓘(ℝ) ∞ β) (a : Projection) :
    IsNullSet Q ((fun y => (1 - β y)⁻¹ • (f y - a)) '' {y | β y ≠ 1}) := by
  refine isNullSet_image_of_finrank_lt_finrank (I := Src) (by simp) fun y hy => ?_
  exact (((contMDiffAt_const.sub hβ.contMDiffAt).inv₀ (sub_ne_zero.mpr hy.symm)).smul
    (hf.contMDiffAt.sub contMDiffAt_const)).mdifferentiableAt (by simp)

omit [ChartedSpace FlagSourcePlane M] in
private theorem exists_cutoff_avoiding_other_sheets
    {e : M → Ambient} (he : Topology.IsEmbedding e)
    {A P : Set M} (hA : IsCompact A) (hP : P.Finite)
    {U : Set Ambient} (hU : IsOpen U) (hPU : e '' P ⊆ U)
    (hDistinct : InjOn (forgetDepth ∘ e) P)
    (hLocal : ∀ x ∈ P, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ InjOn (forgetDepth ∘ e) W) :
    ∃ B : Ambient → ℝ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ U ∧
      (∀ x ∈ P, (B ∘ e) =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ∀ x ∈ P, ∀ y ∈ A, B (e y) = 1 → forgetDepth (e y) = forgetDepth (e x) → y = x := by
  classical
  let := hP.fintype
  choose W hW hxW hInj using fun x : P => hLocal x x.property
  let D (x : P) := e '' ((A \ W x) ∩ (forgetDepth ∘ e) ⁻¹' {forgetDepth (e x)})
  have hD : IsClosed (⋃ x, D x) :=
    isClosed_iUnion_of_finite fun x =>
      (((hA.diff (hW x)).inter_right
        (isClosed_singleton.preimage (forgetDepth.continuous.comp he.continuous))).image
        he.continuous).isClosed
  have hAllowed : e '' P ⊆ U \ ⋃ x, D x := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hPU (mem_image_of_mem e hy), fun h => ?_⟩
    obtain ⟨x, hxD⟩ := mem_iUnion.mp h
    obtain ⟨z, ⟨⟨_, hzW⟩, hzProj⟩, heq⟩ := hxD
    have hzy := he.injective heq
    have hyx := hDistinct hy x.property (show forgetDepth (e y) = forgetDepth (e x) from
      hzy ▸ hzProj)
    exact hzW ((hzy.trans hyx).symm ▸ hxW x)
  obtain ⟨B, hB, hOne, hBc, hBs, _⟩ := (hP.image e).isCompact
    |>.exists_contMDiff_one_nhds_tsupport_subset J (hU.sdiff hD) hAllowed
  refine ⟨B, hB.contDiff, hBc, hBs.trans sdiff_subset, ?_, ?_⟩
  · intro x hx
    have hNear : B =ᶠ[𝓝 (e x)] (fun _ => 1) :=
      hOne.filter_mono (nhds_le_nhdsSet (mem_image_of_mem e hx))
    exact hNear.comp_tendsto (he.continuous.tendsto x)
  · intro x hx y hy hBy hProj
    let p : P := ⟨x, hx⟩
    have hmem : e y ∈ tsupport B := subset_tsupport B (by simp [Function.mem_support, hBy])
    have hyW : y ∈ W p := by
      by_contra hyW
      exact (hBs hmem).2 (mem_iUnion.mpr ⟨p, y, ⟨⟨hy, hyW⟩, hProj⟩, rfl⟩)
    exact hInj p hyW (hxW p) hProj


/-- A small supported translation near the critical set separates each Morse
point from every other sheet of the compact projected surface. The translation
preserves all the Morse germs up to the same height constant, and preserves the
planar local diffeomorphism at each critical point (F l.587–601). -/
theorem exists_relativeMorseProjectionIsolation [IsManifold Src ∞ M]
    {e : M → Ambient} (he : Manifold.IsSmoothEmbedding Src J ∞ e)
    {A : Set M} (hA : IsCompact A) {U : Set Ambient} (hU : IsOpen U)
    (hm : IsMorseOn Src (fun x => (e x).1.2.2) A)
    (hPU : e '' (criticalPoints Src (fun x => (e x).1.2.2) ∩ A) ⊆ U)
    (hDistinct : InjOn (fun x => (e x).1.2.2) (criticalPoints Src (fun x => (e x).1.2.2) ∩ A))
    (hLocal : ∀ x ∈ criticalPoints Src (fun x => (e x).1.2.2) ∩ A,
      IsLocalDiffeomorphAt Src Src ∞ (fun z => ((e z).1.1, (e z).1.2.1)) x) :
    ∃ (Ψ : Diffeotopy J ∞ Ambient) (K : Set Ambient), IsCompact K ∧ K ⊆ U ∧
      (∀ t y, y ∉ K → Ψ (t, y) = y) ∧
      let H := fun x => (Ψ.final (e x)).1.2.2
      let G := fun x => ((Ψ.final (e x)).1.1, (Ψ.final (e x)).1.2.1)
      IsMorseOn Src H A ∧
      criticalPoints Src H ∩ A = criticalPoints Src (fun x => (e x).1.2.2) ∩ A ∧
      InjOn H (criticalPoints Src H ∩ A) ∧
      (∀ x ∈ criticalPoints Src H ∩ A, IsLocalDiffeomorphAt Src Src ∞ G x) ∧
      ∀ x ∈ criticalPoints Src H ∩ A, ∀ y ∈ A, (Ψ.final (e y)).1 = (Ψ.final (e x)).1 → y = x := by
  classical
  let := he.isEmbedding.secondCountableTopology
  let f := forgetDepth ∘ e
  let H := height ∘ f
  let P := criticalPoints Src H ∩ A
  have hf : ContMDiff Src Q ∞ f := forgetDepth.contDiff.contMDiff.comp he.contMDiff
  have hH : ContMDiff Src 𝓘(ℝ) ∞ H := height.contDiff.contMDiff.comp hf
  have hP : P.Finite := finite_criticalPoints_inter_of_isMorseOn hH hA hm
  let := hP.fintype
  have hLocalProj (x : M) (hx : x ∈ P) :
      ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ InjOn f W := by
    let h := hLocal x hx
    refine ⟨h.localInverse.target, h.localInverse.open_target, h.localInverse_mem_target,
      fun y hy z hz heq => ?_⟩
    exact (h.localInverse_left_inv hy).symm.trans
      ((congrArg (fun w : Projection => h.localInverse (w.1, w.2.1)) heq).trans
        (h.localInverse_left_inv hz))
  obtain ⟨B, hB, hBc, hBs, hOne, hFixed⟩ := exists_cutoff_avoiding_other_sheets
    he.isEmbedding hA hP hU hPU (fun _ hx _ hy h => hDistinct hx hy (congrArg height h)) hLocalProj
  let β := B ∘ e
  have hβ : ContMDiff Src 𝓘(ℝ) ∞ β := hB.contMDiff.comp he.contMDiff
  have hNull : IsNullSet Q (⋃ x : P, (fun y => (1 - β y)⁻¹ • (f y - f x)) '' {y | β y ≠ 1}) :=
    IsNullSet.iUnion fun x => nullSet_collisionOffsets hf hβ (f x)
  have hStable := eventually_criticalPoints_inter_eq_add_smul hH hβ hA
    (fun x hx => ⟨1, hOne x hx⟩)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hBc hB (by simp)
  have hSmall : ∀ᶠ v : Projection in 𝓝 0, ‖liftProjection v‖₊ * L < 1 :=
    ((continuous_nnNorm.comp liftProjection.continuous).mul_const L).continuousAt.eventually
      (gt_mem_nhds (by simp))
  have hStable' := (height.continuous.tendsto 0).eventually (by simpa only [map_zero] using hStable)
  obtain ⟨v, hv, hSmallV, hStableV⟩ :=
    hNull.dense_compl.inter_nhds_nonempty (hSmall.and hStable')
  let u (z : Ambient) := B z • liftProjection v
  have hu : ContDiff ℝ ∞ u := hB.smul contDiff_const
  have hLip : LipschitzWith (‖liftProjection v‖₊ * L) u := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have hDiff : u z - u w = (B z - B w) • liftProjection v :=
      (sub_smul (B z) (B w) (liftProjection v)).symm
    rw [dist_eq_norm, hDiff, norm_smul, ← dist_eq_norm]
    simpa only [NNReal.coe_mul, coe_nnNorm, mul_comm ‖liftProjection v‖, mul_assoc] using
      mul_le_mul_of_nonneg_right (hL.dist_le_mul z w) (norm_nonneg (liftProjection v))
  obtain ⟨Ψ, hΨ⟩ := exists_displacementDiffeotopy hu hLip hSmallV
  have hProj (x : M) : (Ψ.final (e x)).1 = f x + β x • v := by
    rw [Diffeotopy.final_apply, hΨ, Set.Icc.coe_one, Real.smoothTransition.one, one_smul]
    rfl
  have hHeight : (fun x => (Ψ.final (e x)).1.2.2) = H + height v • β := by
    funext x
    change height (Ψ.final (e x)).1 = _
    rw [hProj, map_add, map_smul]
    exact congrArg (H x + ·) (mul_comm (β x) (height v))
  have hShift (x : M) (hx : x ∈ P) :
      (fun y => (Ψ.final (e y)).1.2.2) =ᶠ[𝓝 x] (fun y => H y + height v) := by
    rw [hHeight]
    exact (hOne x hx).mono fun y hy => by
      change H y + height v * β y = _
      rw [show β y = 1 from hy, mul_one]
  refine ⟨Ψ, tsupport B, hBc.isCompact, hBs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t y hy
    simp only [hΨ, u, image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero, add_zero]
  · refine isMorseOn_iff_criticalPoints.mpr ⟨?_, fun x hx hc => ?_⟩
    · rw [hHeight]
      exact (hH.add (contMDiff_const.mul hβ)).contMDiffOn
    · have hxP : x ∈ P := by
        change x ∈ criticalPoints Src H ∩ A
        rw [← hStableV, ← hHeight]
        exact ⟨hc, hx⟩
      exact (nondegenerate_add_const
        (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hxP.1) (height v))
        |>.congr_of_eventuallyEq (hShift x hxP).symm
  · exact hHeight.symm ▸ hStableV
  · rw [hHeight, hStableV]
    intro x hx y hy h
    have hx₁ : β x = 1 := (hOne x hx).eq_of_nhds
    have hy₁ : β y = 1 := (hOne y hy).eq_of_nhds
    change H x + height v * β x = H y + height v * β y at h
    rw [hx₁, hy₁, mul_one] at h
    exact hDistinct hx hy (add_right_cancel h)
  · intro x hx
    rw [hHeight, hStableV] at hx
    let w : FlagSourcePlane := (v.1, v.2.1)
    let tr : FlagSourcePlane ≃ₘ^∞⟮Src, Src⟯ FlagSourcePlane :=
      { toEquiv := Equiv.addRight w
        contMDiff_toFun :=
          (contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun z => z + w)).contMDiff
        contMDiff_invFun :=
          (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun z => z - w)).contMDiff }
    have hTr := IsLocalDiffeomorphAt.comp (hf := hLocal x hx) (hg := tr.isLocalDiffeomorph _)
    refine hTr.congr_of_eventuallyEq ?_
    refine (hOne x hx).mono fun y hy => ?_
    have hp := hProj y
    rw [show β y = 1 from hy, one_smul] at hp
    exact congrArg (fun z : Projection => (z.1, z.2.1)) hp
  · intro x hx y hy heq
    rw [hHeight, hStableV] at hx
    rw [hProj, hProj, show β x = 1 from (hOne x hx).eq_of_nhds, one_smul] at heq
    by_cases hy₁ : β y = 1
    · rw [hy₁, one_smul] at heq
      exact hFixed x hx y hy hy₁ (add_right_cancel heq)
    · exfalso
      apply hv
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, y, hy₁, ?_⟩
      have hEq : f y - f x = (1 - β y) • v := by
        rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add]
        exact heq.trans (add_comm _ _)
      change (1 - β y)⁻¹ • (f y - f x) = v
      rw [hEq, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hy₁)), one_smul]

end ExoticS4.Movie
