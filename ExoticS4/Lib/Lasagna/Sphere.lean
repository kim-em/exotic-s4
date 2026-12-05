/-
The skein lasagna module of the four-sphere has rank at most one.
-/
module

public import ExoticS4.Lib.Lasagna.Compress
public import ExoticS4.Lib.Lasagna.Ball
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The skein lasagna module of the four-sphere

X l.62-64: "`S₀²(S⁴) = k`, since any filling of `S⁴` misses a point, so lies in a ball and
evaluates to a multiple of the empty surface."

* `Filling.exists_notMem`: a filling of a connected four-manifold misses a point. The surface is
  nowhere dense, being cut out by a submersion; finitely many disjoint closed balls cannot cover
  a connected manifold, since one closed ball alone does not (its chart is injective on a
  neighbourhood of the closed unit ball).
* `exists_isBallChart_sphere`: a compact subset of `S⁴` missing a point `p` lies in an oriented
  embedded ball, the inverse stereographic projection from `p` rescaled, and precomposed with a
  reflection if it reverses the orientation.
* `Skein.rank_sphere_le_one`: `Module.rank k (Skein A S⁴ o c) ≤ 1`, for a lasagna algebra `A`
  whose value `A.H ∅` on the empty link is spanned by the evaluation of the empty diagram.

The lower bound `S₀²(S⁴) ≠ 0` is not proved here; it is not used by the headline, which only
needs that two linearly independent classes cannot exist in `S⁴`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4

open scoped Manifold ContDiff Topology EuclideanSpace
open Metric Set Filter TauCeti.Manifold.Orientation

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- The closed ball of a ball chart is not the whole manifold. -/
theorem IsBallChart.image_closedBall_ne_univ {β : E4 → W} (hβ : IsBallChart o β) :
    β '' closedBall (0 : E4) 1 ≠ univ := by
  obtain ⟨U, hUo, hBU, hinj, -⟩ := hβ
  intro huniv
  let e : E4 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have heU : e ∈ U := hBU (by simp [he])
  have hcont : ContinuousAt (fun t : ℝ => t • e) 1 := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[>] (1 : ℝ), t • e ∈ U := by
    have : ∀ᶠ t in 𝓝 (1 : ℝ), t • e ∈ U :=
      hcont.eventually (by simpa using hUo.mem_nhds heU)
    exact this.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htU, ht⟩ := (h1.and self_mem_nhdsWithin).exists
  have hmem : β (t • e) ∈ β '' closedBall (0 : E4) 1 := huniv ▸ mem_univ _
  obtain ⟨z, hz, hzt⟩ := hmem
  have := hinj (hBU hz) htU hzt
  rw [this, mem_closedBall, dist_zero_right, norm_smul, he, mul_one,
    Real.norm_of_nonneg (zero_le_one.trans (le_of_lt ht))] at hz
  exact absurd hz (not_le.2 ht)

/-- **A lasagna filling of a connected four-manifold misses a point** (X l.63). -/
theorem Filling.exists_notMem [T2Space W] [ConnectedSpace W] (F : Filling H W o c) :
    ∃ p : W, p ∉ F.surface.carrier ∧ ∀ i, p ∉ F.chart i '' closedBall (0 : E4) 1 := by
  by_contra hcon
  push Not at hcon
  -- The surface has empty interior.
  have hdense : ∀ x ∈ F.surface.carrier, ∀ N ∈ 𝓝 x, ∃ z ∈ N, z ∉ F.surface.carrier := by
    intro x hx N hN
    by_contra hall
    push Not at hall
    have h0 : F.surface.f =ᶠ[𝓝 x] fun _ => (0 : E2) := by
      filter_upwards [hN] with z hz using F.isFramedSurface.f_eq_zero z (hall z hz)
    have hsurj := F.isFramedSurface.submersion x hx
    rw [h0.mfderiv_eq, mfderiv_const] at hsurj
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 0 1)
    have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) = 0 := by
      rw [← hv]
      rfl
    simpa using congrArg (fun w : E2 => w 0) h1
  -- So the closed balls cover.
  have hclosed : ∀ i, IsClosed (F.chart i '' closedBall (0 : E4) 1) := fun i =>
    ((isCompact_closedBall 0 1).image_of_continuousOn (F.isBallChart i).continuousOn).isClosed
  have hcover : ∀ x : W, ∃ i, x ∈ F.chart i '' closedBall (0 : E4) 1 := by
    intro x
    by_cases hx : x ∈ F.surface.carrier
    · have hcl : IsClosed (⋃ i, F.chart i '' closedBall (0 : E4) 1) :=
        isClosed_iUnion_of_finite hclosed
      have : x ∈ closure (⋃ i, F.chart i '' closedBall (0 : E4) 1) := by
        rw [mem_closure_iff_nhds]
        intro N hN
        obtain ⟨z, hzN, hz⟩ := hdense x hx N hN
        obtain ⟨i, hi⟩ := hcon z hz
        exact ⟨z, hzN, mem_iUnion.2 ⟨i, hi⟩⟩
      rw [hcl.closure_eq] at this
      exact mem_iUnion.1 this
    · exact hcon x hx
  -- By connectedness there is only one ball, and it is everything.
  obtain ⟨x₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨i₀, -⟩ := hcover x₀
  have hT : IsClosed (⋃ j : {j // j ≠ i₀}, F.chart j '' closedBall (0 : E4) 1) :=
    isClosed_iUnion_of_finite fun j => hclosed j
  have hone : ∀ j, j = i₀ := by
    by_contra hj
    push Not at hj
    obtain ⟨j, hj⟩ := hj
    have := (isPreconnected_closed_iff.1 (isPreconnected_univ (α := W))) _ _ (hclosed i₀) hT
      (fun x _ => by
        obtain ⟨i, hi⟩ := hcover x
        by_cases h : i = i₀
        · exact .inl (h ▸ hi)
        · exact .inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩))
      ⟨F.chart i₀ 0, mem_univ _, 0, by simp, rfl⟩
      ⟨F.chart j 0, mem_univ _, mem_iUnion.2 ⟨⟨j, hj⟩, 0, by simp, rfl⟩⟩
    obtain ⟨x, -, hx₁, hx₂⟩ := this
    obtain ⟨⟨j', hj'⟩, hx₂⟩ := mem_iUnion.1 hx₂
    exact disjoint_left.1 (F.disjoint hj') hx₂ hx₁
  refine (F.isBallChart i₀).image_closedBall_ne_univ (eq_univ_of_forall fun x => ?_)
  obtain ⟨i, hi⟩ := hcover x
  exact hone i ▸ hi

instance : ConnectedSpace S4 := standardS4.connected

/-- **A compact subset of `S⁴` missing a point lies in an oriented embedded ball**: the inverse
stereographic projection from the missed point, rescaled, and precomposed with a reflection if
it reverses the orientation. -/
theorem exists_isBallChart_sphere (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4))
    {K : Set S4} (hK : IsCompact K) {p : S4} (hp : p ∉ K) :
    ∃ β : E4 → S4, IsBallChart o β ∧ K ⊆ β '' ball (0 : E4) (1 / 2) := by
  let σ : OpenPartialHomeomorph S4 E4 := chartAt E4 (-p)
  have hsrc : σ.source = {p}ᶜ := by
    change (stereographic' 4 (- -p)).source = _
    rw [stereographic'_source, neg_neg]
  have htgt : σ.target = univ := stereographic'_target _
  have hmax : σ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S4 := IsManifold.chart_mem_maximalAtlas (-p)
  have hKsrc : K ⊆ σ.source := fun x hx => hsrc ▸ fun h => hp (h ▸ hx)
  obtain ⟨R₀, hR₀⟩ := (hK.image_of_continuousOn
    (σ.continuousOn.mono hKsrc)).isBounded.subset_ball (0 : E4)
  have hR : 0 < 2 * max R₀ 1 := by positivity
  let β₀ : E4 → S4 := σ.symm ∘ scaleDiffeo (2 * max R₀ 1) hR
  have hloc₀ : ∀ y, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β₀ y := fun y =>
    ((scaleDiffeo (2 * max R₀ 1) hR).isLocalDiffeomorph y).comp
      (hg := σ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hmax (htgt ▸ mem_univ _))
  have hinj₀ : Function.Injective β₀ := by
    intro y y' h
    have := σ.symm.injOn (by simp [htgt]) (by simp [htgt]) h
    exact (scaleDiffeo (2 * max R₀ 1) hR).injective this
  have hK₀ : ∀ x ∈ K, ∃ z : E4, ‖z‖ < 1 / 2 ∧ β₀ z = x := by
    intro x hx
    have h1 : ‖σ x‖ < max R₀ 1 :=
      (mem_ball_zero_iff.1 (hR₀ ⟨x, hx, rfl⟩)).trans_le (le_max_left _ _)
    refine ⟨(2 * max R₀ 1)⁻¹ • σ x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]
      linarith
    · have : scaleDiffeo (2 * max R₀ 1) hR ((2 * max R₀ 1)⁻¹ • σ x) = σ x := by
        rw [scaleDiffeo_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      change σ.symm (scaleDiffeo (2 * max R₀ 1) hR ((2 * max R₀ 1)⁻¹ • σ x)) = x
      rw [this]
      exact σ.left_inv (hKsrc hx)
  have hd : ∀ y, (mfderiv (𝓡 4) (𝓡 4) β₀ y).IsInvertible := fun y =>
    (hloc₀ y).isInvertible_mfderiv (by simp)
  have hiff : ∀ a b, IsOrientationPreservingAt stdOrientation o β₀ a ↔
      IsOrientationPreservingAt stdOrientation o β₀ b := fun a b =>
    isPreconnected_univ.isOrientationPreservingAt_iff
      (fun x _ => (hloc₀ x).contMDiffAt.of_le (by simp)) (fun x _ => hd x) stdOrientation o
      (mem_univ a) (mem_univ b)
  have key : ∃ L : E4 ≃ₗᵢ[ℝ] E4,
      ∀ y, IsOrientationPreservingAt stdOrientation o (β₀ ∘ L) y := by
    obtain ⟨e, he⟩ := hd 0
    rcases isOrientationPreservingAt_or_isOrientationReversingAt stdOrientation o β₀ 0 e he
      with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ E4, fun y => (hiff 0 y).1 h⟩
    · have hrev : ∀ z, IsOrientationReversingAt stdOrientation o β₀ z := by
        intro z
        obtain ⟨ez, hez⟩ := hd z
        rcases isOrientationPreservingAt_or_isOrientationReversingAt stdOrientation o β₀ z ez hez
          with h' | h'
        · exact absurd ⟨(hiff 0 z).2 h', h⟩
            (not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _)
        · exact h'
      let e₀ : E4 := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := by
        intro h0
        simpa [e₀] using congrArg (fun w : E4 => w 0) h0
      let L : E4 ≃ₗᵢ[ℝ] E4 := (ℝ ∙ e₀)ᗮ.reflection
      have hdet : LinearMap.det ((L.toContinuousLinearEquiv : E4 ≃L[ℝ] E4) : E4 →ₗ[ℝ] E4) < 0 := by
        have h1 := Submodule.det_reflection (𝕜 := ℝ) ((ℝ ∙ e₀)ᗮ : Submodule ℝ E4)
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he₀, pow_one] at h1
        have h2 : ((L.toContinuousLinearEquiv : E4 ≃L[ℝ] E4) : E4 →ₗ[ℝ] E4) =
            ((ℝ ∙ e₀)ᗮ.reflection).toLinearMap := rfl
        rw [h2, h1]
        norm_num
      exact ⟨L, fun y => isOrientationPreservingAt_comp_of_det_neg
        (L := L.toContinuousLinearEquiv) (hrev (L y)) hdet⟩
  obtain ⟨L, hL⟩ := key
  refine ⟨β₀ ∘ L, ⟨univ, isOpen_univ, subset_univ _, (hinj₀.comp L.injective).injOn,
    fun y _ => ⟨?_, hL y⟩⟩, fun x hx => ?_⟩
  · exact (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph y).comp
      (hg := hloc₀ (L y))
  · obtain ⟨z, hz, rfl⟩ := hK₀ x hx
    exact ⟨L.symm z, by simpa [mem_ball_zero_iff] using hz, by simp⟩

namespace Skein

variable {k : Type} [Field k]

/-- **The skein lasagna module of `S⁴` has rank at most one** (X l.62-64), for a lasagna algebra
whose value on the empty link is spanned by the evaluation of the empty diagram (for Khovanov
homology, `Kh(∅) = k`). Every filling misses a point, so lies in a ball, so is a multiple of the
empty filling. -/
theorem rank_sphere_le_one (A : LasagnaAlgebra k)
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : k, v = a • A.ev (Filling.emptyBall A.H))
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    Module.rank k (Skein A S4 o c) ≤ 1 := by
  have hc : ∀ᶠ x in cocompact S4, (0 : E2) = c.f x ∧ x ∉ c.carrier := by simp
  rw [rank_le_one_iff]
  refine ⟨mk (Filling.empty A.H o c hc), fun v => ?_⟩
  have hle : (⊤ : Submodule k (Skein A S4 o c)) ≤
      Submodule.span k {mk (Filling.empty A.H o c hc)} := by
    rw [← span_range_mk, Submodule.span_le]
    rintro _ ⟨F, rfl⟩
    obtain ⟨p, hp, hpB⟩ := F.exists_notMem
    have hKc : IsCompact (F.surface.carrier ∪ ⋃ i, F.chart i '' closedBall (0 : E4) 1) :=
      F.isFramedSurface.isClosed.isCompact.union (isCompact_iUnion fun i =>
        (isCompact_closedBall 0 1).image_of_continuousOn (F.isBallChart i).continuousOn)
    obtain ⟨β, hβ, hKβ⟩ := exists_isBallChart_sphere o hKc (p := p) (by
      rintro (h | h)
      · exact hp h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hpB i hi)
    obtain ⟨a, ha⟩ := exists_mk_eq_smul_mk_empty hA hc F hβ (by norm_num : (1 / 2 : ℝ) < 1)
      (subset_union_left.trans hKβ)
      (fun i => ((subset_iUnion _ i).trans subset_union_right).trans hKβ)
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.1 (hle Submodule.mem_top)

/-- The rank bound for the bundled standard four-sphere `standardS4`. -/
theorem rank_standardS4_le_one (A : LasagnaAlgebra k)
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : k, v = a • A.ev (Filling.emptyBall A.H))
    (o : standardS4.Orientation) (c : SurfaceData standardS4) :
    Module.rank k (Skein A standardS4 o c) ≤ 1 :=
  rank_sphere_le_one A hA o c

end Skein

end ExoticS4
