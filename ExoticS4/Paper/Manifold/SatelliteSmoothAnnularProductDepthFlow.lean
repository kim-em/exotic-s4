module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Smooth annular products from a depth flow

Flowing a smooth lower circle through a band gives an embedded annulus when depth
increases at unit speed. Backward flow identifies the upper boundary and, when the
lower circle parametrizes the entire lower level, the whole band
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.Satellite

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] [IsManifold J ∞ M]

variable (φ : Flow ℝ M)
  (hφ : ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
  (depth : C^∞⟮J, M; 𝓘(ℝ), ℝ⟯)
  (f : SmoothEmbedding (𝓡 1) J ∞ Circle M) {a b : ℝ} (hab : a < b)
  (hdim : Module.finrank ℝ E = 2)
  (hdepth : ∀ (w : Circle) (t : unitInterval),
    depth (φ ((b - a) * (t : ℝ)) (f w)) = a + (b - a) * (t : ℝ))

include hφ hab hdim hdepth in
private theorem isSmoothEmbedding_depthFlow :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) J ∞
      (fun p : Circle × unitInterval ↦ φ ((b - a) * (p.2 : ℝ)) (f p.1)) := by
  let A : Circle × ℝ → M := fun p ↦ φ ((b - a) * p.2) (f p.1)
  let i : Circle × unitInterval → Circle × ℝ := Prod.map id Subtype.val
  let F : Circle × unitInterval → M := A ∘ i
  have hcoe : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc
  have hi : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) ∞ i :=
    IsSmoothEmbedding.id.prodMap isSmoothEmbedding_subtypeVal_Icc
  have hA : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) J ∞ A :=
    hφ.comp ((contMDiff_const.mul contMDiff_snd).prodMk (f.contMDiff.comp contMDiff_fst))
  have hF : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) J ∞ F :=
    hA.comp hi.contMDiff
  have hinj : Injective F := by
    rintro ⟨w, s⟩ ⟨z, t⟩ heq
    have ht : s = t := by
      have hd := congrArg depth heq
      change depth (φ ((b - a) * (s : ℝ)) (f w)) =
        depth (φ ((b - a) * (t : ℝ)) (f z)) at hd
      rw [hdepth, hdepth] at hd
      apply Subtype.ext
      exact (mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel hd))
    subst t
    exact Prod.ext (f.isEmbedding.injective ((φ.toHomeomorph _).injective heq)) rfl
  let R : M → M × ℝ := fun x ↦ (φ (a - depth x) x, (depth x - a) / (b - a))
  have hR : ContMDiff J (J.prod 𝓘(ℝ)) ∞ R :=
    (hφ.comp ((contMDiff_const.sub depth.contMDiff).prodMk contMDiff_id)).prodMk
      ((depth.contMDiff.sub contMDiff_const).div_const _)
  have hRF : R ∘ F = Prod.map f (Subtype.val : unitInterval → ℝ) := by
    funext ⟨w, t⟩
    change (φ (a - depth (φ ((b - a) * (t : ℝ)) (f w)))
        (φ ((b - a) * (t : ℝ)) (f w)),
        (depth (φ ((b - a) * (t : ℝ)) (f w)) - a) / (b - a)) = (f w, (t : ℝ))
    rw [hdepth]
    apply Prod.ext
    · rw [← φ.map_add, show a - (a + (b - a) * (t : ℝ)) + (b - a) * (t : ℝ) = 0 by ring,
        φ.map_zero_apply]
    · change (a + (b - a) * (t : ℝ) - a) / (b - a) = (t : ℝ)
      rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
  have hDF (p : Circle × unitInterval) :
      Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) J F p) := by
    have hcomp : mfderiv ((𝓡 1).prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) (R ∘ F) p = _ :=
      mfderiv_comp p (hR.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
    rw [hRF, mfderiv_prodMap (f.contMDiff.mdifferentiableAt (by simp))
      (hcoe.mdifferentiableAt (by simp))] at hcomp
    intro u v huv
    have hp := DFunLike.congr_fun hcomp u
    have hq := DFunLike.congr_fun hcomp v
    have huv' := hp.trans ((congrArg (mfderiv J (J.prod 𝓘(ℝ)) R (F p)) huv).trans hq.symm)
    exact Prod.ext
      (f.isImmersion.mfderiv_injective (by simp) p.1 (congrArg Prod.fst huv'))
      ((isInvertible_mfderiv_subtypeVal_Icc p.2).injective (congrArg Prod.snd huv'))
  have hlocal (p : Circle × unitInterval) :
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) J ∞ A (i p) := by
    have hdi : Surjective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) i p) := by
      change Surjective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ))
        (Prod.map id Subtype.val) p)
      rw [mfderiv_prodMap mdifferentiableAt_id (hcoe.mdifferentiableAt (by simp)), mfderiv_id]
      rintro ⟨u, v⟩
      obtain ⟨w, hw⟩ := (isInvertible_mfderiv_subtypeVal_Icc p.2).surjective v
      exact ⟨(u, w), Prod.ext rfl hw⟩
    have hinjA : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) J A (i p)) := by
      have h := hDF p
      unfold F at h
      rw [mfderiv_comp p (hA.mdifferentiableAt (by simp))
        (hi.contMDiff.mdifferentiableAt (by simp))] at h
      intro u v huv
      obtain ⟨x, rfl⟩ := hdi u
      obtain ⟨y, rfl⟩ := hdi v
      exact congrArg _ (h huv)
    exact isLocalDiffeomorphAt_of_injective_mfderiv hA.contMDiffOn isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) hinjA
      (by simp [Module.finrank_prod, hdim])
  refine ⟨?_, (hF.continuous.isClosedEmbedding hinj).isEmbedding⟩
  refine isImmersion_iff_forall_isImmersionAt.mpr fun p ↦ ?_
  let Φ := (hlocal p).localInverse
  let Θ := Φ.symm
  let U : TopologicalSpace.Opens (Circle × ℝ) := ⟨Θ.source, Θ.open_source⟩
  let V : TopologicalSpace.Opens M := ⟨Θ.target, Θ.open_target⟩
  let W : TopologicalSpace.Opens (Circle × unitInterval) :=
    ⟨i ⁻¹' U ∩ F ⁻¹' V,
      (U.isOpen.preimage hi.contMDiff.continuous).inter (V.isOpen.preimage hF.continuous)⟩
  let wp : W :=
    ⟨p, (hlocal p).localInverse_mem_target, (hlocal p).localInverse_mem_source⟩
  let q : W → U := fun w ↦ ⟨i w, w.property.1⟩
  let ψ := Θ.toDiffeomorphSourceTarget
  have hq : IsSmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) ∞ q :=
    (hi.comp_subtypeVal W).codRestrict U (fun w ↦ w.property.1)
  let D : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] E :=
    ψ.mfderivToContinuousLinearEquiv (by simp : (∞ : ℕ∞ω) ≠ 0) (q wp)
  have hD : D '' range ((𝓡 1).prod 𝓘(ℝ)) = range J := by
    rw [((𝓡 1).prod 𝓘(ℝ)).range_eq_univ, J.range_eq_univ]
    exact image_univ_of_surjective D.surjective
  have himm := isImmersionAt_diffeomorph_comp_of_image_range_eq D hD ψ le_rfl
    (hq.isImmersion.isImmersionAt wp)
  have hcomp : IsImmersionAt ((𝓡 1).prod (𝓡∂ 1)) J ∞ ((Subtype.val : V → M) ∘ (ψ ∘ q))
      wp :=
    isImmersionAt_isLocalDiffeomorphAt_comp (isLocalDiffeomorph_subtype_val _) himm
  have heq : (Subtype.val : V → M) ∘ (ψ ∘ q) = F ∘ (Subtype.val : W → Circle × unitInterval) := by
    funext w
    have hw : Φ (F w) = i w := (hlocal p).localInverse_left_inv w.property.1
    have hΘw := congrArg Θ hw
    exact (Θ.toDiffeomorphSourceTarget_apply_coe (q w)).trans
      (hΘw.symm.trans (Φ.left_inv w.property.2))
  rw [heq] at hcomp
  exact (isImmersionAt_comp_subtypeVal_iff (U := W)).mp hcomp

/-- Given a jointly smooth flow `φ` on a boundaryless Hausdorff smooth surface, a smooth depth
function `depth`, a smooth circle embedding `f`, and `a < b` such that `depth` increases at
unit speed along the flow from `a` to `b` on `f`, flowing the lower circle across the band gives
a smooth embedding of `Circle × unitInterval`. Depth distinguishes the times, and backward flow
recovers the initial point smoothly, including at the boundary of the parameter annulus
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def smoothAnnularProductOfDepthFlow :
    SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) J ∞ (Circle × unitInterval) M :=
  let hemp := isSmoothEmbedding_depthFlow φ hφ depth f hab hdim hdepth
  ⟨⟨_, hemp.contMDiff⟩, hemp⟩

/-- Given the depth-flow hypotheses of `smoothAnnularProductOfDepthFlow`, the annular product
evaluates by flowing for the specified fraction of the traversal time
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
@[simp]
theorem smoothAnnularProductOfDepthFlow_apply (p : Circle × unitInterval) :
    smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth p =
      φ ((b - a) * (p.2 : ℝ)) (f p.1) := by rfl

/-- Given the depth-flow hypotheses of `smoothAnnularProductOfDepthFlow`, the lower endpoint has
the given lower parametrization (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem smoothAnnularProductOfDepthFlow_zero (w : Circle) :
    smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth (w, 0) = f w := by
  change φ ((b - a) * (0 : ℝ)) (f w) = f w
  rw [mul_zero, φ.map_zero_apply]

/-- Given the depth-flow hypotheses of `smoothAnnularProductOfDepthFlow`, the upper endpoint is
the lower circle flowed for the full traversal time
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem smoothAnnularProductOfDepthFlow_one (w : Circle) :
    smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth (w, 1) = φ (b - a) (f w) := by
  change φ ((b - a) * (1 : ℝ)) (f w) = φ (b - a) (f w)
  rw [mul_one]

/-- Given the depth-flow hypotheses of `smoothAnnularProductOfDepthFlow`, an upper
parametrization `g` covering `depth ⁻¹' {b}`, and backward-flow containment
`φ (-(b - a)) (g w) ∈ range f`, the upper endpoint image equals `range g`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem range_smoothAnnularProductOfDepthFlow_one {g : Circle → M}
    (hg : range g = depth ⁻¹' {b})
    (hback : ∀ w, φ (-(b - a)) (g w) ∈ range f) :
    range (fun w : Circle ↦ smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth (w, 1)) =
      range g := by
  apply Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    rw [hg]
    change depth (φ ((b - a) * ((1 : unitInterval) : ℝ)) (f w)) ∈ ({b} : Set ℝ)
    rw [hdepth, mem_singleton_iff]
    change a + (b - a) * (1 : ℝ) = b
    ring
  · rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := hback w
    refine ⟨z, ?_⟩
    change φ ((b - a) * (1 : ℝ)) (f z) = g w
    rw [mul_one, hz, ← φ.map_add, add_neg_cancel, φ.map_zero_apply]

/-- Given the depth-flow hypotheses of `smoothAnnularProductOfDepthFlow`, a lower circle
covering `depth ⁻¹' {a}`, and backward flow returning each point of `depth ⁻¹' Icc a b` to
depth `a` in time `a - depth x`, the annular product covers the entire band `depth ⁻¹' Icc a b`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem range_smoothAnnularProductOfDepthFlow
    (hf : range f = depth ⁻¹' {a})
    (hback : ∀ x ∈ depth ⁻¹' Icc a b, depth (φ (a - depth x) x) = a) :
    range (smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth) = depth ⁻¹' Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨⟨w, t⟩, rfl⟩
    change depth (φ ((b - a) * (t : ℝ)) (f w)) ∈ Icc a b
    rw [hdepth]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) t.property.1),
      by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr t.property.2)]⟩
  · intro x hx
    have hx' : depth x ∈ Icc a b := hx
    have hfx : φ (a - depth x) x ∈ range f := by
      rw [hf]
      exact mem_singleton_iff.mpr (hback x hx)
    obtain ⟨w, hw⟩ := hfx
    let t : unitInterval := ⟨(depth x - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hx'.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx'.2])⟩
    refine ⟨(w, t), ?_⟩
    change φ ((b - a) * ((depth x - a) / (b - a))) (f w) = x
    rw [hw, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), ← φ.map_add]
    rw [show depth x - a + (a - depth x) = 0 by ring, φ.map_zero_apply]

/-- Given a `C^1` complete vector field `v` with unit `depth`-derivative on `K` and an orbit
segment over `uIcc 0 t` contained in `K`, the depth increases by `t` along the global flow
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem depth_globalFlow_eq_add_of_forall_mem {v : (x : M) → TangentSpace J x}
    (hv : ContMDiff J J.tangent 1 (T% v)) (hc : IsCompleteVectorField v)
    {K : Set M} (hrate : ∀ x ∈ K, mvfderiv J (depth : M → ℝ) x (v x) = 1)
    {x : M} {t : ℝ} (hK : ∀ s ∈ uIcc 0 t, globalFlow v hv hc s x ∈ K) :
    depth (globalFlow v hv hc t x) = depth x + t := by
  have hneg : ∀ y ∈ K, mvfderiv J (-(depth : M → ℝ)) y (v y) = -1 := by
    intro y hy
    rw [mvfderiv_neg, neg_apply, hrate y hy]
  have h := apply_globalFlow_eq_sub_of_forall_mem hv hc hneg hK
  simp only [Pi.neg_apply] at h
  linarith

end ExoticS4.KnotBar.Satellite
