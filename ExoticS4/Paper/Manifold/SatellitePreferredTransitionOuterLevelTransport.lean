import ExoticS4.Paper.Manifold.SatellitePreferredTransitionCuffBuffer
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionOuterLevelIsotopy
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionTargetCoordinates
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic

/-!
# Conditional target coordinate change at the preferred outer levels

Given two supplied smooth isotopies straightening the parametrized outer level
circles of the preferred exterior cuff comparison, relative isotopy extension
produces a target cylinder diffeomorphism realizing those parametrizations
(X, §2.2, lines 652–656, and §2.4, lines 864–883). The physical comparison over
the open buffer is preserved by precomposing the physical parametrization with
the inverse diffeomorphism.
-/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder

/-- Given a cylinder diffeomorphism fixing the complement of the buffer image,
postcomposition preserves the buffer image
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
private theorem range_comp_eq_of_fixed_compl {A : Type*} {E : A → Cylinder}
    (H : CylinderDiff) (hfix : ∀ x ∉ range E, H x = x) :
    range (fun q ↦ H (E q)) = range E := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    by_contra hx
    exact hx ⟨q, H.injective (hfix _ hx).symm⟩
  · intro hx
    have hpre : H.symm x ∈ range E := by
      by_contra h
      have he : x = H.symm x := (H.apply_symm_apply x).symm.trans (hfix _ h)
      exact h (he ▸ hx)
    obtain ⟨q, hq⟩ := hpre
    exact ⟨q, (congrArg H hq).trans (H.apply_symm_apply x)⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Type*} [TopologicalSpace Y] {J : ModelWithCorners ℝ F Y}
  {W : Type*} [TopologicalSpace W] [ChartedSpace Y W]

/-- Given the open buffer coordinates, a smooth diffeomorphism to the physical target, and
smooth isotopies of the two parametrized outer level circles, suppose their full tracks lie in
disjoint open subsets of the buffer image away from the zero-depth circle. The transported
coordinates have the same image and the prescribed parametrizations at the signed outer levels.
Inverse precomposition of the physical target diffeomorphism preserves the physical comparison
everywhere on the open buffer. The ambient diffeomorphism fixes a neighborhood of the
zero-depth circle and is the identity off a compact subset of the two open sets
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_outerLevelTargetCoordinates
    {L R a b : ℝ} (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Cylinder} (hE : IsOpenEmbedding E)
    (hzero : ∀ w : Circle, preferredTransitionCuffCoordinates E (w, 0) = (w, 0))
    (c : Cylinder ≃ₘ⟮CylinderModel, J⟯ W)
    {f₁ g₁ f₂ g₂ : C^∞⟮𝓡 1, Circle; CylinderModel, Cylinder⟯}
    (I₁ : TauCeti.SmoothIsotopy f₁ g₁) (I₂ : TauCeti.SmoothIsotopy f₂ g₂)
    (hf₁ : ∀ w : Circle, f₁ w = preferredTransitionCuffCoordinates E (w, -R))
    (hf₂ : ∀ w : Circle, f₂ w = preferredTransitionCuffCoordinates E (w, R))
    (hg₁ : ∀ w : Circle, g₁ w = (w, a)) (hg₂ : ∀ w : Circle, g₂ w = (w, b))
    {U V : Set Cylinder} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (himage : U ∪ V ⊆ range E) (hdisj : ∀ w : Circle, (w, (0 : ℝ)) ∉ U ∪ V)
    (hI₁ : ∀ t w, I₁ (t, w) ∈ U) (hI₂ : ∀ t w, I₂ (t, w) ∈ V) :
    ∃ H : CylinderDiff, ∃ K : Set Cylinder,
      IsCompact K ∧ K ⊆ U ∪ V ∧ (∀ x ∉ K, H x = x) ∧
      (∀ w : Circle, H =ᶠ[𝓝 (w, (0 : ℝ))] id) ∧
      let E' : preferredTransitionCuffBuffer L → Cylinder := H ∘ E
      let c' := H.symm.trans c
      IsOpenEmbedding E' ∧ range E' = range E ∧
      (∀ q : preferredTransitionCuffBuffer L, c' (E' q) = c (E q)) ∧
      (∀ w : Circle, preferredTransitionCuffCoordinates E' (w, -R) = (w, a)) ∧
      (∀ w : Circle, preferredTransitionCuffCoordinates E' (w, R) = (w, b)) ∧
      (∀ w : Circle, preferredTransitionCuffCoordinates E' (w, 0) = (w, 0)) := by
  obtain ⟨H, hlower, hupper, hnear, K, hK, hKU, hfix⟩ :=
    exists_preferredTransition_outerLevelDiffeomorph I₁ I₂ hg₁ hg₂ hU hV hUV hdisj hI₁ hI₂
  have hrange := range_comp_eq_of_fixed_compl H (fun x hx ↦ hfix x fun h ↦ hx (himage (hKU h)))
  refine ⟨H, K, hK, hKU, hfix, hnear, ?_, hrange, ?_, ?_, ?_, ?_⟩
  · exact preferredTransition_targetCoordinates_isOpenEmbedding hE H
  · intro q
    simpa only [preferredTransitionCuffCoordinates_val] using
      preferredTransition_targetCoordinates_cancel E H c q
  · intro w
    have hmem : (w, -R) ∈ preferredTransitionCuffBuffer L := by
      change |-R| < L
      rwa [abs_neg, abs_of_pos hR]
    exact (preferredTransitionCuffCoordinates_targetTransport E H ⟨(w, -R), hmem⟩).trans
      ((congrArg H (hf₁ w).symm).trans (hlower w))
  · intro w
    have hmem : (w, R) ∈ preferredTransitionCuffBuffer L := by
      change |R| < L
      rwa [abs_of_pos hR]
    exact (preferredTransitionCuffCoordinates_targetTransport E H ⟨(w, R), hmem⟩).trans
      ((congrArg H (hf₂ w).symm).trans (hupper w))
  · exact preferredTransitionCuffCoordinates_fixedZero (hR.trans hRL) E H hzero
      (fun w ↦ Filter.EventuallyEq.eq_of_nhds (hnear w))

end ExoticS4.KnotBar.Satellite
