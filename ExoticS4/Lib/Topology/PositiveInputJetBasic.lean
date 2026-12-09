/-
Basic facts on the centre jets of positive input balls.
-/
module

public import ExoticS4.Lib.Annular.FramedExterior

import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Centre jets of positive input balls

The jet of a ball configuration records, for each ball, the image of the origin and the
derivative there composed with the reference frame of the disc. A tuple of smooth embeddings with
disjoint images in the allowed region is a positive input configuration as soon as its jets form
an oriented frame configuration: orientation preservation at the origin propagates over the
connected disc (`IsPreconnected.isOrientationPreservingAt_iff`).

## Main results

* `ExoticS4.Annular.positiveInputJet_val_proj`, `ExoticS4.Annular.positiveInputJet_frameEquiv`:
  the centre and frame of a jet.
* `ExoticS4.Annular.positiveInputJet_eq_iff`: equality of a jet with a frame configuration.
* `ExoticS4.Annular.PositiveInputConfiguration.ofJet`: build a configuration from embeddings
  whose jets are an oriented frame configuration.
-/

@[expose] public noncomputable section

open Set Function TauCeti Manifold TauCeti.Manifold.Orientation
open scoped ContDiff Manifold

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N]
  {n : ℕ} {U : Set N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
  {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin}

/-- Frames are determined by their base point and their values. -/
theorem frameBundle_ext {v w : FrameBundle ℝ 3 E₃ (TangentSpace I (M := N))}
    (h : v.proj = w.proj) (hf : ∀ u, (v.frameEquiv u : E₃) = (w.frameEquiv u : E₃)) : v = w := by
  rw [← FrameBundle.mk_frameEquiv v, ← FrameBundle.mk_frameEquiv w]
  obtain ⟨⟨x, f⟩, hv⟩ := v
  obtain ⟨⟨y, g⟩, hw⟩ := w
  change x = y at h
  subst h
  exact congrArg _ (ContinuousLinearEquiv.ext (funext hf))

/-- The centre of the jet of a ball is the image of the origin. -/
theorem positiveInputJet_val_proj (balls : PositiveInputConfiguration n U disc ambient)
    (i : Fin n) :
    ((positiveInputJet (coordinates := coordinates) frame hframe balls).val i).proj =
      balls.val i inputDiscOrigin :=
  rfl

/-- The frame of the jet of a ball is its derivative at the origin applied to the reference
frame. -/
theorem positiveInputJet_frameEquiv (balls : PositiveInputConfiguration n U disc ambient)
    (i : Fin n) (u : Fin 3 → ℝ) :
    (((positiveInputJet (coordinates := coordinates) frame hframe balls).val i).frameEquiv u :
      E₃) = mfderiv (𝓡∂ 3) I (balls.val i) inputDiscOrigin (frame u) := by
  have h :=
    (isOrientationPreservingAt_iff disc ambient (balls.val i) inputDiscOrigin).mp
      ((balls.property.1 i).2.2 inputDiscOrigin)
  change (FrameBundle.mk (balls.val i inputDiscOrigin) (frame.trans h.choose)).frameEquiv u = _
  rw [FrameBundle.frameEquiv_mk]
  exact congrArg (· (frame u)) h.choose_spec.1

/-- A jet equals a frame configuration exactly when the centres and the frames agree. -/
theorem positiveInputJet_eq_iff (balls : PositiveInputConfiguration n U disc ambient)
    (c : LinearInputConfiguration n U coordinates ambient) :
    positiveInputJet frame hframe balls = c ↔ ∀ i, balls.val i inputDiscOrigin = (c.val i).proj ∧
      ∀ u, mfderiv (𝓡∂ 3) I (balls.val i) inputDiscOrigin (frame u) =
        ((c.val i).frameEquiv u : E₃) := by
  constructor
  · rintro rfl i
    exact ⟨rfl, fun u ↦ (positiveInputJet_frameEquiv balls i u).symm⟩
  · intro h
    refine Subtype.ext (funext fun i ↦ frameBundle_ext (h i).1 fun u ↦ ?_)
    rw [positiveInputJet_frameEquiv]
    exact (h i).2 u

omit [IsManifold I ∞ N] in
/-- An immersion of the closed `3`-ball has invertible derivatives. -/
theorem isInvertible_mfderiv_of_isImmersion {e : D₃ → N}
    (he : IsImmersion (𝓡∂ 3) I ∞ e) (x : D₃) :
    (mfderiv (𝓡∂ 3) I e x).IsInvertible := by
  have hinj : Injective (mfderiv (𝓡∂ 3) I e x) := he.mfderiv_injective (by simp) x
  let L : E₃ →ₗ[ℝ] E₃ := (mfderiv (𝓡∂ 3) I e x).toLinearMap
  let L' : E₃ ≃ₗ[ℝ] E₃ := LinearEquiv.ofInjectiveEndo L hinj
  exact ⟨L'.toContinuousLinearEquiv, ContinuousLinearMap.ext fun v ↦ rfl⟩

include hframe in
/-- An immersion of the closed `3`-ball whose derivative at the origin carries the reference frame
to an oriented frame preserves orientations everywhere. -/
theorem isOrientationPreservingAt_of_isImmersion {e : D₃ → N}
    (he : IsImmersion (𝓡∂ 3) I ∞ e) (A : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace I (e inputDiscOrigin))
    (hA : ∀ u, mfderiv (𝓡∂ 3) I e inputDiscOrigin (frame u) = A u)
    (hor : _root_.Orientation.map (Fin 3) A.toLinearEquiv coordinates =
      ambient.orientationAt (e inputDiscOrigin)) (x : D₃) :
    IsOrientationPreservingAt disc ambient e x := by
  have hcont : ∀ y ∈ (univ : Set D₃), ContMDiffAt (𝓡∂ 3) I 1 e y := fun y _ ↦
    (he.contMDiff.of_le (by simp)) y
  have hd : ∀ y ∈ (univ : Set D₃), (mfderiv (𝓡∂ 3) I e y).IsInvertible := fun y _ ↦
    isInvertible_mfderiv_of_isImmersion he y
  have : PreconnectedSpace D₃ :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E₃) 1).isPreconnected
  have hconn : IsPreconnected (univ : Set D₃) := isPreconnected_univ
  refine (hconn.isOrientationPreservingAt_iff hcont hd disc ambient (mem_univ inputDiscOrigin)
    (mem_univ x)).1 ?_
  -- At the origin the derivative is `A ∘ frame⁻¹`.
  let d : TangentSpace (𝓡∂ 3) inputDiscOrigin ≃L[ℝ] TangentSpace I (e inputDiscOrigin) :=
    frame.symm.trans A
  have hd0 : (d : TangentSpace (𝓡∂ 3) inputDiscOrigin →L[ℝ] TangentSpace I (e inputDiscOrigin)) =
      mfderiv (𝓡∂ 3) I e inputDiscOrigin := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u, rfl⟩ := frame.surjective v
    simp [d, hA]
  refine (isOrientationPreservingAt_iff_of_coe_eq disc ambient e _ d hd0).2 ?_
  rw [← hframe, ← _root_.Orientation.map_trans, ← hor]
  congr 2
  ext u
  simp [d]

/-- Smooth embeddings with disjoint images in the allowed region, whose jets are an oriented frame
configuration, form a positive input configuration with that jet. -/
def PositiveInputConfiguration.ofJet (e : Fin n → C^∞⟮𝓡∂ 3, D₃; I, N⟯)
    (he : ∀ i, IsSmoothEmbedding (𝓡∂ 3) I ∞ (e i)) (hU : ∀ i, range (e i) ⊆ U)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (c : LinearInputConfiguration n U coordinates ambient)
    (hc : ∀ i, e i inputDiscOrigin = (c.val i).proj ∧
      ∀ u, mfderiv (𝓡∂ 3) I (e i) inputDiscOrigin (frame u) = ((c.val i).frameEquiv u : E₃)) :
    {b : PositiveInputConfiguration n U disc ambient // positiveInputJet frame hframe b = c} := by
  refine ⟨⟨e, fun i ↦ ⟨he i, hU i, fun x ↦ ?_⟩, hdisj⟩, ?_⟩
  · obtain ⟨h0, hfr⟩ := hc i
    let A : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace I (e i inputDiscOrigin) := (c.val i).frameEquiv
    refine isOrientationPreservingAt_of_isImmersion (hframe := hframe) (he i).isImmersion A
      hfr ?_ x
    have := ((c.property).1 i).2
    exact (congrArg (fun p ↦ _root_.Orientation.map (Fin 3) A.toLinearEquiv coordinates =
      ambient.orientationAt p) h0).mpr this
  · exact (positiveInputJet_eq_iff _ c).2 hc

end ExoticS4.Annular
