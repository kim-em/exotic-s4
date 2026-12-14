module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Smooth isotopy from an embedded annular product

Given a smooth annular product embedding, slicing it gives a smooth isotopy of its boundary
parametrizations with compact track equal to the annulus. This provides input to relative
isotopy extension for the preferred outer level circles (X, §2.2, lines 652–656,
and §2.4, lines 864–883).
-/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.Satellite

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] [IsManifold J ∞ M]

variable (P : SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) J ∞ (Circle × unitInterval) M)

/-- Given a smooth annular product embedding and a time, restricting to that circle gives a
smooth embedding (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem isSmoothEmbedding_smoothAnnularProductSlice (t : unitInterval) :
    IsSmoothEmbedding (𝓡 1) J ∞ (fun w : Circle ↦ P (w, t)) := by
  let i : Circle → Circle × unitInterval := fun w ↦ (w, t)
  have hi : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) ∞ i :=
    contMDiff_id.prodMk contMDiff_const
  have hfst : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) ∞
      (Prod.fst : Circle × unitInterval → Circle) := contMDiff_fst
  refine ⟨(P.contMDiff.comp hi).isImmersion_of_injective_mfderiv (by simp) ?_,
    P.isEmbedding.comp (isEmbedding_prodMkLeft t)⟩
  intro w
  have hleft := mfderiv_comp w (hfst.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))
  change mfderiv (𝓡 1) (𝓡 1) id w = _ at hleft
  rw [mfderiv_id] at hleft
  have hinj : Function.Injective (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) i w) := by
    intro u v huv
    have hu := DFunLike.congr_fun hleft u
    have hv := DFunLike.congr_fun hleft v
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, huv] at hu hv
    exact hu.trans hv.symm
  rw [mfderiv_comp w (P.contMDiff.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))]
  exact (P.isImmersion.mfderiv_injective (by simp) (i w)).comp hinj

/-- Given a jointly smooth annular product embedding and its pointwise endpoint identities,
construct a smooth isotopy with those endpoint parametrizations (X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
def smoothIsotopyOfSmoothAnnularProduct {f g : C^∞⟮𝓡 1, Circle; J, M⟯}
    (h₀ : ∀ w, P (w, 0) = f w) (h₁ : ∀ w, P (w, 1) = g w) : SmoothIsotopy f g where
  toContMDiffMap := ⟨fun p ↦ P (p.2, p.1),
    P.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)⟩
  map_zero_left := h₀
  map_one_left := h₁
  isSmoothEmbedding := isSmoothEmbedding_smoothAnnularProductSlice P

/-- Given a smooth annular product embedding and its endpoint identities, the sliced isotopy
evaluates the product at the corresponding circle
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
@[simp]
theorem smoothIsotopyOfSmoothAnnularProduct_apply {f g : C^∞⟮𝓡 1, Circle; J, M⟯}
    (h₀ : ∀ w, P (w, 0) = f w) (h₁ : ∀ w, P (w, 1) = g w) (p : unitInterval × Circle) :
    smoothIsotopyOfSmoothAnnularProduct P h₀ h₁ p = P (p.2, p.1) := (rfl)

/-- Given a smooth annular product embedding and its endpoint identities, the isotopy track
is exactly the image of the supplied annular product
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem range_smoothIsotopyOfSmoothAnnularProduct {f g : C^∞⟮𝓡 1, Circle; J, M⟯}
    (h₀ : ∀ w, P (w, 0) = f w) (h₁ : ∀ w, P (w, 1) = g w) :
    range (smoothIsotopyOfSmoothAnnularProduct P h₀ h₁) = range P := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t, w⟩, rfl⟩
    exact ⟨(w, t), rfl⟩
  · rintro _ ⟨⟨w, t⟩, rfl⟩
    exact ⟨(t, w), rfl⟩

/-- Given a smooth annular product embedding, its endpoint identities and a set containing
its image, the full track of the sliced isotopy is compact and lies in that set (X, §2.2, lines
652–656, and §2.4, lines 864–883). -/
theorem compact_track_smoothIsotopyOfSmoothAnnularProduct {f g : C^∞⟮𝓡 1, Circle; J, M⟯}
    (h₀ : ∀ w, P (w, 0) = f w) (h₁ : ∀ w, P (w, 1) = g w) {U : Set M}
    (hU : range P ⊆ U) :
    IsCompact (range (smoothIsotopyOfSmoothAnnularProduct P h₀ h₁)) ∧
      range (smoothIsotopyOfSmoothAnnularProduct P h₀ h₁) ⊆ U := by
  rw [range_smoothIsotopyOfSmoothAnnularProduct]
  exact ⟨isCompact_range P.contMDiff.continuous, hU⟩

end ExoticS4.KnotBar.Satellite
