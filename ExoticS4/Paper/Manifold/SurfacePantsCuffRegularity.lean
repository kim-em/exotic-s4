import ExoticS4.Paper.Manifold.SurfacePantsComplement

/-! # Regularity required of cuffs by the C7 consumer

The annular coordinates in the source input at X 1490–1496 force the
specified cuff maps themselves to be smooth embeddings. Smooth pants
coordinates together with continuous embedded cuffs alone do not give
this input.
-/

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.SurfacePantsComplement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Type*} [TopologicalSpace U] {I : ModelWithCorners ℝ E U}
  {M : Type*} [TopologicalSpace M] [ChartedSpace U M]
  {g : ℕ} {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
  {cuff : Fin (3 * g - 3) → C(Circle, M)}
  (D : SurfacePantsComplement I M legs cuff)

include D

/-- The exact cuff parametrizations required by the source consumer
are smooth (X 1490–1496). -/
theorem cuff_contMDiff (e : Fin (3 * g - 3)) : ContMDiff (𝓡 1) I ∞ (cuff e) := by
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ (D.cuffCollar e) :=
    contMDiffOn_univ.mp ((D.collar_source e) ▸ D.collar_smooth e)
  simpa only [Function.comp_def, D.collar_zero] using
    h.comp (show ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun u : Circle => (u, (0 : ℝ))) from contMDiff_id.prodMk contMDiff_const)

/-- The exact cuffs are embedded as the zero sections of their
annular coordinates (X 1490–1496). -/
theorem cuff_isEmbedding (e : Fin (3 * g - 3)) : IsEmbedding (cuff e) := by
  simpa only [Function.comp_def, D.collar_zero] using
    ((D.cuffCollar e).isOpenEmbedding (D.collar_source e)).isEmbedding.comp
      (isEmbedding_prodMkLeft (X := Circle) (0 : ℝ))

/-- On a Hausdorff surface the exact cuff embeddings are closed
(X 1490–1496). -/
theorem cuff_isClosedEmbedding [T2Space M] (e : Fin (3 * g - 3)) :
    IsClosedEmbedding (cuff e) :=
  (cuff e).continuous.isClosedEmbedding (D.cuff_isEmbedding e).injective

end ExoticS4.KnotBar.SurfacePantsComplement
