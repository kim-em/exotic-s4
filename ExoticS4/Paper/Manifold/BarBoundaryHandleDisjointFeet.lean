import ExoticS4.Paper.Manifold.BarBoundaryHandleTransport

/-! # Disjoint boundary-handle feet after collar transport

The fixed closed set may be the union of the old compression-handle
attachments. This is the disjointness used in X l.1448–1451, 3421–3425 and
3532–3541. The negative product collar and its avoidance are supplied here;
this lemma does not construct a splitting or an attached handle.
-/

open Set Topology Manifold
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

variable {S M : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [TopologicalSpace M] [ChartedSpace (ℂ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Carry two disjoint compact feet up a supplied smooth negative collar,
fixing the old attachment set and keeping the transported feet disjoint
from it (X l.1448–1451, 3421–3425, 3532–3541). -/
theorem exists_move_disjoint_boundaryHandle_feet
    (e : OpenPartialHomeomorph (S × ℝ) M) (he : e.source = univ)
    (sm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ e e.source)
    (si : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (feet : Fin 2 → Set S) (hfeet : ∀ i, IsCompact (feet i))
    (hdisjoint : Pairwise fun i j ↦ Disjoint (feet i) (feet j))
    {fixed : Set M} (hf : IsClosed fixed) (a b : ℝ)
    (havoid : ∀ (t : I) i x, x ∈ feet i → e (x, a + (b - a) * t.val) ∉ fixed) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, ℂ × ℝ) ∞ M,
      (∀ (t : I) y, y ∈ fixed → Φ (t, y) = y) ∧
      (∀ i x, x ∈ feet i → Φ (1, e (x, a)) = e (x, b)) ∧
      (Pairwise fun i j ↦ Disjoint
        ((fun x ↦ e (x, b)) '' feet i) ((fun x ↦ e (x, b)) '' feet j)) ∧
      (∀ i, Disjoint ((fun x ↦ e (x, b)) '' feet i) fixed) := by
  obtain ⟨Φ, _, _, _, htrack, hfix⟩ :=
    exists_move_boundaryHandle_feet e he sm si (isCompact_iUnion hfeet) hf a b
      (fun t x hx ↦ (mem_iUnion.mp hx).elim (fun i hi ↦ havoid t i x hi))
  refine ⟨Φ, hfix, ?_, ?_, ?_⟩
  · exact fun i x hx ↦ by simpa using htrack 1 x (mem_iUnion.mpr ⟨i, hx⟩)
  · exact fun i j hij ↦ disjoint_image_of_injective
      (fun x y h ↦ congrArg Prod.fst ((e.isOpenEmbedding he).injective h)) (hdisjoint hij)
  · exact fun i ↦ disjoint_left.mpr fun _ hy hfixed ↦
      hy.elim fun x hx ↦
        (show e (x, b) ∉ fixed from by simpa using havoid (1 : I) i x hx.1)
          ((congrArg (fun z ↦ z ∈ fixed) hx.2).mpr hfixed)

end ExoticS4.KnotBar
