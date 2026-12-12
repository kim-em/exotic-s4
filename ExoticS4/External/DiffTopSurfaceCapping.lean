module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Interior
public import ExoticS4.Lib.Topology.SurfaceCap

/-!
# Capping the boundary circles of an oriented surface

This standard differential topology input supplies the intrinsic closed
surface used to compute the parity of the sheet Euler weights in
F l.1294–1306.
-/

@[expose] public section

namespace ExoticS4.External.DiffTop

open Set TauCeti
open scoped ContDiff ContinuousMap Manifold

/-- Cap each boundary circle of a compact connected oriented smooth surface
by a disk, with its orientation chosen to extend the surface orientation.
Deleting the disk centres gives a space homotopy equivalent to the original
surface, by radial retraction on the punctured disks. This is the disk case of
J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.29
(Attaching Smooth Manifolds Along Their Boundaries). Used in F l.1294–1306. -/
theorem exists_cappedSurface_withPunctureBijection (N : Type) [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) :=
  SurfaceCap.exists_capped o

/-- The punctures of the capped surface form a finite set, since they correspond
to components of the compact, locally connected boundary. Used in F l.1294–1306. -/
theorem exists_cappedSurface (N : Type) [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      P.Finite ∧ Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) := by
  obtain ⟨M, top, t2, compact, connected, charted, smooth, P, ho, h, ⟨e⟩⟩ :=
    exists_cappedSurface_withPunctureBijection N o
  let : CompactSpace ↥((𝓡∂ 2).boundary N) :=
    isCompact_iff_compactSpace.mp
      ((𝓡∂ 2).isClosed_boundary (M := N) (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact
  let : LocallyConnectedSpace ↥((𝓡∂ 2).boundary N) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let := Finite.of_injective e e.injective
  exact ⟨M, top, t2, compact, connected, charted, smooth, P, Set.toFinite P, ho, h, ⟨e⟩⟩
end ExoticS4.External.DiffTop
