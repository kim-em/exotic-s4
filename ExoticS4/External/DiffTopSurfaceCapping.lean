module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Interior
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Capping the boundary circles of an oriented surface

This standard differential topology input supplies the intrinsic closed
surface used to compute the parity of the sheet Euler weights in
F l.1294–1306.

## Status

The boundary of a compact manifold with boundary is compact and has only finitely many
connected components (`isCompact_boundary`, `finite_connectedComponents_boundary`); those
parts of the capping argument are proved below. What is missing for the capping theorem
itself is a smooth classification of compact `1`-manifolds — every boundary component is
diffeomorphic to a circle — together with gluing the disks onto the boundary and transporting
the orientation. Neither exists in Mathlib or TauCeti at the pinned revisions; see
`exists_cappedSurface_withPunctureBijection` below and the discharge log
(`blueprint/difftop-discharge-log.md`).
-/

@[expose] public section

namespace ExoticS4.External.DiffTop

open Set TauCeti
open scoped ContDiff ContinuousMap Manifold

/-- The boundary of a compact manifold with boundary is compact. -/
theorem isCompact_boundary {n : ℕ} {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N] :
    IsCompact ((𝓡∂ (n + 1)).boundary N) :=
  (ModelWithCorners.isClosed_boundary_of_finiteDimensional (I := 𝓡∂ (n + 1)) (M := N)).isCompact

/-- The boundary of a compact manifold with boundary is compact. -/
instance compactSpace_boundary {n : ℕ} {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N] :
    CompactSpace ↥((𝓡∂ (n + 1)).boundary N) :=
  isCompact_iff_compactSpace.mp isCompact_boundary

/-- The boundary of a manifold with boundary is locally connected. -/
instance locallyConnectedSpace_boundary {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N] :
    LocallyConnectedSpace ↥((𝓡∂ (n + 1)).boundary N) := by
  have : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ ((𝓡∂ (n + 1)).boundary N) :=
    TauCeti.isManifold_boundary (n := n) (k := ∞) N
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) _

/-- The boundary of a compact manifold with boundary has finitely many connected components. -/
theorem finite_connectedComponents_boundary {n : ℕ} {N : Type*} [TopologicalSpace N]
    [CompactSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N] :
    Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary N)) := by
  have := compactSpace_boundary (n := n) (N := N)
  have := locallyConnectedSpace_boundary (n := n) (N := N)
  infer_instance

/-- Cap each boundary circle of a compact connected oriented smooth surface
by a disk, with its orientation chosen to extend the surface orientation.
Deleting the disk centres gives a space homotopy equivalent to the original
surface, by radial retraction on the punctured disks. This is the disk case of
J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.29
(Attaching Smooth Manifolds Along Their Boundaries). Used in F l.1294–1306. -/
theorem exists_cappedSurface_withPunctureBijection (N : Type) [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) := by
  sorry

/-- The punctures of the capped surface form a finite set, since they correspond
to components of the compact, locally connected boundary. Used in F l.1294–1306. -/
theorem exists_cappedSurface (N : Type) [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      P.Finite ∧ Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) := by
  obtain ⟨M, top, t2, compact, connected, charted, smooth, P, ho, h, ⟨e⟩⟩ :=
    exists_cappedSurface_withPunctureBijection N o
  have : Finite (ConnectedComponents ((𝓡∂ 2).boundary N)) :=
    finite_connectedComponents_boundary (N := N)
  have : Finite ↥P := Finite.of_injective e e.injective
  exact ⟨M, top, t2, compact, connected, charted, smooth, P, Set.toFinite P, ho, h, ⟨e⟩⟩

end ExoticS4.External.DiffTop
