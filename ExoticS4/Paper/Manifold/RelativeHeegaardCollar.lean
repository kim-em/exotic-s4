import ExoticS4.Paper.Manifold.RelativeHeegaard
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Collar.Shrink

/-! # Smooth collars avoiding the exterior compression disks

X l.1445–1451. The old co-core neighborhoods lie in the intrinsic interior.
Shrinking the proved smooth boundary collar therefore puts its whole image
in the negative side, away from all the old negative co-core neighborhoods.
This is a collar near the original boundary, rather than a product extending
to the Heegaard surface.
-/

open Set Topology Filter Manifold TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The union of the closed co-core neighborhoods (X l.1445–1451). -/
def RelativeHeegaardDiskSystem.neighborhoods {g n : ℕ}
    {S : RelativeHeegaardSurface M g} {side : Set M}
    (D : RelativeHeegaardDiskSystem S side n) : Set M :=
  ⋃ i, D.disk i '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- Every co-core chart has image in the intrinsic interior, by invariance
of the boundary in dimension three (X l.1445–1451). -/
theorem RelativeHeegaardDiskSystem.neighborhoods_subset_interior {g n : ℕ}
    {S : RelativeHeegaardSurface M g} {side : Set M}
    (D : RelativeHeegaardDiskSystem S side n) :
    D.neighborhoods ⊆ (𝓡∂ 3).interior M := by
  intro x hx
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
  apply ((D.disk i).isInteriorPoint_iff 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) (by simp)
    (D.source_contains i hy)).mp
  exact BoundarylessManifold.isInteriorPoint

/-- The finitely many closed co-core neighborhoods form a compact set
(X l.1445–1451). -/
theorem RelativeHeegaardDiskSystem.isCompact_neighborhoods {g n : ℕ}
    {S : RelativeHeegaardSurface M g} {side : Set M}
    (D : RelativeHeegaardDiskSystem S side n) : IsCompact D.neighborhoods := by
  exact isCompact_iUnion fun i ↦
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      ((D.disk i).continuousOn.mono (D.source_contains i))

/-- None of the old co-core neighborhoods meets the original boundary
(X l.1445–1451). -/
theorem RelativeHeegaardDiskSystem.neighborhoods_disjoint_boundary {g n : ℕ}
    {S : RelativeHeegaardSurface M g} {side : Set M}
    (D : RelativeHeegaardDiskSystem S side n) :
    Disjoint D.neighborhoods ((𝓡∂ 3).boundary M) := by
  exact disjoint_left.mpr fun x hx hb ↦
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp hb
      (D.neighborhoods_subset_interior hx)

open TauCeti.EuclideanHalfSpace

private theorem exists_shrunkCollar_subset
    [CompactSpace ↥((𝓡∂ 3).boundary M)] (c : SmoothCollar 2 ∞ M)
    {U : Set M} (hU : IsOpen U) (hb : (𝓡∂ 3).boundary M ⊆ U) :
    ∃ d : SmoothCollar 2 ∞ M, range d ⊆ U := by
  obtain ⟨u, v, _, hv, hu, hzero, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set ↥((𝓡∂ 3).boundary M)))
    (isCompact_singleton (x := normalIioOpensZero one_pos))
    (hU.preimage c.continuous)
    (fun q hq ↦ show c (q.1, q.2) ∈ U from by
      simpa only [mem_singleton_iff.mp hq.2, c.apply_zero] using hb q.1.property)
  obtain ⟨δ, hδ, hδ1, hδv⟩ := exists_forall_mem_of_normalIioOpensZero_mem
    one_pos hv (hzero (mem_singleton _))
  refine ⟨c.shrink hδ hδ1.le, ?_⟩
  rw [c.range_shrink hδ hδ1.le]
  exact image_subset_iff.mpr fun q hq ↦ huv ⟨hu (mem_univ q.1), hδv q.2 hq⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A smooth collar of the whole original boundary lies in the negative
compression body and avoids the positive handlebody and all the old negative
co-core neighborhoods. Its existence uses the proved smooth collar theorem,
not Heegaard existence (X l.1445–1451). -/
theorem RelativeHeegaardSplitting.exists_negativeCollar {b g : ℕ}
    (S : RelativeHeegaardSplitting M b g) :
    ∃ c : SmoothCollar 2 ∞ M, range c ⊆ S.negative ∧
      Disjoint (range c) (S.positive ∪ S.negativeDisks.neighborhoods) := by
  obtain ⟨c⟩ := nonempty_smoothCollar (n := 2) (M := M)
  obtain ⟨d, hd⟩ := exists_shrunkCollar_subset c
    (S.positive_closed.union S.negativeDisks.isCompact_neighborhoods.isClosed).isOpen_compl
    (fun x hx h ↦ h.elim
      (fun hp ↦ disjoint_left.mp S.positive_disjoint_boundary hp hx)
      (fun hn ↦ disjoint_left.mp S.negativeDisks.neighborhoods_disjoint_boundary hn hx))
  exact ⟨d, fun x hx ↦
    ((Set.ext_iff.mp S.covers x).mpr (mem_univ x)).resolve_left
      (fun hp ↦ hd hx (Or.inl hp)), disjoint_left.mpr hd⟩

end ExoticS4.KnotBar
