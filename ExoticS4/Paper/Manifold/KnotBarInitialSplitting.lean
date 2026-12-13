import ExoticS4.External.DiffTopKnotBar
import ExoticS4.Paper.Manifold.ClosedBarPlacement
import ExoticS4.Paper.Manifold.KnotBarPantsBasis

/-! # Initial relative splittings of the two marked knot bars

The standard existence statement proposed in draft #2043 supplies the initial
splittings at X l.1445–1461 and 1477–1480. Their positive disk neighborhoods
are compact and avoid the marked boundary. This does not construct the
stabilizations, positive free bases, pants or surgery framings of X l.1489–1522.
-/

open Set Metric Topology

namespace ExoticS4.KnotBar

namespace BarDiskSystem

variable {H : CollaredGenusTwoEnd} {g n : ℕ} {S : BarHeegaardSurface H g}
  {side : Set H.carrier} (D : BarDiskSystem S side n)

/-- The union of the given closed co-core neighborhoods (X l.1477–1480). -/
noncomputable def thickenings : Set H.carrier :=
  ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The given finite family of closed disk neighborhoods is compact
(X l.1477–1480). Only continuity on the actual chart domains is needed. -/
theorem isCompact_thickenings : IsCompact D.thickenings := by
  exact isCompact_iUnion fun i =>
    (isCompact_closedBall (0 : ℂ) 1 |>.prod isCompact_Icc).image_of_continuousOn
      ((D.disk i).continuousOn.mono (D.source_contains i))

/-- Every disk neighborhood is contained in its assigned side (X l.1477–1480). -/
theorem thickenings_subset : D.thickenings ⊆ side :=
  iUnion_subset fun i => D.disk_subset i

/-- Reattaching the closed co-core neighborhoods recovers the side from its
complete compression (X l.1477–1480). -/
theorem cutSide_union_thickenings : D.cutSide ∪ D.thickenings = side := by
  apply Set.Subset.antisymm
  · exact union_subset sdiff_subset D.thickenings_subset
  · exact fun x hx => (Classical.em (x ∈ D.thickenings)).elim Or.inr
      (fun h => Or.inl ⟨hx, fun hrem => (mem_iUnion.mp hrem).elim fun i hi =>
        h (mem_iUnion.mpr ⟨i,
          Set.image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self) hi⟩)⟩)

end BarDiskSystem

namespace BarHeegaardSplitting

variable {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSplitting H g)

/-- The complete positive compression and its finitely many co-core
neighborhoods make the actual positive handlebody compact (X l.1477–1480). -/
theorem isCompact_positive : IsCompact S.positive := by
  have hcut := isCompact_range (continuous_subtypeVal.comp S.positiveComplete.symm.continuous)
  have hc : IsCompact S.positiveDisks.cutSide := by
    simpa only [Set.range_comp, S.positiveComplete.symm.surjective.range_eq,
      Set.image_univ, Subtype.range_val] using hcut
  exact S.positiveDisks.cutSide_union_thickenings ▸
    hc.union S.positiveDisks.isCompact_thickenings

/-- Every positive co-core neighborhood avoids the original marked boundary,
including its two attaching disks (X l.1445–1455, 1477–1480). -/
theorem positive_thickenings_disjoint_boundary :
    Disjoint S.positiveDisks.thickenings (range H.boundaryMap) :=
  S.positive_disjoint_boundary.mono_left S.positiveDisks.thickenings_subset

end BarHeegaardSplitting

/-- Simultaneous initial relative splittings on the two actual marked knot
bars. The only admission used is standard relative Heegaard existence; the
positive handlebodies and their closed disk neighborhoods are compact and
miss the original boundary (X l.1445–1461, 1477–1480). This does not assign a
free basis to either positive inclusion or place any surgery ribbon. -/
theorem exists_initialKnotBarSplittings {B : BarGroups}
    (bar : (i : Fin 2) → MarkedBarSpace B i.castSucc) :
    ∃ g : Fin 2 → ℕ, ∃ s : (i : Fin 2) → BarHeegaardSplitting (bar i).space (g i),
      ∀ i, 2 ≤ g i ∧ IsCompact (s i).positive ∧
        IsCompact (s i).positiveDisks.thickenings ∧
        Disjoint (s i).positiveDisks.thickenings (range (bar i).space.boundaryMap) := by
  choose g hg hs using fun i => External.DiffTop.exists_barHeegaardSplitting (bar i).space
  exact ⟨g, fun i => Classical.choice (hs i), fun i =>
    ⟨hg i, (Classical.choice (hs i)).isCompact_positive,
      (Classical.choice (hs i)).positiveDisks.isCompact_thickenings,
      (Classical.choice (hs i)).positive_thickenings_disjoint_boundary⟩⟩

/-- The fixed genus-27 model can have seven new reserved handles only when
its initial genus is at most twenty (X l.1500–1504, 1513–1519). This is the
numerical constraint, not the existence of a stabilization. -/
theorem Pants.stabilizationToModel_iff (g : ℕ) :
    (∃ n : ℕ, g + n = Pants.genus ∧ Fintype.card Satellite.BarGenerator ≤ n) ↔ g ≤ 20 := by
  norm_num [Pants.genus, Satellite.BarGenerator, Fintype.card_sum, Fintype.card_fin]
  constructor
  · exact fun ⟨n, hn, hseven⟩ => by omega
  · exact fun hg => ⟨27 - g, by omega, by omega⟩

end ExoticS4.KnotBar
