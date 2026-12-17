import ExoticS4.Paper.Manifold.SatelliteHeegaardConnectingHandle
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandles

/-! # The positive side after attaching the exterior connecting handle

The original positive handlebody and the full connecting handle form an
actual closed one-handle attachment in the bar (X l.1445–1451).
No incidence condition on the original positive disks is needed for this
topological construction. No smooth boundary is asserted.
-/

open Set Topology Metric
open scoped Manifold ContDiff unitInterval ContinuousMap

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The actual positive side obtained by adjoining the entire connecting
handle to the original positive handlebody (X l.1445–1451). -/
def attachedPositive : Set (Bar p hp) :=
  fromExterior p hp '' S.positive ∪ range (exteriorConnectingHandle p hp S)

/-- The actual embedded connecting handle, with codomain restricted to
the positive attachment (X l.1445–1451). -/
def attachedPositiveHandle :
    C(closedBall (0 : ℂ) 1 × I, attachedPositive p hp S) :=
  ⟨fun q ↦ ⟨exteriorConnectingHandle p hp S q, Or.inr (mem_range_self q)⟩,
    (exteriorConnectingHandle p hp S).continuous.subtype_mk _⟩

/-- The old positive handlebody inside the attached positive side
(X l.1445–1451). -/
def attachedPositiveCore : Set (attachedPositive p hp S) :=
  Subtype.val ⁻¹' (fromExterior p hp '' S.positive)

/-- The old positive core is compact, as a closed subspace of the compact
exterior, with its actual topology in the bar (X l.1445–1451). -/
theorem attachedPositiveCore_compact : IsCompact (attachedPositiveCore p hp S) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [attachedPositiveCore, image_preimage_eq_inter_range, Subtype.range_val,
    attachedPositive, inter_eq_left.mpr subset_union_left]
  exact S.positive_closed.isCompact.image (fromExterior_closed p hp).continuous

/-- The positive attachment is a closed one-handle decomposition with
core equal to the original positive handlebody. This construction does
not require the old positive disks to avoid the new handle
(X l.1445–1451). -/
def attachedPositiveClosedHandles :
    OAI.AlgebraicTopology.VanKampen.ClosedHandles Unit (closedBall (0 : ℂ) 1)
      (attachedPositive p hp S) := by
  refine
    { core := attachedPositiveCore p hp S
      isCompact_core := attachedPositiveCore_compact p hp S
      handle := fun _ ↦ attachedPositiveHandle p hp S
      embedding := fun _ ↦ (exteriorConnectingHandle_closed p hp S).isEmbedding.codRestrict
        (attachedPositive p hp S) (fun q ↦ Or.inr (mem_range_self q))
      disjoint := fun _ _ hij ↦ (hij (Subsingleton.elim _ _)).elim
      covers := ?_
      attaches := fun _ q ↦ exteriorConnectingHandle_mem_positive_iff p hp S q }
  exact fun x ↦ x.property.elim Or.inl
    (fun ⟨q, hq⟩ ↦ Or.inr ⟨(), q, Subtype.ext hq⟩)

/-- The original positive handlebody maps to the core with its actual
exterior inclusion (X l.1445–1451). -/
def attachedPositiveCoreMap : C(S.positive, attachedPositiveCore p hp S) :=
  ⟨fun x ↦ ⟨⟨fromExterior p hp x.val, Or.inl ⟨x.val, x.property, rfl⟩⟩,
    ⟨x.val, x.property, rfl⟩⟩,
    (((fromExterior_closed p hp).continuous.comp continuous_subtypeVal).subtype_mk
      (fun x ↦ Or.inl ⟨x.val, x.property, rfl⟩)).subtype_mk _⟩

/-- The core has exactly the topology of the supplied positive
handlebody, with no replacement of the exterior inclusion
(X l.1445–1451). -/
def attachedPositiveCoreHomeomorph : S.positive ≃ₜ attachedPositiveCore p hp S := by
  letI : CompactSpace S.positive := isCompact_iff_compactSpace.mp S.positive_closed.isCompact
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (attachedPositiveCoreMap p hp S)
      ⟨fun _ _ he ↦ Subtype.ext ((fromExterior_closed p hp).injective
          (congrArg (fun x ↦ x.val.val) he)),
        fun x ↦ x.property.elim fun y hy ↦
          ⟨⟨y, hy.1⟩, Subtype.ext (Subtype.ext hy.2)⟩⟩)
    (attachedPositiveCoreMap p hp S).continuous

/-- The quotient from the disjoint union of the old positive side and
the closed connecting handle presents the actual attached positive side
(X l.1445–1451). -/
theorem attachedPositive_isQuotientMap :
    IsQuotientMap (attachedPositiveClosedHandles p hp S).quotientMap :=
  (attachedPositiveClosedHandles p hp S).isQuotientMap_quotientMap

/-- After deleting the middle third of the new handle, the remaining
open region is homotopy equivalent to the original positive handlebody.
This is a topological statement about the actual attached side, without
any adjustment of the old positive disk system (X l.1445–1451). -/
theorem attachedPositiveCenter_homotopyEquiv :
    Nonempty ((attachedPositiveClosedHandles p hp S).center ≃ₕ S.positive) :=
  ⟨(Classical.choice (attachedPositiveClosedHandles p hp S).nonempty_center_homotopyEquiv).trans
    (attachedPositiveCoreHomeomorph p hp S).symm.toHomotopyEquiv⟩

/-- The actual co-core of #2242 lies in the new attached positive side
(X l.1445–1451, 3532–3541). -/
def attachedPositiveCoCore : C(closedBall (0 : ℂ) 1, attachedPositive p hp S) :=
  ⟨fun z ↦ ⟨exteriorConnectingCoCore p hp S z,
    Or.inr ⟨(z, ⟨3 / 8, by norm_num⟩), rfl⟩⟩,
    (exteriorConnectingCoCore p hp S).continuous.subtype_mk _⟩

/-- The co-core avoids the region which retracts to the original
positive handlebody (X l.1445–1451, 3532–3541). -/
theorem attachedPositiveCoCore_notMem_center (z : closedBall (0 : ℂ) 1) :
    attachedPositiveCoCore p hp S z ∉ (attachedPositiveClosedHandles p hp S).center := by
  change (attachedPositiveClosedHandles p hp S).handle ()
    (z, ⟨3 / 8, by norm_num⟩) ∉ (attachedPositiveClosedHandles p hp S).center
  norm_num [(attachedPositiveClosedHandles p hp S).mem_center_handle]

/-- The positive attachment is compact in the actual bar
(X l.1445–1451). -/
theorem attachedPositive_compact : IsCompact (attachedPositive p hp S) :=
  (S.positive_closed.isCompact.image (fromExterior_closed p hp).continuous).union
    (isCompact_range (exteriorConnectingHandle p hp S).continuous)

/-- The new co-core misses the original positive handlebody itself
(X l.1445–1451, 3532–3541). -/
theorem attachedPositiveCoCore_notMem_core (z : closedBall (0 : ℂ) 1) :
    attachedPositiveCoCore p hp S z ∉ attachedPositiveCore p hp S :=
  fun hz ↦ attachedPositiveCoCore_notMem_center p hp S z
    ((attachedPositiveClosedHandles p hp S).core_subset_center hz)

/-- Attaching the connecting handle does not enlarge the intersection
of the positive side with any old negative co-core neighborhood
(X l.1445–1451, 3532–3541). -/
theorem attachedPositive_inter_negativeDisks :
    attachedPositive p hp S ∩ fromExterior p hp '' S.negativeDisks.neighborhoods =
      fromExterior p hp '' (S.positive ∩ S.negativeDisks.neighborhoods) := by
  rw [attachedPositive, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp (exteriorConnectingHandle_disjoint_negative p hp S), union_empty,
    ← image_inter (fromExterior_closed p hp).injective]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
