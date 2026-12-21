import ExoticS4.Paper.Manifold.SatelliteHeegaardSubhandle
import ExoticS4.Paper.Manifold.ProductPathGluing

/-! # The entire connecting handle from the exterior splitting surface

Join the two selected negative products and the thinner boundary handle
in the actual bar. The end disks remain on the original `Sigma_K`
(X l.1445–1451, 3421–3425, 3532–3541). All assertions about the joined
handle in this module are topological.
-/

open Set Topology TauCeti Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- The selected negative product in the actual bar, with the same
end parameters as the thinner handle (X l.1445–1451). -/
def subhandleNegativeProductInBar (i : Fin 2) :
    C(closedBall (0 : ℂ) 1 × I, Bar p hp) :=
  ⟨fun q ↦ (subhandleNegativeProduct p hp S i q).val,
    continuous_subtypeVal.comp (subhandleNegativeProduct p hp S i).continuous⟩

/-- The whole negative product is closed embedded in the actual bar
(X l.1445–1451). -/
theorem subhandleNegativeProductInBar_closed (i : Fin 2) :
    IsClosedEmbedding (subhandleNegativeProductInBar p hp S i) :=
  (subhandleNegativeProductInBar p hp S i).continuous.isClosedEmbedding
    fun _ _ he ↦ (subhandleNegativeProduct_closed p hp S i).injective (Subtype.ext he)

/-- The two negative products are disjoint in the actual bar
(X l.1445–1451, 3532–3541). -/
theorem subhandleNegativeProductInBar_disjoint : Pairwise fun i j ↦
    Disjoint (range (subhandleNegativeProductInBar p hp S i))
      (range (subhandleNegativeProductInBar p hp S j)) :=
  fun _ _ hij ↦ disjoint_range_iff.mpr fun q r he ↦
    disjoint_range_iff.mp (subhandleNegativeProduct_disjoint p hp S hij)
      q r (Subtype.ext he)

/-- The actual thinner handle meets a selected negative product only
at their corresponding common disk face (X l.1445–1451). -/
theorem subhandleInBar_eq_negativeProduct_iff (i : Fin 2)
    (q r : closedBall (0 : ℂ) 1 × I) :
    subhandleInBar p hp S q = subhandleNegativeProductInBar p hp S i r ↔
      q.1 = r.1 ∧ q.2 = subhandleEndTime i ∧ r.2 = 0 := by
  constructor
  · intro he
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, q.2 = subhandleEndTime j :=
      ((subhandleInBar_mem_cutComplement p hp S q).mp
        (he.symm ▸ (subhandleNegativeProduct p hp S i r).property)).elim
        (fun ht ↦ ⟨0, ht⟩) (fun ht ↦ ⟨1, ht⟩)
    have he' : subhandleNegativeProductInBar p hp S j (q.1, 0) =
        subhandleNegativeProductInBar p hp S i r :=
      (subhandleInBar_glues_negativeProduct p hp S j q.1).symm.trans
        ((congrArg (subhandleInBar p hp S)
          (show (q.1, subhandleEndTime j) = q from Prod.ext rfl hj.symm)).trans he)
    obtain rfl : j = i := Classical.byContradiction fun hji ↦
      disjoint_range_iff.mp (subhandleNegativeProductInBar_disjoint p hp S hji) _ _ he'
    have hqr := (subhandleNegativeProductInBar_closed p hp S j).injective he'
    exact let hz := congrArg (Prod.fst : closedBall (0 : ℂ) 1 × I → _) hqr
      let ht := congrArg (Prod.snd : closedBall (0 : ℂ) 1 × I → _) hqr
      ⟨hz, hj, ht.symm⟩
  · exact fun ⟨hz, ht, hr⟩ ↦
      (congrArg (subhandleInBar p hp S)
        (show q = (r.1, subhandleEndTime i) from Prod.ext hz ht)).trans
        ((subhandleInBar_glues_negativeProduct p hp S i r.1).trans
          (congrArg (subhandleNegativeProductInBar p hp S i)
            (show (r.1, 0) = r from Prod.ext rfl hr.symm)))

private def reversedLowerProduct : C(closedBall (0 : ℂ) 1 × I, Bar p hp) :=
  (subhandleNegativeProductInBar p hp S 0).comp
    ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph).toContinuousMap

private theorem lowerProduct_glues (z : closedBall (0 : ℂ) 1) :
    reversedLowerProduct p hp S (z, 1) = subhandleInBar p hp S (z, 0) := by
  simpa [reversedLowerProduct, subhandleNegativeProductInBar, subhandleEndTime] using
    (subhandleInBar_glues_negativeProduct p hp S 0 z).symm

private def lowerConnectingHandle : C(closedBall (0 : ℂ) 1 × I, Bar p hp) :=
  concatenateProducts (reversedLowerProduct p hp S) (subhandleInBar p hp S)
    (lowerProduct_glues p hp S)

private theorem lowerConnectingHandle_closed :
    IsClosedEmbedding (lowerConnectingHandle p hp S) := by
  apply concatenateProducts_closed (reversedLowerProduct p hp S) (subhandleInBar p hp S)
    (lowerProduct_glues p hp S)
    (((subhandleNegativeProductInBar_closed p hp S 0).comp
      ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph).isClosedEmbedding).injective)
    (subhandleInBar_closed p hp S).injective
  intro q r he
  have hm := (subhandleInBar_eq_negativeProduct_iff p hp S 0 r
    (q.1, unitInterval.symm q.2)).mp he.symm
  exact ⟨hm.1.symm, unitInterval.symm_eq_zero.mp hm.2.2, hm.2.1⟩

private theorem upperProduct_glues (z : closedBall (0 : ℂ) 1) :
    lowerConnectingHandle p hp S (z, 1) =
      subhandleNegativeProductInBar p hp S 1 (z, 0) :=
  (concatenateProducts_one _ _ _ z).trans (subhandleInBar_glues_negativeProduct p hp S 1 z)

/-- The entire connecting handle: first the reversed lower negative
product, then the thinner boundary handle, then the upper negative
product. Both end disks are on the original `Sigma_K`
(X l.1445–1451, 3421–3425). -/
def exteriorConnectingHandle : C(closedBall (0 : ℂ) 1 × I, Bar p hp) :=
  concatenateProducts (lowerConnectingHandle p hp S) (subhandleNegativeProductInBar p hp S 1)
    (upperProduct_glues p hp S)

/-- The full connecting handle is closed embedded, including its two
junction disks (X l.1445–1451). -/
theorem exteriorConnectingHandle_closed : IsClosedEmbedding (exteriorConnectingHandle p hp S) := by
  apply concatenateProducts_closed (lowerConnectingHandle p hp S)
    (subhandleNegativeProductInBar p hp S 1) (upperProduct_glues p hp S)
    (lowerConnectingHandle_closed p hp S).injective
    (subhandleNegativeProductInBar_closed p hp S 1).injective
  intro q r he
  rw [lowerConnectingHandle, concatenateProducts_apply] at he
  split_ifs at he with ht
  · exact False.elim (disjoint_range_iff.mp
      (subhandleNegativeProductInBar_disjoint p hp S (by decide : (0 : Fin 2) ≠ 1)) _ _ he)
  · have hm := (subhandleInBar_eq_negativeProduct_iff p hp S 1 _ r).mp he
    exact ⟨hm.1, Subtype.ext (show q.2.val = (1 : ℝ) from by
      linarith [show 2 * q.2.val - 1 = (1 : ℝ) from congrArg Subtype.val hm.2.1]), hm.2.2⟩

/-- No part of either negative product or the thinner original handle
is discarded when they are joined (X l.1445–1451). -/
theorem exteriorConnectingHandle_range :
    range (exteriorConnectingHandle p hp S) =
      (range (subhandleNegativeProductInBar p hp S 0) ∪ range (subhandleInBar p hp S)) ∪
        range (subhandleNegativeProductInBar p hp S 1) := by
  simp only [exteriorConnectingHandle, concatenateProducts_range, lowerConnectingHandle,
    reversedLowerProduct, ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap,
    EquivLike.range_comp]

/-- The first end is the originally selected smooth disk on `Sigma_K`,
pointwise with its original parameters (X l.3421–3425). -/
@[simp] theorem exteriorConnectingHandle_zero (z : closedBall (0 : ℂ) 1) :
    exteriorConnectingHandle p hp S (z, 0) =
      fromExterior p hp (S.surface.incl (S.surfaceDiskCoordinates 0 z.val)) := by
  simp [exteriorConnectingHandle, lowerConnectingHandle, reversedLowerProduct,
    subhandleNegativeProductInBar, subhandleNegativeProduct_one, subhandleEndDiskComparison,
    exteriorInComplement]

/-- The second end is the same original selected smooth disk on
`Sigma_K`, with #2231's explicit disk reparametrization retained
(X l.3421–3425). -/
@[simp] theorem exteriorConnectingHandle_one (z : closedBall (0 : ℂ) 1) :
    exteriorConnectingHandle p hp S (z, 1) =
      fromExterior p hp (S.surface.incl (S.surfaceDiskCoordinates 1
        (subhandleDiskComparison p hp S z).val)) := by
  simp [exteriorConnectingHandle, subhandleNegativeProductInBar,
    subhandleNegativeProduct_one, subhandleEndDiskComparison, exteriorInComplement]

/-- Membership in any retained part of the original compression data
is unchanged along a selected product. This includes the positive
handlebody and every old co-core neighborhood
(X l.1445–1451, 3532–3541). -/
theorem subhandleNegativeProductInBar_mem_image_iff (i : Fin 2)
    (A : Set (Exterior p hp)) (hA : A ⊆ S.positive ∪ S.negativeDisks.neighborhoods)
    (q : closedBall (0 : ℂ) 1 × I) :
    subhandleNegativeProductInBar p hp S i q ∈ fromExterior p hp '' A ↔
      S.surfaceDiskProduct i (subhandleEndDiskComparison p hp S i q.1, q.2) ∈ A := by
  constructor
  · exact fun ⟨x, hx, he⟩ ↦
      have he' := congrArg
        (cutComplementHomeomorphAfterBoundaryIsotopy p hp S (innerFeetIsotopy p hp S).symm)
        (show exteriorInComplement p hp x = subhandleNegativeProduct p hp S i q from
          Subtype.ext he)
      have hfix := cutComplementHomeomorphAfterBoundaryIsotopy_fixed p hp S
        (innerFeetIsotopy p hp S).symm (hA hx)
      have hxq : x = S.surfaceDiskProduct i
          (subhandleEndDiskComparison p hp S i q.1, q.2) :=
        hfix.symm.trans (he'.trans
          ((cutComplementHomeomorphAfterBoundaryIsotopy p hp S
            (innerFeetIsotopy p hp S).symm).apply_symm_apply _))
      hxq ▸ hx
  · exact fun hx ↦ ⟨S.surfaceDiskProduct i
      (subhandleEndDiskComparison p hp S i q.1, q.2), hx,
        congrArg Subtype.val
          ((cutComplementHomeomorphAfterBoundaryIsotopy p hp S
            (innerFeetIsotopy p hp S).symm).injective
            ((cutComplementHomeomorphAfterBoundaryIsotopy_fixed p hp S
              (innerFeetIsotopy p hp S).symm (hA hx)).trans
                ((cutComplementHomeomorphAfterBoundaryIsotopy p hp S
                  (innerFeetIsotopy p hp S).symm).apply_symm_apply _).symm))⟩

/-- Each negative product meets the original positive handlebody
exactly at its upper end disk (X l.1445–1451, 3421–3425). -/
theorem subhandleNegativeProductInBar_mem_positive_iff (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) :
    subhandleNegativeProductInBar p hp S i q ∈ fromExterior p hp '' S.positive ↔ q.2 = 1 :=
  (subhandleNegativeProductInBar_mem_image_iff p hp S i S.positive subset_union_left q).trans
    (S.surfaceDiskProduct_mem_positive_iff i _)

/-- The thinner original boundary handle misses the whole original
exterior constituent (X l.1445–1451). -/
theorem subhandleInBar_disjoint_exterior :
    Disjoint (range (subhandleInBar p hp S)) (range (fromExterior p hp)) :=
  Disjoint.mono_left
    (show range (subhandleInBar p hp S) ⊆ range (thickening p hp) from
      fun _ ⟨q, hq⟩ ↦ ⟨subhandleBlockCoordinates (subhandleTube p hp S q), hq⟩)
    (thickening_disjoint_exterior p hp)

/-- The full connecting handle meets the positive handlebody precisely
in its two end disks on the retained `Sigma_K`
(X l.1445–1451, 3421–3425). -/
theorem exteriorConnectingHandle_inter_positive :
    range (exteriorConnectingHandle p hp S) ∩ fromExterior p hp '' S.positive =
      range (fun z ↦ exteriorConnectingHandle p hp S (z, 0)) ∪
        range (fun z ↦ exteriorConnectingHandle p hp S (z, 1)) := by
  apply subset_antisymm
  · rintro x ⟨hx, hpos⟩
    rcases (exteriorConnectingHandle_range p hp S ▸ hx) with (⟨q, hq⟩ | ⟨q, hq⟩) | ⟨q, hq⟩
    · have ht := (subhandleNegativeProductInBar_mem_positive_iff p hp S 0 q).mp
        (hq.symm ▸ hpos)
      exact Or.inl ⟨q.1,
        (show exteriorConnectingHandle p hp S (q.1, 0) =
            subhandleNegativeProductInBar p hp S 0 (q.1, 1) from by
          simp [exteriorConnectingHandle, lowerConnectingHandle, reversedLowerProduct]).trans
          ((congrArg (subhandleNegativeProductInBar p hp S 0)
            (show (q.1, 1) = q from Prod.ext rfl ht.symm)).trans hq)⟩
    · exact False.elim (disjoint_left.mp (subhandleInBar_disjoint_exterior p hp S)
        ⟨q, hq⟩ (image_subset_range _ _ hpos))
    · have ht := (subhandleNegativeProductInBar_mem_positive_iff p hp S 1 q).mp
        (hq.symm ▸ hpos)
      exact Or.inr ⟨q.1, (concatenateProducts_one _ _ _ q.1).trans
        ((congrArg (subhandleNegativeProductInBar p hp S 1)
          (show (q.1, 1) = q from Prod.ext rfl ht.symm)).trans hq)⟩
  · exact fun _ hx ↦ hx.elim
      (fun ⟨z, hz⟩ ↦ ⟨⟨(z, 0), hz⟩,
        ⟨S.surface.incl (S.surfaceDiskCoordinates 0 z.val),
          (S.meets.symm ▸ mem_range_self _).1,
          (exteriorConnectingHandle_zero p hp S z).symm.trans hz⟩⟩)
      (fun ⟨z, hz⟩ ↦ ⟨⟨(z, 1), hz⟩,
        ⟨S.surface.incl (S.surfaceDiskCoordinates 1 (subhandleDiskComparison p hp S z).val),
          (S.meets.symm ▸ mem_range_self _).1,
          (exteriorConnectingHandle_one p hp S z).symm.trans hz⟩⟩)

/-- The whole negative product avoids every old negative co-core
neighborhood in the actual bar (X l.3532–3541). -/
theorem subhandleNegativeProductInBar_disjoint_negative (i : Fin 2) :
    Disjoint (range (subhandleNegativeProductInBar p hp S i))
      (fromExterior p hp '' S.negativeDisks.neighborhoods) :=
  disjoint_left.mpr fun _ ⟨q, hq⟩ hn ↦
    S.surfaceDiskProduct_notMem_neighborhoods i _
      ((subhandleNegativeProductInBar_mem_image_iff p hp S i
        S.negativeDisks.neighborhoods subset_union_right q).mp (hq.symm ▸ hn))

/-- The entire connecting handle avoids all old negative co-core
neighborhoods, including both junction disks (X l.3532–3541). -/
theorem exteriorConnectingHandle_disjoint_negative :
    Disjoint (range (exteriorConnectingHandle p hp S))
      (fromExterior p hp '' S.negativeDisks.neighborhoods) := by
  rw [exteriorConnectingHandle_range]
  exact ((subhandleNegativeProductInBar_disjoint_negative p hp S 0).union_left
    ((subhandleInBar_disjoint_exterior p hp S).mono_right (image_subset_range _ _))).union_left
      (subhandleNegativeProductInBar_disjoint_negative p hp S 1)

/-- Only the two end disks of the full connecting handle meet the old
positive handlebody; every other interval level is outside it
(X l.1445–1451, 3421–3425). -/
theorem exteriorConnectingHandle_mem_positive_iff (q : closedBall (0 : ℂ) 1 × I) :
    exteriorConnectingHandle p hp S q ∈ fromExterior p hp '' S.positive ↔
      q.2 = 0 ∨ q.2 = 1 := by
  constructor
  · exact fun hq ↦
      ((exteriorConnectingHandle_inter_positive p hp S).subset
        ⟨mem_range_self q, hq⟩).elim
        (fun ⟨z, hz⟩ ↦ Or.inl (congrArg Prod.snd
          ((exteriorConnectingHandle_closed p hp S).injective hz)).symm)
        (fun ⟨z, hz⟩ ↦ Or.inr (congrArg Prod.snd
          ((exteriorConnectingHandle_closed p hp S).injective hz)).symm)
  · exact fun hq ↦ ((exteriorConnectingHandle_inter_positive p hp S).superset
      (hq.elim
        (fun ht ↦ Or.inl ⟨q.1, congrArg (exteriorConnectingHandle p hp S)
          (show (q.1, 0) = q from Prod.ext rfl ht.symm)⟩)
        (fun ht ↦ Or.inr ⟨q.1, congrArg (exteriorConnectingHandle p hp S)
          (show (q.1, 1) = q from Prod.ext rfl ht.symm)⟩))).2

/-- The disk images at both ends are exactly the originally selected
surface disks, regardless of the radial parameter change
(X l.3421–3425). -/
theorem exteriorConnectingHandle_end_range (i : Fin 2) :
    range (fun z ↦ exteriorConnectingHandle p hp S (z, subhandleEndTime i)) =
      fromExterior p hp '' range
        (fun z : closedBall (0 : ℂ) 1 ↦ S.surface.incl (S.surfaceDiskCoordinates i z.val)) := by
  fin_cases i
  · simp [subhandleEndTime, ← range_comp, Function.comp_def]
  · simpa [subhandleEndTime, ← range_comp, Function.comp_def] using
      (subhandleDiskComparison p hp S).surjective.range_comp
        (fun z : closedBall (0 : ℂ) 1 ↦ fromExterior p hp
          (S.surface.incl (S.surfaceDiskCoordinates 1 z.val)))

private theorem connectingHandle_disjoint_positiveSet_iff (A : Set (Exterior p hp))
    (hA : A ⊆ S.positive) :
    Disjoint (range (exteriorConnectingHandle p hp S)) (fromExterior p hp '' A) ↔
      ∀ i : Fin 2, Disjoint
        (range (fun z ↦ exteriorConnectingHandle p hp S (z, subhandleEndTime i)))
        (fromExterior p hp '' A) := by
  exact ⟨fun hd _ ↦ disjoint_left.mpr fun _ ⟨z, hz⟩ ha ↦
    disjoint_left.mp hd ⟨(_, _), hz⟩ ha,
    fun hd ↦ disjoint_left.mpr fun x hx ha ↦
      ((exteriorConnectingHandle_inter_positive p hp S).subset
        ⟨hx, image_mono hA ha⟩).elim
          (fun hzero ↦ disjoint_left.mp (hd 0) hzero ha)
          (fun hone ↦ disjoint_left.mp (hd 1) hone ha)⟩

/-- Avoiding the old positive co-core neighborhoods is equivalent to
avoiding them with both originally selected upper disks. Fixing the
old positive handlebody alone does not give this disk-incidence condition
(X l.1445–1451, 3421–3425). -/
theorem exteriorConnectingHandle_disjoint_positiveDisks_iff :
    Disjoint (range (exteriorConnectingHandle p hp S))
        (fromExterior p hp '' S.positiveDisks.neighborhoods) ↔
      ∀ i : Fin 2, Disjoint
        (range (fun z : closedBall (0 : ℂ) 1 ↦
          S.surface.incl (S.surfaceDiskCoordinates i z.val))) S.positiveDisks.neighborhoods := by
  simpa only [exteriorConnectingHandle_end_range,
    disjoint_image_iff (fromExterior_closed p hp).injective] using
      connectingHandle_disjoint_positiveSet_iff p hp S S.positiveDisks.neighborhoods
        (fun _ hx ↦ (mem_iUnion.mp hx).elim fun i hi ↦ S.positiveDisks.disk_subset i hi)

/-- Every selected negative product lies in the intrinsic interior of
the actual bar, including its boundary curves. At its lower face this
uses the matching to the thinner handle; at positive times it follows
from invariance of the interior (X l.1445–1451). -/
theorem subhandleNegativeProductInBar_notMem_boundary (i : Fin 2)
    (q : closedBall (0 : ℂ) 1 × I) :
    subhandleNegativeProductInBar p hp S i q ∉ (𝓡∂ 3).boundary (Bar p hp) := by
  by_cases ht : q.2 = 0
  · exact fun hb ↦ subhandleInBar_notMem_boundary p hp S _
      (((subhandleInBar_glues_negativeProduct p hp S i q.1).trans
        (congrArg (subhandleNegativeProductInBar p hp S i)
          (show (q.1, 0) = q from Prod.ext rfl ht.symm))).symm ▸ hb)
  · have hi : (𝓡∂ 3).IsInteriorPoint (S.surfaceDiskProduct i
        (subhandleEndDiskComparison p hp S i q.1, q.2)) :=
      Classical.byContradiction fun hn ↦ ht
        ((S.surfaceDiskProduct_mem_boundary_iff i
          (subhandleEndDiskComparison p hp S i q.1, q.2)).mp
          (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mpr hn))
    let F := cutComplementHomeomorphAfterBoundaryIsotopy p hp S (innerFeetIsotopy p hp S).symm
    have hF := (continuous_subtypeVal.comp F.symm.continuous).continuousOn.isInteriorPoint_of_injOn
      («I» := 𝓡∂ 3) (I' := 𝓡∂ 3) rfl Filter.univ_mem
      (fun x _ y _ he ↦ F.symm.injective (Subtype.ext he)) hi
    exact fun hb ↦ ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mp hb hF

/-- The full connecting handle, including both end disks and its
lateral cylinder, misses the boundary of the bar (X l.1445–1451). -/
theorem exteriorConnectingHandle_notMem_boundary
    (q : closedBall (0 : ℂ) 1 × I) :
    exteriorConnectingHandle p hp S q ∉ (𝓡∂ 3).boundary (Bar p hp) :=
  have hx := (exteriorConnectingHandle_range p hp S).subset (mem_range_self q)
  hx.elim
    (fun h ↦ h.elim
      (fun ⟨r, hr⟩ ↦ hr ▸ subhandleNegativeProductInBar_notMem_boundary p hp S 0 r)
      (fun ⟨r, hr⟩ ↦ hr ▸ subhandleInBar_notMem_boundary p hp S r))
    (fun ⟨r, hr⟩ ↦ hr ▸ subhandleNegativeProductInBar_notMem_boundary p hp S 1 r)

/-- The two end disks are the only intersection of the complete
connecting handle with the retained exterior splitting surface
(X l.1445–1451, 3421–3425). -/
theorem exteriorConnectingHandle_mem_surface_iff (q : closedBall (0 : ℂ) 1 × I) :
    exteriorConnectingHandle p hp S q ∈ fromExterior p hp '' range S.surface.incl ↔
      q.2 = 0 ∨ q.2 = 1 := by
  constructor
  · exact fun hx ↦ (exteriorConnectingHandle_mem_positive_iff p hp S q).mp
      (image_mono (fun _ hx ↦ (S.meets.symm ▸ hx).1) hx)
  · exact fun hq ↦ hq.elim
      (fun ht ↦ ⟨S.surface.incl (S.surfaceDiskCoordinates 0 q.1.val), mem_range_self _,
        (exteriorConnectingHandle_zero p hp S q.1).symm.trans
          (congrArg (exteriorConnectingHandle p hp S)
            (show (q.1, 0) = q from Prod.ext rfl ht.symm))⟩)
      (fun ht ↦ ⟨S.surface.incl
        (S.surfaceDiskCoordinates 1 (subhandleDiskComparison p hp S q.1).val), mem_range_self _,
        (exteriorConnectingHandle_one p hp S q.1).symm.trans
          (congrArg (exteriorConnectingHandle p hp S)
            (show (q.1, 1) = q from Prod.ext rfl ht.symm))⟩)

/-- The interior of the thinner band handle sits at the corresponding
affine time in the complete connecting handle (X l.1445–1451). -/
theorem exteriorConnectingHandle_band (z : closedBall (0 : ℂ) 1) (t : I)
    (ht : 0 < t.val) :
    exteriorConnectingHandle p hp S
      (z, ⟨(t.val + 1) / 4, by constructor <;> linarith [t.property.1, t.property.2]⟩) =
      subhandleInBar p hp S (z, t) := by
  rw [exteriorConnectingHandle, concatenateProducts_apply,
    dite_eq_left (show (t.val + 1) / 4 ≤ 1 / 2 by linarith [t.property.2]),
    lowerConnectingHandle, concatenateProducts_apply,
    dite_eq_right (show ¬2 * ((t.val + 1) / 4) ≤ 1 / 2 by linarith)]
  exact congrArg (subhandleInBar p hp S) (Prod.ext rfl (Subtype.ext
    (show 2 * (2 * ((t.val + 1) / 4)) - 1 = t.val from by ring)))

/-- The middle cross-section of the original thinner handle occurs
at time `3/8` in the complete connecting handle (X l.1445–1451). -/
theorem exteriorConnectingHandle_three_eighths (z : closedBall (0 : ℂ) 1) :
    exteriorConnectingHandle p hp S (z, ⟨3 / 8, by norm_num⟩) =
      subhandleInBar p hp S (z, ⟨1 / 2, by norm_num⟩) := by
  norm_num [exteriorConnectingHandle, lowerConnectingHandle, concatenateProducts_apply]

/-- The new topological co-core disk, as a full cross-section of the
connecting handle. No smooth ambient product neighborhood is asserted
(X l.1445–1451, 3532–3541). -/
def exteriorConnectingCoCore : C(closedBall (0 : ℂ) 1, Bar p hp) :=
  (exteriorConnectingHandle p hp S).comp
    ⟨fun z ↦ (z, ⟨3 / 8, by norm_num⟩), continuous_id.prodMk continuous_const⟩

/-- The entire new topological co-core is closed embedded
(X l.1445–1451, 3532–3541). -/
theorem exteriorConnectingCoCore_closed : IsClosedEmbedding (exteriorConnectingCoCore p hp S) :=
  (exteriorConnectingCoCore p hp S).continuous.isClosedEmbedding
    fun _ _ he ↦ congrArg Prod.fst ((exteriorConnectingHandle_closed p hp S).injective he)

/-- This co-core lies in the original band co-core, with its actual
cross-section coordinates (X l.1445–1451, 3532–3541). -/
theorem exteriorConnectingCoCore_eq_band (z : closedBall (0 : ℂ) 1) :
    exteriorConnectingCoCore p hp S z =
      coCore p hp (subhandleTube p hp S (z, ⟨1 / 2, by norm_num⟩)).2 := by
  change exteriorConnectingHandle p hp S (z, ⟨3 / 8, by norm_num⟩) = _
  rw [exteriorConnectingHandle_three_eighths]
  norm_num [subhandleInBar, subhandleBlockInBar, subhandleBlockCoordinates,
    subhandleNormalCoordinates, coCore, subhandleTube, AmbientIsotopy.totalHomeomorph_apply,
    show (iccHomeoI (-(1 / 8) : ℝ) (1 / 8) (by norm_num)).symm
        (⟨1 / 2, by norm_num⟩ : I) = ⟨0, by norm_num⟩ from
      Subtype.ext (by norm_num [iccHomeoI_symm_apply_coe])]

/-- The new topological co-core misses the retained cut complement,
so cutting here is separate from the old negative compressions
(X l.3532–3541). -/
theorem exteriorConnectingCoCore_disjoint_cutComplement :
    Disjoint (range (exteriorConnectingCoCore p hp S)) (cutComplement p hp) :=
  Disjoint.mono_left
    (show range (exteriorConnectingCoCore p hp S) ⊆ range (coCore p hp) from
      fun _ ⟨z, hz⟩ ↦ ⟨_, (exteriorConnectingCoCore_eq_band p hp S z).symm.trans hz⟩)
    (coCore_disjoint_cutComplement p hp)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
