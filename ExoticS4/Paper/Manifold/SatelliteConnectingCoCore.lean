import ExoticS4.Paper.Manifold.SatellitePositiveHandleAttachment
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # A smooth co-core neighborhood in the satellite bar

The round middle section of the thinner connecting handle lies in the
original smooth band coordinates. Its lateral annulus is on the actual
frontier of the attached positive side (X l.1445–1451, 3532–3541).
-/

open Set Topology Metric TauCeti
open scoped Manifold ContDiff unitInterval ContinuousMap

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption

variable (p : ℕ) (hp : Odd p) {g : ℕ}
  (S : RelativeHeegaardSplitting (Exterior p hp) 1 g)

/-- In every middle slice of the actual band, the attached positive side
is exactly the round disk (X l.1445–1451). -/
theorem subhandleBlockInBar_mem_attachedPositive_middle (t : I) (q : I × I)
    (ht : t.val ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    subhandleBlockInBar p hp (t, q) ∈ attachedPositive p hp S ↔
      q ∈ range roundCrossSection := by
  have hn : subhandleBlockInBar p hp (t, q) ∉ cutComplement p hp :=
    fun hx ↦ ((subhandleBlockInBar_mem_cutComplement p hp (t, q)).mp hx).elim
      (fun hz ↦ by linarith [ht.1, show t.val = 0 from congrArg Subtype.val hz])
      (fun hz ↦ by linarith [ht.2, show t.val = 1 from congrArg Subtype.val hz])
  have he : subhandleBlockInBar p hp (t, q) ∉ fromExterior p hp '' S.positive :=
    fun hx ↦ hn (exterior_subset_cutComplement p hp (image_subset_range _ _ hx))
  have hprod (i : Fin 2) :
      subhandleBlockInBar p hp (t, q) ∉ range (subhandleNegativeProductInBar p hp S i) :=
    fun ⟨a, ha⟩ ↦ hn (ha ▸ (subhandleNegativeProduct p hp S i a).property)
  simp only [attachedPositive, exteriorConnectingHandle_range, mem_union, he, hprod,
    false_or, or_false]
  exact ⟨fun ⟨a, ha⟩ ↦
    have hpair : subhandleTube p hp S a = (t, q) :=
      (subhandleBlockInBar_closed p hp).injective ha
    have htime : a.2 = t := congrArg Prod.fst hpair
    have hround := (subhandleTube_middle p hp S a.1 t ht).symm.trans
      ((congrArg (fun s ↦ subhandleTube p hp S (a.1, s)) htime.symm).trans hpair)
    ⟨subhandleRoundDiskComparison p hp S a.1, congrArg Prod.snd hround⟩,
    fun ⟨z, hz⟩ ↦
      ⟨((subhandleRoundDiskComparison p hp S).symm z, t),
        congrArg (subhandleBlockInBar p hp)
          (by simp only [subhandleTube_middle p hp S _ _ ht, Homeomorph.apply_symm_apply, hz])⟩⟩

/-- The new co-core equals the round disk pointwise after the single
disk reparametrization used in the middle product (X l.1445–1451). -/
theorem exteriorConnectingCoCore_eq_round (z : closedBall (0 : ℂ) 1) :
    exteriorConnectingCoCore p hp S z =
      roundTubeCoCore p hp (subhandleRoundDiskComparison p hp S z) := by
  calc
    _ = subhandleInBar p hp S (z, ⟨1 / 2, by norm_num⟩) :=
      exteriorConnectingHandle_three_eighths p hp S z
    _ = _ := by
      simpa only [roundTubeCoCore, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] using
        subhandleInBar_middle p hp S z ⟨1 / 2, by norm_num⟩ (by norm_num)

/-- The co-core is the entire smoothly embedded round disk in the actual
bar, as a subset (X l.1445–1451). -/
theorem exteriorConnectingCoCore_range :
    range (exteriorConnectingCoCore p hp S) = range (roundTubeCoCore p hp) :=
  calc
    _ = range (roundTubeCoCore p hp ∘ subhandleRoundDiskComparison p hp S) :=
      congrArg range (funext (exteriorConnectingCoCore_eq_round p hp S))
    _ = _ := (subhandleRoundDiskComparison p hp S).surjective.range_comp _

/-- In the smooth round coordinates, the attached positive side is the
closed unit disk throughout the central normal interval (X l.1445–1451). -/
theorem roundTubeDiffeomorph_mem_attachedPositive {q : ℂ × ℝ}
    (hq : q ∈ (roundTubeDiffeomorph p hp).source)
    (hn : q.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    roundTubeDiffeomorph p hp q ∈ attachedPositive p hp S ↔
      q.1 ∈ closedBall (0 : ℂ) 1 := by
  have h := roundTubeDiffeomorph_source p hp ▸ hq
  let u : I := ⟨1 / 2 + q.1.re / 8, h.1.1.le, h.1.2.le⟩
  let v : I := ⟨1 / 2 + q.1.im / 8, h.2.1.1.le, h.2.1.2.le⟩
  let t : I := ⟨(q.2 + 1) / 2, by constructor <;> linarith [hn.1, hn.2]⟩
  let n : Normal := ⟨q.2 / 8, by constructor <;> linarith [hn.1, hn.2]⟩
  have hblock : roundTubeDiffeomorph p hp q = subhandleBlockInBar p hp (t, (u, v)) :=
    ((roundTubeDiffeomorph_apply p hp q h).trans
      (interiorParam_eq_thickening p hp u v n h.1 h.2.1)).trans
      (congrArg (thickening p hp) (Prod.ext rfl (Prod.ext rfl (Subtype.ext
        (show q.2 / 8 = (1 / 8 - -(1 / 8)) * ((q.2 + 1) / 2) + -(1 / 8) from by ring)))))
  rw [hblock, subhandleBlockInBar_mem_attachedPositive_middle p hp S t (u, v)
    ⟨show 1 / 4 ≤ (q.2 + 1) / 2 from by linarith [hn.1],
      show (q.2 + 1) / 2 ≤ 3 / 4 from by linarith [hn.2]⟩]
  exact ⟨fun ⟨z, hz⟩ ↦
    have hzq : z.val = q.1 := Complex.ext
      (by linarith [show 1 / 2 + z.val.re / 8 = 1 / 2 + q.1.re / 8 from
        congrArg (fun w : I × I ↦ w.1.val) hz])
      (by linarith [show 1 / 2 + z.val.im / 8 = 1 / 2 + q.1.im / 8 from
        congrArg (fun w : I × I ↦ w.2.val) hz])
    hzq ▸ z.property,
    fun hz ↦ ⟨⟨q.1, hz⟩, rfl⟩⟩

private abbrev diskModel := 𝓘(ℝ, ℂ × ℝ)

private def coCoreNormalRescaling : (ℂ × ℝ) ≃ₘ⟮diskModel, diskModel⟯ (ℂ × ℝ) where
  toFun q := (q.1, q.2 / 4)
  invFun q := (q.1, 4 * q.2)
  left_inv q := Prod.ext rfl (by ring)
  right_inv q := Prod.ext rfl (by ring)
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.div_const 4)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff

/-- Smooth ambient coordinates extending beyond the full closed co-core
thickening in the original bar atlas (X l.1445–1451, 3532–3541). -/
def exteriorConnectingCoCoreCoordinates :
    PartialDiffeomorph diskModel (𝓡∂ 3) (ℂ × ℝ) (Bar p hp) ∞ :=
  (coCoreNormalRescaling.toPartialDiffeomorph.trans (roundTubeDiffeomorph p hp)).restrOpen
    {q | q.2 ∈ Ioo (-2 : ℝ) 2} (isOpen_Ioo.preimage continuous_snd)

/-- The ambient coordinates extend beyond both the side and the ends of
the unit disk thickening (X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_source_contains :
    closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆
      (exteriorConnectingCoCoreCoordinates p hp).source :=
  fun q hq ↦ ⟨⟨mem_univ _, roundTubeDiffeomorph_source_contains p hp
    ⟨hq.1, show q.2 / 4 ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩⟩,
    by constructor <;> linarith [hq.2.1, hq.2.2]⟩

/-- The disk at zero is the smooth parametrization of the entire new
co-core (X l.1445–1451, 3532–3541). -/
theorem exteriorConnectingCoCoreCoordinates_zero (z : closedBall (0 : ℂ) 1) :
    exteriorConnectingCoCoreCoordinates p hp (z.val, 0) = roundTubeCoCore p hp z :=
  congrArg (roundTubeDiffeomorph p hp)
    (Prod.ext rfl (show (0 : ℝ) / 4 = 0 by norm_num))

/-- The positive side is the closed cylinder in the open coordinates
extending the complete thickening (X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_mem_attachedPositive {q : ℂ × ℝ}
    (hq : q ∈ (exteriorConnectingCoCoreCoordinates p hp).source) :
    exteriorConnectingCoCoreCoordinates p hp q ∈ attachedPositive p hp S ↔
      q.1 ∈ closedBall (0 : ℂ) 1 :=
  roundTubeDiffeomorph_mem_attachedPositive p hp S
    (q := coCoreNormalRescaling q) hq.1.2
    (show q.2 / 4 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from
      ⟨by linarith [show (-2 : ℝ) < q.2 from hq.2.1],
        by linarith [show q.2 < 2 from hq.2.2]⟩)

/-- Throughout the open co-core coordinates, the frontier of the
attached positive side is exactly the unit circle times the normal
interval (X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_mem_frontier {q : ℂ × ℝ}
    (hq : q ∈ (exteriorConnectingCoCoreCoordinates p hp).source) :
    exteriorConnectingCoCoreCoordinates p hp q ∈ frontier (attachedPositive p hp S) ↔
      q.1 ∈ sphere (0 : ℂ) 1 := by
  let E := (exteriorConnectingCoCoreCoordinates p hp).toOpenPartialHomeomorph
  let V := attachedPositive p hp S
  let D := closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ)
  have hpre : E.source ∩ E ⁻¹' V = E.source ∩ D :=
    Set.ext fun r ↦ and_congr_right fun hr ↦
      let h := exteriorConnectingCoCoreCoordinates_mem_attachedPositive p hp S hr
      ⟨fun hv ↦ ⟨h.mp hv, mem_univ r.2⟩, fun hd ↦ h.mpr hd.1⟩
  have hcut (T : Set (ℂ × ℝ)) :
      E.source ∩ frontier (E.source ∩ T) = E.source ∩ frontier T := calc
    _ = frontier (T ∩ E.source) ∩ E.source := by
      rw [inter_comm E.source T, inter_comm E.source (frontier _)]
    _ = frontier T ∩ E.source := frontier_inter_open_inter E.open_source
    _ = _ := inter_comm _ _
  have hfront : E.source ∩ E ⁻¹' frontier V = E.source ∩ frontier D := calc
    _ = E.source ∩ frontier (E ⁻¹' V) := E.preimage_frontier V
    _ = E.source ∩ frontier (E.source ∩ E ⁻¹' V) := (hcut _).symm
    _ = E.source ∩ frontier (E.source ∩ D) := congrArg (fun s ↦ E.source ∩ frontier s) hpre
    _ = _ := hcut _
  have hmem := Set.ext_iff.mp hfront q
  rw [show frontier D = sphere (0 : ℂ) 1 ×ˢ (univ : Set ℝ) from
    (frontier_prod_univ_eq _).trans (congrArg (fun s ↦ s ×ˢ (univ : Set ℝ))
      (frontier_closedBall (0 : ℂ) (by norm_num)))] at hmem
  exact ⟨fun h ↦ (hmem.mp ⟨hq, h⟩).2.1,
    fun h ↦ (hmem.mpr ⟨hq, h, trivial⟩).2⟩

/-- The entire thickening is inside the attached positive side
(X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_image_subset :
    exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
      ⊆ attachedPositive p hp S :=
  fun _ ⟨q, hq, he⟩ ↦ he ▸
    (exteriorConnectingCoCoreCoordinates_mem_attachedPositive p hp S (q := q)
      (exteriorConnectingCoCoreCoordinates_source_contains p hp hq)).mpr hq.1

/-- The new thickening meets the frontier of the attached positive side
in precisely its closed lateral annulus (X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_image_inter_frontier :
    exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
      frontier (attachedPositive p hp S) =
    exteriorConnectingCoCoreCoordinates p hp '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  subset_antisymm
    (fun _ ⟨⟨q, hq, he⟩, hf⟩ ↦
      ⟨q, ⟨(exteriorConnectingCoCoreCoordinates_mem_frontier p hp S
        (exteriorConnectingCoCoreCoordinates_source_contains p hp hq)).mp (he.symm ▸ hf),
        hq.2⟩, he⟩)
    (fun _ ⟨q, hq, he⟩ ↦
      have hD : q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨sphere_subset_closedBall hq.1, hq.2⟩
      ⟨⟨q, hD, he⟩, he ▸ (exteriorConnectingCoCoreCoordinates_mem_frontier p hp S
        (exteriorConnectingCoCoreCoordinates_source_contains p hp hD)).mpr hq.1⟩)

private theorem exteriorConnectingCoCoreCoordinates_eq_subhandle
    (z : closedBall (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    exteriorConnectingCoCoreCoordinates p hp (z.val, r) =
      subhandleInBar p hp S ((subhandleRoundDiskComparison p hp S).symm z,
        ⟨1 / 2 + r / 8, by constructor <;> linarith [hr.1, hr.2]⟩) := by
  let t : I := ⟨1 / 2 + r / 8, by constructor <;> linarith [hr.1, hr.2]⟩
  have ht : t.val ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨show 1 / 4 ≤ 1 / 2 + r / 8 from by linarith [hr.1],
      show 1 / 2 + r / 8 ≤ 3 / 4 from by linarith [hr.2]⟩
  calc
    _ = roundTubeBlock p hp (z, ⟨r / 4, by constructor <;> linarith [hr.1, hr.2]⟩) := rfl
    _ = _ := (congrArg (roundTubeBlock p hp) (Prod.ext
      ((subhandleRoundDiskComparison p hp S).apply_symm_apply z).symm (Subtype.ext
      (show r / 4 = 2 * (1 / 2 + r / 8) - 1 from by ring)))).trans
        (subhandleInBar_middle p hp S _ t ht).symm

/-- The entire new co-core thickening misses the original exterior in
the bar, hence both old disk systems (X l.1445–1451, 3532–3541). -/
theorem exteriorConnectingCoCoreCoordinates_image_disjoint_exterior :
    Disjoint
      (exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (range (fromExterior p hp)) :=
  disjoint_left.mpr fun x ⟨⟨z, r⟩, h, he⟩ hx ↦
    let q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 :=
      (⟨z, h.1⟩, ⟨r / 4, by constructor <;> linarith [h.2.1, h.2.2]⟩)
    have hq : roundTubeBlock p hp q = x := he
    have hcut : roundTubeBlock p hp q ∈ cutComplement p hp :=
      hq.symm ▸ exterior_subset_cutComplement p hp hx
    ((roundTubeBlock_mem_cutComplement_iff p hp q).mp hcut).elim
      (fun hr ↦ by linarith [show r / 4 = -1 from hr, h.2.1])
      (fun hr ↦ by linarith [show r / 4 = 1 from hr, h.2.2])

/-- The smooth thickening has this exact longitudinal coordinate in the
complete connecting handle (X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_eq_handle
    (z : closedBall (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    exteriorConnectingCoCoreCoordinates p hp (z.val, r) =
      exteriorConnectingHandle p hp S ((subhandleRoundDiskComparison p hp S).symm z,
        ⟨3 / 8 + r / 32, by constructor <;> linarith [hr.1, hr.2]⟩) :=
  let t : I := ⟨1 / 2 + r / 8, by constructor <;> linarith [hr.1, hr.2]⟩
  (exteriorConnectingCoCoreCoordinates_eq_subhandle p hp S z hr).trans
    ((exteriorConnectingHandle_band p hp S _ t
      (show 0 < 1 / 2 + r / 8 from by linarith [hr.1])).symm.trans
      (congrArg (exteriorConnectingHandle p hp S) (Prod.ext rfl (Subtype.ext
        (show ((1 / 2 + r / 8) + 1) / 4 = 3 / 8 + r / 32 from by ring)))))

/-- Cutting the smooth co-core thickening removes exactly the open
longitudinal interval between its two end disks (X l.1445–1451). -/
theorem exteriorConnectingCoCoreCoordinates_image_open_thickening :
    exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) =
      exteriorConnectingHandle p hp S '' {q | q.2.val ∈ Ioo (11 / 32 : ℝ) (13 / 32)} :=
  subset_antisymm
    (fun _ ⟨⟨z, r⟩, h, he⟩ ↦
      have htime : 3 / 8 + r / 32 ∈ Ioo (11 / 32 : ℝ) (13 / 32) :=
        ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
      ⟨((subhandleRoundDiskComparison p hp S).symm ⟨z, h.1⟩,
          ⟨3 / 8 + r / 32, by linarith [htime.1], by linarith [htime.2]⟩), htime,
        (exteriorConnectingCoCoreCoordinates_eq_handle p hp S ⟨z, h.1⟩
          ⟨h.2.1.le, h.2.2.le⟩).symm.trans he⟩)
    (fun _ ⟨⟨z, t⟩, h, he⟩ ↦
      let w := subhandleRoundDiskComparison p hp S z
      have hr : (32 * t.val - 12) ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [h.1], by linarith [h.2]⟩
      ⟨(w.val, 32 * t.val - 12), ⟨w.property, hr⟩,
        (exteriorConnectingCoCoreCoordinates_eq_handle p hp S w ⟨hr.1.le, hr.2.le⟩).trans
          ((congrArg (exteriorConnectingHandle p hp S)
            (Prod.ext ((subhandleRoundDiskComparison p hp S).symm_apply_apply z)
              (Subtype.ext (show 3 / 8 + (32 * t.val - 12) / 32 = t.val from by ring)))).trans he)⟩)

/-- Cutting the new co-core leaves the original positive handlebody
and the two closed end pieces of the connecting handle. Both new end
disks are retained, as required in a compression (X l.1445–1451). -/
theorem attachedPositive_cut_connectingCoCore :
    attachedPositive p hp S \
        (exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)) =
      fromExterior p hp '' S.positive ∪
        exteriorConnectingHandle p hp S ''
          {q | q.2.val ≤ (11 / 32 : ℝ) ∨ (13 / 32 : ℝ) ≤ q.2.val} := by
  have hd : Disjoint (fromExterior p hp '' S.positive)
      (exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)) :=
    (exteriorConnectingCoCoreCoordinates_image_disjoint_exterior p hp).symm.mono
      (image_subset_range _ _) (image_mono (show closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆
        closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 from prod_mono Subset.rfl Ioo_subset_Icc_self))
  rw [attachedPositive, union_sdiff_distrib, hd.sdiff_eq_left,
    exteriorConnectingCoCoreCoordinates_image_open_thickening p hp S, ← image_univ,
    ← image_sdiff (exteriorConnectingHandle_closed p hp S).injective]
  exact congrArg (fun T : Set (closedBall (0 : ℂ) 1 × I) ↦
    fromExterior p hp '' S.positive ∪ exteriorConnectingHandle p hp S '' T)
    (Set.ext fun _ ↦ by simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_Ioo,
      not_and_or, not_lt])

private def collapseConnectingHandleEnds : C(I, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one (16 * t.val - 11 / 2),
    continuous_projIcc.comp (by fun_prop)⟩

private theorem collapseConnectingHandleEnds_lower {t : I} (h : t.val ≤ 11 / 32) :
    collapseConnectingHandleEnds t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

private theorem collapseConnectingHandleEnds_upper {t : I} (h : 13 / 32 ≤ t.val) :
    collapseConnectingHandleEnds t = 1 :=
  projIcc_of_right_le zero_le_one (by linarith)

private def connectingHandleEndDeformation : C(I × I, I) :=
  ⟨fun q ↦ Icc.convexComb q.2 (collapseConnectingHandleEnds q.2) q.1,
    Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk ((collapseConnectingHandleEnds.continuous.comp continuous_snd).prodMk
        continuous_fst))⟩

/-- Collapsing the two end pieces after cutting the smooth co-core
gives a homotopy equivalence with the original positive handlebody.
The deformation fixes that handlebody pointwise, including both
attaching disks (X l.1445–1451). -/
theorem attachedPositive_cut_connectingCoCore_homotopyEquiv :
    Nonempty (↥(attachedPositive p hp S \
        (exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1))) ≃ₕ
      S.positive) := by
  let A := attachedPositiveClosedHandles p hp S
  let R := exteriorConnectingCoCoreCoordinates p hp '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)
  let U : Set (attachedPositive p hp S) := {x | x.val ∉ R}
  let C := attachedPositive p hp S \ R
  let e : U ≃ₜ C :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcore : A.core ⊆ U :=
    fun x hx h ↦ disjoint_left.mp
      (exteriorConnectingCoCoreCoordinates_image_disjoint_exterior p hp)
      (image_mono (show closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆
        closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 from prod_mono Subset.rfl Ioo_subset_Icc_self) h)
      (image_subset_range _ _ hx)
  have hhandle (i : Unit) (q : closedBall (0 : ℂ) 1 × I) :
      A.handle i q ∈ U ↔ q.2.val ≤ (11 / 32 : ℝ) ∨ (13 / 32 : ℝ) ≤ q.2.val := by
    change exteriorConnectingHandle p hp S q ∉ R ↔ _
    simp only [R, exteriorConnectingCoCoreCoordinates_image_open_thickening p hp S,
      (exteriorConnectingHandle_closed p hp S).injective.mem_set_image, mem_ofPred_eq, mem_Ioo,
      not_and_or, not_lt]
  obtain ⟨M, hMcore, hMhandle⟩ := A.exists_reparametrization connectingHandleEndDeformation
    (fun s ↦ by
      exact (congrArg (fun y : I ↦ Icc.convexComb 0 y s)
        (collapseConnectingHandleEnds_lower (show ((0 : I) : ℝ) ≤ 11 / 32 by norm_num))).trans
          (Icc.convexComb_eq 0 s))
    (fun s ↦ by
      exact (congrArg (fun y : I ↦ Icc.convexComb 1 y s)
        (collapseConnectingHandleEnds_upper (show (13 / 32 : ℝ) ≤ ((1 : I) : ℝ) by norm_num))).trans
          (Icc.convexComb_eq 1 s))
  have hstart (x : attachedPositive p hp S) : M (0, x) = x := (A.covers x).elim
    (fun h ↦ hMcore 0 ⟨x, h⟩)
    (fun ⟨i, q, hq⟩ ↦ hq ▸ (hMhandle 0 i q).trans
      (congrArg (A.handle i) (Prod.ext rfl (Icc.convexComb_zero _ _))))
  have hmap (s : I) (x : attachedPositive p hp S) (hx : x ∈ U) : M (s, x) ∈ U := by
    rcases A.covers x with h | ⟨i, q, rfl⟩
    · exact hMcore s ⟨x, h⟩ ▸ hx
    · refine hMhandle s i q ▸ (hhandle i _).mpr (((hhandle i q).mp hx).imp ?_ ?_)
      · intro h
        simp only [connectingHandleEndDeformation, ContinuousMap.coe_mk, Icc.coe_convexComb,
          collapseConnectingHandleEnds_lower h, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, add_zero]
        nlinarith [s.property.1, q.2.property.1]
      · intro h
        simp only [connectingHandleEndDeformation, ContinuousMap.coe_mk, Icc.coe_convexComb,
          collapseConnectingHandleEnds_upper h, show ((1 : I) : ℝ) = 1 from rfl, mul_one]
        nlinarith [s.property.1, q.2.property.2]
  have hend (x : attachedPositive p hp S) (hx : x ∈ U) : M (1, x) ∈ A.core := by
    rcases A.covers x with h | ⟨i, q, rfl⟩
    · exact hMcore 1 ⟨x, h⟩ ▸ h
    · exact hMhandle 1 i q ▸ (A.attaches i _).mpr
        (((hhandle i q).mp hx).imp
          (fun h ↦ (Icc.convexComb_one _ _).trans (collapseConnectingHandleEnds_lower h))
          (fun h ↦ (Icc.convexComb_one _ _).trans (collapseConnectingHandleEnds_upper h)))
  let r : C(U, A.core) := ⟨fun x ↦ ⟨M (1, x.val), hend x.val x.property⟩,
    (M.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  let j : C(A.core, U) := ContinuousMap.inclusion hcore
  let H : (ContinuousMap.id U).Homotopy (j.comp r) :=
    { toFun := fun q ↦ ⟨M (q.1, q.2.val), hmap q.1 q.2.val q.2.property⟩
      continuous_toFun := (M.continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (hstart x.val)
      map_one_left := fun _ ↦ rfl }
  have hrj : r.comp j = ContinuousMap.id A.core :=
    ContinuousMap.ext fun x ↦ Subtype.ext (hMcore 1 x)
  let L : U ≃ₕ A.core :=
    { toFun := r
      invFun := j
      left_inv := ⟨H.symm⟩
      right_inv := hrj.symm ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id A.core) }
  exact ⟨(e.symm.toHomotopyEquiv.trans L).trans
    (attachedPositiveCoreHomeomorph p hp S).symm.toHomotopyEquiv⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk.CollarAbsorption
