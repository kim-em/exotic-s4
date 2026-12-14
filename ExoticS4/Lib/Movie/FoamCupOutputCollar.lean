module

public import ExoticS4.Lib.Movie.FoamCupPlacement

/-!
# Output side collars for placed cups and caps

A planar placement carries the cup away from the output disk boundary:
open maps carry interior points into the interior, and the compact disk
has a uniform positive distance from that boundary. This constructs an
output radial side collar, in addition to the placed input-annulus
condition (BHPW l.597–620). The width is chosen from the actual surface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.DiskPlacement

open Set Function Topology
open scoped Manifold ContDiff

/-- A planar placement sends the interior of the input disk to the
interior of the output disk (BHPW l.597–620). -/
theorem norm_apply_lt_one (p : DiskPlacement) {x : DiskPlane} (hx : ‖x‖ < 1) :
    ‖p x‖ < 1 := by
  have h : p x ∈ interior (p '' webDisk) :=
    (p.embedding.isLocalDiffeomorph rfl (by simp)).isOpenMap.image_interior_subset webDisk
      ⟨x, by simpa only [webDisk, interior_closedBall _ one_ne_zero,
        Metric.mem_ball, dist_zero_right] using hx, rfl⟩
  simpa only [webDisk, interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right] using
    (interior_mono (show p '' webDisk ⊆ webDisk from
      Set.image_subset_iff.mpr (fun _ hx => p.mapsTo_disk hx))) h

end ExoticS4.Gl2.Blanchet.DiskPlacement

namespace ExoticS4.Movie.FoamCupModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped Manifold ContDiff

/-- The placed oriented boundary is an actual smooth circle embedding
in the output disk (BHPW l.597–620). -/
def placedCircleEmbedding (p : DiskPlacement) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ, DiskPlane) DiskPlane :=
  (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding circleParametrization
    isSmoothEmbedding_circleParametrization).transLocalDiffeomorph p.embedding
      (s := univ) (fun _ _ => p.embedding.isLocalDiffeomorph rfl (by simp) _)
      (p.embedding.isEmbedding.comp IsEmbedding.subtypeVal) (subset_univ _)

/-- The marking uses the same planar placement as the whole disk
(BHPW l.597–620). -/
@[simp] theorem placedCircleEmbedding_apply (p : DiskPlacement) (z : Circle) :
    placedCircleEmbedding p z = p (circleParametrization z) := by
  simp only [placedCircleEmbedding, TauCeti.SmoothEmbedding.transLocalDiffeomorph_apply,
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

/-- The placed circle with its original orientation is a disk-web object
with no boundary endpoints (BHPW l.597–620). -/
def placedCircleTangle (p : DiskPlacement) : EmbeddedBlueTangle 0 1 where
  arc := Fin.elim0
  circles := TauCeti.SmoothLinkEmbedding.singleton (placedCircleEmbedding p)
  arc_disjoint := fun i => Fin.elim0 i
  arc_circle_disjoint := fun i => Fin.elim0 i
  arc_interior := fun i => Fin.elim0 i
  arc_boundary := fun i => Fin.elim0 i
  circle_interior := by
    intro i z
    simpa only [TauCeti.SmoothLinkEmbedding.singleton_apply, placedCircleEmbedding_apply] using
      p.norm_apply_lt_one (by rw [norm_circleParametrization]; norm_num)

/-- The actual placed disk web is exactly the placed boundary circle
(BHPW l.597–620). -/
theorem placedCircleTangle_carrier (p : DiskPlacement) :
    (placedCircleTangle p).carrier = p '' circleTangle.carrier := by
  rw [circleTangle_carrier, ← range_circleParametrization, ← range_comp]
  ext y
  simp only [EmbeddedBlueTangle.carrier, EmbeddedBlueTangle.parametrization,
    placedCircleTangle, mem_range, Sum.exists, Sigma.exists, IsEmpty.exists_iff,
    false_or, TauCeti.SmoothLinkEmbedding.singleton_apply, placedCircleEmbedding_apply,
    Sum.elim_inr, exists_const]
  rfl

/-- The birth point belongs to the actual cup disk
(BHPW l.597–620). -/
theorem birth_mem_cup : ((0 : DiskPlane), (1 / 4 : ℝ)) ∈ cup := by
  exact ⟨⟨0, by simp [webDisk]⟩, by simp [diskParametrization, parametrization]⟩

/-- Every spatial point of the cup lies strictly inside the disk
(BHPW l.597–620). -/
theorem cup_spatial_lt {z : DiskPlane × ℝ} (hz : z ∈ cup) : ‖z.1‖ < 1 := by
  obtain ⟨x, rfl⟩ := hz
  exact (norm_parametrization_le (x : DiskPlane)).trans_lt (by norm_num)

/-- The entire placed disk lies strictly inside the output disk, rather
than merely its outgoing circle (BHPW l.597–620). -/
theorem placedCup_spatial_lt (p : DiskPlacement) {z : DiskPlane × ℝ}
    (hz : z ∈ p.place cup) : ‖z.1‖ < 1 := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [DiskPlacement.product_apply]
  exact p.norm_apply_lt_one (cup_spatial_lt hx)

/-- Compactness supplies a uniform output radius strictly below one
for the whole placed cup (BHPW l.597–620). -/
theorem exists_placedCup_bound (p : DiskPlacement) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ z ∈ p.place cup, ‖z.1‖ ≤ c := by
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_cup.image p.product.isEmbedding.continuous).exists_isMaxOn
      ((show cup.Nonempty from ⟨_, birth_mem_cup⟩).image p.product)
      (continuous_norm.comp continuous_fst).continuousOn
  exact ⟨‖z.1‖, norm_nonneg _, placedCup_spatial_lt p hz, hmax⟩

/-- The actual placed surface has a positive empty output annulus
at all heights (BHPW l.597–620). -/
theorem exists_placedCup_empty_radialBand (p : DiskPlacement) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ p.place cup ∩ (radialBand ε ×ˢ univ) = ∅ := by
  obtain ⟨c, hc0, hc1, hbound⟩ := exists_placedCup_bound p
  refine ⟨(1 - c) / 2, by linarith, by linarith, ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hband⟩
  linarith [hbound z hz, hband.1.1]

/-- Both placed generators admit the same actual output radial side
collar for their disk-web object (BHPW l.597–627). -/
theorem exists_placedCupCap_radialSide (p : DiskPlacement) :
    ∃ ε : ℝ, (placedCircleTangle p).HasRadialSide (p.place cup) ε ∧
      (placedCircleTangle p).HasRadialSide (p.place cap) ε := by
  obtain ⟨ε, hε0, hε1, hside⟩ := exists_placedCup_empty_radialBand p
  have hcup : (placedCircleTangle p).HasRadialSide (p.place cup) ε :=
    ⟨hε0, hε1, by simpa only [range_eq_empty, DiskPlacement.cylinder, empty_prod] using hside⟩
  exact ⟨ε, hcup, by simpa only [place_cap] using hcup.reflect (placedCircleTangle p)⟩

/-- The placed cup's chronological markings are the empty source and
the actual placed target disk web (BHPW l.597–620). -/
theorem hasProductEnds_placedCup_tangle (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place cup) ∅ (placedCircleTangle p).carrier (1 / 8) := by
  simpa only [placedCircleTangle_carrier] using hasProductEnds_placedCup p

/-- The placed cap has precisely the reverse chronological markings
(BHPW (2.20), l.621–627). -/
theorem hasProductEnds_placedCap_tangle (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place cap) (placedCircleTangle p).carrier ∅ (1 / 8) := by
  simpa only [placedCircleTangle_carrier] using hasProductEnds_placedCap p

end ExoticS4.Movie.FoamCupModel
