module

public import ExoticS4.Lib.Movie.FoamSaddleBoundary

/-!
# Complete boundary markings of the collared saddle

The two parametrized disk-web arcs cover precisely each chronological
section. The incoming and outgoing markings therefore give the actual
product ends of the constructed surface, with no unmarked components
(BHPW l.597–620).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- Every point of either compact marked arc lies in its prescribed
chronological section (BHPW l.597–620). -/
theorem endArc_mem_endSection (upper negative : Bool) {u : ℝ} (hu : u ^ 2 ≤ 1) :
    endArc upper negative u ∈ endSection upper := by
  refine ⟨?_, ?_⟩
  · apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    have h := arcRadiusSq_le_one hu
    rw [← norm_sq_endArc upper negative] at h
    nlinarith [norm_nonneg (endArc upper negative u)]
  · rw [norm_sq_endArc]
    have h := arcSum_sq u
    have he := arcRadiusSq_equation u
    cases upper <;> cases negative <;> simp [endArc, branchSign, endSign] <;> nlinarith

/-- The two marked arcs omit no point of either end section
(BHPW l.597–620). -/
theorem exists_endArc_of_mem {upper : Bool} {p : DiskPlane} (hp : p ∈ endSection upper) :
    ∃ negative : Bool, ∃ u : ℝ, u ^ 2 ≤ 1 ∧ endArc upper negative u = p := by
  let negative : Bool := decide (p 0 + endSign upper * p 1 < 0)
  let u := branchSign negative * (p 0 - endSign upper * p 1)
  have hu2 : u ^ 2 = (p 0 - endSign upper * p 1) ^ 2 := by
    dsimp only [u]
    cases negative <;> dsimp [branchSign] <;> ring
  have he0 : ‖p‖ ^ 2 - cutoff (‖p‖ ^ 2) = (p 0 - endSign upper * p 1) ^ 2 := by
    have hn := norm_sq_coordinates p
    have hprod := hp.2
    cases upper <;> simp [endSign] at hprod ⊢ <;> nlinarith
  have he : radiusChange (‖p‖ ^ 2) = u ^ 2 := he0.trans hu2.symm
  have hr : ‖p‖ ^ 2 = arcRadiusSq u := by
    apply strictMono_radiusChange.injective
    exact he.trans (arcRadiusSq_equation u).symm
  have hsq : arcSum u ^ 2 = (p 0 + endSign upper * p 1) ^ 2 := by
    rw [arcSum_sq, ← hr, hu2, norm_sq_coordinates]
    cases upper <;> dsimp [endSign] <;> ring
  have hs : branchSign negative * arcSum u = p 0 + endSign upper * p 1 := by
    have hpos := arcSum_pos u
    by_cases h : p 0 + endSign upper * p 1 < 0
    · have hb : negative = true := by simp [negative, h]
      rw [hb]
      dsimp [branchSign]
      nlinarith
    · have hb : negative = false := by simp [negative, h]
      rw [hb]
      dsimp [branchSign]
      nlinarith
  refine ⟨negative, u, ?_, ?_⟩
  · have hn : ‖p‖ ≤ 1 := by simpa [webDisk] using hp.1
    rw [← he]
    dsimp [radiusChange]
    nlinarith [cutoff_nonneg (‖p‖ ^ 2), norm_nonneg p]
  · have hb : branchSign negative * branchSign negative = 1 := by
      cases negative <;> norm_num [branchSign]
    have hu : branchSign negative * u = p 0 - endSign upper * p 1 := by
      dsimp only [u]
      rw [← mul_assoc, hb, one_mul]
    have hsum := endArc_sum upper negative u
    have hdiff := endArc_difference upper negative u
    rw [hs] at hsum
    rw [hu] at hdiff
    ext i
    fin_cases i
    · change (endArc upper negative u) 0 = p 0
      linarith
    · change (endArc upper negative u) 1 = p 1
      cases upper <;> simp [endSign] at hsum hdiff <;> linarith

/-- The actual disk-web carrier is the entire prescribed saddle end,
including both arcs and all four side endpoints (BHPW l.597–620). -/
theorem endTangle_carrier (upper : Bool) : (endTangle upper).carrier = endSection upper := by
  apply Set.Subset.antisymm
  · rintro p ⟨⟨i, s⟩ | ⟨i, z⟩, rfl⟩
    · change arcEmbedding upper (i == 1) s ∈ endSection upper
      rw [arcEmbedding_apply]
      exact endArc_mem_endSection upper (i == 1) (by
        nlinarith [s.property.1, s.property.2])
    · exact i.elim0
  · intro p hp
    obtain ⟨negative, u, hu, rfl⟩ := exists_endArc_of_mem hp
    let s : unitInterval := ⟨(u + 1) / 2, by constructor <;> nlinarith⟩
    have hs : 2 * (s : ℝ) - 1 = u := by dsimp [s]; ring
    cases negative
    · simpa [endTangle, arcEmbedding_apply, hs] using (endTangle upper).arc_mem_carrier 0 s
    · simpa [endTangle, arcEmbedding_apply, hs] using (endTangle upper).arc_mem_carrier 1 s

/-- The constructed saddle has precisely these two marked disk webs
as its chronological product ends (BHPW l.597–620). -/
theorem hasProductEnds_saddle_tangles :
    DiskPlacement.HasProductEnds saddle (endTangle false).carrier
      (endTangle true).carrier (1 / 4) := by
  rw [endTangle_carrier, endTangle_carrier]
  exact hasProductEnds_saddle

/-- All prescribed planar placements retain the actual marked end
carriers and their entire product collars (BHPW l.597–620). -/
theorem hasProductEnds_placedSaddle_tangles (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place saddle) (p '' (endTangle false).carrier)
      (p '' (endTangle true).carrier) (1 / 4) :=
  hasProductEnds_saddle_tangles.place p

end ExoticS4.Movie.FoamSaddleModel
