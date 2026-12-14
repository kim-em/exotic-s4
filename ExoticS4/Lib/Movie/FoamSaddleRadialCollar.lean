module

public import ExoticS4.Lib.Movie.FoamSaddleMarking

/-!
# Radial endpoint collars of the marked saddle

Near both ends of each interval parametrization the end arcs are
exactly radial. Compactness gives a common positive radial width for
both marked webs, and the entire saddle in that side collar is the
product of their common endpoint rays (BHPW l.597–620).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The incoming interval endpoint has its fixed signed coordinate
on the boundary circle (BHPW l.597–620). -/
theorem arcEmbedding_zero (upper negative : Bool) :
    arcEmbedding upper negative 0 = !₂[0, branchSign negative * endSign upper] := by
  rw [arcEmbedding_apply]
  norm_num only [Icc.coe_zero, mul_zero, zero_sub]
  have hs : arcSum (-1) = 1 := by
    simpa using arcSum_outer (u := -1) (by norm_num)
  ext i
  fin_cases i <;> dsimp only [endArc]
  all_goals rw [hs]
  all_goals ring

/-- The outgoing interval endpoint is fixed independently of the
chronological end (BHPW l.597–620). -/
theorem arcEmbedding_one (upper negative : Bool) :
    arcEmbedding upper negative 1 = !₂[branchSign negative, 0] := by
  rw [arcEmbedding_apply]
  norm_num only [Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num]
  have hs : arcSum 1 = 1 := by
    simpa using arcSum_outer (u := 1) (by norm_num)
  ext i
  fin_cases i <;> dsimp only [endArc]
  all_goals rw [hs]
  all_goals ring

/-- Both disk-web markings have exactly the same four endpoints;
only their pairing changes across the saddle (BHPW l.597–620). -/
theorem range_endpoints_eq :
    range (endTangle false).endpoint = range (endTangle true).endpoint := by
  apply Set.Subset.antisymm
  all_goals
    rintro _ ⟨⟨i, b⟩, rfl⟩
    refine ⟨(if b then i else Fin.rev i, b), ?_⟩
    cases b <;> fin_cases i <;>
      norm_num [EmbeddedBlueTangle.endpoint, endTangle, arcEmbedding_zero,
        arcEmbedding_one, branchSign, endSign]

/-- The initial part of every marked end arc is an exact radial
segment, including its boundary point (BHPW l.597–620). -/
theorem arcEmbedding_lower_radial (upper negative : Bool) (s : unitInterval)
    (hs : (s : ℝ) ≤ 1 / 16) :
    arcEmbedding upper negative s = (1 - 2 * (s : ℝ)) • arcEmbedding upper negative 0 := by
  have hsq : 1 / 2 ≤ (2 * (s : ℝ) - 1) ^ 2 := by nlinarith [s.property.1]
  have hneg : 2 * (s : ℝ) - 1 ≤ 0 := by linarith
  rw [arcEmbedding_apply, arcEmbedding_apply]
  simp only [endArc, arcSum_outer hsq, abs_of_nonpos hneg]
  norm_num only [Icc.coe_zero, mul_zero, zero_sub,
    arcSum_outer (by norm_num : (1 / 2 : ℝ) ≤ (-1) ^ 2), abs_neg, abs_one]
  ext i
  fin_cases i
  · simp
  · simp
    ring

/-- The terminal part of every marked end arc is also an exact radial
segment, with its original orientation (BHPW l.597–620). -/
theorem arcEmbedding_upper_radial (upper negative : Bool) (s : unitInterval)
    (hs : (s : ℝ) ≤ 1 / 16) :
    arcEmbedding upper negative (unitInterval.symm s) =
      (1 - 2 * (s : ℝ)) • arcEmbedding upper negative 1 := by
  have hsq : 1 / 2 ≤ (2 * (1 - (s : ℝ)) - 1) ^ 2 := by nlinarith [s.property.1]
  have hpos : 0 ≤ 2 * (1 - (s : ℝ)) - 1 := by linarith
  rw [arcEmbedding_apply, arcEmbedding_apply]
  change endArc upper negative (2 * (1 - (s : ℝ)) - 1) = _
  simp only [endArc, arcSum_outer hsq, abs_of_nonneg hpos]
  norm_num only [Icc.coe_one, mul_one, sub_self, show (2 : ℝ) - 1 = 1 by norm_num,
    arcSum_outer (by norm_num : (1 / 2 : ℝ) ≤ 1 ^ 2), abs_one]
  ext i
  fin_cases i
  · simp
    ring
  · simp

/-- Each of the two disk-web markings has its prescribed radial
endpoint parametrizations (BHPW l.597–620). -/
theorem radialNearEnds_endTangle (upper : Bool) :
    (endTangle upper).RadialNearEnds (1 / 16) := by
  intro i b s hs
  cases b
  · exact arcEmbedding_lower_radial upper (i == 1) s hs
  · exact arcEmbedding_upper_radial upper (i == 1) s hs

/-- Each actual end web has a positive radial product collar,
including the complete compact middle-part exclusion
(BHPW l.597–620). -/
theorem exists_hasRadialEnds_endTangle (upper : Bool) :
    ∃ ε : ℝ, (endTangle upper).HasRadialEnds ε :=
  (endTangle upper).exists_hasRadialEnds (by norm_num) (by norm_num)
    (radialNearEnds_endTangle upper)

/-- The same four radial segments occur in either marked end section
(BHPW l.597–620). -/
theorem endTangle_inter_radialBand (upper : Bool) :
    (endTangle upper).carrier ∩ radialBand (1 / 8) = radialSection := by
  rw [endTangle_carrier]
  ext p
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨hb, ?_⟩
    simpa only [cutoff_radialBand hb, mul_zero] using hp.2
  · rintro ⟨hb, he⟩
    refine ⟨⟨?_, ?_⟩, hb⟩
    · simpa only [webDisk, Metric.mem_closedBall, dist_zero_right] using hb.2
    · simp only [cutoff_radialBand hb, mul_zero, he]

/-- At every smaller width, the entire saddle side remains the
product of either end web's radial part (BHPW l.597–620). -/
theorem saddle_inter_smaller_radialBand (upper : Bool) {ε : ℝ} (hε : ε ≤ 1 / 8) :
    saddle ∩ (radialBand ε ×ˢ univ) =
      DiskPlacement.cylinder ((endTangle upper).carrier ∩ radialBand ε) 0 1 := by
  have hb : radialBand ε ⊆ radialBand (1 / 8) := fun p hp =>
    ⟨by linarith [hp.1], hp.2⟩
  ext z
  constructor
  · rintro ⟨hz, hp, _⟩
    have h := Set.ext_iff.mp saddle_inter_radialBand z |>.mp ⟨hz, hb hp, trivial⟩
    exact ⟨⟨(Set.ext_iff.mp (endTangle_inter_radialBand upper) z.1).mpr h.1 |>.1, hp⟩, h.2⟩
  · rintro ⟨⟨hz, hp⟩, ht⟩
    have hr := (Set.ext_iff.mp (endTangle_inter_radialBand upper) z.1).mp ⟨hz, hb hp⟩
    exact ⟨((Set.ext_iff.mp saddle_inter_radialBand z).mpr ⟨hr, ht⟩).1, hp, trivial⟩

/-- Both marked end webs admit a common positive radial width at which
the entire saddle satisfies the disk-web side condition
(BHPW l.597–620). -/
theorem exists_hasRadialSide_saddle :
    ∃ ε : ℝ, (endTangle false).HasRadialSide saddle ε ∧
      (endTangle true).HasRadialSide saddle ε := by
  obtain ⟨ε, hε⟩ := exists_hasRadialEnds_endTangle false
  obtain ⟨δ, hδ⟩ := exists_hasRadialEnds_endTangle true
  let r := min (1 / 8 : ℝ) (min ε δ)
  have hr0 : 0 < r := lt_min (by norm_num) (lt_min hε.1 hδ.1)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hf := EmbeddedBlueTangle.HasRadialEnds.mono (endTangle false) hε hr0 hrε
  have ht := EmbeddedBlueTangle.HasRadialEnds.mono (endTangle true) hδ hr0 hrδ
  refine ⟨r, ⟨hr0, hr1, ?_⟩, ⟨hr0, hr1, ?_⟩⟩
  · rw [saddle_inter_smaller_radialBand false (min_le_left _ _), hf.2.2]
  · rw [saddle_inter_smaller_radialBand true (min_le_left _ _), ht.2.2]

end ExoticS4.Movie.FoamSaddleModel
