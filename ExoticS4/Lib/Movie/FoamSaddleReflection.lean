module

public import ExoticS4.Lib.Movie.FoamSaddleRadialCollar

/-!
# Reflection and placement of the marked saddle

Chronological reversal exchanges the two complete end markings and
preserves their side collars. Reflecting the second planar coordinate
realizes that reversal on the actual saddle carrier (BHPW (2.20),
l.621–627). No equality in a foam quotient is used.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The coefficient changes sign under chronological reflection
(BHPW (2.20), l.621–627). -/
theorem timeCoefficient_reflect (t : ℝ) : timeCoefficient (1 - t) = -timeCoefficient t := by
  have hs : (4 * (1 - t) - 2) ^ 2 = (4 * t - 2) ^ 2 := by ring
  rw [timeCoefficient, timeCoefficient, hs]
  ring

/-- Reflection across the first coordinate axis of the disk
(BHPW (2.20), l.621–627). -/
def planarReflect (p : DiskPlane) : DiskPlane := !₂[p 0, -p 1]

/-- The planar reflection is involutive on the full disk plane
(BHPW (2.20), l.621–627). -/
theorem planarReflect_involutive : Involutive planarReflect := by
  intro p
  ext i
  fin_cases i <;> simp [planarReflect]

/-- Planar reflection preserves the actual disk and radial widths
(BHPW (2.20), l.621–627). -/
theorem norm_planarReflect (p : DiskPlane) : ‖planarReflect p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm_sq_coordinates, planarReflect]

/-- Combined planar and chronological reflection changes only the
sign of the defining equation (BHPW (2.20), l.621–627). -/
theorem equation_reflect (z : DiskPlane × ℝ) :
    equation (planarReflect z.1, 1 - z.2) = -equation z := by
  dsimp only [equation]
  rw [norm_planarReflect, timeCoefficient_reflect]
  simp only [planarReflect, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  ring

/-- Combined reflection preserves every point of the compact saddle
and exchanges its two chronological ends (BHPW (2.20), l.621–627). -/
theorem reflect_mem_saddle_iff (z : DiskPlane × ℝ) :
    (planarReflect z.1, 1 - z.2) ∈ saddle ↔ z ∈ saddle := by
  simp only [saddle, mem_inter_iff, mem_ofPred_eq, equation_reflect, neg_eq_zero,
    DiskPlacement.cylinder, mem_prod, webDisk, Metric.mem_closedBall,
    dist_zero_right, norm_planarReflect, mem_Icc]
  constructor <;> rintro ⟨he, hp, ht0, ht1⟩ <;> exact ⟨he, hp, by linarith, by linarith⟩

/-- Chronological reversal is realized by the actual planar reflected
carrier, including all boundary and collar points (BHPW (2.20), l.621–627). -/
theorem reflect_saddle : DiskPlacement.reflect '' saddle =
    (fun z : DiskPlane × ℝ => (planarReflect z.1, z.2)) '' saddle := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(planarReflect z.1, 1 - z.2), (reflect_mem_saddle_iff z).mpr hz, ?_⟩
    simp [DiskPlacement.reflect, DiskPlacement.changeHeight, planarReflect_involutive z.1]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(planarReflect z.1, 1 - z.2), (reflect_mem_saddle_iff z).mpr hz,
      by simp [DiskPlacement.reflect, DiskPlacement.changeHeight]⟩

/-- The reversed saddle has the exchanged actual disk-web product
ends with the same positive width (BHPW (2.20), l.621–627). -/
theorem hasProductEnds_reflectedSaddle :
    DiskPlacement.HasProductEnds (DiskPlacement.reflect '' saddle)
      (endTangle true).carrier (endTangle false).carrier (1 / 4) :=
  hasProductEnds_saddle_tangles.reflect

/-- Both side conditions survive chronological reversal on one common
positive radial collar (BHPW (2.20), l.621–627). -/
theorem exists_hasRadialSide_reflectedSaddle :
    ∃ ε : ℝ, (endTangle false).HasRadialSide (DiskPlacement.reflect '' saddle) ε ∧
      (endTangle true).HasRadialSide (DiskPlacement.reflect '' saddle) ε := by
  obtain ⟨ε, hf, ht⟩ := exists_hasRadialSide_saddle
  exact ⟨ε, hf.reflect (endTangle false), ht.reflect (endTangle true)⟩

/-- Reflection commutes with every specified planar placement of the
whole saddle, before taking any local-relation quotient
(BHPW (2.20), l.621–627). -/
theorem place_reflectedSaddle (p : DiskPlacement) :
    p.place (DiskPlacement.reflect '' saddle) = DiskPlacement.reflect '' p.place saddle :=
  p.place_reflect saddle

end ExoticS4.Movie.FoamSaddleModel
