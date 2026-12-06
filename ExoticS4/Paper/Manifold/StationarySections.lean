/-
The actual leg section windings of the two stationary fixed-hole seams.
-/
module

public import ExoticS4.Paper.Manifold.FixedHoleSlots
public import ExoticS4.Paper.Manifold.SeamData

/-!
# Marked section windings on seams 1 and 2

Use the actual stationary collars and the midpoint tracks of the A slots. In the order
of Table 1 (X l.580–595) the three sections have fiber degrees `(1,0,0)`.
Their projections in the base pants wind `(-1,1,0)` about B and `(-1,0,1)`
about C. These calculations use the positive normal coordinates `f-3` and `1/f`.
-/

@[expose] public section

open scoped unitInterval
open Set Topology

namespace ExoticS4.KnotBar.StationarySections

open PantsShear

/-- Indices 0 and 1 select seams 1 and 2. The chart coordinates are `(f,w)`. -/
noncomputable def seamChart : Fin 2 → OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  ![seamOneChart, seamTwoChart]

/-- The positive normal coordinates in the two receiving charts. -/
noncomputable def fiberCoord : Fin 2 → ℂ → ℂ := ![fun f ↦ f - 3, fun f ↦ f⁻¹]

/-- The inverse normal coordinates sending a nonzero normal value to `f`. -/
noncomputable def fiberOf : Fin 2 → ℂ → ℂ := ![fun a ↦ a + 3, fun a ↦ a⁻¹]

/-- The normal radii at the two stationary marks in R12. -/
noncomputable def fiberRadius : Fin 2 → ℝ := ![1 / 8, 1 / 10]

private theorem radius_pos (i : Fin 2) : 0 < fiberRadius i := by
  fin_cases i <;> norm_num [fiberRadius]

/-- The marked normal track. Only the A midpoint section turns in the normal direction. -/
noncomputable def fiberTrack (i : Fin 2) (r : Fin 3) :
    Path (0 + (fiberRadius i : ℂ)) (0 + (fiberRadius i : ℂ)) :=
  if r = 0 then circleLoop 0 (fiberRadius i) else Path.refl _

/-- The marked base tracks in Table 1 order, at A, B and C. -/
noncomputable def baseTrackData : Fin 3 → Σ z : ℂ, Path z z :=
  ![⟨0 + (2 : ℝ), (circleLoop 0 2).symm⟩,
    ⟨0 + (1 / 8 : ℝ), circleLoop 0 (1 / 8)⟩,
    ⟨1 + (1 / 8 : ℝ), circleLoop 1 (1 / 8)⟩]

/-- The base projection of the three marked sections. -/
noncomputable def baseTrack (r : Fin 3) : Path (baseTrackData r).1 (baseTrackData r).1 :=
  (baseTrackData r).2

/-- The chosen normal radius stays constant along each marked track. -/
theorem norm_fiberTrack (i : Fin 2) (r : Fin 3) (t : I) :
    ‖fiberTrack i r t‖ = fiberRadius i := by
  by_cases h : r = 0
  · simpa [fiberTrack, h, abs_of_pos (radius_pos i)] using
      norm_circleLoop_sub 0 (fiberRadius i) t
  · simp [fiberTrack, h, abs_of_pos (radius_pos i)]

/-- The track stays in the punctured normal disk. -/
theorem fiberTrack_ne_zero (i : Fin 2) (r : Fin 3) (t : I) :
    fiberTrack i r t ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_fiberTrack]
  exact radius_pos i

/-- The marked base sections stay in the twice-punctured plane. -/
theorem baseTrack_mem (r : Fin 3) (t : I) : baseTrack r t ∈ pants := by
  fin_cases r
  · exact circleLoop_mem (by norm_num) (by norm_num) (unitInterval.symm t)
  · exact circleLoop_mem (by norm_num) (by norm_num) t
  · exact circleLoop_mem (by norm_num) (by norm_num) t

/-- The inverse fiber coordinate is continuous on the punctured plane. -/
theorem continuousOn_fiberOf (i : Fin 2) :
    ContinuousOn (fiberOf i) {z : ℂ | z ≠ 0} := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (continuous_id.add continuous_const).continuousOn
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (continuousOn_inv₀ : ContinuousOn (Inv.inv : ℂ → ℂ) {0}ᶜ)

/-- The marked section in the actual `(f,w)` coordinates. -/
noncomputable def coordinateTrack (i : Fin 2) (r : Fin 3) :
    Path (fiberOf i (0 + (fiberRadius i : ℂ)), (baseTrackData r).1)
      (fiberOf i (0 + (fiberRadius i : ℂ)), (baseTrackData r).1) :=
  (pathOn (fiberTrack i r) (continuousOn_fiberOf i) (fiberTrack_ne_zero i r)).prod
    (baseTrack r)

/-- The coordinate track is the pointwise product of the two prescribed tracks. -/
theorem coordinateTrack_apply (i : Fin 2) (r : Fin 3) (t : I) :
    coordinateTrack i r t = (fiberOf i (fiberTrack i r t), baseTrack r t) := rfl

/-- Both components of the marked section stay in the receiving chart range. -/
theorem coordinateTrack_mem (i : Fin 2) (r : Fin 3) (t : I) :
    coordinateTrack i r t ∈ (seamChart i).target := by
  have hb := baseTrack_mem r t
  fin_cases i
  · change coordinateTrack 0 r t ∈ seamOneChart.target
    rw [seamOneChart_target]
    refine ⟨⟨?_, ?_⟩, hb.1, hb.2⟩
    · change 0 < ‖fiberTrack 0 r t + 3 - 3‖
      rw [add_sub_cancel_right, norm_fiberTrack 0 r t]
      exact radius_pos 0
    · change ‖fiberTrack 0 r t + 3 - 3‖ < 1 / 4
      rw [add_sub_cancel_right, norm_fiberTrack 0 r t]
      norm_num [fiberRadius]
  · change coordinateTrack 1 r t ∈ seamTwoChart.target
    rw [seamTwoChart_target]
    refine ⟨?_, hb.1, hb.2⟩
    change 5 < ‖(fiberTrack 1 r t)⁻¹‖
    rw [norm_inv, norm_fiberTrack 1 r t]
    norm_num [fiberRadius]

/-- The actual marked loop in the constructed receiving seam. -/
noncomputable def sectionLoop (i : Fin 2) (r : Fin 3) :=
  pathOn (coordinateTrack i r) (seamChart i).continuousOn_symm (coordinateTrack_mem i r)

/-- Applying the receiving chart recovers the coordinates pointwise along the marked loop. -/
theorem section_coordinates (i : Fin 2) (r : Fin 3) (t : I) :
    seamChart i (sectionLoop i r t) = coordinateTrack i r t :=
  (seamChart i).right_inv (coordinateTrack_mem i r t)

/-- The normal coordinate measured on the actual receiving loop is the marked normal track. -/
theorem section_fiber (i : Fin 2) (r : Fin 3) (t : I) :
    fiberCoord i (seamChart i (sectionLoop i r t)).1 = fiberTrack i r t := by
  rw [section_coordinates]
  fin_cases i
  · change fiberTrack 0 r t + 3 - 3 = fiberTrack 0 r t
    exact add_sub_cancel_right _ _
  · change (fiberTrack 1 r t)⁻¹⁻¹ = fiberTrack 1 r t
    exact inv_inv _

/-- The base coordinate measured on the actual receiving loop is the marked pants track. -/
theorem section_base (i : Fin 2) (r : Fin 3) (t : I) :
    (seamChart i (sectionLoop i r t)).2 = baseTrack r t := by
  rw [section_coordinates]
  rfl


private theorem expLoop_reverse (t : I) :
    Circle.expLoop (unitInterval.symm t) = (Circle.expLoop t)⁻¹ := by
  rw [Circle.expLoop_apply, Circle.expLoop_apply, ← Circle.exp_neg]
  change Circle.exp (2 * Real.pi * (1 - (t : ℝ))) = _
  rw [show 2 * Real.pi * (1 - (t : ℝ)) = -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi by ring,
    Circle.exp_add_two_pi]

private theorem outer_base_as_reciprocal (t : I) :
    baseTrack 0 t = ((Circle.expLoop t : ℂ) * (1 / 2))⁻¹ := by
  change 0 + (2 : ℂ) * (Circle.expLoop (unitInterval.symm t) : ℂ) = _
  rw [expLoop_reverse]
  simp [mul_inv_rev]

/-- The marked A section of seam 1 is exactly the `x₈` midpoint track at the R12 radii. -/
theorem section_one_midpoint (t : I) :
    sectionLoop 0 0 t = slotOneThreeLoop 1 1 fixedHoleYMark t := by
  rw [sectionLoop, pathOn_apply, slotOneThree_midpoint_track]
  congr 1
  apply Prod.ext
  · change 0 + (↑(1 / 8 : ℝ) : ℂ) * (Circle.expLoop t : ℂ) + 3 = _
    simp [mul_comm]
  · exact outer_base_as_reciprocal t

/-- The marked A section of seam 2 is exactly the `x₉` midpoint track at the R12 radii. -/
theorem section_two_midpoint (t : I) :
    sectionLoop 1 0 t = slotTwoThreeLoop 1 1 fixedHoleZMark t := by
  rw [sectionLoop, pathOn_apply, slotTwoThree_midpoint_track]
  congr 1
  apply Prod.ext
  · change (0 + (↑(1 / 10 : ℝ) : ℂ) * (Circle.expLoop t : ℂ))⁻¹ = _
    simp [mul_comm]
  · exact outer_base_as_reciprocal t

private theorem slot_base_mem (t : I) :
    (circleLoop 0 (1 / 8) t) ∈ baseEndAnnulus 0 := by
  have h := norm_circleLoop_sub 0 (1 / 8) t
  change 0 < ‖circleLoop 0 (1 / 8) t - 0‖ ∧ ‖circleLoop 0 (1 / 8) t - 0‖ < 1 / 4
  rw [h]
  norm_num

private theorem small_slot_mem {a : ℂ} (ha : a ∈ baseEndAnnulus 0) (t : I) :
    (a, circleLoop 0 (1 / 8) t) ∈
      (baseEndAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) :=
  ⟨ha, slot_base_mem t⟩

/-- The B section on seam 1 is the positive `w` circle in the `1|4` slot. -/
theorem section_one_B (t : I) :
    sectionLoop 0 1 t = slotOneFourChart.symm (1 / 8, circleLoop 0 (1 / 8) t) := by
  rw [slotOneFourChart_symm_eq_seamOne _ (small_slot_mem (by norm_num [baseEndAnnulus]) t),
    sectionLoop, pathOn_apply]
  congr 1
  change (0 + (↑(1 / 8 : ℝ) : ℂ) + 3, circleLoop 0 (1 / 8) t) =
    ((1 / 8 : ℂ) + 3, circleLoop 0 (1 / 8) t + 0)
  simp [add_comm]

/-- The C section on seam 1 is the positive `w-1` circle in the `1|7` slot. -/
theorem section_one_C (t : I) :
    sectionLoop 0 2 t = slotOneSevenChart.symm (1 / 8, circleLoop 0 (1 / 8) t) := by
  rw [slotOneSevenChart_symm_eq_seamOne _ (small_slot_mem (by norm_num [baseEndAnnulus]) t),
    sectionLoop, pathOn_apply]
  congr 1
  change (0 + (↑(1 / 8 : ℝ) : ℂ) + 3, 1 + (↑(1 / 8 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) =
    ((1 / 8 : ℂ) + 3, (0 + (↑(1 / 8 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) + 1)
  simp [add_comm]

private theorem outer_slot_mem (t : I) :
    ((1 / 10 : ℂ), circleLoop 0 (1 / 8) t) ∈
      {a : ℂ | 0 < ‖a‖ ∧ ‖a‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ) :=
  ⟨by norm_num, slot_base_mem t⟩

/-- The B section on seam 2 is the positive `w` circle in the `2|4` slot. -/
theorem section_two_B (t : I) :
    sectionLoop 1 1 t = slotTwoFourChart.symm (1 / 10, circleLoop 0 (1 / 8) t) := by
  rw [slotTwoFourChart_symm_eq_seamTwo _ (outer_slot_mem t), outerSlotCoordinates_symm_apply,
    sectionLoop, pathOn_apply]
  congr 1
  change ((0 + (↑(1 / 10 : ℝ) : ℂ))⁻¹, circleLoop 0 (1 / 8) t) =
    ((1 / 10 : ℂ)⁻¹, circleLoop 0 (1 / 8) t - -(0 : ℂ))
  simp

/-- The C section on seam 2 is the positive `w-1` circle in the `2|5` slot. -/
theorem section_two_C (t : I) :
    sectionLoop 1 2 t = slotTwoFiveChart.symm (1 / 10, circleLoop 0 (1 / 8) t) := by
  rw [slotTwoFiveChart_symm_eq_seamTwo _ (outer_slot_mem t), outerSlotCoordinates_symm_apply,
    sectionLoop, pathOn_apply]
  congr 1
  change ((0 + (↑(1 / 10 : ℝ) : ℂ))⁻¹, 1 + (↑(1 / 8 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) =
    ((1 / 10 : ℂ)⁻¹, (0 + (↑(1 / 8 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) - -(1 : ℂ))
  simp [add_comm]

/-- The fiber winding, measured in the actual chart, is one on the A mark and zero on B and C. -/
theorem section_fiber_degree (i : Fin 2) (r : Fin 3) :
    Circle.degree (phaseLoop (fiberTrack i r) (fiberTrack_ne_zero i r)) =
      (![1, 0, 0] : Fin 3 → ℤ) r := by
  apply Eq.trans (b := if r = 0 then 1 else 0)
  · by_cases h : r = 0
    · subst r
      exact degree_phaseLoop_center (radius_pos i)
    · rw [ite_eq_right h]
      apply Eq.trans _ (Circle.degree_refl (circlePhase (fiberTrack i r 0)
          (fiberTrack_ne_zero i r 0)))
      apply Circle.degree_congr
      intro t
      apply Circle.ext
      change phase (fiberTrack i r t) = phase (fiberTrack i r 0)
      simp [fiberTrack, h]
  · fin_cases r <;> decide

/-- The base windings measured in the actual chart certify the two inner legs and the
clockwise outer leg of the punctured base. -/
theorem section_base_degree (r : Fin 3) :
    Circle.degree (phaseLoop (baseTrack r) (fun t ↦ (baseTrack_mem r t).1)) =
      (![(-1), 1, 0] : Fin 3 → ℤ) r ∧
    Circle.degree (phaseLoop (subOneLoop (baseTrack r))
      (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2)) =
      (![(-1), 0, 1] : Fin 3 → ℤ) r := by
  fin_cases r
  · constructor
    · change Circle.degree (phaseLoop (circleLoop 0 2).symm _) = -1
      exact (degree_phaseLoop_symm (circleLoop 0 2) (circleLoop_ne_zero (by norm_num))).trans
        (congrArg Neg.neg (degree_phaseLoop_center (by norm_num)))
    · change Circle.degree (phaseLoop (subOneLoop (circleLoop 0 2).symm) _) = -1
      apply (degree_phaseLoop_symm (subOneLoop (circleLoop 0 2))
        (fun t hz ↦ circleLoop_ne_zero (by norm_num : ‖(0 : ℂ) - 1‖ ≠ |(2 : ℝ)|) t
          ((circleLoop_sub 0 1 2 t).symm.trans hz))).trans
      exact congrArg Neg.neg ((degree_phaseLoop_subOne_circle (by norm_num)).trans
        (degree_phaseLoop_inside (by norm_num) (by norm_num)))
  · exact ⟨degree_phaseLoop_center (by norm_num),
      (degree_phaseLoop_subOne_circle (by norm_num)).trans
        (degree_phaseLoop_outside (by norm_num) (by norm_num))⟩
  · exact ⟨degree_phaseLoop_outside (by norm_num) (by norm_num),
      (degree_phaseLoop_subOne_circle (by norm_num)).trans
        (degree_phaseLoop_inside (by norm_num) (by norm_num))⟩

/-- The measured fiber sum is the stationary Euler number in Table 1. -/
theorem section_euler (i : Fin 2) :
    ∑ r : Fin 3, Circle.degree (phaseLoop (fiberTrack i r) (fiberTrack_ne_zero i r)) =
      seamEulerNumber (if i = 0 then 1 else 2) := by
  simp only [section_fiber_degree]
  fin_cases i <;> decide

/-- The three marked projections have zero total winding about each base puncture. -/
theorem section_base_sum :
    (∑ r : Fin 3, Circle.degree (phaseLoop (baseTrack r) (fun t ↦ (baseTrack_mem r t).1))) = 0 ∧
    (∑ r : Fin 3, Circle.degree (phaseLoop (subOneLoop (baseTrack r))
      (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2))) = 0 := by
  constructor <;> rw [Fin.sum_univ_three]
  · rw [(section_base_degree 0).1, (section_base_degree 1).1, (section_base_degree 2).1]
    decide
  · rw [(section_base_degree 0).2, (section_base_degree 1).2, (section_base_degree 2).2]
    decide

end ExoticS4.KnotBar.StationarySections
