/-
Stationary slot coordinates at the two fixed holes over the A end.
-/
module

public import ExoticS4.Paper.Manifold.OuterSlots
public import ExoticS4.Paper.Manifold.PantsDegree
public import ExoticS4.Paper.Manifold.PathSquare

/-!
# Fixed-hole slots over A

At the two fixed holes of the inverse half-turn (X l.492–495), the stationary collar
coordinates are `(f - 3, 1 / w)` and `(1 / f, 1 / w)`. In particular the positive
base loop winds counterclockwise in `1 / w`, as opposed to the original base
coordinate `w`. We use the full stationary seam charts so the slot loops are actual
loops in `OSpace` and can be read in the bar-12 collar parameters of R12.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

/-- The outer base coordinate vanishes at the A end. -/
noncomputable def outerBaseCoordinates : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (p.1, p.2⁻¹)
  invFun p := (p.1, p.2⁻¹)
  source := {p | p.2 ≠ 0}
  target := {p | p.2 ≠ 0}
  map_source' _ hp := inv_ne_zero hp
  map_target' _ hp := inv_ne_zero hp
  left_inv' _ _ := by simp
  right_inv' _ _ := by simp
  open_source := isOpen_ne_fun continuous_snd continuous_const
  open_target := isOpen_ne_fun continuous_snd continuous_const
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.inv₀ fun _ hp ↦ hp)
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.inv₀ fun _ hp ↦ hp)

/-- The ambient change to `1 / w` is smooth in either direction. -/
theorem contDiffOn_outerBaseCoordinates : ContDiffOn ℝ ∞ outerBaseCoordinates
    outerBaseCoordinates.source :=
  contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.inv fun _ hp ↦ hp)

/-- Slot `1|3`, in positively oriented coordinates `(f - 3, 1 / w)` (X l.525–535). -/
noncomputable def slotOneThreeChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  (seamOneChart.trans (slotTranslation 3 0).toOpenPartialHomeomorph).trans outerBaseCoordinates

/-- Slot `2|3`, in positively oriented coordinates `(1 / f, 1 / w)` (X l.525–535). -/
noncomputable def slotTwoThreeChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  (seamTwoChart.trans (outerSlotCoordinates 0)).trans outerBaseCoordinates

/-- Inverse coordinates at `1|3` use exactly the seam 1 collar. -/
theorem slotOneThreeChart_symm_apply (p : ℂ × ℂ) :
    slotOneThreeChart.symm p = seamOneChart.symm (p.1 + 3, p.2⁻¹) := by
  simp [slotOneThreeChart, outerBaseCoordinates, slotTranslation]

/-- Inverse coordinates at `2|3` use exactly the seam 2 collar. -/
theorem slotTwoThreeChart_symm_apply (p : ℂ × ℂ) :
    slotTwoThreeChart.symm p = seamTwoChart.symm (p.1⁻¹, p.2⁻¹) := by
  simp [slotTwoThreeChart, outerBaseCoordinates, outerSlotMap]

/-- The ambient range of the `1|3` coordinates. Restricting to `|1 / w| < 1`
selects the A-end collar. -/
theorem slotOneThreeChart_target : slotOneThreeChart.target =
    {p | p.1 ∈ baseEndAnnulus 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  rw [slotOneThreeChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.trans_target, seamOneChart_target]
  ext p
  simp [outerBaseCoordinates, slotTranslation, seamOneFiber, baseEndAnnulus, and_assoc]; tauto

/-- The ambient range of the `2|3` coordinates, in the positive outer-hole direction. -/
theorem slotTwoThreeChart_target : slotTwoThreeChart.target =
    {p | 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 5 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  rw [slotTwoThreeChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.trans_target, seamTwoChart_target]
  ext p
  by_cases h : p.1 = 0
  · simp [outerBaseCoordinates, outerSlotMap, seamTwoFiber, h]
  · have hf : (5 : ℝ) < ‖p.1⁻¹‖ ↔ ‖p.1‖ < 1 / 5 := by
      simpa only [norm_inv, one_div] using
        (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 5) (norm_pos_iff.mpr h))
    simp [outerBaseCoordinates, outerSlotMap, seamTwoFiber, h, -norm_inv, hf]; tauto

/-- Both directions of the `1|3` chart are smooth. -/
theorem slotOneThreeChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneThreeChart slotOneThreeChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotOneThreeChart.symm
      slotOneThreeChart.target :=
  ⟨contDiffOn_outerBaseCoordinates.contMDiffOn.comp'
      ((contDiff_slotTranslation 3 0).contMDiff.contMDiffOn.comp' seamOneChart_smooth.1),
    (seamOneChart_smooth.2.comp' (contDiff_slotTranslation_symm 3 0).contMDiff.contMDiffOn).comp'
      contDiffOn_outerBaseCoordinates.contMDiffOn⟩

/-- Both directions of the `2|3` chart are smooth. -/
theorem slotTwoThreeChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoThreeChart slotTwoThreeChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotTwoThreeChart.symm
      slotTwoThreeChart.target :=
  ⟨contDiffOn_outerBaseCoordinates.contMDiffOn.comp'
      ((contDiffOn_outerSlotMap 0).contMDiffOn.comp' seamTwoChart_smooth.1),
    by
      rw [show (slotTwoThreeChart.symm : (ℂ × ℂ) → OSpace) =
        fun p ↦ seamTwoChart.symm (p.1⁻¹, p.2⁻¹) from funext slotTwoThreeChart_symm_apply]
      apply seamTwoChart_smooth.2.comp
        ((contDiff_fst.contDiffOn.inv fun _ hp ↦
          norm_pos_iff.mp (slotTwoThreeChart_target ▸ hp).1).prodMk
          (contDiff_snd.contDiffOn.inv fun _ hp ↦
            (slotTwoThreeChart_target ▸ hp).2.2.1)).contMDiffOn
      intro p hp
      rw [slotTwoThreeChart, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.trans_target] at hp
      simpa [outerBaseCoordinates, outerSlotMap] using hp.2.2⟩

/-- A common product of punctured disks in both fixed-hole slots over A. -/
def fixedHoleSlotBlock : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | (0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 5) ∧ (0 < ‖p.2‖ ∧ ‖p.2‖ < 1)},
    ((isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).inter
    ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))⟩

/-- The stationary chart at `y` contains the full smaller open slot. -/
theorem fixedHoleSlotBlock_target_one : (fixedHoleSlotBlock : Set (ℂ × ℂ)) ⊆
    slotOneThreeChart.target := by
  rw [slotOneThreeChart_target]
  rintro p ⟨⟨ha, hb⟩, hc, hd⟩
  exact ⟨⟨by simpa only [sub_zero] using ha,
    by simpa only [sub_zero] using hb.trans (by norm_num : (1 / 5 : ℝ) < 1 / 4)⟩,
    norm_pos_iff.mp hc, fun h ↦ by simp [h] at hd⟩

/-- The stationary chart at `z` contains the full smaller open slot. -/
theorem fixedHoleSlotBlock_target_two : (fixedHoleSlotBlock : Set (ℂ × ℂ)) ⊆
    slotTwoThreeChart.target := by
  rw [slotTwoThreeChart_target]
  rintro p ⟨⟨ha, hb⟩, hc, hd⟩
  exact ⟨ha, hb, norm_pos_iff.mp hc, fun h ↦ by simp [h] at hd⟩

/-- An integral torus slope, acting at fixed radial coordinates in either slot. -/
noncomputable def fixedHoleSlope (a b : ℤ) (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlotBlock :=
  ⟨((u : ℂ) ^ a * p.val.1, (u : ℂ) ^ b * p.val.2), by
    simpa [fixedHoleSlotBlock, norm_mul, norm_zpow, zpow_ne_zero _ u.coe_ne_zero] using p.property⟩

/-- The parametrized slope at an actual slot point (X l.525–535). -/
noncomputable def fixedHoleSlopeLoop (a b : ℤ) (p : fixedHoleSlotBlock) : Path p p where
  toFun t := fixedHoleSlope a b (Circle.expLoop t) p
  continuous_toFun :=
    let hc : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtypeVal
    (((hc.comp ((continuous_zpow a).comp Circle.expLoop.continuous)).mul
      (continuous_const : Continuous fun _ : I ↦ p.val.1)).prodMk
        ((hc.comp ((continuous_zpow b).comp Circle.expLoop.continuous)).mul
          (continuous_const : Continuous fun _ : I ↦ p.val.2))).subtype_mk _
  source' := Subtype.ext (by simp [fixedHoleSlope])
  target' := Subtype.ext (by simp [fixedHoleSlope])

/-- Push a slot slope into `OSpace` through the stationary chart at `y`. -/
noncomputable def slotOneThreeLoop (a b : ℤ) (p : fixedHoleSlotBlock) :=
  pathOn ((fixedHoleSlopeLoop a b p).map continuous_subtypeVal)
    slotOneThreeChart.continuousOn_symm (fun t ↦
      fixedHoleSlotBlock_target_one (fixedHoleSlopeLoop a b p t).property)

/-- Push a slot slope into `OSpace` through the stationary chart at `z`. -/
noncomputable def slotTwoThreeLoop (a b : ℤ) (p : fixedHoleSlotBlock) :=
  pathOn ((fixedHoleSlopeLoop a b p).map continuous_subtypeVal)
    slotTwoThreeChart.continuousOn_symm (fun t ↦
      fixedHoleSlotBlock_target_two (fixedHoleSlopeLoop a b p t).property)

/-- Normalized coordinate loop of a slope exponent. -/
noncomputable def fixedHoleExponentLoop (a : ℤ) := Circle.expLoop.map (continuous_zpow a)

/-- The actual coordinate winding of an exponent, with the positive directions
chosen as `f - 3`, `1 / f` and `1 / w` (X l.525–535). -/
theorem degree_fixedHoleExponentLoop (a : ℤ) : Circle.degree (fixedHoleExponentLoop a) = a := by
  simp [fixedHoleExponentLoop, Circle.degree_map_zpow, Circle.degree_expLoop]

/-- The slot chart at `y` recovers the two windings of the pushed-in loop pointwise. -/
theorem slotOneThreeLoop_coordinates (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    slotOneThreeChart (slotOneThreeLoop a b p t) =
      ((fixedHoleExponentLoop a t : ℂ) * p.val.1, (fixedHoleExponentLoop b t : ℂ) * p.val.2) :=
  slotOneThreeChart.right_inv (fixedHoleSlotBlock_target_one (fixedHoleSlopeLoop a b p t).property)

/-- The slot chart at `z` recovers the two windings in the positive reciprocal directions. -/
theorem slotTwoThreeLoop_coordinates (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    slotTwoThreeChart (slotTwoThreeLoop a b p t) =
      ((fixedHoleExponentLoop a t : ℂ) * p.val.1, (fixedHoleExponentLoop b t : ℂ) * p.val.2) :=
  slotTwoThreeChart.right_inv (fixedHoleSlotBlock_target_two (fixedHoleSlopeLoop a b p t).property)

/-- Twice the candidate section `(1,1)` is the sum of the meridian and the
candidate twice-around curve `(1,2)`, as torus parametrizations (X l.530–535). -/
theorem fixedHole_midpoint (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope 1 1 u (fixedHoleSlope 1 1 u p) =
      fixedHoleSlope 1 0 u (fixedHoleSlope 1 2 u p) :=
  Subtype.ext (by simp [fixedHoleSlope, pow_two, mul_assoc])

/-- The marked torus at `y` uses the radii in R12's first receiving collar. -/
noncomputable def fixedHoleYMark : fixedHoleSlotBlock :=
  ⟨(1 / 8, 1 / 2), by norm_num [fixedHoleSlotBlock]⟩

/-- The marked torus at `z` uses the radii in R12's second receiving collar. -/
noncomputable def fixedHoleZMark : fixedHoleSlotBlock :=
  ⟨(1 / 10, 1 / 2), by norm_num [fixedHoleSlotBlock]⟩

/-- The candidate section at `y` is the one-turn track in R12's seam 1 collar. -/
theorem slotOneThree_midpoint_track (t : I) :
    slotOneThreeLoop 1 1 fixedHoleYMark t = seamOneChart.symm
      ((Circle.expLoop t : ℂ) * (1 / 8) + 3, ((Circle.expLoop t : ℂ) * (1 / 2))⁻¹) := by
  rw [slotOneThreeLoop, pathOn_apply, slotOneThreeChart_symm_apply]
  change seamOneChart.symm (((Circle.expLoop t : ℂ) ^ (1 : ℤ) * (1 / 8)) + 3,
    ((Circle.expLoop t : ℂ) ^ (1 : ℤ) * (1 / 2))⁻¹) = _
  simp only [zpow_one]

/-- The candidate section at `z` is the one-turn track in R12's seam 2 collar. -/
theorem slotTwoThree_midpoint_track (t : I) :
    slotTwoThreeLoop 1 1 fixedHoleZMark t = seamTwoChart.symm
      (((Circle.expLoop t : ℂ) * (1 / 10))⁻¹, ((Circle.expLoop t : ℂ) * (1 / 2))⁻¹) := by
  rw [slotTwoThreeLoop, pathOn_apply, slotTwoThreeChart_symm_apply]
  change seamTwoChart.symm (((Circle.expLoop t : ℂ) ^ (1 : ℤ) * (1 / 10))⁻¹,
    ((Circle.expLoop t : ℂ) ^ (1 : ℤ) * (1 / 2))⁻¹) = _
  simp only [zpow_one]

end ExoticS4.KnotBar
