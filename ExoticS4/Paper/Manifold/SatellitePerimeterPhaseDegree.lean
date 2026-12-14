import ExoticS4.Paper.Manifold.SatelliteExternalPreferredSmoothPhase

/-!
# Degree of the native satellite perimeter phase

Paper X, §2.4, lines 867–874, describes the separating curve on the
satellite bar. In the
perimeter parametrization used here, the first eighth traverses the low
chord. Its reciprocal phase lies in the right half-plane and runs from
negative to positive imaginary part, which determines the degree.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SeparatingSlit DrilledTube CornerRounding EndPantsAnnuli OneHoleContour
open private trace trace_on_outer from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips
open private slit_model from ExoticS4.Paper.Manifold.SatelliteSectorSignedBand
open private place_end chordLow from ExoticS4.Paper.Manifold.SatelliteCuffClass
open private exp_neg_reach from ExoticS4.Paper.Manifold.SatelliteCutPantsPlane
open private angle angle_upper angle_bounds corner_coordinates
  from ExoticS4.Paper.Manifold.SatelliteContourPieces
open private point radius_bounds direction_bound
  from ExoticS4.Paper.Manifold.SatelliteOneHoleContour
open private half_radius from ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli

private def firstEighth (t : I) : I :=
  ⟨t.val / 8, div_nonneg t.property.1 (by norm_num), by linarith [t.property.2]⟩

private theorem perimeter_firstEighth (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    perimeter p hp n (firstEighth t) = chordLow p hp t := by
  unfold perimeter
  rw [Path.trans_apply]
  split
  · rw [Path.trans_apply]
    split
    · rw [Path.trans_apply]
      split
      · apply congrArg (chordLow p hp)
        apply Subtype.ext
        change 2 * (2 * (2 * ((t : ℝ) / 8))) = t.val
        ring
      · rename_i h
        exfalso
        apply h
        change 2 * (2 * ((t : ℝ) / 8)) ≤ 1 / 2
        linarith [t.property.2]
    · rename_i h
      exfalso
      apply h
      change 2 * ((t : ℝ) / 8) ≤ 1 / 2
      linarith [t.property.2]
  · rename_i h
    exfalso
    apply h
    change (t : ℝ) / 8 ≤ 1 / 2
    linarith [t.property.2]

private def chordPhase (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) : Circle :=
  perimeterPhase p hp n (unitToCircle (firstEighth t))

private def chordSector (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) : SectorRim :=
  markedSectorRim p hp n (unitToCircle (firstEighth t))

private theorem chordSector_placement (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    let v := chordSector p hp n t
    let q := logarithmicCylinder false v.val
    ((halfAnnulus false (q.1, 1)).val, (openRimParam q.2).val.2) = (chordCrossing t, 0) := by
  let v := chordSector p hp n t
  let P := placementHomeomorph p hp n
  let y : pantsProductBoundary := ⟨(chordCrossing t, 0), Or.inl (Or.inl rfl)⟩
  have hpv : sectorSlit p hp n false v = chordLow p hp t := by
    change sectorSlit p hp n false (markedSectorRim p hp n _) = _
    rw [markedSectorRim_apply, Path.toCircle_unitToCircle, perimeter_firstEighth]
  have hpy : P y = chordLow p hp t := place_end p hp n (chordCrossing t) 0 (Or.inl rfl)
  have he := congrArg (fun z : boundaryFaces p hp ↦ (P.symm z).val) (hpv.trans hpy.symm)
  change (P.symm (sectorSlit p hp n false v)).val = (P.symm (P y)).val at he
  rw [P.symm_apply_apply, slit_model] at he
  exact he

private theorem chordSector_snd (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    (chordSector p hp n t).val.2 = -1 := by
  let v := chordSector p hp n t
  let q := logarithmicCylinder false v.val
  have ht := (logarithmicCylinder_square false (x := v.val) (by simp)).2
  have hr : (openRimParam q.2).val.2.val = q.2.val + 1 / 2 := by
    change (trace q.2.val).2 = _
    rw [show q.2.val = (q.2.val + 1 / 2) - 1 / 2 by ring]
    have hm : q.2.val + 1 / 2 ∈ Icc 0 1 := by
      obtain ⟨hl, hh⟩ := abs_le.mp ht
      exact ⟨by linarith, by linarith⟩
    rw [trace_on_outer _ hm]
    ring
  have hh := congrArg (fun z : Pants × I ↦ z.2.val) (chordSector_placement p hp n t)
  change (openRimParam q.2).val.2.val = 0 at hh
  rw [hr] at hh
  have he : Real.exp (reach * v.val.2) = 3 / 5 := by
    have hg := logarithmicCylinder_height false v.val
    change q.2.val = _ at hg
    rw [hg] at hh
    field_simp [show Real.exp (reach * v.val.2) + 1 ≠ 0 by positivity] at hh
    linarith
  rw [← exp_neg_reach] at he
  have he' := Real.exp_injective he
  change v.val.2 = -1
  apply mul_left_cancel₀ reach_pos.ne'
  linarith

private theorem chordPhase_coe (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    (chordPhase p hp n t : ℂ) =
      NormedSpace.normalize (⟨reach, -aperture * (chordSector p hp n t).val.1⟩ : ℂ) := by
  change (polarRim.symm (chordSector p hp n t) : ℂ) = _
  rw [polarRim_symm_apply, chordSector_snd]
  congr 2
  ring

private theorem chordPhase_re_pos (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    0 < (chordPhase p hp n t : ℂ).re := by
  rw [chordPhase_coe]
  let z : ℂ := ⟨reach, -aperture * (chordSector p hp n t).val.1⟩
  have hz : z ≠ 0 := fun h ↦ reach_pos.ne' (congrArg Complex.re h)
  change 0 < (‖z‖⁻¹ • z : ℂ).re
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hz)) reach_pos

private theorem upperCut_im_pos : 0 < (loop upperCut : ℂ).im := by
  let w := Circle.expLoop upperCut
  have h : 0 < (w : ℂ).im := by
    change 0 < (Circle.expLoop upperCut : ℂ).im
    rw [Circle.expLoop_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    change 0 < Real.sin (angle upperCut)
    rw [angle_upper]
    exact Real.sin_pos_of_pos_of_lt_pi angle_bounds.1 angle_bounds.2
  have hr : 0 < radius (w : ℂ).re := by
    linarith [(radius_bounds (direction_bound w)).1]
  change 0 < (point w (radius (w : ℂ).re)).im
  simpa only [point, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add] using
    mul_pos hr h

private theorem lowerCut_im_neg : (loop lowerCut : ℂ).im < 0 := by
  rw [corner_coordinates.2.2.2]
  exact neg_neg_of_pos upperCut_im_pos

private theorem chordSector_im (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    (chordCrossing t : ℂ).im =
      outerRadius false (Circle.exp (aperture * (chordSector p hp n t).val.1)) *
        Real.sin (aperture * (chordSector p hp n t).val.1) := by
  let v := chordSector p hp n t
  let q := logarithmicCylinder false v.val
  have he := congrArg Prod.fst (chordSector_placement p hp n t)
  change (halfAnnulus false (q.1, 1)).val = chordCrossing t at he
  rw [← he, halfAnnulus_outer, show q.1 = Circle.exp (aperture * v.val.1) from
    logarithmicCylinder_angle false v.val, ray, EndPantsAnnuli.center]
  simp only [zero_add, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rfl

private theorem chordSector_sin_sign (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    0 < Real.sin (aperture * (chordSector p hp n t).val.1) ↔
      0 < (chordSector p hp n t).val.1 := by
  let v := chordSector p hp n t
  have hnorm := mem_sphere_zero_iff_norm.mp v.property
  have hv : |v.val.1| ≤ 1 := by
    change ‖v.val.1‖ ≤ 1
    rw [← hnorm, Prod.norm_def]
    exact le_max_left _ _
  have hap : aperture < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hbound : |aperture * v.val.1| < Real.pi := by
    rw [abs_mul, abs_of_pos aperture_pos]
    exact (mul_le_of_le_one_right aperture_pos.le hv).trans_lt hap
  change 0 < Real.sin (aperture * v.val.1) ↔ 0 < v.val.1
  constructor
  · intro hs
    by_contra! h
    rcases lt_or_eq_of_le h with hn | hz
    · have hp : 0 < -(aperture * v.val.1) := neg_pos.mpr (mul_neg_of_pos_of_neg aperture_pos hn)
      have hs' := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(abs_lt.mp hbound).1])
      rw [Real.sin_neg] at hs'
      linarith
    · rw [hz, mul_zero, Real.sin_zero] at hs
      exact lt_irrefl _ hs
  · intro h
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos aperture_pos h) (lt_of_abs_lt hbound)

private theorem chordPhase_im_sign (p : ℕ) (hp : Odd p) (n : ℤ) (t : I) :
    (chordPhase p hp n t : ℂ).im < 0 ↔ 0 < (chordCrossing t : ℂ).im := by
  let v := chordSector p hp n t
  let z : ℂ := ⟨reach, -aperture * v.val.1⟩
  have hz : z ≠ 0 := fun h ↦ reach_pos.ne' (congrArg Complex.re h)
  have hnorm : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hr : 0 < outerRadius false (Circle.exp (aperture * v.val.1)) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_radius false _)
  rw [chordPhase_coe, chordSector_im p hp n t]
  change (‖z‖⁻¹ • z : ℂ).im < 0 ↔
    0 < outerRadius false (Circle.exp (aperture * v.val.1)) * Real.sin (aperture * v.val.1)
  rw [Complex.real_smul, Complex.im_ofReal_mul, mul_pos_iff_of_pos_left hr]
  change ‖z‖⁻¹ * (-aperture * v.val.1) < 0 ↔ 0 < Real.sin (aperture * v.val.1)
  rw [neg_mul, mul_neg, neg_lt_zero, mul_pos_iff_of_pos_left hnorm,
    mul_pos_iff_of_pos_left aperture_pos]
  exact (chordSector_sin_sign p hp n t).symm

private theorem circleDegree_eq_one_of_rightArc (f : Circle ≃ₜ Circle) {a : ℝ} (ha : 0 < a)
    (hre : ∀ t : I, 0 < (f (Circle.exp (a * t.val)) : ℂ).re)
    (hstart : (f (Circle.exp 0) : ℂ).im < 0) (hend : 0 ≤ (f (Circle.exp a) : ℂ).im) :
    f.toContinuousMap.circleDegree = 1 := by
  rcases f.circleDegree_eq_one_or_eq_neg_one with h | h
  · exact h
  obtain ⟨F, hF, hlift⟩ := Circle.exists_lift_continuousMap f.toContinuousMap
  let g := f.trans (Homeomorph.inv Circle)
  have hg : g.toContinuousMap.circleDegree = 1 := by
    change ((Homeomorph.inv Circle).toContinuousMap.comp f.toContinuousMap).circleDegree = _
    simp [ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_inv, h]
  have hm := Circle.strictMono_lift (f := g) hg hF.neg (fun θ ↦ by
    change Circle.exp (-(F θ)) = _
    rw [Circle.exp_neg, hlift]
    rfl)
  let A (t : I) := Complex.arg (f (Circle.exp (a * t.val)) : ℂ)
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun t ↦ by
    have hc : Continuous (fun u : I ↦ (f (Circle.exp (a * u.val)) : ℂ)) := by fun_prop
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hre t)))).comp
      (f := fun u : I ↦ (f (Circle.exp (a * u.val)) : ℂ)) (hc.continuousAt (x := t))
  have hFA : Continuous (fun t : I ↦ F (a * t.val)) :=
    hF.comp (continuous_const.mul continuous_subtypeVal)
  obtain ⟨k, hk⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hFA hA fun t ↦ by
    rw [hlift]
    exact (Circle.exp_arg _).symm
  have h0 : A 0 < 0 := by
    apply Complex.arg_neg_iff.mpr
    simpa [A] using hstart
  have h1 : 0 ≤ A 1 := by
    apply Complex.arg_nonneg_iff.mpr
    simpa [A] using hend
  have hh0 : F 0 = A 0 + k * (2 * Real.pi) := by simpa only [Set.Icc.coe_zero, mul_zero] using hk 0
  have hh1 : F a = A 1 + k * (2 * Real.pi) := by simpa only [Set.Icc.coe_one, mul_one] using hk 1
  have hmono := hm ha
  change -F 0 < -F a at hmono
  linarith

/-- Given odd p and an integer winding, the native reciprocal perimeter phase has degree one in
the model of the separating curve (X, §2.4, lines 867–874). -/
theorem perimeterPhase_degree (p : ℕ) (hp : Odd p) (n : ℤ) :
    (perimeterPhase p hp n).toContinuousMap.circleDegree = 1 := by
  have he (t : I) : perimeterPhase p hp n (Circle.exp ((2 * Real.pi / 8) * t.val)) =
      chordPhase p hp n t := by
    change _ = perimeterPhase p hp n (unitToCircle (firstEighth t))
    rw [unitToCircle_apply]
    apply congrArg (fun u ↦ perimeterPhase p hp n (Circle.exp u))
    change (2 * Real.pi / 8) * t.val = 2 * Real.pi * (t.val / 8)
    ring
  apply circleDegree_eq_one_of_rightArc _ (show 0 < 2 * Real.pi / 8 by positivity)
  · intro t
    rw [he]
    exact chordPhase_re_pos p hp n t
  · have hh := he 0
    rw [show (0 : I).val = 0 from rfl, mul_zero] at hh
    rw [hh, chordPhase_im_sign, Path.source]
    exact upperCut_im_pos
  · have hh := he 1
    rw [show (1 : I).val = 1 from rfl, mul_one] at hh
    rw [hh, ← not_lt, chordPhase_im_sign, Path.target]
    exact lowerCut_im_neg.not_gt

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding.PreferredSmoothCuff
open DrilledTube CutPants

/-- Given a preferred smooth cuff, the exact parameter change for its reversed traversal has
degree minus one. (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem reversedStandardPhase_degree_neg_one {p : ℕ} {hp : Odd p} (D : PreferredSmoothCuff p hp) :
    D.reversedStandardPhase.toContinuousMap.circleDegree = -1 := by
  rw [D.reversedStandardPhase_degree, perimeterPhase_degree]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding.PreferredSmoothCuff
