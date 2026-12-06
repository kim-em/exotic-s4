module

public import ExoticS4.Paper.Manifold.ProductBarSelf
import all ExoticS4.Paper.Manifold.ProductBarCore
import all ExoticS4.Paper.Manifold.ProductBarTorus

/-!
# The band joining the two self circles of bar 45

The new pants of X l.1619–1624 use the two self circles on opposite sheets
of the rounded boundary. The joining arc below travels out along the
anti-diagonal of the torus and back. It meets each circle just at its endpoint.
The opposite angular signs specify the band sum with an inverse generator.
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar

private def bridgeAxis (t : ℝ) : axis :=
  let x := Real.sqrt (7 / 4) * Real.sin (Real.pi * t)
  have h : |x| ≤ Real.sqrt (7 / 4) := by
    simpa only [x, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_one] using
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin (Real.pi * t), Real.sin_le_one _⟩)
        (Real.sqrt_nonneg (7 / 4))
  ⟨x, abs_lt.mp (h.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))⟩

private def bridgeCircle (t : ℝ) : Circle := -(fromHalfAngleCircle (bridgeAxis t)).val

private theorem bridgeCircle_re (t : ℝ) :
    (bridgeCircle t : ℂ).re = 1 - (7 / 4) * Real.sin (Real.pi * t) ^ 2 := by
  change -((Real.sqrt (7 / 4) * Real.sin (Real.pi * t)) ^ 2 - 1) = _
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  ring

private def bridgeAmbient (t : ℝ) : Ambient :=
  ((bridgeCircle t, (bridgeCircle t)⁻¹), Real.sqrt (7 / 2) * Real.cos (Real.pi * t))

private theorem bridgeEquation (t : ℝ) : coreEquation (bridgeAmbient t) = 0 := by
  simp only [bridgeAmbient, coreEquation, torusRadiusSq, Circle.coe_inv_eq_conj, Complex.conj_re,
    bridgeCircle_re, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]

private def bridgePoint (t : ℝ) : RoundedBoundary :=
  ⟨⟨bridgeAmbient t, (bridgeEquation t).le⟩,
    (Set.ext_iff.mp roundedCore_boundary _).mpr (bridgeEquation t)⟩

private theorem continuous_bridgePoint : Continuous bridgePoint :=
  have ha : Continuous bridgeAxis := Continuous.subtype_mk (by fun_prop) _
  have hu : Continuous bridgeCircle := (continuous_subtypeVal.comp
    (halfAngleHomeomorph.symm.continuous.comp ha)).neg
  have hp : Continuous bridgeAmbient :=
    (hu.prodMk hu.inv).prodMk (by fun_prop)
  (hp.subtype_mk _).subtype_mk _

private theorem selfCuff_base_height (b : Bool) :
    (selfCuff b 1).val.val.2 = (if b then 1 else -1) * Real.sqrt (7 / 2) := by
  have h := ((mem_range_selfCuff b _).mp ⟨1, rfl⟩).1
  have hs := height_sq (selfCuff b 1)
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)
  cases b
  · rw [selfCuff_vertical_torus] at hs
    change 0 < (-1 : ℝ) * _ at h
    norm_num [torusRadiusSq] at hs
    simp only [Bool.false_eq_true, ite_false, neg_one_mul]
    nlinarith [Real.sqrt_nonneg (7 / 2)]
  · rw [selfCuff_horizontal_torus] at hs
    change 0 < (1 : ℝ) * _ at h
    norm_num [torusRadiusSq] at hs
    simp only [ite_true, one_mul]
    nlinarith [Real.sqrt_nonneg (7 / 2)]

private theorem bridgeCircle_one {t : ℝ} (h : Real.sin (Real.pi * t) = 0) : bridgeCircle t = 1 :=
  Circle.ext (Complex.ext (by simp [bridgeCircle_re, h])
    (by change -(Real.sqrt (7 / 4) * Real.sin (Real.pi * t) * _) = _; simp [h]))

private theorem bridge_zero : bridgePoint 0 = selfCuff true 1 :=
  Subtype.ext (Subtype.ext (Prod.ext
    (by change (bridgeCircle 0, (bridgeCircle 0)⁻¹) = _
        simp [bridgeCircle_one (by simp : Real.sin (Real.pi * 0) = 0), selfCuff_horizontal_torus])
    (by change Real.sqrt (7 / 2) * Real.cos _ = _; simp [selfCuff_base_height])))

private theorem bridge_one : bridgePoint 1 = selfCuff false 1 :=
  Subtype.ext (Subtype.ext (Prod.ext
    (by change (bridgeCircle 1, (bridgeCircle 1)⁻¹) = _
        simp [bridgeCircle_one (by simp : Real.sin (Real.pi * 1) = 0), selfCuff_vertical_torus])
    (by change Real.sqrt (7 / 2) * Real.cos _ = _; simp [selfCuff_base_height])))

/-- The band core on the actual rounded surface, from the first self circle to
the second (X l.1619–1624). -/
def thetaBridge : Path (selfCuff true 1) (selfCuff false 1) where
  toFun t := bridgePoint t
  continuous_toFun := continuous_bridgePoint.comp continuous_subtypeVal
  source' := bridge_zero
  target' := bridge_one

/-- Strict decrease of height makes the joining arc embedded (X l.1620–1623). -/
theorem thetaBridge_isEmbedding : IsEmbedding thetaBridge :=
  (thetaBridge.continuous.isClosedEmbedding fun s t h =>
    have he := congrArg (fun p : RoundedBoundary => p.val.val.2) h
    have hc : Real.cos (Real.pi * (s : ℝ)) = Real.cos (Real.pi * (t : ℝ)) :=
      mul_left_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7 / 2)).ne' he
    have hr (v : I) : Real.pi * (v : ℝ) ∈ Icc 0 Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le v.property.1, mul_le_of_le_one_right Real.pi_pos.le v.property.2⟩
    Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero
      (Real.strictAntiOn_cos.injOn (hr s) (hr t) hc))).isEmbedding

/-- The open band core misses both self circles, so the band can meet the two
annuli along different feet (X l.1620–1624). -/
theorem thetaBridge_interior_avoids_self (t : I) (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1)
    (b : Bool) : thetaBridge t ∉ range (selfCuff b) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
    (mul_lt_of_lt_one_right Real.pi_pos ht')
  have hr : (bridgeCircle t : ℂ).re < 1 := by rw [bridgeCircle_re]; nlinarith [sq_pos_of_pos hs]
  rintro ⟨u, hu⟩
  have he := congrArg (fun p : RoundedBoundary => p.val.val.1) hu
  cases b
  · rw [selfCuff_vertical_torus] at he
    have h := congrArg (fun p : Circle × Circle => (p.1 : ℂ).re) he
    change (1 : ℂ).re = (bridgeCircle t : ℂ).re at h
    exact hr.ne h.symm
  · rw [selfCuff_horizontal_torus] at he
    have h := congrArg (fun p : Circle × Circle => (p.2 : ℂ).re) he
    change (1 : ℂ).re = (((bridgeCircle t)⁻¹ : Circle) : ℂ).re at h
    exact hr.ne (by simpa [Circle.coe_inv_eq_conj] using h.symm)

/-- The torus projection of the bridge stays in the contractible overlap of
the two cylinder charts. Basing the lower circle by this bridge therefore
introduces no conjugator in the free group (X l.1621–1624). -/
theorem thetaBridge_projection_null (p : Path torusBase torusBase)
    (hp : ∀ t, (p t).val = (thetaBridge t).val.val.1) :
    p.Homotopic (Path.refl torusBase) := by
  have hu (t : ℝ) : bridgeCircle t ≠ -1 := fun h =>
    (fromHalfAngleCircle (bridgeAxis t)).property (neg_injective h)
  obtain ⟨F, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    overlap_simplyConnected).2 torusBase p (fun t => by
      change (p t).val.2 ≠ -1 ∧ (p t).val.1 ≠ -1
      rw [hp]
      change (bridgeCircle t)⁻¹ ≠ -1 ∧ bridgeCircle t ≠ -1
      exact ⟨fun h => hu t (by simpa using congrArg Inv.inv h), hu t⟩)
  exact ⟨F⟩

end ExoticS4.KnotBar.ProductBar
