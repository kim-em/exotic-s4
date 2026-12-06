/-
Slot comparisons for the two sheets of the exchanged-hole collar.
-/
module

public import ExoticS4.Paper.Manifold.SeamZero
public import ExoticS4.Paper.Manifold.SeamSixSections
public import ExoticS4.Paper.Manifold.SeamSeven
public import TauCeti.Analysis.Complex.Sqrt

/-!
# The B and C slots of seam 0

The B leg uses the lifted coordinate `s`; one turn of `s` is two turns of `w`.
On the remaining C leg the negative root of `w` selects the p sheet; the
stationary leg coordinate is `w-1`. These changes of coordinates are compared
inside `OSpace` (X l.500–511, 535–539 and Table 1).
-/

public section

open Set Topology

namespace ExoticS4.KnotBar

/-- The principal square root selects the root with positive real part. -/
theorem slit_sqrt_sq_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.sqrt (s ^ 2) = s := by
  have he := (sq_eq_sq_iff_eq_or_eq_neg).1 (halfTurnRoot_sq (s ^ 2))
  rcases he with he | he
  · exact he
  · have h := Complex.sqrt_re_nonneg (s ^ 2)
    rw [he, Complex.neg_re] at h
    linarith

private theorem exchanged_sqrt_re_pos {a : ℂ} (ha : a ∈ exchangedDisk) :
    0 < (Complex.sqrt (1 + a)).re :=
  (Complex.sqrt_re_pos_iff _).2 <| Complex.mem_slitPlane_of_norm_lt_one <|
    lt_trans (by simpa [exchangedDisk, baseEndAnnulus] using ha.2)
      (by norm_num : (1 / 4 : ℝ) < 1)

/-- The half-turn coordinate change intertwines the positive B leg in the
exchanged-hole collar with the regular fiber of seam 6 (X l.535–536). -/
theorem slotZeroSix_fiber (u : Circle) (q : ℂ × ℂ) :
    seamSixRotate u (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) =
      ((u : ℂ) * q.2 * Complex.sqrt (1 + q.1), ((u : ℂ) * q.2) ^ 2) := by
  simp [seamSixRotate, seamSixSlope, mul_assoc, mul_pow]

/-- The positive normal phase of seam 0 is the positive leg coordinate on
seam 6, translated by one in its orbit surface (X l.535–536). -/
theorem slotZeroSix_leg (q : ℂ × ℂ) (hs : q.2 ≠ 0) :
    seamSixOrbit (q.2 * Complex.sqrt (1 + q.1), q.2 ^ 2) = 1 + q.1 := by
  simp [seamSixOrbit, mul_pow, hs]

/-- Compare seam 0 to any stationary chart at the C end, where both local
lifts are principal roots multiplied by the sheet sign (X l.500–519). -/
theorem seamZero_symm_stationaryC (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) (q : ℂ × ℂ)
    (ha : q.1 ∈ exchangedDisk) (hw : q.2 ^ 2 ∈ baseEndAnnulus 1)
    (hU : exchangedCoordinatesInv Complex.sqrt q ∈ U) :
    seamZeroChart.symm q =
      (stationaryRegionOSpaceChart U hfix).symm (exchangedCoordinatesInv Complex.sqrt q) := by
  have hw' := baseEndAnnulus_one_avoids hw
  have hf : (exchangedCoordinatesInv Complex.sqrt q).1 ∉ punctures := by
    apply exchangedFiber_notMem
    rw [exchangedCoordinatesInv_fiber_sq Complex.sqrt q hw'.1 (halfTurnRoot_sq _),
      add_sub_cancel_left]
    exact ha
  rw [seamZeroChart_symm_apply]
  apply congrArg bundleOpenInclusion
  change seamZeroBundleChart.symm q = (stationaryRegionChart U hfix).symm _
  rcases (Set.ext_iff.mp baseA_union_baseB (q.2 ^ 2)).2 hw' with hA | hB
  · rw [seamZeroBundleChart_symm_baseA q ha hA,
      stationaryRegionChart_symm_of_mem_baseA U hfix _ hf hA hU, ptA_of_mem ⟨hf, hA⟩]
  · rw [seamZeroBundleChart_symm_baseB_right q ha hB (baseEndAnnulus_one_re hw),
      stationaryRegionChart_symm_of_mem_baseB U hfix _ hf hB hU, ptB_of_mem ⟨hf, hB⟩]

/-- On the p sheet the stationary collar of seam 5 has coordinates
`(-√(1+a), s²)`. Both charts therefore give the same slot `0|5` in `OSpace`
(X l.500–504 and l.589). -/
theorem slotZeroFive_symm (q : ℂ × ℂ) (ha : q.1 ∈ exchangedDisk)
    (hw : q.2 ^ 2 ∈ baseEndAnnulus 1) (hs : q.2.re < 0) :
    seamZeroChart.symm q = seamFiveChart.symm (-Complex.sqrt (1 + q.1), q.2 ^ 2) := by
  have hs' : 0 < (-q.2).re := by simpa only [Complex.neg_re] using neg_pos.mpr hs
  have hroot : Complex.sqrt (q.2 ^ 2) = -q.2 := by
    simpa only [neg_sq] using slit_sqrt_sq_of_re_pos hs'
  have hne : q.2 ≠ 0 := fun h ↦ (baseEndAnnulus_one_avoids hw).1 (by simp [h])
  have hc : exchangedCoordinatesInv Complex.sqrt q = (-Complex.sqrt (1 + q.1), q.2 ^ 2) := by
    simp [exchangedCoordinatesInv, hroot, hne]
  have hp : (-Complex.sqrt (1 + q.1), q.2 ^ 2) ∈ seamFiveRegion := by
    refine ⟨?_, hw⟩
    have hh := Complex.abs_re_le_norm (-Complex.sqrt (1 + q.1) - 2)
    have hp := exchanged_sqrt_re_pos ha
    have ht : (2 : ℂ).re = 2 := by norm_num
    simp only [Complex.sub_re, Complex.neg_re, ht] at hh
    change 2 < ‖-Complex.sqrt (1 + q.1) - 2‖
    linarith [neg_le_abs (-((Complex.sqrt (1 + q.1)).re) - 2)]
  rw [seamZero_symm_stationaryC seamFiveRegion seamFiveRegion_fixed q ha hw (hc.symm ▸ hp), hc]
  rfl

end ExoticS4.KnotBar
