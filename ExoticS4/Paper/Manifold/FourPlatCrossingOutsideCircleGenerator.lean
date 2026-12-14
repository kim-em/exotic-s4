import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideMarkLowerWord

/-!
# The marked free basis of the outside overlap

The marked positive disk circuit is a circle of radius less than one in the
normalized punctured plane. Its winding about zero gives the first free factor
in the van Kampen splitting. The other two generators are the positive peripheral loops
of the right factor, pulled back with one common whisker (X, lines 947–955 and 1034–1039).
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def outsideCircleHeight : Height := ⟨0, by norm_num⟩

private def outsideCircleLogRadius : ℝ :=
  (Real.log (1 / 12) - Real.log (inner outsideCircleHeight)) /
    (Real.log (outer outsideCircleHeight) - Real.log (inner outsideCircleHeight))

private theorem outsideCircleLogRadius_neg : outsideCircleLogRadius < 0 := by
  obtain ⟨hi, hio, _⟩ := inner_outer_bounds outsideCircleHeight
  have hr : (1 / 12 : ℝ) < inner outsideCircleHeight := by
    linarith [(strand_windows outsideCircleHeight).1]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log (by norm_num) hr))
    (sub_pos.mpr (Real.log_lt_log hi hio))

private theorem outsideCircle_normalized (t : I) :
    outsidePlaneCoordinate (outsideMarkCircuit t) =
      circleMap 0 (Real.exp outsideCircleLogRadius) (Real.pi / 2 + 2 * Real.pi * t) := by
  let z : Circle := Circle.exp (Real.pi / 2 + 2 * Real.pi * t)
  have hz : (z : ℂ) = Complex.I * (Circle.expLoop t : ℂ) := by
    simp only [z, Circle.exp_add, Circle.expLoop_apply, Circle.coe_mul, Circle.coe_exp,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hw : (outsideMarkCircuit t).val.val.1 =
      (1 + (1 / 12 : ℝ)) • (z : ℂ) - 1 := by
    change crossingCirclePoint (Circle.expLoop t) = _
    rw [crossingCirclePoint, Complex.real_smul, hz, show 1 + (1 / 12 : ℝ) = 13 / 12 by norm_num]
    ring
  have hh : (outsideProduct.symm (outsideMarkCircuit t)).1 = outsideCircleHeight := by
    apply Subtype.ext
    rw [← outsideProduct_height (outsideProduct.symm (outsideMarkCircuit t)),
      Homeomorph.apply_symm_apply]
    rfl
  have hcoords := outsideProduct_symm_radial (outsideMarkCircuit t) (by norm_num) z hw
  dsimp only at hcoords
  rw [hh] at hcoords
  rw [outsidePlaneCoordinate_apply, hcoords]
  change Real.exp outsideCircleLogRadius • (z : ℂ) = _
  rw [Complex.real_smul, circleMap_zero]
  exact congrArg (fun w : ℂ ↦ (Real.exp outsideCircleLogRadius : ℂ) * w) (Circle.coe_exp _)

private theorem outsideMark_planeCoordinate :
    outsidePlaneCoordinate outsideMark = (Real.exp outsideCircleLogRadius : ℂ) * Complex.I := by
  have he := outsideCircle_normalized 0
  rw [outsideMarkCircuit.source] at he
  simpa [circleMap_zero, Complex.exp_pi_div_two_mul_I] using he

private theorem outsideMark_re_lt_one : (outsidePlaneCoordinate outsideMark).re < 1 := by
  rw [outsideMark_planeCoordinate]
  simp [Complex.mul_re]

private theorem outsideMark_im_pos : 0 < (outsidePlaneCoordinate outsideMark).im := by
  rw [outsideMark_planeCoordinate]
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero] using Real.exp_pos outsideCircleLogRadius

/-- The two positive strand peripheral loops pulled back from the right factor to the
original outside mark (X, lines 947–955 and 1034–1039). -/
def outsideMarkPeripheralLoop (i : Fin 2) : Path outsideMark outsideMark :=
  outsidePeripheralLoop outsideMark outsideMark_re_lt_one outsideMark_im_pos i

/-- The original outside group with the disk circuit and the two positive right-factor
peripheral loops as free generators (X, lines 947–955 and 1034–1039). -/
def outsideMarkGeometricGroup : FundamentalGroup _ outsideMark ≃* FreeGroup (Fin 3) :=
  outsidePeripheralGroup outsideMark outsideMark_re_lt_one outsideMark_im_pos

/-- The positive disk circuit represents the first basis generator
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkGeometricGroup_apply_circle :
    outsideMarkGeometricGroup
      (FundamentalGroup.fromPath (.mk outsideMarkCircuit)) = FreeGroup.of 0 :=
  outsidePeripheralGroup_apply_circle outsideMark_re_lt_one outsideMark_im_pos outsideMarkCircuit
    (Real.exp_pos _)
    (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr outsideCircleLogRadius_neg)
    outsideCircle_normalized

/-- The two positive peripheral loops represent the second and third basis generators
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkGeometricGroup_apply_peripheral (i : Fin 2) :
    outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk (outsideMarkPeripheralLoop i))) =
      FreeGroup.of i.succ :=
  outsidePeripheralGroup_apply_peripheral outsideMark outsideMark_re_lt_one outsideMark_im_pos i


/-- Given a point `y` of the zero-height exterior slice with nonnegative imaginary coordinate
in the normalized plane, there exists a path from `outsideMark` to `y` with nonnegative
normalized imaginary coordinate (X, lines 947–955 and 1034–1039). -/
theorem exists_outsideMarkAccess_im_nonneg
    {y : Side ((closedBall (-1 : ℂ) 1)ᶜ)} (hy0 : y.val.val.2 = 0)
    (hy : 0 ≤ (outsidePlaneCoordinate y).im) :
    ∃ a : Path outsideMark y, ∀ t, 0 ≤ (outsidePlaneCoordinate (a t)).im :=
  exists_outsidePath_im_nonneg (show outsideMark.val.val.2 = y.val.val.2 from hy0.symm)
    outsideMark_im_pos.le hy

/-- Given an access path `p` from `outsideMark` to `y` with nonnegative normalized imaginary
coordinate, a loop `m` at `y` in the right half `re > 0` staying within distance `1` of
`rightPuncture i` in right-factor coordinates, and a loop `q` in `ℂ \ {rightPuncture i}` with
the same right-factor coordinates and winding number `1` about `rightPuncture i`,
`outsideMarkGeometricGroup` maps `[p * m * p⁻¹]` to `FreeGroup.of i.succ`
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkGeometricGroup_apply_of_winding
    {y : Side ((closedBall (-1 : ℂ) 1)ᶜ)} (i : Fin 2)
    (p : Path outsideMark y) (m : Path y y)
    (hp : ∀ t, 0 ≤ (outsidePlaneCoordinate (p t)).im)
    (hr : ∀ t, 0 < (outsidePlaneCoordinate (m t)).re)
    (hm : ∀ t, dist (outsideRightPlaneCoordinate (m t)) (rightPuncture i) < 1)
    {z : ↥((univ : Set ℂ) \ {rightPuncture i})} (q : Path z z)
    (hq : ∀ t, (q t).val = outsideRightPlaneCoordinate (m t))
    (hw : Circle.degree (q.map ((rightPuncture i).directionFrom univ).continuous) = 1) :
    outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk (p.trans (m.trans p.symm)))) =
      FreeGroup.of i.succ :=
  outsidePeripheralGroup_apply_of_winding outsideMark_re_lt_one outsideMark_im_pos
    i p m hp hr hm q hq hw


/-- At the original outside mark, the positive physical disk circuit is the first generator
of a free basis of the outside overlap group (X, lines 947–955 and 1034–1039). -/
theorem exists_outsideGroup_outsideMarkCircuit :
    ∃ e : FundamentalGroup _ outsideMark ≃* FreeGroup (Fin 3),
      e (FundamentalGroup.fromPath (.mk outsideMarkCircuit)) = FreeGroup.of 0 :=
  ⟨outsideMarkGeometricGroup, outsideMarkGeometricGroup_apply_circle⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
