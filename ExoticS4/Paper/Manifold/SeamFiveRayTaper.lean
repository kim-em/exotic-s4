import ExoticS4.Paper.Manifold.StationaryTaper

/-!
# The seam-five pants taper on stationary fiber rays

At the physical puncture `f = -1`, the native pants coordinate
`seamFiveFiberInv f` tends to one. The native taper on a ray factors
as the square of the physical displacement times a positive continuous
directional coefficient. This controls the seam-five overlap of the 5|0
crossing uniformly in both its phase and time (X l.589–605, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.SeamFiveRay

private def centerNorm (u : Circle) (r : ℝ) : ℝ := ‖(3 : ℂ) - (r : ℂ) * u‖

private def directionFactor (u : Circle) (r : ℝ) : ℝ :=
  let a := centerNorm u r
  let k := (a - 2) / (3 * a)
  k + (1 - k) * ((r - 6 * (u : ℂ).re) / (a + 3)) ^ 2

/-- The angular factor of the seam-five pants taper at physical fiber
`-1 + r u`, including its value along each direction at the puncture. -/
def coefficient (u : Circle) (r : ℝ) : ℝ :=
  let a := centerNorm u r
  let k := directionFactor u r
  (a - 2) ^ 2 * k / ((1 + (a - 2) ^ 2) ^ 2 * (1 + r ^ 2 * k))

private theorem center_sq (u : Circle) (r : ℝ) :
    centerNorm u r ^ 2 = 9 - 6 * r * (u : ℂ).re + r ^ 2 := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    change sqNorm (u : ℂ) = _
    rw [sqNorm_eq,Circle.norm_coe,one_pow]
  unfold centerNorm
  rw [← sqNorm_eq]
  simp [sqNorm,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  linear_combination r ^ 2 * hu

private theorem center_gt (u : Circle) {r : ℝ} (hr : |r| < 1) : 2 < centerNorm u r := by
  have hn := norm_sub_norm_le (3 : ℂ) ((r : ℂ) * u)
  rw [norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,Real.norm_eq_abs] at hn
  change 2 < ‖(3 : ℂ) - (r : ℂ) * u‖
  norm_num at hn
  linarith

private theorem offset_sq (u : Circle) {r : ℝ} (hr : |r| < 1) :
    ‖seamFiveFiberInv (-1 + (r : ℂ) * u) - 1‖ ^ 2 = r ^ 2 * directionFactor u r := by
  let a := centerNorm u r
  let c := (u : ℂ).re
  let v := (3 : ℂ) - (r : ℂ) * u
  let z := outerFiberInv v
  have ha : 2 < a := center_gt u hr
  have ha0 : a ≠ 0 := by linarith
  have ha3 : a + 3 ≠ 0 := by linarith
  have hsq : a ^ 2 = 9 - 6*r*c + r^2 := center_sq u r
  have hrad : (a - 3) = r * ((r - 6*c)/(a + 3)) := by
    field_simp [ha3]
    linarith [hsq]
  have hz : ‖z‖ = a - 2 := norm_outerFiberInv (f := v) ha
  have hre : z.re = (1-2/a)*(3-r*c) := by
    dsimp only [z, outerFiberInv]
    simp [v, c, Complex.mul_re, a, centerNorm]
  have hnear : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2*z.re + 1 := by
    rw [← sqNorm_eq,← sqNorm_eq]
    simp [sqNorm,Complex.sub_re,Complex.sub_im]
    ring
  have he : (2 : ℂ) - (-1 + (r : ℂ)*u) = v := by dsimp [v]; ring
  rw [seamFiveFiberInv,he]
  change ‖z - 1‖ ^ 2 = _
  rw [hnear,hz,hre]
  calc
    _ = (a-2)/(3*a)*r^2 + (1-(a-2)/(3*a))*(a-3)^2 := by
      rw [show r^2 = a^2 - 9 + 6*r*c by linarith [hsq]]
      field_simp [ha0]
      ring
    _ = _ := by
      change _ = r^2*((a-2)/(3*a)+(1-(a-2)/(3*a))*((r-6*c)/(a+3))^2)
      rw [hrad]
      ring

/-- Exact factorization on the unit disk about the deleted fiber. -/
theorem taper_eq (u : Circle) {r : ℝ} (hr : |r| < 1) :
    pantsTaper (seamFiveFiberInv (-1 + (r : ℂ)*u)) = r ^ 2 * coefficient u r := by
  have he : (2 : ℂ) - (-1 + (r : ℂ)*u) = 3 - (r : ℂ)*u := by ring
  have hz : ‖seamFiveFiberInv (-1 + (r : ℂ)*u)‖ = centerNorm u r - 2 := by
    rw [seamFiveFiberInv,he]
    exact norm_outerFiberInv (center_gt u hr)
  rw [pantsTaper,sqNorm_eq,sqNorm_eq,hz,offset_sq u hr]
  dsimp only [coefficient]
  ring

@[simp] private theorem center_zero (u : Circle) : centerNorm u 0 = 3 := by norm_num [centerNorm]

/-- At the puncture the coefficient lies between the positive principal
quadratic coefficients in the radial and tangential directions. -/
theorem coefficient_zero (u : Circle) : coefficient u 0 = (1 + 8*(u : ℂ).re^2)/36 := by
  simp only [coefficient,directionFactor,center_zero]
  ring

private theorem coefficient_pos (u : Circle) : 0 < coefficient u 0 := by
  rw [coefficient_zero]
  positivity

private theorem continuousAt_coefficient (u : Circle) :
    ContinuousAt (fun p : Circle × ℝ ↦ coefficient p.1 p.2) (u,0) := by
  have h : Continuous (fun p : Circle × ℝ ↦ centerNorm p.1 p.2) := by
    unfold centerNorm
    fun_prop
  unfold coefficient directionFactor
  fun_prop (disch := norm_num)

/-- The angular coefficients on any two shrinking displacements along a
common, possibly varying ray have ratio tending to one. -/
theorem coefficient_ratio {ι : Type*} {l : Filter ι} (u : ι → Circle) (r s : ι → ℝ)
    (hr : Tendsto r l (𝓝 0)) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun j ↦ coefficient (u j) (s j) / coefficient (u j) (r j)) l (𝓝 1) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro F hF
  let U := Ultrafilter.map u F
  have hu : Tendsto u F (𝓝 U.lim) := U.le_nhds_lim
  have hc := continuousAt_coefficient U.lim
  have h₁ := hc.tendsto.comp (hu.prodMk_nhds (hs.mono_left hF))
  have h₂ := hc.tendsto.comp (hu.prodMk_nhds (hr.mono_left hF))
  simpa only [Pi.div_def, Function.comp_def, div_self (coefficient_pos U.lim).ne'] using h₁.div h₂ (coefficient_pos U.lim).ne'

/-- The seam-five taper ratio is asymptotic to the square of the radial
fraction, uniformly over radial fractions and directions as the puncture
is approached. -/
theorem taper_ratio_sub_sq {ι : Type*} {l : Filter ι} (u : ι → Circle) (r : ι → ℝ) (t : ι → I)
    (hr : Tendsto r l (𝓝 0)) (hp : ∀ᶠ j in l, 0 < r j) :
    Tendsto (fun j ↦ pantsTaper (seamFiveFiberInv (-1 + ((t j : ℝ) * r j : ℝ) * (u j : ℂ))) /
      pantsTaper (seamFiveFiberInv (-1 + (r j : ℂ) * u j)) - (t j : ℝ) ^ 2) l (𝓝 0) := by
  let s (j : ι) := (t j : ℝ) * r j
  have hs : Tendsto s l (𝓝 0) := by
    apply squeeze_zero' (hp.mono fun j hj ↦ mul_nonneg (t j).2.1 hj.le) _ hr
    exact hp.mono fun j hj ↦ mul_le_of_le_one_left hj.le (t j).2.2
  have he := (coefficient_ratio u r s hr hs).sub_const 1
  rw [sub_self] at he
  have ht : Tendsto (fun j ↦ (t j : ℝ)^2 * (coefficient (u j) (s j) / coefficient (u j) (r j) - 1)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp he ε hε] with j hj
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)]
    rw [Real.dist_eq,sub_zero] at hj
    apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) hj
    nlinarith [mul_nonneg (t j).2.1 (sub_nonneg.mpr (t j).2.2), (t j).2.2]
  apply ht.congr'
  filter_upwards [hp,hr.abs.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hs.abs.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with j hj hjr hjs
  change |r j| < 1 at hjr
  change |s j| < 1 at hjs
  change (t j : ℝ)^2 * (coefficient (u j) (s j) / coefficient (u j) (r j) - 1) =
    pantsTaper (seamFiveFiberInv (-1 + ((s j : ℝ) : ℂ) * u j)) /
      pantsTaper (seamFiveFiberInv (-1 + (r j : ℂ) * u j)) - (t j : ℝ)^2
  rw [taper_eq _ hjs,taper_eq _ hjr]
  dsimp only [s]
  field_simp [hj.ne']

open BarPantsCollar

private theorem base_dist (p : Domain) :
    ‖(seamFiveCoord p).2 - 1‖ = baseSeamRadius p.2.1 p.2.2 := by
  simp [seamFiveCoord,Real.norm_of_nonneg (baseSeamRadius_pos p.2.1.property p.2.2).le]

/-- At fixed stationary base, contracting the physical fiber toward
`-1` along a ray cannot yield a bounded native seam-five height when the
incoming cusp depth vanishes and its native height tends to infinity. -/
theorem height_of_coordinates {ι : Type*} {l : Filter ι} (u : ι → Circle) (r : ι → ℝ) (t : ι → I)
    (p q : ι → Domain) (hr : Tendsto r l (𝓝 0)) (hp : ∀ᶠ j in l, 0 < r j)
    (hheight : Tendsto (fun j ↦ (p j).2.2) l atTop)
    (hcoord : ∀ᶠ j in l, (seamFiveCoord (p j)).1 = -1 + (r j : ℂ) * u j ∧
      (seamFiveCoord (q j)).1 = -1 + ((t j : ℝ) * r j : ℝ) * (u j : ℂ) ∧
      (seamFiveCoord (p j)).2 = (seamFiveCoord (q j)).2) :
    Tendsto (fun j ↦ (q j).2.2) l atTop := by
  apply tendsto_atTop.mpr
  intro R
  let B := unitSigmoid (R+1) / unitSigmoid R
  have hB : 0 < B-1 := sub_pos.mpr ((one_lt_div (unitSigmoid_pos R)).mpr
    (unitSigmoid_strictMono (by linarith : R < R+1)))
  have ht := (taper_ratio_sub_sq u r t hr hp).eventually_lt_const hB
  filter_upwards [hcoord,tendsto_atTop.mp hheight (R+1),ht] with j hj hh hratio
  have hf (d : Domain) : seamFiveFiberInv (seamFiveCoord d).1 = (d.2.1 : ℂ) :=
    seamFiveFiberInv_map d.2.1.property.1
  rw [← hj.1, ← hj.2.1, hf, hf] at hratio
  let P := pantsTaper (p j).2.1
  let Q := pantsTaper (q j).2.1
  have hP : 0 < P := pantsTaper_pos (p j).2.1.property
  have hQ : 0 ≤ Q := pantsTaper_nonneg _
  have hratio' : Q/P < B := by
    change Q/P - (t j : ℝ)^2 < B-1 at hratio
    nlinarith [mul_nonneg (t j).2.1 (sub_nonneg.mpr (t j).2.2), (t j).2.2]
  have hrad := (base_dist (p j)).symm.trans ((congrArg (fun w : ℂ ↦ ‖w-1‖) hj.2.2).trans (base_dist (q j)))
  change (1/64 : ℝ)*unitSigmoid (p j).2.2*P = (1/64 : ℝ)*unitSigmoid (q j).2.2*Q at hrad
  have he : unitSigmoid (p j).2.2 = unitSigmoid (q j).2.2*(Q/P) := by
    rw [← mul_div_assoc,eq_div_iff hP.ne']
    linarith
  by_contra! hlow
  have hbound := mul_le_mul_of_nonneg_right (unitSigmoid_strictMono hlow).le (div_nonneg hQ hP.le)
  have hstrict := mul_lt_mul_of_pos_left hratio' (unitSigmoid_pos R)
  have hcancel : unitSigmoid R * B = unitSigmoid (R+1) := mul_div_cancel₀ _ (unitSigmoid_pos R).ne'
  linarith [unitSigmoid_strictMono.monotone hh]

end ExoticS4.KnotBar.SeamFiveRay
