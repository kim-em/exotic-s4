import ExoticS4.Paper.Manifold.SatelliteOuterRimNativeRadiusDerivative

/-!
# Uniform monotonicity of the native radius near the regular outer rim

On the strict rim side, the native radius is smooth and increasing in
the radial parameter near the outer rim. A common parameter interval
works for every angle in a compact subset of this side
(Paper X, §2.2, lines 652–656 and §2.4, lines 857–898).
-/

open TauCeti Set Function Topology
open scoped ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle

open private norm_sq_ray
  from ExoticS4.Paper.Manifold.SatelliteOuterRimNativeRadiusDerivative

/-- Given an end-pants strand and a pair consisting of a real angle and
a radial parameter, the native radius is the distance from the outer
disk center of the smoothed planar radial parametrization
(Paper X, §2.2, lines 652–656 and §2.4, lines 857–898). -/
def nativeProfileRadius (b : Bool) (x : ℝ × ℝ) : ℝ :=
  ‖ray b (Circle.exp x.1) (radius b x.1 x.2)‖

private def profileRadiusSq (b : Bool) (x : ℝ × ℝ) : ℝ :=
  let r := radius b x.1 x.2
  let c := (center b).re
  r ^ 2 + 2 * r * c * Real.cos x.1 + c ^ 2

private theorem nativeProfileRadius_sq (b : Bool) (x : ℝ × ℝ) :
    nativeProfileRadius b x ^ 2 = profileRadiusSq b x := by
  rw [nativeProfileRadius, norm_sq_ray]
  simp [profileRadiusSq, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re]

private theorem contDiffAt_profileRadiusSq {b : Bool} {x : ℝ × ℝ}
    (h : facing b (Circle.exp x.1) < 1 / 4) : ContDiffAt ℝ ∞ (profileRadiusSq b) x := by
  have hr := contDiffAt_radius_of_slopes_ne (n := ⊤) (t := x.2) b
    ((slopeB_lt_slopeA_iff_facing b x.1).mpr h).ne'
  let c := (center b).re
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.cos z.1) x :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffAt
  exact ((hr.pow 2).add (((contDiffAt_const.mul hr).mul contDiffAt_const).mul hc)).add
    contDiffAt_const

private theorem nativeProfileRadius_eq_sqrt (b : Bool) :
    nativeProfileRadius b = Real.sqrt ∘ profileRadiusSq b := by
  funext x
  have hn : 0 ≤ nativeProfileRadius b x := norm_nonneg _
  rw [comp_apply, ← nativeProfileRadius_sq, Real.sqrt_sq hn]

private theorem hasDerivAt_nativeProfileRadius_vertical {b : Bool} {θ t : ℝ}
    (h : DifferentiableAt ℝ (nativeProfileRadius b) (θ, t)) :
    HasDerivAt (fun y ↦ nativeProfileRadius b (θ, y))
      ((fderiv ℝ (nativeProfileRadius b) (θ, t)) (0, 1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))

/-- Given a compact set of real angles with facing coordinates strictly less
than `1 / 4` and a positive bound `R`, there is a common half-width
`0 < r < R`. On the strip `1 - r < t < 1 + r` the native radius is jointly
smooth and its derivative in `t` is strictly positive. Its value is less
than `2` exactly when `t < 1` and greater than `2` exactly when `1 < t`
(Paper X, §2.2, lines 652–656 and §2.4, lines 857–898). -/
theorem exists_uniform_nativeProfileRadius_strip (b : Bool) {K : Set ℝ}
    (hK : IsCompact K) (hreg : ∀ θ ∈ K, facing b (Circle.exp θ) < 1 / 4)
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ θ ∈ K, ∀ t ∈ Ioo (1 - r) (1 + r),
        ContDiffAt ℝ ∞ (nativeProfileRadius b) (θ, t) ∧
        0 < deriv (fun y ↦ nativeProfileRadius b (θ, y)) t ∧
        (nativeProfileRadius b (θ, t) < 2 ↔ t < 1) ∧
        (2 < nativeProfileRadius b (θ, t) ↔ 1 < t) := by
  let S : Set (ℝ × ℝ) := {q | facing b (Circle.exp q.1) < 1 / 4}
  have hS : IsOpen S := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ Real.cos q.1) :=
      Real.continuous_cos.comp continuous_fst
    cases b
    · convert (isOpen_Iio (a := (1 / 4 : ℝ))).preimage hc using 1
      ext q
      simp [S, facing, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re]
    · convert (isOpen_Iio (a := (1 / 4 : ℝ))).preimage hc.neg using 1
      ext q
      simp [S, facing, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re]
  have hQ : ContDiffOn ℝ ∞ (profileRadiusSq b) S :=
    fun x hx ↦ (contDiffAt_profileRadiusSq hx).contDiffWithinAt
  let U := S ∩ profileRadiusSq b ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U := (continuousOn_open_iff hS).mp hQ.continuousOn _ isOpen_Ioi
  have hsmooth (x : ℝ × ℝ) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ (nativeProfileRadius b) x := by
    rw [nativeProfileRadius_eq_sqrt]
    exact (Real.contDiffAt_sqrt (ne_of_gt hx.2)).comp x (contDiffAt_profileRadiusSq hx.1)
  have hD : ContinuousOn (fun q ↦ (fderiv ℝ (nativeProfileRadius b) q) (0, 1)) U := by
    have hF : ContDiffOn ℝ ∞ (nativeProfileRadius b) U :=
      fun x hx ↦ (hsmooth x hx).contDiffWithinAt
    exact (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  let N := U ∩ (fun q ↦ (fderiv ℝ (nativeProfileRadius b) q) (0, 1)) ⁻¹' Ioi (0 : ℝ)
  have hN : IsOpen N := (continuousOn_open_iff hU).mp hD _ isOpen_Ioi
  have hrim (θ : ℝ) (hθ : θ ∈ K) : nativeProfileRadius b (θ, 1) = 2 := by
    unfold nativeProfileRadius
    rw [radius_one, ← outerRadius_exp, ← halfAnnulus_outer]
    exact (halfAnnulus_on_rim b (Circle.exp θ)).mpr (hreg θ hθ).le
  have hline : K ×ˢ ({1} : Set ℝ) ⊆ N := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    have ht' : t = 1 := Set.mem_singleton_iff.mp ht
    subst t
    have hQpos : 0 < profileRadiusSq b (θ, 1) := by
      rw [← nativeProfileRadius_sq, hrim θ hθ]
      norm_num
    have hu : (θ, 1) ∈ U := ⟨hreg θ hθ, hQpos⟩
    refine ⟨hu, ?_⟩
    change 0 < (fderiv ℝ (nativeProfileRadius b) (θ, 1)) (0, 1)
    rw [← (hasDerivAt_nativeProfileRadius_vertical
      ((hsmooth (θ, 1) hu).differentiableAt (by simp))).deriv]
    exact deriv_nativeRimRadius_pos b (hreg θ hθ)
  obtain ⟨A, B, _, hB, hA, hB₀, hAB⟩ :=
    generalized_tube_lemma hK isCompact_singleton hN hline
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB 1 (hB₀ (by simp))
  let r := min (δ / 2) (R / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hin (θ : ℝ) (hθ : θ ∈ K) (t : ℝ) (ht : t ∈ Ioo (1 - r) (1 + r)) :
      (θ, t) ∈ N := by
    refine hAB ⟨hA hθ, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlocal (θ : ℝ) (hθ : θ ∈ K) (t : ℝ) (ht : t ∈ Ioo (1 - r) (1 + r)) :
      ContDiffAt ℝ ∞ (nativeProfileRadius b) (θ, t) ∧
        0 < deriv (fun y ↦ nativeProfileRadius b (θ, y)) t := by
    have hz := hin θ hθ t ht
    have hs := hsmooth (θ, t) hz.1
    refine ⟨hs, ?_⟩
    rw [(hasDerivAt_nativeProfileRadius_vertical (hs.differentiableAt (by simp))).deriv]
    exact hz.2
  refine ⟨r, hr, hrR, fun θ hθ t ht ↦ ?_⟩
  have hcont : ContinuousOn (fun y ↦ nativeProfileRadius b (θ, y)) (Ioo (1 - r) (1 + r)) :=
    fun y hy ↦ ((hasDerivAt_nativeProfileRadius_vertical
      ((hlocal θ hθ y hy).1.differentiableAt (by simp))).continuousAt).continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Ioo (1 - r) (1 + r)) hcont
    (fun y hy ↦ (hlocal θ hθ y (interior_subset hy)).2)
  have hone : (1 : ℝ) ∈ Ioo (1 - r) (1 + r) := ⟨by linarith, by linarith⟩
  obtain ⟨hsm, hd⟩ := hlocal θ hθ t ht
  refine ⟨hsm, hd, ?_, ?_⟩
  · rw [← hrim θ hθ]
    exact hm.lt_iff_lt ht hone
  · rw [← hrim θ hθ]
    exact hm.lt_iff_lt hone ht

end ExoticS4.KnotBar.Satellite.MarkedSatellite.EndPantsAnnuli.RadialAngle
