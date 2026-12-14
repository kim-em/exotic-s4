import ExoticS4.Paper.Manifold.FourPlatCapTubeComparison
import ExoticS4.Paper.Manifold.FourPlatLinearMeridianOrientation
import ExoticS4.Paper.Manifold.FourPlatStrandTangent

/-!
# The transverse derivative on the selected surviving tube

In the plotted coordinates, subtract the horizontal position of the left-inner
strand at the current height. The kernel of this differential is the core
tangent, and the selected smooth normal disc is complementary to the core.
The resulting planar derivative determines the meridian winding
(X, lines 947–961 and 1034–1035).
-/

open TauCeti Set Topology Metric Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

private abbrev SphereThree := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem exists_survivingTubeSphereGerm (z : Circle) :
    ∃ G : ℂ × ℝ → SphereThree,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ G 0 ∧
      ∀ᶠ v : ℂ × ℝ in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
        G v = tubes 0 (⟨v.1, hv⟩, z * Circle.exp v.2) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨G, hG, he⟩ := NormalFraming.exists_core_germ_at (tubes_smooth 0) s
  let shift : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := fun v ↦ (0, s) + v
      invFun := fun v ↦ v - (0, s)
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp
      contMDiff_toFun := by
        apply contMDiff_iff_contDiff.mpr
        change ContDiff ℝ ∞ (fun v : ℂ × ℝ ↦ ((0 : ℂ), s) + v)
        fun_prop
      contMDiff_invFun := by
        apply contMDiff_iff_contDiff.mpr
        change ContDiff ℝ ∞ (fun v : ℂ × ℝ ↦ v - ((0 : ℂ), s))
        fun_prop }
  have hshift : shift 0 = (0, s) := add_zero _
  refine ⟨G ∘ shift, (shift.isLocalDiffeomorph 0).comp (hg := hshift.symm ▸ hG), ?_⟩
  have hlim : Tendsto shift (𝓝 0) (𝓝 (0, s)) := hshift ▸ shift.continuous.continuousAt.tendsto
  have hn : ∀ᶠ v : ℂ × ℝ in 𝓝 0, ‖v.1‖ < 1 :=
    (isOpen_lt continuous_fst.norm continuous_const).mem_nhds (by simp)
  filter_upwards [he.comp_tendsto hlim, hn] with v hv hnv
  refine ⟨mem_closedBall_zero_iff.mpr hnv.le, Subtype.ext ?_⟩
  have hv' : shift v = (v.1, s + v.2) := Prod.ext (zero_add _) rfl
  change SolidTorus.coreReading _ (shift v) = (G (shift v) : EuclideanSpace ℝ (Fin 4)) at hv
  rw [hv', SolidTorus.coreReading_of_norm_le _
    (show ‖((v.1, s + v.2) : ℂ × ℝ).1‖ ≤ 1 from hnv.le)] at hv
  simpa only [Function.comp_apply, hv', Circle.exp_add] using hv.symm

/-- Given a core longitude `z` of the selected surviving tube in `FourPlat`, in
plotted local coordinates at `strand z` the tube is a smooth local diffeomorphism
in its normal and longitudinal parameters (X, lines 947–961 and 1034–1035). -/
theorem exists_survivingTubePlottedGerm (z : Circle) :
    ∃ G : ℂ × ℝ → ℂ × ℝ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ G 0 ∧ G 0 = strand z ∧
      ∀ᶠ v : ℂ × ℝ in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
        chart (G v) = tubes 0 (⟨v.1, hv⟩, z * Circle.exp v.2) := by
  obtain ⟨S, hS, hSn⟩ := exists_survivingTubeSphereGerm z
  obtain ⟨h0, hS0⟩ := hSn.self_of_nhds
  have hSz : S 0 = chart (strand z) := by
    change S 0 = tubes 0 (⟨0, h0⟩, z * Circle.exp 0) at hS0
    rw [Circle.exp_zero, mul_one] at hS0
    exact hS0.trans ((tubes_isNeighborhood.neighborhood 0).apply_zero z)
  let c := chart_isLocalDiffeomorph (strand z)
  let G := c.localInverse ∘ S
  have hc : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ c.localInverse (S 0) :=
    hSz.symm ▸ c.localInverse_isLocalDiffeomorphAt
  have hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ G 0 :=
    hS.comp (hg := hc)
  have hr := c.localInverse_eventuallyEq_right.comp_tendsto (by
    rw [← hSz]
    exact hS.contMDiffAt.continuousAt)
  have hE : ∀ᶠ v : ℂ × ℝ in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
      chart (G v) = tubes 0 (⟨v.1, hv⟩, z * Circle.exp v.2) := by
    filter_upwards [hr, hSn] with v hv ⟨hv', hs⟩
    exact ⟨hv', hv.trans hs⟩
  obtain ⟨hv, hG0⟩ := hE.self_of_nhds
  change chart (G 0) = tubes 0 (⟨0, hv⟩, z * Circle.exp 0) at hG0
  rw [Circle.exp_zero, mul_one] at hG0
  exact ⟨G, hG, chart_embedding.isEmbedding.injective
    (hG0.trans ((tubes_isNeighborhood.neighborhood 0).apply_zero z)), hE⟩


private theorem contDiff_turn_complex : ContDiff ℝ ∞ (fun s : ℝ ↦ (turn s : ℂ)) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  simp only [turn, Circle.coe_exp]
  fun_prop

private theorem continuous_turn_complex : Continuous (fun s : ℝ ↦ (turn s : ℂ)) :=
  contDiff_turn_complex.continuous

private theorem differentiableAt_turn_complex (s : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ ↦ (turn x : ℂ)) s :=
  contDiff_turn_complex.differentiable (by simp) s

private theorem leftInnerStrandProfile_continuous : Continuous leftInnerStrandProfile := by
  let s (h : ℝ) := (1 + Real.sqrt (33 - 32 * h)) / 8
  have hs : Continuous s := by unfold s; fun_prop
  have hn : Continuous (fun h : ℝ ↦ Real.sqrt (1 - (s h) ^ 2)) :=
    (continuous_const.sub (hs.pow 2)).sqrt
  exact (Complex.continuous_ofReal.comp hn).neg.mul (continuous_turn_complex.comp hs)

private theorem leftInnerStrandProfile_differentiableAt {h : ℝ}
    (hh : h ∈ Ioo (3 / 4 : ℝ) 1) : DifferentiableAt ℝ leftInnerStrandProfile h := by
  let s (x : ℝ) := (1 + Real.sqrt (33 - 32 * x)) / 8
  have hd : 0 < 33 - 32 * h := by linarith [hh.2]
  have hs : DifferentiableAt ℝ s h := by
    unfold s
    fun_prop (disch := exact hd.ne')
  have hsb := innerParameter_bounds (⟨h, hh.1.le, hh.2.le⟩ : TwistHeight)
  change 1 / 4 ≤ s h ∧ s h ≤ 1 / 2 at hsb
  have hn : 0 < 1 - (s h) ^ 2 := by
    nlinarith [hsb.1, hsb.2, mul_nonneg (by linarith [hsb.1] : 0 ≤ s h)
      (sub_nonneg.mpr hsb.2)]
  have hroot : DifferentiableAt ℝ (fun x : ℝ ↦ Real.sqrt (1 - (s x) ^ 2)) h :=
    ((differentiableAt_const (1 : ℝ)).sub (hs.pow 2)).sqrt hn.ne'
  exact (Complex.ofRealCLM.differentiableAt.comp h hroot).neg.mul
    ((differentiableAt_turn_complex (s h)).comp h hs)

private def clampTwistHeight (h : ℝ) : TwistHeight :=
  ⟨max (3 / 4) (min h 1), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem clampTwistHeight_eq (h : TwistHeight) : clampTwistHeight h = h := by
  apply Subtype.ext
  exact (max_eq_right (h.property.1.trans_eq (min_eq_left h.property.2).symm)).trans
    (min_eq_left h.property.2)

private theorem twistPuncture_continuous (i : Fin 4) : Continuous (fun h ↦ twistPuncture h i) := by
  have hinner : Continuous innerRadius := by unfold innerRadius innerParameter; fun_prop
  have houter : Continuous outerRadius := by unfold outerRadius outerParameter; fun_prop
  have hparam : Continuous innerParameter := by unfold innerParameter; fun_prop
  have hphase : Continuous (fun h : TwistHeight ↦ (innerPhase h : ℂ)) :=
    continuous_turn_complex.comp hparam
  fin_cases i
  · exact (Complex.continuous_ofReal.comp houter).neg
  · exact (Complex.continuous_ofReal.comp hinner).neg.mul hphase
  · exact (Complex.continuous_ofReal.comp hinner).mul hphase
  · exact Complex.continuous_ofReal.comp houter

private theorem eventually_leftInnerProfile_of_strand (a : unitInterval)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (g : ℝ → ℂ × ℝ) (hg : ContinuousAt g 0)
    (h0 : g 0 = (twistPuncture (twistBoxHeight a) 1, (twistBoxHeight a : ℝ)))
    (hcore : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ range strand) :
    ∀ᶠ t : ℝ in 𝓝 0, (g t).1 = leftInnerStrandProfile (g t).2 := by
  have hclamp : Continuous clampTwistHeight :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have hx : (g 0).2 ∈ Ioo (3 / 4 : ℝ) 1 := by
    rw [h0]
    change 1 - (a : ℝ) / 4 ∈ Ioo (3 / 4 : ℝ) 1
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hheight : ∀ᶠ t : ℝ in 𝓝 0, (g t).2 ∈ Ioo (3 / 4 : ℝ) 1 :=
    (continuous_snd.continuousAt.comp hg).preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)
  have he (i : Fin 4) (hi : i ≠ 1) : ∀ᶠ t : ℝ in 𝓝 0,
      (g t).1 ≠ twistPuncture (clampTwistHeight (g t).2) i := by
    have hp : ContinuousAt (fun t ↦ twistPuncture (clampTwistHeight (g t).2) i) 0 :=
      (twistPuncture_continuous i).continuousAt.comp
        (hclamp.continuousAt.comp (continuous_snd.continuousAt.comp hg))
    have hne : (g 0).1 ≠ twistPuncture (clampTwistHeight (g 0).2) i := by
      rw [h0]
      change twistPuncture (twistBoxHeight a) 1 ≠
        twistPuncture (clampTwistHeight (twistBoxHeight a)) i
      rw [clampTwistHeight_eq]
      exact fun he ↦ hi ((twistPuncture_injective a he).symm)
    exact ((continuous_fst.continuousAt.comp hg).prodMk hp).preimage_mem_nhds
      ((isClosed_eq (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
        continuous_snd).isOpen_compl.mem_nhds hne)
  filter_upwards [hcore, hheight, he 0 (by decide), he 2 (by decide), he 3 (by decide)] with
    t ht hht h₀ h₂ h₃
  let H : TwistHeight := ⟨(g t).2, hht.1.le, hht.2.le⟩
  obtain ⟨i, hi⟩ := (mem_twistPunctures_iff H (g t).1).2 ht
  have hh : clampTwistHeight (g t).2 = H := clampTwistHeight_eq H
  rw [hh] at h₀ h₂ h₃
  change (g t).1 = leftInnerStrandProfile H
  rw [leftInnerStrandProfile_eq]
  fin_cases i
  · exact (h₀ hi.symm).elim
  · exact hi.symm
  · exact (h₂ hi.symm).elim
  · exact (h₃ hi.symm).elim

/-- The actual smooth normal coordinate in the plotted plane is the horizontal
difference from the left-inner strand at the current height
(X l.947–961 and 1034–1035). -/
def leftInnerRelativeCoordinate (p : ℂ × ℝ) : ℂ :=
  p.1 - leftInnerStrandProfile p.2

private theorem leftInnerRelativeCoordinate_continuous : Continuous leftInnerRelativeCoordinate :=
  continuous_fst.sub (leftInnerStrandProfile_continuous.comp continuous_snd)

/-- The differential of left-inner subtraction has horizontal component equal to
the input horizontal vector minus the derivative of the height profile
(X l.947–950, l.1034–1035). -/
def leftInnerRelativeDifferential (D : ℝ →L[ℝ] ℂ) : (ℂ × ℝ) →L[ℝ] ℂ :=
  ContinuousLinearMap.fst ℝ ℂ ℝ - D.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)

/-- Given an interior twist height `p.2 ∈ (3/4, 1)`, the differential of
`leftInnerRelativeCoordinate` at `p` is `leftInnerRelativeDifferential` applied to
the derivative of `leftInnerStrandProfile` at `p.2`
(X, lines 947–950 and 1034–1035). -/
theorem leftInnerRelativeCoordinate_hasFDerivAt {p : ℂ × ℝ}
    (h : p.2 ∈ Ioo (3 / 4 : ℝ) 1) :
    HasFDerivAt leftInnerRelativeCoordinate
      (leftInnerRelativeDifferential (fderiv ℝ leftInnerStrandProfile p.2)) p :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.sub
    ((leftInnerStrandProfile_differentiableAt h).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt)

/-- Given a real linear automorphism `A` of `ℂ × ℝ` and `D : ℝ →L[ℝ] ℂ` whose
relative differential kills `A (0, 1)`, the kernel of
`leftInnerRelativeDifferential D ∘ A` is precisely the longitudinal line
`v.1 = 0` (X, lines 947–961 and 1034–1035). -/
theorem leftInnerRelativeDifferential_comp_kernel
    (A : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ)) (D : ℝ →L[ℝ] ℂ)
    (ht : leftInnerRelativeDifferential D (A (0, 1)) = 0) (v : ℂ × ℝ) :
    leftInnerRelativeDifferential D (A v) = 0 ↔ v.1 = 0 := by
  let w := A (0, 1)
  have hw : w.1 = D w.2 := sub_eq_zero.mp ht
  have hw₂ : w.2 ≠ 0 := by
    intro he
    have hw₁ : w.1 = 0 := by rw [hw, he, map_zero]
    have hwz : A (0, 1) = A 0 := by
      rw [map_zero]
      exact Prod.ext hw₁ he
    have hvz : ((0, 1) : ℂ × ℝ) = 0 := A.injective hwz
    exact one_ne_zero (congrArg Prod.snd hvz)
  constructor
  · intro hv
    let x := A v
    have hx : x.1 = D x.2 := sub_eq_zero.mp hv
    let s := x.2 / w.2
    have hs : s * w.2 = x.2 := div_mul_cancel₀ _ hw₂
    have hxe : x = s • w := by
      refine Prod.ext ?_ hs.symm
      change x.1 = s • w.1
      rw [hx, hw, ← map_smul D, smul_eq_mul, hs]
    have he : v = s • ((0, 1) : ℂ × ℝ) := A.injective (hxe.trans (map_smul A _ _).symm)
    exact (congrArg Prod.fst he).trans (smul_zero _)
  · intro hv
    have he : v = v.2 • ((0, 1) : ℂ × ℝ) :=
      Prod.ext (hv.trans (smul_zero _).symm) (by change v.2 = v.2 • (1 : ℝ); simp)
    rw [he, map_smul, map_smul, ht, smul_zero]

private theorem leftInnerCoreCoordinates (a : unitInterval)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩) :
    strand z = (twistPuncture (twistBoxHeight a) 1, (twistBoxHeight a : ℝ)) := by
  have he := chart_embedding.isEmbedding.injective hz
  change strand z = (twistBoxPlane a (boxModelPuncture 1), (twistBoxHeight a : ℝ)) at he
  rwa [twistBoxPlane_apply_puncture] at he

/-- Given a twist height `h` and a circle parameter `z` mapping to the left inner
puncture `(twistPuncture h 1, h)`, the real part of `z` is `-innerRadius h` and its
imaginary part is `innerParameter h` (X, lines 926–930 and 947–950). -/
theorem strand_parameter_eq_leftInner (h : TwistHeight) (z : Circle)
    (hz : strand z = (twistPuncture h 1, (h : ℝ))) :
    (z : ℂ).re = -innerRadius h ∧ (z : ℂ).im = innerParameter h := by
  have hr := Real.sq_sqrt ((Real.sqrt_pos.mp (innerRadius_pos h)).le)
  have hd := Real.sq_sqrt (show 0 ≤ 33 - 32 * (h : ℝ) by linarith [h.property.2])
  let w : Circle := ⟨⟨-innerRadius h, innerParameter h⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
    simpa [innerRadius, Complex.normSq_apply, ← sq] using
      (show (-innerRadius h) ^ 2 + innerParameter h ^ 2 = 1 by
        unfold innerRadius
        nlinarith)⟩
  have hw : strand w = (twistPuncture h 1, (h : ℝ)) := by
    refine Prod.ext (by simp [w, strand, twistPuncture, innerPhase]) ?_
    change 2 * (-innerRadius h) ^ 2 - 1 + innerParameter h / 2 = (h : ℝ)
    unfold innerRadius
    rw [neg_sq, hr]
    unfold innerParameter
    nlinarith
  rw [strand_embedding.isEmbedding.injective (hz.trans hw.symm)]
  exact ⟨rfl, rfl⟩

/-- Given an interior height `a ∈ (0, 1)`, a longitude `z` at the left inner strand,
and a plotted coordinate map `G` differentiable at `0` matching the selected
surviving tube near `(0, z)`, its positive longitudinal derivative points toward
increasing height with horizontal component given by the derivative of
`leftInnerStrandProfile` (X, lines 926–930, 947–950, and 1034–1035). -/
theorem leftInnerSurvivingTube_axialDerivative (a : unitInterval)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩)
    {G : ℂ × ℝ → ℂ × ℝ} (hG : DifferentiableAt ℝ G 0) (hG0 : G 0 = strand z)
    (hmatch : ∀ᶠ v : ℂ × ℝ in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
      chart (G v) = tubes 0 (⟨v.1, hv⟩, z * Circle.exp v.2)) :
    ∃ t : ℝ, 0 < t ∧ fderiv ℝ G 0 (0, 1) =
      t • (fderiv ℝ leftInnerStrandProfile (G 0).2 1, (1 : ℝ)) := by
  have hcore := leftInnerCoreCoordinates a ha z hz
  have h0 := hG0.trans hcore
  have hheight : (G 0).2 ∈ Ioo (3 / 4 : ℝ) 1 := by
    rw [h0]
    change 1 - (a : ℝ) / 4 ∈ Ioo (3 / 4 : ℝ) 1
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  let j := ContinuousLinearMap.inr ℝ ℂ ℝ
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.tendsto 0
  have haxis : (fun θ : ℝ ↦ G (j θ)) =ᶠ[𝓝 0]
      fun θ ↦ strand (z * Circle.exp θ) := by
    filter_upwards [hj.eventually hmatch] with θ ⟨hθ, he⟩
    exact chart_embedding.isEmbedding.injective
      (he.trans ((tubes_isNeighborhood.neighborhood 0).apply_zero (z * Circle.exp θ)))
  let w := fderiv ℝ G 0 (0, 1)
  have hg : HasDerivAt (fun θ : ℝ ↦ G (j θ)) w 0 :=
    (hG.hasFDerivAt.comp (0 : ℝ) j.hasFDerivAt).hasDerivAt
  have hg₂ : HasDerivAt (fun θ : ℝ ↦ (G (j θ)).2) w.2 0 := hg.snd
  have hparam := strand_parameter_eq_leftInner (twistBoxHeight a) z hcore
  have hpos : 0 < w.2 := by
    rw [← (hg₂.congr_of_eventuallyEq (haxis.fun_comp Prod.snd).symm).deriv]
    apply strandHeight_deriv_pos_of_left_inner
    · rw [hparam.1]
      exact neg_neg_of_pos (innerRadius_pos _)
    · rw [hparam.2]
      linarith [(innerParameter_bounds (twistBoxHeight a)).1]
  have hprofile := eventually_leftInnerProfile_of_strand a ha (fun θ ↦ G (j θ))
    hg.continuousAt (by simpa using h0) (by
      filter_upwards [haxis] with θ hθ
      exact ⟨z * Circle.exp θ, hθ.symm⟩)
  have hp : HasDerivAt (fun θ : ℝ ↦ leftInnerStrandProfile (G (j θ)).2)
      (fderiv ℝ leftInnerStrandProfile (G 0).2 w.2) 0 :=
    (leftInnerStrandProfile_differentiableAt hheight).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg₂
      (by rw [map_zero])
  have hg₁ : HasDerivAt (fun θ : ℝ ↦ (G (j θ)).1) w.1 0 := hg.fst
  have hhorizontal : w.1 = fderiv ℝ leftInnerStrandProfile (G 0).2 w.2 :=
    hg₁.unique (hp.congr_of_eventuallyEq hprofile)
  refine ⟨w.2, hpos, Prod.ext ?_ ?_⟩
  · change w.1 = w.2 • fderiv ℝ leftInnerStrandProfile (G 0).2 1
    rw [hhorizontal, ← map_smul, smul_eq_mul, mul_one]
  · change w.2 = w.2 • (1 : ℝ)
    simp

/-- Given an interior height `a ∈ (0, 1)` and a longitude `z` at the left inner
strand of the selected surviving tube, the derivative of
`leftInnerRelativeCoordinate` restricted to the normal disc is a real linear
isomorphism, witnessed by a plotted coordinate germ `G` matching the tube
parameters (X, lines 947–961 and 1034–1035). -/
theorem exists_survivingMeridianNormalDerivative (a : unitInterval)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩) :
    ∃ (G : ℂ × ℝ → ℂ × ℝ) (e : ℂ ≃L[ℝ] ℂ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ G 0 ∧ G 0 = strand z ∧
      (∀ᶠ v : ℂ × ℝ in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
        chart (G v) = tubes 0 (⟨v.1, hv⟩, z * Circle.exp v.2)) ∧
      leftInnerRelativeCoordinate (G 0) = 0 ∧
      e.toContinuousLinearMap =
        ((leftInnerRelativeDifferential (fderiv ℝ leftInnerStrandProfile (G 0).2)).comp
          (fderiv ℝ G 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) ∧
      HasFDerivAt (fun w : ℂ ↦ leftInnerRelativeCoordinate (G (w, 0)))
        e.toContinuousLinearMap 0 := by
  obtain ⟨G, hG, hG0, hE⟩ := exists_survivingTubePlottedGerm z
  have hcore := leftInnerCoreCoordinates a ha z hz
  have h00 := hG0.trans hcore
  have hheight : (G 0).2 ∈ Ioo (3 / 4 : ℝ) 1 := by
    rw [h00]
    change 1 - (a : ℝ) / 4 ∈ Ioo (3 / 4 : ℝ) 1
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  let A : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
    hG.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hA : HasFDerivAt G A.toContinuousLinearMap 0 := by
    have hD := (mdifferentiableAt_iff_differentiableAt.mp
      (hG.contMDiffAt.mdifferentiableAt (by simp))).hasFDerivAt
    change HasFDerivAt G (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) G 0) 0
    rw [mfderiv_eq_fderiv]
    exact hD
  let D := fderiv ℝ leftInnerStrandProfile (G 0).2
  have hF : HasFDerivAt (leftInnerRelativeCoordinate ∘ G)
      ((leftInnerRelativeDifferential D).comp A.toContinuousLinearMap) 0 :=
    (leftInnerRelativeCoordinate_hasFDerivAt hheight).comp 0 hA
  have hGzero : leftInnerRelativeCoordinate (G 0) = 0 := by
    simp [leftInnerRelativeCoordinate, h00, leftInnerStrandProfile_eq]
  obtain ⟨t, _, hax⟩ :=
    leftInnerSurvivingTube_axialDerivative a ha z hz hA.differentiableAt hG0 hE
  have ht : leftInnerRelativeDifferential D (A (0, 1)) = 0 := by
    rw [hA.fderiv] at hax
    change leftInnerRelativeDifferential D (A.toContinuousLinearMap (0, 1)) = 0
    rw [hax, map_smul]
    simp [leftInnerRelativeDifferential, D]
  let L := ((leftInnerRelativeDifferential D).comp A.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ ℂ ℝ)
  have hL : Function.Injective L := by
    intro x y he
    have hzero : L (x - y) = 0 := by rw [map_sub, he, sub_self]
    change leftInnerRelativeDifferential D (A (x - y, 0)) = 0 at hzero
    exact sub_eq_zero.mp ((leftInnerRelativeDifferential_comp_kernel A D ht (x - y, 0)).mp hzero)
  have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hL
  let e := ContinuousLinearEquiv.ofBijective L hker
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hker)
  refine ⟨G, e, hG, hG0, hE, hGzero, ?_, ?_⟩
  · have hAf : fderiv ℝ G 0 = A.toContinuousLinearMap := hA.fderiv
    rw [hAf]
    rfl
  · exact hF.comp (0 : ℂ) (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt

private def clipNormalDisc (r : ℝ) (hr : 0 < r) : C(ℂ, ℂ) :=
  ⟨fun z ↦ (r / max r ‖z‖) • z,
    ((continuous_const.div (continuous_const.max continuous_norm)
      (fun z ↦ (hr.trans_le (le_max_left r ‖z‖)).ne')).smul continuous_id)⟩

private theorem clipNormalDisc_norm_le (r : ℝ) (hr : 0 < r) (z : ℂ) :
    ‖clipNormalDisc r hr z‖ ≤ r := by
  have hm : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  change ‖(r / max r ‖z‖) • z‖ ≤ r
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hm.le),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

private theorem clipNormalDisc_eq (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    clipNormalDisc r hr z = z := by
  change (r / max r ‖z‖) • z = z
  rw [max_eq_left hz, div_self hr.ne', one_smul]

private theorem exists_continuous_extension_germ (f : ℂ → ℂ) {U : Set ℂ}
    (hU : U ∈ 𝓝 0) (hf : ContinuousOn f U) : ∃ f' : C(ℂ, ℂ), ⇑f' =ᶠ[𝓝 0] f := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let c := clipNormalDisc (r / 2) (half_pos hr)
  have hc : MapsTo c univ U := by
    intro z _
    exact hrU (mem_ball_zero_iff.mpr ((clipNormalDisc_norm_le _ _ _).trans_lt (half_lt_self hr)))
  let f' : C(ℂ, ℂ) := ⟨f ∘ c, continuousOn_univ.mp (hf.comp c.continuous.continuousOn hc)⟩
  refine ⟨f', ?_⟩
  have he : ball (0 : ℂ) (r / 2) ∈ 𝓝 0 := ball_mem_nhds _ (half_pos hr)
  filter_upwards [he] with z hz
  change f (c z) = f z
  rw [clipNormalDisc_eq _ _ (mem_ball_zero_iff.mp hz).le]

open scoped unitInterval in
/-- Given an interior height `a ∈ (0, 1)` and a longitude `z` at the left inner
strand of the selected surviving tube, the measured meridian degree at every
sufficiently small positive radius equals the determinant sign of the real
normal-disc derivative (X, lines 947–961 and 1034–1035). -/
theorem leftInnerKnotTubeMeridianDegree_eq_sign_det (a : I)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩) :
    ∃ (G : ℂ × ℝ → ℂ × ℝ) (e : ℂ ≃L[ℝ] ℂ)
      (ρ : ℝ) (hρ₁ : ρ ≤ 1) (_ : 0 < ρ) (h : KnotTubeMeridiansInTwist z ρ hρ₁),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ G 0 ∧ G 0 = strand z ∧
      (∀ᶠ v : ℂ × ℝ in 𝓝 0, ∃ hv : v.1 ∈ closedBall (0 : ℂ) 1,
        chart (G v) = tubes 0 (⟨v.1, hv⟩, z * Circle.exp v.2)) ∧
      e.toContinuousLinearMap =
        ((leftInnerRelativeDifferential (fderiv ℝ leftInnerStrandProfile (G 0).2)).comp
          (fderiv ℝ G 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) ∧
      HasFDerivAt (fun w : ℂ ↦ leftInnerRelativeCoordinate (G (w, 0))) e.toContinuousLinearMap 0 ∧
      ∀ r : Ioo (0 : ℝ) ρ,
        knotTubeMeridianDegree z r.val r.property.1 (r.property.2.le.trans hρ₁)
          (fun t ↦ h r (Circle.expLoop t)) =
            (↑(SignType.sign e.toLinearEquiv.toLinearMap.det) : ℤ) := by
  obtain ⟨G, e, hG, hG0, hE, hGzero, hDformula, hD⟩ :=
    exists_survivingMeridianNormalDerivative a ha z hz
  let j := ContinuousLinearMap.inl ℝ ℂ ℝ
  have hGc : ContDiffAt ℝ ∞ G 0 := hG.contMDiffAt.contDiffAt
  have hGjc : ContDiffAt ℝ ∞ (G ∘ j) 0 :=
    hGc.comp (0 : ℂ) j.contDiff.contDiffAt
  obtain ⟨U, hU, hGU⟩ := hGjc.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨f, hf⟩ := exists_continuous_extension_germ (leftInnerRelativeCoordinate ∘ G ∘ j) hU
    (leftInnerRelativeCoordinate_continuous.comp_continuousOn hGU.continuousOn)
  have hf0 : f 0 = 0 := hf.eq_of_nhds.trans hGzero
  have hfD : HasFDerivAt f e.toContinuousLinearMap 0 := hD.congr_of_eventuallyEq hf
  obtain ⟨δ, hδ, hphase⟩ := exists_meridianPhase_degree_eq_sign_det f hf0 e hfD
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.tendsto 0
  obtain ⟨d, hd, hsmall⟩ := Metric.mem_nhds_iff.mp (hf.and (hj.eventually hE))
  obtain ⟨ε, hε, hεpos, hεrange, _, _⟩ := leftInnerKnotTubeMeridianDegree_stable a ha z hz
  let ρ := min ε (min δ d)
  have hρε : ρ ≤ ε := min_le_left _ _
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hρd : ρ ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hρ : 0 < ρ := lt_min hεpos (lt_min hδ hd)
  have hρ₁ : ρ ≤ 1 := hρε.trans hε
  have hmem : KnotTubeMeridiansInTwist z ρ hρ₁ := by
    intro r u
    exact hεrange ⟨r.val, r.property.1, r.property.2.trans_le hρε⟩ u
  refine ⟨G, e, ρ, hρ₁, hρ, hmem, hG, hG0, hE, hDformula, hD, ?_⟩
  intro r
  let hr := r.property.1
  let hr' := r.property.2.le.trans hρ₁
  let hm (t : I) := hmem r (Circle.expLoop t)
  obtain ⟨hne, hdegree⟩ := hphase r.val hr (r.property.2.trans_le hρδ)
  rw [knotTubeMeridianDegree_eq_physicalDirection z r.val hr hr' hm, ← hdegree]
  apply Circle.degree_congr _ _
  intro t
  let u := r.val • (Circle.expLoop t : ℂ)
  have hnorm : ‖u‖ = r.val := by
    change ‖r.val • (Circle.expLoop t : ℂ)‖ = r.val
    rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg hr.le, mul_one]
  have hu : u ∈ ball (0 : ℂ) d := mem_ball_zero_iff.mpr (by
    rw [hnorm]
    exact r.property.2.trans_le hρd)
  obtain ⟨hfu, htv, htu⟩ := hsmall hu
  change chart (G (u, 0)) = tubes 0 (⟨u, htv⟩, z * Circle.exp 0) at htu
  rw [Circle.exp_zero, mul_one] at htu
  let p : TwistInteriorComplement := ⟨knotTubeMeridian r.val hr hr' z t, hm t⟩
  have hp : chart (G (u, 0)) = p.val.val := htu
  change twistInteriorPhysicalDirection p = meridianPhase f r.val hne (Circle.expLoop t)
  apply Circle.ext
  change (twistInteriorPhysicalNormal.normalizeToCircle _ p : ℂ) =
    (meridianPhase f r.val hne (Circle.expLoop t) : ℂ)
  rw [ContinuousMap.coe_normalizeToCircle_apply, coe_meridianPhase_apply,
    twistInteriorPhysicalNormal_eq_chart p (G (u, 0)) hp]
  change leftInnerRelativeCoordinate (G (u, 0)) / ‖leftInnerRelativeCoordinate (G (u, 0))‖ =
    f u / ‖f u‖
  change f u = leftInnerRelativeCoordinate (G (u, 0)) at hfu
  rw [hfu]

end ExoticS4.KnotBar.Satellite.FourPlat
