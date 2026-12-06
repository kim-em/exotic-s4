import ExoticS4.Paper.Manifold.FourPlatCapBasing
import ExoticS4.Paper.Manifold.FourPlatCrossingSlope

/-!
# The crossing-circle longitude at the lower twist-box slice

The disk parallel moves vertically to the bottom of the box. The orientation of the two
real-axis crossings orders strands 1 and 2 (X l.947–958, l.1034–1037).

The remaining presentation calculation uses the two actual lower caps. In path
order set `u = m₁`, `v = m₃`, and `d = (u⁻¹ v)²` at the upper annular base.
The straight lower slice reads strands `12` as `u, d⁻¹ u⁻¹ d`. The right-hand
pair in the same convention is `d⁻¹ v d, v⁻¹`. The cap `14` needs the comparison
`m u m⁻¹ = v`, where `m` is the crossing-circle meridian based by following the
change of approach around the crossing disk. The other cap `23` needs
`m (d⁻¹ u⁻¹ d) m⁻¹ = d⁻¹ v⁻¹ d` with the same approach and direction of `m`.
The peripheral commutation `[m, u d⁻¹ u⁻¹ d] = 1` makes the cap equations
equivalent. X l.1037–1039 uses redundancy after twist filling.
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- Below the twist box both branches of the first component have real coordinates
(X l.947–950). -/
theorem lowerStrand_real {z : Circle} (hh : (strand z).2 ≤ 3 / 4) :
    (strand z).1 = ((z : ℂ).re : ℂ) := by
  have hc : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 ≤ 3 / 4 at hh
  have hp : 0 ≤ ((z : ℂ).im + 1 / 4) * ((z : ℂ).im - 1 / 2) := by nlinarith
  rcases mul_nonneg_iff.mp hp with h | h
  · simp [strand, turn_high (sub_nonneg.mp h.2)]
  · have hs : (z : ℂ).im ≤ 1 / 4 := by linarith [h.1]
    simp [strand, turn_low hs]

private theorem lowerStrand_abs_bounds {z : Circle} (hh : 0 ≤ (strand z).2) :
    1 / 2 ≤ |(z : ℂ).re| ∧ |(z : ℂ).re| ≤ 1 := by
  have hc : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  have hi : (z : ℂ).im ≤ 1 :=
    (Complex.im_le_norm _).trans (by simp)
  change 0 ≤ 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 at hh
  constructor
  · apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    linarith
  · exact (Complex.abs_re_le_norm _).trans (by simp)

private def parallelCoord (u : Circle) : ℂ :=
  (11 / 12 : ℝ) • (Complex.I * (u : ℂ)) - 1

private theorem parallelCoord_continuous : Continuous parallelCoord := by
  unfold parallelCoord
  fun_prop

private theorem parallelCoord_avoids_strand (u : Circle) {h : ℝ}
    (h₀ : 0 ≤ h) (h₁ : h ≤ 3 / 4) : (parallelCoord u, h) ∉ range strand := by
  rintro ⟨z, hz⟩
  have hh := congrArg Prod.snd hz
  have he := congrArg Prod.fst hz
  change (strand z).2 = h at hh
  change (strand z).1 = parallelCoord u at he
  rw [lowerStrand_real (hh ▸ h₁)] at he
  have him : (u : ℂ).re = 0 := by
    have hi := congrArg Complex.im he
    simp [parallelCoord, Complex.real_smul, Complex.mul_im] at hi
    linarith
  have hre := congrArg Complex.re he
  simp [parallelCoord, Complex.real_smul, Complex.mul_re] at hre
  have hc : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  have hsign : (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 := sq_eq_one_iff.mp (by nlinarith)
  obtain ⟨hl, hu⟩ := lowerStrand_abs_bounds (hh ▸ h₀)
  rcases hsign with hu' | hu' <;> rw [hu'] at hre
  · exact (not_lt_of_ge hu) (by rw [hre]; norm_num)
  · exact (not_lt_of_ge hl) (by rw [hre]; norm_num)

private theorem parallelCoord_avoids_crossing (u : Circle) (h : ℝ) :
    (parallelCoord u, h) ∉ range crossing := by
  rintro ⟨z, hz⟩
  have he : (z : ℂ) - 1 = parallelCoord u := congrArg Prod.fst hz
  have hz₁ : ‖((z : ℂ) - 1) + 1‖ = 1 := by simp
  rw [he, parallelCoord, sub_add_cancel, norm_smul, norm_mul, Complex.norm_I,
    Circle.norm_coe] at hz₁
  norm_num at hz₁

private theorem lowerParallel_mem (p : I × Circle) :
    chart (parallelCoord p.2, (3 / 4) * (p.1 : ℝ)) ∈ LinkComplement := by
  change chart (parallelCoord p.2, (3 / 4) * (p.1 : ℝ)) ∉ ⋃ i,
    range (fun z : Circle ↦ link i z)
  rintro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
  fin_cases i
  · exact parallelCoord_avoids_strand p.2 (by linarith [p.1.property.1])
      (by linarith [p.1.property.2]) ⟨z, chart_embedding.isEmbedding.injective hz⟩
  · exact parallelCoord_avoids_crossing p.2 _ ⟨z, chart_embedding.isEmbedding.injective hz⟩

private def lowerParallelSweep : C(I × Circle, LinkComplement) :=
  ⟨fun p ↦ ⟨chart (parallelCoord p.2, (3 / 4) * (p.1 : ℝ)), lowerParallel_mem p⟩,
    (chart_embedding.contMDiff.continuous.comp
      ((parallelCoord_continuous.comp continuous_snd).prodMk (by fun_prop))).subtype_mk _⟩

private def lowerParallelAt (t : I) : C(Circle, LinkComplement) :=
  lowerParallelSweep.comp ⟨fun u ↦ (t, u), continuous_const.prodMk continuous_id⟩

private def lowerParallelHomotopy : (lowerParallelAt 0).Homotopy (lowerParallelAt 1) where
  toFun := lowerParallelSweep
  continuous_toFun := lowerParallelSweep.continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl

private theorem lowerParallelAt_zero : lowerParallelAt 0 1 = crossingParallelBase := by
  apply Subtype.ext
  rw [← crossingDiskParallel.source, crossingDiskParallel_chart]
  change chart (parallelCoord 1, (3 / 4 : ℝ) * (0 : ℝ)) = _
  norm_num [parallelCoord, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

private theorem lowerParallelAt_zero_loop :
    (Circle.expLoop.map (lowerParallelAt 0).continuous).cast
      lowerParallelAt_zero.symm lowerParallelAt_zero.symm = crossingDiskParallel := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [crossingDiskParallel_chart]
  change chart (parallelCoord (Circle.exp (2 * Real.pi * (t : ℝ))), (3 / 4 : ℝ) * (0 : ℝ)) = _
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by simp [Circle.coe_exp]
  simp [parallelCoord, Circle.exp_add, hi]

/-- The vertical path carrying the crossing-disk parallel to the bottom slice
(X l.947–955, l.1034–1037). -/
def crossingParallelToBottom : Path crossingParallelBase (lowerParallelAt 1 1) :=
  (lowerParallelHomotopy.evalAt 1).cast lowerParallelAt_zero.symm rfl

/-- At height `3/4` the positively oriented parallel is still the actual longitude
of the crossing circle, with the specified vertical basing (X l.947–958, l.1037). -/
theorem crossingParallelToBottom_transport :
    PathGroup.conjPath crossingParallelToBottom
      (pathClass (Circle.expLoop.map (lowerParallelAt 1).continuous)) =
        pathClass crossingDiskParallel := by
  have h := (Path.Homotopic.map_trans_evalAt lowerParallelHomotopy Circle.expLoop).pathCast
    lowerParallelAt_zero.symm rfl
  rw [Path.cast_trans _ _ _ lowerParallelAt_zero.symm, Path.cast_trans _ _ _ rfl,
    Path.cast_rfl_rfl, lowerParallelAt_zero_loop] at h
  exact conjPath_eq_of_homotopic h

private abbrev ModelPlane := ↥((range boxModelPuncture)ᶜ)

private def radialBump (r : ℝ) : ℝ := max 0 (min (r - 1 / 2) ((1 - r) / 3))

private def pushFactor (t : I) (r : ℝ) : ℝ := 1 + (t : ℝ) * radialBump r / max r (1 / 2)

private theorem pushFactor_pos (t : I) (r : ℝ) : 0 < pushFactor t r :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg t.property.1 (le_max_left _ _)) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans
      (le_max_right _ _))))

private def radialPush (t : I) (z : ℂ) : ℂ := pushFactor t ‖z‖ • z

private theorem radialPush_continuous : Continuous (fun p : I × ℂ ↦ radialPush p.1 p.2) := by
  have hb : Continuous radialBump := by unfold radialBump; fun_prop
  have h : Continuous (fun p : I × ℂ ↦ pushFactor p.1 ‖p.2‖) := continuous_const.add
    (((continuous_subtypeVal.comp continuous_fst).mul (hb.comp continuous_snd.norm)).div
      (continuous_snd.norm.max continuous_const)
      (fun q : I × ℂ ↦ ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (le_max_right ‖q.2‖ (1 / 2)))))
  exact h.smul continuous_snd

private theorem radialBump_zero_low {r : ℝ} (h : r ≤ 1 / 2) : radialBump r = 0 := by
  exact max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h))

private theorem radialBump_zero_high {r : ℝ} (h : 1 ≤ r) : radialBump r = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (by norm_num)))

private theorem radialPush_fixed (t : I) (z : ℂ) (h : ‖z‖ ≤ 1 / 2 ∨ 1 ≤ ‖z‖) :
    radialPush t z = z := by
  have hz : radialBump ‖z‖ = 0 := h.elim radialBump_zero_low radialBump_zero_high
  simp [radialPush, pushFactor, hz]

private theorem norm_radialPush (t : I) (z : ℂ) :
    ‖radialPush t z‖ = ‖z‖ + (t : ℝ) * radialBump ‖z‖ := by
  rcases le_or_gt ‖z‖ (1 / 2) with hz | hz
  · simp [radialPush_fixed t z (Or.inl hz), radialBump_zero_low hz]
  · rw [radialPush, norm_smul, Real.norm_of_nonneg (pushFactor_pos t _).le,
      pushFactor, max_eq_left hz.le, add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]

private theorem radialPush_mem (t : I) (z : ModelPlane) :
    radialPush t z ∈ (range boxModelPuncture)ᶜ := by
  rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hl | hl
  · simpa only [radialPush_fixed t z (Or.inl hl)] using z.property
  rcases le_or_gt 1 ‖(z : ℂ)‖ with hu | hu
  · simpa only [radialPush_fixed t z (Or.inr hu)] using z.property
  have hmin : radialBump ‖(z : ℂ)‖ ≤ (1 - ‖(z : ℂ)‖) / 3 :=
    max_le (by linarith) (min_le_right _ _)
  have hb : 0 ≤ radialBump ‖(z : ℂ)‖ := le_max_left _ _
  have hpush₀ := mul_nonneg t.property.1 hb
  have hpush₁ := mul_le_of_le_one_left hb t.property.2
  rintro ⟨i, hi⟩
  have hn := congrArg norm hi
  rw [norm_radialPush] at hn
  fin_cases i <;> norm_num [boxModelPuncture] at hn <;> linarith

private def pushAt (t : I) : C(ModelPlane, ModelPlane) where
  toFun z := ⟨radialPush t z, radialPush_mem t z⟩
  continuous_toFun := (radialPush_continuous.comp
    (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _

private def pushHomotopy : (ContinuousMap.id ModelPlane).Homotopy (pushAt 1) where
  toFun p := pushAt p.1 p.2
  continuous_toFun := (radialPush_continuous.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  map_zero_left z := Subtype.ext (by simp [pushAt, radialPush, pushFactor])
  map_one_left _ := rfl

private theorem norm_radialPush_one_of_ge {z : ℂ} (hz : 5 / 8 ≤ ‖z‖) :
    3 / 4 ≤ ‖radialPush 1 z‖ := by
  rw [norm_radialPush]
  rcases le_or_gt 1 ‖z‖ with h | h
  · simp [radialBump_zero_high h]
    linarith
  · rw [radialBump, min_eq_right (by linarith), max_eq_right (by linarith)]
    simp only [Set.Icc.coe_one, one_mul]
    linarith

private theorem radialBump_inner : radialBump (5 / 8) = 1 / 8 := by
  norm_num [radialBump]

private theorem push_inner (t : I) :
    (pushAt t twistBoxInnerAnnularBase : ℂ) = (5 / 8 + (t : ℝ) / 8 : ℝ) • Complex.I := by
  have he : (twistBoxInnerAnnularBase : ℂ) = (5 / 8 : ℝ) • Complex.I := by
    change ((5 / 8 : ℝ) • Complex.I) * (↑(1 : Circle) : ℂ) = _
    simp
  have hn : ‖(twistBoxInnerAnnularBase : ℂ)‖ = 5 / 8 := by
    rw [he, norm_smul, Complex.norm_I, mul_one]
    norm_num
  change radialPush t twistBoxInnerAnnularBase = _
  rw [radialPush, hn, he, smul_smul, pushFactor, radialBump_inner, max_eq_left (by norm_num)]
  congr 1
  ring

private theorem push_base : pushAt 1 twistBoxInnerAnnularBase = twistBoxAnnularBase := by
  apply Subtype.ext
  rw [push_inner]
  have h := (twistBoxIncomingBasing_apply 0).symm
  rw [twistBoxIncomingBasing.source] at h
  rw [← h]
  norm_num

private theorem pushTrack_eq :
    ((pushHomotopy.evalAt twistBoxInnerAnnularBase).cast rfl push_base.symm).symm =
      twistBoxIncomingBasing := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (pushAt (σ t) twistBoxInnerAnnularBase : ℂ) = (twistBoxIncomingBasing t : ℂ)
  rw [push_inner, twistBoxIncomingBasing_apply]
  congr 1
  change (5 / 8 : ℝ) + (1 - (t : ℝ)) / 8 = _
  ring

private def pushed (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :
    Path twistBoxAnnularBase twistBoxAnnularBase :=
  (γ.map (pushAt 1).continuous).cast push_base.symm push_base.symm

private theorem pathClass_pushed (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :
    pathClass (pushed γ) = PathGroup.conjPath twistBoxIncomingBasing (pathClass γ) := by
  have h := (Path.Homotopic.map_trans_evalAt pushHomotopy γ).pathCast rfl push_base.symm
  rw [Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ push_base.symm, Path.cast_rfl_rfl] at h
  change (γ.trans _).Homotopic _ at h
  let track : Path twistBoxInnerAnnularBase twistBoxAnnularBase :=
    (pushHomotopy.evalAt twistBoxInnerAnnularBase).cast rfl push_base.symm
  have ht : PathGroup.conjPath track (pathClass (pushed γ)) = pathClass γ :=
    conjPath_eq_of_homotopic h
  calc
    pathClass (pushed γ) = (PathGroup.conjPath track).symm (pathClass γ) :=
      ((PathGroup.conjPath track).symm_apply_apply _).symm.trans
        (congrArg (PathGroup.conjPath track).symm ht)
    _ = _ := by rw [← PathGroup.conjPath_symm, show track.symm = _ from pushTrack_eq]


private theorem circle_real_crossings (u : Circle) (h : (u : ℂ).re = 0) :
    (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 := by
  have hc : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  exact sq_eq_one_iff.mp (by nlinarith)

private def leftProfile (u : Circle) : ℂ :=
  ⟨min (-2 * (u : ℂ).im) 0, (5 / 8) * (u : ℂ).re⟩

private theorem leftProfile_mem (u : Circle) : leftProfile u ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  have him := congrArg Complex.im hi
  have hre := congrArg Complex.re hi
  have hz : (u : ℂ).re = 0 := by fin_cases i <;> norm_num [boxModelPuncture, leftProfile] at him <;>
    linarith
  rcases circle_real_crossings u hz with hu | hu <;>
    fin_cases i <;> norm_num [boxModelPuncture, leftProfile, hu] at hre

private theorem leftProfile_continuous : Continuous leftProfile :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun u : Circle ↦ (min (-2 * (u : ℂ).im) 0, (5 / 8) * (u : ℂ).re)) by
      fun_prop)

private theorem leftProfile_im (u : Circle) : (leftProfile u).im = (5 / 8) * (u : ℂ).re := rfl

private def modelLeftProfile : C(Circle, ModelPlane) :=
  ⟨fun u ↦ ⟨leftProfile u, leftProfile_mem u⟩, leftProfile_continuous.subtype_mk _⟩

private theorem modelLeftProfile_top : modelLeftProfile 1 = twistBoxInnerAnnularBase := by
  apply Subtype.ext
  change leftProfile 1 = ((5 / 8 : ℝ) • Complex.I) * ((1 : Circle) : ℂ)
  apply Complex.ext <;> norm_num [leftProfile, Complex.real_smul]

private theorem modelLeftProfile_bottom : modelLeftProfile (-1) = twistBoxInnerBoundary (-1) := by
  apply Subtype.ext
  change leftProfile (-1) = ((5 / 8 : ℝ) • Complex.I) * ((-1 : Circle) : ℂ)
  simp only [Circle.coe_neg, Circle.coe_one, mul_neg, mul_one]
  apply Complex.ext <;> norm_num [leftProfile, Complex.real_smul]

private theorem leftHalf_im (t : I) : 0 ≤ (twistBoxLeftHalfCircle t : ℂ).im := by
  change 0 ≤ (Circle.exp (Real.pi * (t : ℝ)) : ℂ).im
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg t.property.1)
    (mul_le_of_le_one_right Real.pi_nonneg t.property.2)

private theorem rightHalf_im (t : I) : (twistBoxRightHalfCircle t : ℂ).im ≤ 0 := by
  change (Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).im ≤ 0
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_nonneg t.property.1) (mul_le_of_le_one_right Real.pi_nonneg t.property.2))

private theorem verticalModel_mem (x : ℝ) : x • Complex.I ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  have hr := congrArg Complex.re hi
  fin_cases i <;> norm_num [boxModelPuncture, Complex.real_smul] at hr

private def verticalModel : C(ℝ, ModelPlane) where
  toFun x := ⟨x • Complex.I, verticalModel_mem x⟩
  continuous_toFun := (continuous_id.smul continuous_const).subtype_mk verticalModel_mem

private theorem axis_paths_homotopic {a b : ModelPlane} (p q : Path a b)
    (hp : ∀ t, (p t : ℂ).re = 0) (hq : ∀ t, (q t : ℂ).re = 0) : p.Homotopic q := by
  let f : C(ModelPlane, ℝ) := ⟨fun z ↦ (z : ℂ).im, Complex.continuous_im.comp continuous_subtypeVal⟩
  have hom := (SimplyConnectedSpace.paths_homotopic (p.map f.continuous) (q.map f.continuous)).map
    verticalModel
  have he (z : ModelPlane) (hz : (z : ℂ).re = 0) : z = verticalModel (f z) := by
    apply Subtype.ext
    change (z : ℂ) = (z : ℂ).im • Complex.I
    apply Complex.ext <;> simp [Complex.real_smul, hz]
  exact Path.Homotopic.of_coe_eq (funext fun t ↦ he (p t) (hp t))
    (funext fun t ↦ he (q t) (hq t)) hom

private theorem leftProfile_homotopic :
    ((Circle.expLoop.map modelLeftProfile.continuous).cast
      modelLeftProfile_top.symm modelLeftProfile_top.symm).Homotopic
      (leftCapArch.trans twistBoxDiameter) := by
  rw [twistBox_halfCircles, Path.map_trans,
    Path.cast_trans _ _ _ modelLeftProfile_bottom.symm]
  have hleft : ((twistBoxLeftHalfCircle.map modelLeftProfile.continuous).cast
      modelLeftProfile_top.symm modelLeftProfile_bottom.symm) = leftCapArch := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rw [leftCapArch_apply]
    change leftProfile (twistBoxLeftHalfCircle t) = _
    dsimp only [leftProfile]
    rw [min_eq_left (by linarith [leftHalf_im t])]
  rw [hleft]
  apply (Path.Homotopic.refl leftCapArch).hcomp
  apply axis_paths_homotopic
  · intro t
    change min (-2 * (twistBoxRightHalfCircle t : ℂ).im) 0 = 0
    exact min_eq_right (by linarith [rightHalf_im t])
  · intro t
    change (((2 * (t : ℝ) - 1) * (5 / 8 : ℝ)) • Complex.I).re = 0
    simp [Complex.real_smul]

private def bottomProfile : C(Circle, LinkComplement) :=
  twistBoxStraightBottom.comp ((pushAt 1).comp modelLeftProfile)

private def bottomProfileCoord : Circle → ℂ :=
  (twistBoxRadial (twistBoxHeight 1)) ∘ (fun p : I × ℂ ↦ radialPush p.1 p.2) ∘
    (fun u ↦ ((1 : I), leftProfile u))

private theorem bottomProfileCoord_apply (u : Circle) : bottomProfileCoord u =
    twistBoxRadial (twistBoxHeight 1) (radialPush 1 (leftProfile u)) := rfl

private theorem bottomProfileCoord_continuous : Continuous bottomProfileCoord := by
  unfold bottomProfileCoord
  apply (twistBoxRadial (twistBoxHeight 1)).continuous.comp
  apply radialPush_continuous.comp
  exact (continuous_const : Continuous (fun _ : Circle ↦ (1 : I))).prodMk leftProfile_continuous

private theorem bottomProfile_base :
    bottomProfile 1 = twistBoxStraightBottom twistBoxAnnularBase := by
  simp only [bottomProfile, ContinuousMap.comp_apply, modelLeftProfile_top, push_base]

private def compareCoord (t : I) (u : Circle) : ℂ :=
  (1 - (t : ℝ)) • parallelCoord u + (t : ℝ) • bottomProfileCoord u

private theorem compareCoord_continuous :
    Continuous (fun p : I × Circle ↦ compareCoord p.1 p.2) := by
  have ht : Continuous (fun p : I × Circle ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  exact ((continuous_const.sub ht).smul (parallelCoord_continuous.comp continuous_snd)).add
    (ht.smul (bottomProfileCoord_continuous.comp continuous_snd))

private theorem compareCoord_real (t : I) (u : Circle) (he : (compareCoord t u).im = 0) :
    (u : ℂ).re = 0 := by
  obtain ⟨k, hk, hk'⟩ := twistBoxRadial_pos_smul (twistBoxHeight 1) (radialPush 1 (leftProfile u))
  have hfac : 0 < pushFactor 1 ‖leftProfile u‖ := pushFactor_pos _ _
  have hprod : 0 < k * pushFactor 1 ‖leftProfile u‖ * (5 / 8) := by positivity
  have hneg : 0 ≤ (1 - (t : ℝ)) * (11 / 12) := by
    exact mul_nonneg (sub_nonneg.mpr t.property.2) (by norm_num)
  have hpos : 0 < (1 - (t : ℝ)) * (11 / 12) + (t : ℝ) *
      (k * pushFactor 1 ‖leftProfile u‖ * (5 / 8)) := by
    by_cases ht : (0 : ℝ) < t
    · exact add_pos_of_nonneg_of_pos hneg (mul_pos ht hprod)
    · have ht' : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
      norm_num [ht']
  have hzero : ((1 - (t : ℝ)) * (11 / 12) + (t : ℝ) *
      (k * pushFactor 1 ‖leftProfile u‖ * (5 / 8))) * (u : ℂ).re = 0 := by
    unfold compareCoord at he
    rw [bottomProfileCoord_apply, hk', radialPush] at he
    simp only [Complex.add_im, Complex.smul_im, parallelCoord, Complex.sub_im, Complex.one_im,
      sub_zero, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      leftProfile_im, smul_eq_mul] at he
    convert he using 1
    ring
  exact (mul_eq_zero.mp hzero).resolve_left hpos.ne'

private theorem bottomProfileCoord_left (u : Circle) (hr : (u : ℂ).re = 0)
    (hi : (u : ℂ).im = 1) : bottomProfileCoord u = (-1 - outerRadius (twistBoxHeight 1) : ℝ) := by
  have he : leftProfile u = -2 := by apply Complex.ext <;> norm_num [leftProfile, hr, hi]
  rw [bottomProfileCoord_apply, he, radialPush_fixed _ _ (Or.inr (by norm_num)), twistBoxRadial_neg_two]

private theorem bottomProfileCoord_right (u : Circle) (hr : (u : ℂ).re = 0)
    (hi : (u : ℂ).im = -1) : bottomProfileCoord u = 0 := by
  have he : leftProfile u = 0 := by apply Complex.ext <;> norm_num [leftProfile, hr, hi]
  obtain ⟨k, _, hk⟩ := twistBoxRadial_pos_smul (twistBoxHeight 1) 0
  rw [bottomProfileCoord_apply, he, radialPush_fixed _ _ (Or.inl (by norm_num)), hk, smul_zero]

private theorem compareCoord_mem (t : I) (u : Circle) :
    chart (compareCoord t u, 3 / 4) ∈ LinkComplement := by
  change chart (compareCoord t u, 3 / 4) ∉ ⋃ i, range (fun z : Circle ↦ link i z)
  intro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
  fin_cases i
  · have he : strand z = (compareCoord t u, 3 / 4) := chart_embedding.isEmbedding.injective hz
    have ht : (strand z).2 = 3 / 4 := congrArg Prod.snd he
    have hfirst : ((z : ℂ).re : ℂ) = compareCoord t u :=
      (lowerStrand_real ht.le).symm.trans (congrArg Prod.fst he)
    obtain ⟨hl, hu⟩ := lowerStrand_abs_bounds (by linarith)
    have him := (congrArg Complex.im hfirst).symm.trans (Complex.ofReal_im _)
    have hr := compareCoord_real t u him
    have hh := congrArg Complex.re hfirst
    rcases circle_real_crossings u hr with hside | hside
    · have hp := outerRadius_pos (twistBoxHeight 1)
      have h₀ := mul_nonneg (sub_nonneg.mpr t.property.2) (show (0 : ℝ) ≤ 11 / 12 by norm_num)
      have h₁ := mul_nonneg t.property.1 hp.le
      have hg := (abs_le.mp hu).1
      simp [compareCoord, parallelCoord, hside, bottomProfileCoord_left u hr hside,
        Complex.real_smul, Complex.mul_re] at hh
      have hpos : 0 < (1 - (t : ℝ)) * (11 / 12) + (t : ℝ) * outerRadius (twistBoxHeight 1) := by
        rcases t.property.1.eq_or_lt with hzero | hpos
        · norm_num [← hzero]
        · exact add_pos_of_nonneg_of_pos h₀ (mul_pos hpos hp)
      nlinarith
    · simp [compareCoord, parallelCoord, hside, bottomProfileCoord_right u hr hside,
        Complex.real_smul, Complex.mul_re] at hh
      have habs : |(z : ℂ).re| < 1 / 2 := by
        apply abs_lt.mpr
        constructor <;> nlinarith [t.property.1, t.property.2]
      exact (not_lt_of_ge hl) habs
  · have he : crossing z = (compareCoord t u, 3 / 4) := chart_embedding.isEmbedding.injective hz
    have hs : (0 : ℝ) = 3 / 4 := congrArg Prod.snd he
    norm_num at hs

private def bottomComparison : (lowerParallelAt 1).Homotopy bottomProfile where
  toFun p := ⟨chart (compareCoord p.1 p.2, 3 / 4), compareCoord_mem p.1 p.2⟩
  continuous_toFun := (chart_embedding.contMDiff.continuous.comp
    (compareCoord_continuous.prodMk continuous_const)).subtype_mk _
  map_zero_left u := by
    apply Subtype.ext
    change chart (compareCoord 0 u, 3 / 4) = chart (parallelCoord u, (3 / 4 : ℝ) * (1 : ℝ))
    norm_num [compareCoord]
  map_one_left u := by
    apply Subtype.ext
    change chart (compareCoord 1 u, 3 / 4) =
      (twistBoxStraightBottom (pushAt 1 (modelLeftProfile u))).val
    rw [twistBoxStraightBottom_apply]
    have h : compareCoord 1 u = bottomProfileCoord u := by norm_num [compareCoord]
    rw [h]
    rfl

private def bottomComparisonPath : Path (lowerParallelAt 1 1)
    (twistBoxStraightBottom twistBoxAnnularBase) :=
  (bottomComparison.evalAt 1).cast rfl bottomProfile_base.symm

private def bottomProfileLoop :
    Path (twistBoxStraightBottom twistBoxAnnularBase) (twistBoxStraightBottom twistBoxAnnularBase) :=
  (Circle.expLoop.map bottomProfile.continuous).cast bottomProfile_base.symm bottomProfile_base.symm

private theorem bottomProfile_loop : bottomProfileLoop.Homotopic
    ((pushed (leftCapArch.trans twistBoxDiameter)).map twistBoxStraightBottom.continuous) := by
  have hb := leftProfile_homotopic.map (twistBoxStraightBottom.comp (pushAt 1))
  refine Path.Homotopic.of_coe_eq ?_ ?_ hb
  · funext t
    change bottomProfile (Circle.expLoop t) =
      (twistBoxStraightBottom.comp (pushAt 1)) (modelLeftProfile (Circle.expLoop t))
    simp only [bottomProfile, ContinuousMap.comp_apply]
  · funext t
    change twistBoxStraightBottom (pushAt 1 ((leftCapArch.trans twistBoxDiameter) t)) =
      (twistBoxStraightBottom.comp (pushAt 1)) ((leftCapArch.trans twistBoxDiameter) t)
    rw [ContinuousMap.comp_apply]

private theorem bottomComparison_natural :
    PathGroup.conjPath bottomComparisonPath (pathClass bottomProfileLoop) =
      pathClass (Circle.expLoop.map (lowerParallelAt 1).continuous) := by
  have h := (Path.Homotopic.map_trans_evalAt bottomComparison Circle.expLoop).pathCast
    rfl bottomProfile_base.symm
  rw [Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ bottomProfile_base.symm,
    Path.cast_rfl_rfl] at h
  exact conjPath_eq_of_homotopic h

private theorem bottomComparison_transport :
    PathGroup.conjPath bottomComparisonPath
      (pathClass ((pushed (leftCapArch.trans twistBoxDiameter)).map
        twistBoxStraightBottom.continuous)) =
      pathClass (Circle.expLoop.map (lowerParallelAt 1).continuous) :=
  (congrArg (PathGroup.conjPath bottomComparisonPath)
    (pathClass_eq bottomProfile_loop).symm).trans bottomComparison_natural

private theorem bottomLevelBase_eq : twistBoxStraightBottom twistBoxAnnularBase =
    twistBoxLevel 1 twistBoxAnnularBase := by
  have hbase : ‖(twistBoxAnnularBase : ℂ)‖ = 3 / 4 := by
    rw [← twistBoxIncomingBasing.source, twistBoxIncomingBasing_apply, Set.Icc.coe_zero]
    norm_num [norm_smul, Complex.norm_I]
  have he : twistBoxEndpoint (twistBoxAnnularBase : ℂ) = twistBoxAnnularBase :=
    twistBoxEndpoint_fixes _ (Or.inr hbase.ge)
  apply Subtype.ext
  rw [twistBoxStraightBottom_apply]
  change chart (twistBoxRadial (twistBoxHeight 1) twistBoxAnnularBase, 3 / 4) =
    chart (twistBoxPlane 1 twistBoxAnnularBase, (twistBoxHeight 1 : ℝ))
  rw [twistBoxPlane_bottom, he]
  norm_num [twistBoxHeight]

/-- The actual outside basepoint track through the twist slab (X l.947–950, l.1034–1037). -/
def peripheralBoxTrack : Path capTwistBase (twistBoxStraightBottom twistBoxAnnularBase) :=
  (twistBoxLevelHomotopy.evalAt twistBoxAnnularBase).cast rfl bottomLevelBase_eq

private def topRead : PathGroup ModelPlane twistBoxAnnularBase →*
    PathGroup LinkComplement capTwistBase :=
  PathGroup.map (twistBoxLevel 0) twistBoxAnnularBase

/-- Read a loop in the straight lower slice using the actual outside box track
(X l.947–950, l.1034–1037). -/
def lowerTwistBoxRead : PathGroup ↥((range boxModelPuncture)ᶜ) twistBoxAnnularBase →*
    PathGroup LinkComplement capTwistBase :=
  (PathGroup.conjPath peripheralBoxTrack).toMonoidHom.comp
    (PathGroup.map twistBoxStraightBottom twistBoxAnnularBase)

private theorem read_endpoint (γ δ : Path twistBoxAnnularBase twistBoxAnnularBase)
    (hδ : ∀ t, (δ t : ℂ) = twistBoxEndpoint (γ t : ℂ)) :
    lowerTwistBoxRead (pathClass δ) = topRead (pathClass γ) := by
  have h := (twistBoxLevel_map_trans_evalAt γ).pathCast rfl bottomLevelBase_eq
  rw [Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ bottomLevelBase_eq,
    Path.cast_rfl_rfl] at h
  have he : ((γ.map (twistBoxLevel 1).continuous).cast bottomLevelBase_eq bottomLevelBase_eq) =
      δ.map twistBoxStraightBottom.continuous := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change chart (twistBoxPlane 1 (γ t), (twistBoxHeight 1 : ℝ)) =
      (twistBoxStraightBottom (δ t)).val
    rw [twistBoxStraightBottom_apply, twistBoxPlane_bottom, hδ]
    norm_num [twistBoxHeight]
  rw [he] at h
  rw [lowerTwistBoxRead, topRead, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    PathGroup.map_pathClass, PathGroup.map_pathClass]
  exact conjPath_eq_of_homotopic h

private def whisker (e : Path twistBoxAnnularBase twistBoxInnerAnnularBase)
    (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :
    Path twistBoxAnnularBase twistBoxAnnularBase :=
  (e.trans γ).trans e.symm

private theorem whisker_endpoint (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase)
    (hγ : ∀ t, ‖(γ t : ℂ)‖ ≤ 5 / 8) (t : I) :
    (whisker twistBoxOutgoingBasing γ t : ℂ) =
      twistBoxEndpoint (whisker twistBoxIncomingBasing γ t : ℂ) := by
  simp only [whisker, Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs
  · exact twistBoxOutgoingBasing_apply _
  · exact (twistBoxEndpoint_fixes _ (Or.inl (hγ _))).symm
  · exact twistBoxOutgoingBasing_apply _

/-- Whisker a middle-disk loop to the outside annular base (X l.1034–1035). -/
def withTwistBoxIncomingBasing (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :=
  PathGroup.conjPath twistBoxIncomingBasing (pathClass γ)

private theorem read_twist (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase)
    (hγ : ∀ t, ‖(γ t : ℂ)‖ ≤ 5 / 8) :
    let a := lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop)
    let b := lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxRightDiskLoop)
    topRead (withTwistBoxIncomingBasing γ) =
      (a * b) ^ 2 * lowerTwistBoxRead (withTwistBoxIncomingBasing γ) * ((a * b) ^ 2)⁻¹ := by
  have ht : lowerTwistBoxRead (PathGroup.conjPath twistBoxOutgoingBasing (pathClass γ)) =
      topRead (withTwistBoxIncomingBasing γ) := by
    rw [PathGroup.conjPath_pathClass, withTwistBoxIncomingBasing, PathGroup.conjPath_pathClass]
    exact read_endpoint (whisker twistBoxIncomingBasing γ)
      (whisker twistBoxOutgoingBasing γ) (whisker_endpoint γ hγ)
  calc
    topRead (withTwistBoxIncomingBasing γ) =
        lowerTwistBoxRead (PathGroup.conjPath twistBoxOutgoingBasing (pathClass γ)) :=
      ht.symm
    _ = _ := by
      rw [twistBox_conj_disk_product]
      simp only [map_mul, map_pow, map_inv, withTwistBoxIncomingBasing]

private theorem topRead_left :
    topRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop) = pathClass upperMeridian₂ := by
  rw [topRead, withTwistBoxIncomingBasing, PathGroup.map_conjPath, PathGroup.map_pathClass,
    PathGroup.conjPath_pathClass]
  rfl

private theorem topRead_right :
    topRead (withTwistBoxIncomingBasing twistBoxRightDiskLoop) = pathClass upperMeridian₃ := by
  rw [topRead, withTwistBoxIncomingBasing, PathGroup.map_conjPath, PathGroup.map_pathClass,
    PathGroup.conjPath_pathClass]
  rfl

private theorem topRead_outer : topRead (pathClass (pushed leftCapOuterMeridian)) =
    pathClass upperMeridian₁ := by
  have h : topRead (pathClass (pushed leftCapOuterMeridian)) *
      topRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop) = 1 := by
    rw [← map_mul, pathClass_pushed]
    change topRead (PathGroup.conjPath twistBoxIncomingBasing (pathClass leftCapOuterMeridian) *
      PathGroup.conjPath twistBoxIncomingBasing (pathClass twistBoxLeftDiskLoop)) = 1
    rw [← map_mul, ← leftCapOuterMeridian_product, topRead, PathGroup.map_conjPath,
      PathGroup.map_pathClass, leftCapArch_diameter_null, map_one]
  rw [topRead_left] at h
  exact (mul_eq_one_iff_eq_inv.mp h).trans upperCap_meridian₁.symm

private theorem lowerTwistBoxRead_outer :
    lowerTwistBoxRead (pathClass (pushed leftCapOuterMeridian)) = pathClass upperMeridian₁ := by
  rw [← topRead_outer]
  apply read_endpoint
  intro t
  apply (twistBoxEndpoint_fixes _ (Or.inr ?_)).symm
  exact norm_radialPush_one_of_ge (leftCapOuterMeridian_norm t)

/-- The square of the positive ordered middle-pair product at the first physical
slice, with the common cap basing (X l.1034–1036). -/
def upperTwistWord : PathGroup LinkComplement capTwistBase :=
  ((pathClass upperMeridian₁)⁻¹ * pathClass upperMeridian₃) ^ 2

/-- Both middle meridians in the straight lower slice, based by the same track.
They read as `d⁻¹ u⁻¹ d` and `d⁻¹ v d` (X l.1034–1037). -/
theorem lowerTwistBoxRead_middle :
    lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop) =
      upperTwistWord⁻¹ * (pathClass upperMeridian₁)⁻¹ * upperTwistWord ∧
    lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxRightDiskLoop) =
      upperTwistWord⁻¹ * pathClass upperMeridian₃ * upperTwistWord := by
  let a := lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop)
  let b := lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxRightDiskLoop)
  let l := pathClass upperMeridian₂
  let r := pathClass upperMeridian₃
  have hl : l = (a * b) ^ 2 * a * ((a * b) ^ 2)⁻¹ := by
    exact topRead_left.symm.trans (read_twist _ (fun t ↦ (twistBoxDiskLoops_norm_le t).1))
  have hr : r = (a * b) ^ 2 * b * ((a * b) ^ 2)⁻¹ := by
    exact topRead_right.symm.trans (read_twist _ (fun t ↦ (twistBoxDiskLoops_norm_le t).2))
  have hprod : l * r = a * b := by
    rw [hl, hr]
    simp only [pow_two]
    group
  have hd : upperTwistWord = (a * b) ^ 2 := by
    rw [upperTwistWord, upperCap_meridian₁, inv_inv]
    change (l * r) ^ 2 = _
    rw [hprod]
  have hu : (pathClass upperMeridian₁)⁻¹ = l := by rw [upperCap_meridian₁, inv_inv]
  change a = _ ∧ b = _
  constructor
  · rw [hd, hu, hl]
    simp only [pow_two]
    group
  · rw [hd, show pathClass upperMeridian₃ = r from rfl, hr]
    simp only [pow_two]
    group

/-- The outside basepoint track descends the box, reverses the bottom-slice
comparison, and descends to the crossing-disk parallel (X l.947–958, l.1034–1037). -/
def twistToCrossingParallel : Path capTwistBase crossingParallelBase :=
  (peripheralBoxTrack.trans bottomComparisonPath.symm).trans crossingParallelToBottom.symm

/-- Reading the positive disk parallel in path order gives `u d⁻¹ u⁻¹ d`.
The inverse on `d` comes from reading the fixed bottom basing through the
reverse of the moving annular comparison (X l.947–958, l.1034–1037). -/
theorem crossingParallel_word :
    PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel) =
      pathClass upperMeridian₁ * upperTwistWord⁻¹ *
        (pathClass upperMeridian₁)⁻¹ * upperTwistWord := by
  have h : PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel) =
      lowerTwistBoxRead (pathClass (pushed (leftCapArch.trans twistBoxDiameter))) := by
    unfold twistToCrossingParallel
    simp only [PathGroup.conjPath_trans, PathGroup.conjPath_symm]
    rw [← crossingParallelToBottom_transport, MulEquiv.symm_apply_apply,
      ← bottomComparison_transport, MulEquiv.symm_apply_apply]
    simp only [lowerTwistBoxRead, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      PathGroup.map_pathClass]
  rw [h, pathClass_pushed, leftCapOuterMeridian_product, map_mul, map_mul,
    ← pathClass_pushed, lowerTwistBoxRead_outer]
  change pathClass upperMeridian₁ *
    lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop) = _
  rw [lowerTwistBoxRead_middle.1]
  group

/-- The actual preferred longitude on the attaching torus, with the disk-to-torus
whisker appended to the explicit track, is conjugate to the inverse of the word
in X l.1036. The formula gives the conjugator and the order of all factors for the
positive geometric slope (X l.953–958, l.1009–1027, l.1034–1037). -/
theorem crossingPreferredLoop_cap_word :
    ∃ q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1))),
      PathGroup.conjPath (twistToCrossingParallel.trans q) (pathClass crossingPreferredLoop) =
        upperTwistWord⁻¹ * (pathClass upperMeridian₁ * upperTwistWord *
          (pathClass upperMeridian₁)⁻¹ * upperTwistWord⁻¹)⁻¹ * upperTwistWord := by
  obtain ⟨q, hq⟩ := crossingDiskParallel_preferredLongitude
  refine ⟨q, ?_⟩
  rw [PathGroup.conjPath_trans, conjPath_eq_of_homotopic hq, crossingParallel_word]
  group

end

end ExoticS4.KnotBar.Satellite.FourPlat
