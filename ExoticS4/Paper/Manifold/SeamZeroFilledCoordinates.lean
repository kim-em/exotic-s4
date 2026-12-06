/-
Normal coordinates extending seam 0 over its filled leg.
-/
module

public import ExoticS4.Paper.Manifold.SeamZeroSlots

/-!
# Filled normal coordinate on seam 0

Use an annulus variable `d` and the lifted base coordinate `s`. Away from
`s=1` use `f-1 = ρ(s)d` on the positive sheet near C, where
`ρ(s)=(s-1)²/(1+100‖s-1‖²)`. The old invariant coordinate is then
`a=(1+ρ(s)d)²-1` on both sheets. At the filled leg the gluing coordinate
is `β=d/((s+1)²(1+100‖s-1‖²))`. It remains nonzero when `s=1`.
This realizes the degree-one base filling of X l.514–519 with the actual
annular restriction of `fillBlock`.
-/

public section

open Set Topology
open scoped ContDiff

namespace ExoticS4.KnotBar

/-- A constant annulus for the extended normal variable. -/
@[expose] def seamZeroAnnulus : TopologicalSpace.Opens ℂ :=
  ⟨{d | 3 < ‖d‖ ∧ ‖d‖ < 5},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- The positive real factor that shrinks the normal radius uniformly in `s`. -/
@[expose] noncomputable def seamZeroScale (s : ℂ) : ℂ := (1 + 100 * Complex.normSq (s - 1) : ℝ)

/-- The normal radius factor with its two turns at the filled leg (X l.514–519). -/
@[expose] noncomputable def seamZeroRadius (s : ℂ) : ℂ := (s - 1) ^ 2 / seamZeroScale s

/-- The factor relating the new coordinate to the existing corner coordinate `β`. -/
@[expose] noncomputable def seamZeroCornerScale (s : ℂ) : ℂ := (s + 1) ^ 2 * seamZeroScale s

/-- The original normal coordinate `a` in terms of the extended coordinates `(d,s)`. -/
@[expose] noncomputable def seamZeroOldCoordinates (q : ℂ × ℂ) : ℂ × ℂ :=
  ((1 + seamZeroRadius q.2 * q.1) ^ 2 - 1, q.2)

/-- The new coordinates expressed in the q-corner chart across `α=0`. -/
@[expose] noncomputable def seamZeroFillParameters (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2 * seamZeroCornerScale (Complex.sqrt (1 + p.1)), Complex.sqrt (1 + p.1))

/-- Recover the existing `(α,β)` corner chart in the extended coordinates. -/
@[expose] noncomputable def seamZeroFillCoordinates (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.2 ^ 2 - 1, q.1 / seamZeroCornerScale q.2)

private theorem scale_pos (s : ℂ) : 0 < 1 + 100 * Complex.normSq (s - 1) := by
  linarith [Complex.normSq_nonneg (s - 1)]

/-- The radial factor is smooth and positive at every lifted base point. -/
theorem contDiff_seamZeroScale : ContDiff ℝ ∞ seamZeroScale := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    rw [show (fun z : ℂ ↦ Complex.normSq z) =
      fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 from funext (fun z ↦ by simp [Complex.normSq_apply, sq])]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (contDiff_const.mul (hn.comp (contDiff_id.sub contDiff_const))))

/-- The positive shrink factor stays nonzero in complex coordinates. -/
theorem seamZeroScale_ne_zero (s : ℂ) : seamZeroScale s ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (scale_pos s).ne'

private theorem norm_scale (s : ℂ) : ‖seamZeroScale s‖ = 1 + 100 * ‖s - 1‖ ^ 2 := by
  rw [seamZeroScale, Complex.norm_real, Real.norm_of_nonneg (scale_pos s).le,
    Complex.normSq_eq_norm_sq]

/-- The radius vanishes precisely on the sheet whose leg was filled. -/
theorem seamZeroRadius_ne_zero {s : ℂ} (hs : s ≠ 1) : seamZeroRadius s ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hs)) (seamZeroScale_ne_zero s)

/-- The bounded radial factor keeps the new normal disk in the puncture charts. -/
theorem norm_seamZeroRadius_lt (s : ℂ) : ‖seamZeroRadius s‖ < 1 / 100 := by
  rw [seamZeroRadius, norm_div, norm_pow, norm_scale, div_lt_iff₀ (by positivity)]
  linarith [sq_nonneg ‖s - 1‖]

/-- In the chosen annulus the recovered point is uniformly close to its puncture. -/
theorem seamZero_small_normal {d s : ℂ} (hd : d ∈ seamZeroAnnulus) :
    ‖seamZeroRadius s * d‖ < 1 / 20 := by
  rw [norm_mul]
  calc
    ‖seamZeroRadius s‖ * ‖d‖ < (1 / 100 : ℝ) * 5 :=
      mul_lt_mul'' (norm_seamZeroRadius_lt s) hd.2 (norm_nonneg _) (norm_nonneg _)
    _ = 1 / 20 := by norm_num

private theorem old_normal_bound {u : ℂ} (hu : ‖u‖ < 1 / 20) :
    ‖(1 + u) ^ 2 - 1‖ < 1 / 4 := by
  rw [show (1 + u) ^ 2 - 1 = u * (2 + u) by ring, norm_mul]
  calc
    ‖u‖ * ‖2 + u‖ ≤ ‖u‖ * (2 + ‖u‖) := by gcongr; simpa using norm_add_le (2 : ℂ) u
    _ < 1 / 4 := by nlinarith [norm_nonneg u, mul_nonneg (norm_nonneg u) (sub_nonneg.mpr hu.le)]

/-- The old seam chart contains the entire normalized annulus off the filled base leg. -/
theorem seamZeroOld_mem_disk {q : ℂ × ℂ} (hd : q.1 ∈ seamZeroAnnulus) (hs : q.2 ≠ 1) :
    (seamZeroOldCoordinates q).1 ∈ exchangedDisk := by
  have h := seamZero_small_normal (s := q.2) hd
  have hd' : q.1 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 3).trans hd.1)
  have htwo : 2 + seamZeroRadius q.2 * q.1 ≠ 0 := by
    intro hz
    rw [show seamZeroRadius q.2 * q.1 = -2 by linear_combination hz, norm_neg] at h
    norm_num at h
  refine ⟨?_, by simpa [seamZeroOldCoordinates, sub_zero] using old_normal_bound h⟩
  change 0 < ‖(1 + seamZeroRadius q.2 * q.1) ^ 2 - 1 - 0‖
  rw [sub_zero, show (1 + seamZeroRadius q.2 * q.1) ^ 2 - 1 =
    (seamZeroRadius q.2 * q.1) * (2 + seamZeroRadius q.2 * q.1) by ring]
  exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (seamZeroRadius_ne_zero hs) hd') htwo)

private theorem pos_re_of_small {u : ℂ} (hu : ‖u‖ < 1 / 20) : 0 < (1 + u).re := by
  rw [Complex.add_re, Complex.one_re]
  linarith [neg_le_abs u.re, Complex.abs_re_le_norm u]

/-- The root needed on the q sheet is in the positive half-plane. -/
theorem seamZeroOld_sqrt {q : ℂ × ℂ} (hd : q.1 ∈ seamZeroAnnulus) :
    Complex.sqrt (1 + (seamZeroOldCoordinates q).1) = 1 + seamZeroRadius q.2 * q.1 := by
  change Complex.sqrt (1 + ((1 + seamZeroRadius q.2 * q.1) ^ 2 - 1)) = _
  rw [show 1 + ((1 + seamZeroRadius q.2 * q.1) ^ 2 - 1) =
    (1 + seamZeroRadius q.2 * q.1) ^ 2 by ring]
  exact slit_sqrt_sq_of_re_pos (pos_re_of_small (seamZero_small_normal hd))

/-- Smoothness of the chosen radius scale as a function of the lifted base variable. -/
theorem contDiff_seamZeroRadius : ContDiff ℝ ∞ seamZeroRadius := by
  change ContDiff ℝ ∞ (fun s : ℂ ↦ (s - 1) ^ 2 / seamZeroScale s)
  have hs : ContDiff ℝ ∞ (fun s : ℂ ↦ s - 1) := contDiff_id.sub contDiff_const
  rw [show (fun s : ℂ ↦ (s - 1) ^ 2 / seamZeroScale s) =
    fun s : ℂ ↦ (s - 1) ^ 2 * (seamZeroScale s)⁻¹ from funext (fun _ ↦ div_eq_mul_inv _ _)]
  exact (hs.pow 2).mul (contDiff_seamZeroScale.inv seamZeroScale_ne_zero)

/-- Smoothness of the old coordinates, including the formal value at `s=1`. -/
theorem contDiff_seamZeroOldCoordinates : ContDiff ℝ ∞ seamZeroOldCoordinates :=
  ((contDiff_const.add ((contDiff_seamZeroRadius.comp contDiff_snd).mul contDiff_fst)).pow 2
    |>.sub contDiff_const).prodMk contDiff_snd

/-- Smooth change from the annulus variable to the fill-block framing. -/
theorem contDiff_seamZeroCornerScale : ContDiff ℝ ∞ seamZeroCornerScale :=
  ((contDiff_id.add contDiff_const).pow 2).mul contDiff_seamZeroScale

/-- Read the new normal annulus parameter in the portion of seam 0 off the filling. -/
noncomputable def seamZeroUnfilledParameters (p : ℂ × ℂ) : ℂ × ℂ :=
  ((Complex.sqrt (1 + p.1) - 1) / seamZeroRadius p.2, p.2)

private def zeroOldSource : Set (ℂ × ℂ) := {p | p.1 ∈ exchangedDisk ∧ p.2 ≠ 1}

private theorem isOpen_zeroOldSource : IsOpen zeroOldSource :=
  (exchangedDisk.isOpen.preimage continuous_fst).inter
    (isOpen_ne_fun continuous_snd continuous_const)

private theorem zeroUnfilled_smooth : ContDiffOn ℝ ∞ seamZeroUnfilledParameters zeroOldSource := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ Complex.sqrt (1 + p.1)) zeroOldSource :=
    (show ContDiffOn ℝ ∞ Complex.sqrt Complex.slitPlane from
      fun _ h ↦ (contDiffAt_halfTurnRoot h).contDiffWithinAt).comp
        (contDiff_const.add contDiff_fst).contDiffOn (fun p hp ↦
          Complex.mem_slitPlane_of_norm_lt_one <| lt_trans
            (by simpa [exchangedDisk, baseEndAnnulus] using hp.1.2) (by norm_num : (1 / 4 : ℝ) < 1))
  have hr : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ seamZeroRadius p.2) zeroOldSource :=
    (contDiff_seamZeroRadius.comp contDiff_snd).contDiffOn
  change ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦
    ((Complex.sqrt (1 + p.1) - 1) / seamZeroRadius p.2, p.2)) _
  simpa only [div_eq_mul_inv, Function.comp_apply, Pi.inv_apply] using
    ((hs.sub contDiff_const.contDiffOn).mul (hr.inv (fun _ hp ↦ seamZeroRadius_ne_zero hp.2)))
      |>.prodMk contDiff_snd.contDiffOn

private theorem zeroUnfilled_left (p : ℂ × ℂ) (hp : p ∈ zeroOldSource) :
    seamZeroOldCoordinates (seamZeroUnfilledParameters p) = p := by
  have h : seamZeroRadius p.2 * ((Complex.sqrt (1 + p.1) - 1) / seamZeroRadius p.2) =
      Complex.sqrt (1 + p.1) - 1 := mul_div_cancel₀ _ (seamZeroRadius_ne_zero hp.2)
  simp [seamZeroOldCoordinates, seamZeroUnfilledParameters, h]

private theorem zeroUnfilled_right (q : ℂ × ℂ) (hd : q.1 ∈ seamZeroAnnulus)
    (hs : q.2 ≠ 1) : seamZeroUnfilledParameters (seamZeroOldCoordinates q) = q := by
  have h : seamZeroRadius (seamZeroOldCoordinates q).2 = seamZeroRadius q.2 := rfl
  unfold seamZeroUnfilledParameters
  rw [seamZeroOld_sqrt hd, h]
  simp [seamZeroOldCoordinates, seamZeroRadius_ne_zero hs]

/-- The extended normal coordinate, on the part of the collar in the unfilled bundle. -/
noncomputable def seamZeroUnfilledChange : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := seamZeroUnfilledParameters
  invFun := seamZeroOldCoordinates
  source := zeroOldSource ∩ {p | (seamZeroUnfilledParameters p).1 ∈ seamZeroAnnulus}
  target := {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 1}
  map_source' _ hp := ⟨hp.2, hp.1.2⟩
  map_target' q hq := ⟨⟨seamZeroOld_mem_disk hq.1 hq.2, hq.2⟩, by
    rw [mem_ofPred_eq, zeroUnfilled_right q hq.1 hq.2]
    exact hq.1⟩
  left_inv' p hp := zeroUnfilled_left p hp.1
  right_inv' q hq := zeroUnfilled_right q hq.1 hq.2
  open_source := zeroUnfilled_smooth.continuousOn.isOpen_inter_preimage isOpen_zeroOldSource
    (seamZeroAnnulus.isOpen.preimage continuous_fst)
  open_target := (seamZeroAnnulus.isOpen.preimage continuous_fst).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  continuousOn_toFun := zeroUnfilled_smooth.continuousOn.mono inter_subset_left
  continuousOn_invFun := contDiff_seamZeroOldCoordinates.continuous.continuousOn

/-- Both directions of the unfilled change of normal coordinate are smooth. -/
theorem seamZeroUnfilledChange_smooth :
    ContDiffOn ℝ ∞ seamZeroUnfilledChange seamZeroUnfilledChange.source ∧
    ContDiffOn ℝ ∞ seamZeroUnfilledChange.symm seamZeroUnfilledChange.target :=
  ⟨zeroUnfilled_smooth.mono inter_subset_left, contDiff_seamZeroOldCoordinates.contDiffOn⟩

/-- Exact range of the part of the extended normal chart away from the filled base leg. -/
theorem seamZeroUnfilledChange_target : seamZeroUnfilledChange.target =
    {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ≠ 1} := by rw [seamZeroUnfilledChange]

/-- Inverse coordinate formula for the unfilled change. -/
theorem seamZeroUnfilledChange_symm_apply (q : ℂ × ℂ) :
    seamZeroUnfilledChange.symm q = seamZeroOldCoordinates q := by
  rw [seamZeroUnfilledChange]
  rfl

/-- A lifted base neighborhood of the filled leg, small enough to use the existing fill block. -/
@[expose] noncomputable def seamZeroFillBase : TopologicalSpace.Opens ℂ :=
  ⟨{s | 0 < s.re ∧ ‖s ^ 2 - 1‖ < 1 / 4 ∧
      5 / 2 < ‖seamZeroCornerScale s‖ ∧ ‖seamZeroCornerScale s‖ < 6},
    by
      have hn : Continuous (fun s : ℂ ↦ ‖s ^ 2 - 1‖) :=
        ((continuous_id.pow 2).sub continuous_const).norm
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt hn continuous_const).inter
          ((isOpen_lt continuous_const contDiff_seamZeroCornerScale.continuous.norm).inter
            (isOpen_lt contDiff_seamZeroCornerScale.continuous.norm continuous_const)))⟩

/-- The corner scale stays nonzero on its chosen lifted base neighborhood. -/
theorem seamZeroCornerScale_ne_zero {s : ℂ} (hs : s ∈ seamZeroFillBase) :
    seamZeroCornerScale s ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 5 / 2).trans hs.2.2.1)

/-- The filled base actually contains the new point `s=1`. -/
theorem one_mem_seamZeroFillBase : (1 : ℂ) ∈ seamZeroFillBase := by
  norm_num [seamZeroFillBase, seamZeroCornerScale, seamZeroScale]

private theorem fill_base_slit {p : ℂ × ℂ} (hp : p ∈ fillSet) : 1 + p.1 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (hp.1.trans (by norm_num))

private theorem fillParameters_smooth : ContDiffOn ℝ ∞ seamZeroFillParameters fillSet := by
  have hsqrt : ContDiffOn ℝ ∞ Complex.sqrt Complex.slitPlane :=
    fun _ h ↦ (contDiffAt_halfTurnRoot h).contDiffWithinAt
  have hs : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ Complex.sqrt (1 + p.1)) fillSet :=
    hsqrt.comp (contDiff_const.add contDiff_fst).contDiffOn (fun _ hp ↦ fill_base_slit hp)
  exact (contDiff_snd.contDiffOn.mul (contDiff_seamZeroCornerScale.comp_contDiffOn hs)).prodMk hs

private def zeroFillTarget : Set (ℂ × ℂ) := {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ∈ seamZeroFillBase}

private theorem isOpen_zeroFillTarget : IsOpen zeroFillTarget :=
  (seamZeroAnnulus.isOpen.preimage continuous_fst).inter
    (seamZeroFillBase.isOpen.preimage continuous_snd)

private theorem fillCoordinates_smooth : ContDiffOn ℝ ∞ seamZeroFillCoordinates zeroFillTarget := by
  have hd : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ seamZeroCornerScale q.2) zeroFillTarget :=
    (contDiff_seamZeroCornerScale.comp contDiff_snd).contDiffOn
  change ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ (q.2 ^ 2 - 1, q.1 / seamZeroCornerScale q.2)) _
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    ((contDiff_snd.pow 2).sub contDiff_const).contDiffOn.prodMk
      (contDiff_fst.contDiffOn.mul (hd.inv (fun _ hq ↦ seamZeroCornerScale_ne_zero hq.2)))

private theorem fillCoordinates_mem {q : ℂ × ℂ} (hq : q ∈ zeroFillTarget) :
    seamZeroFillCoordinates q ∈ fillSet := by
  have h : 0 < ‖seamZeroCornerScale q.2‖ := norm_pos_iff.mpr (seamZeroCornerScale_ne_zero hq.2)
  refine ⟨hq.2.2.1, ?_, ?_⟩
  · change 1 / 2 < ‖q.1 / seamZeroCornerScale q.2‖
    rw [norm_div, lt_div_iff₀ h]
    linarith [hq.2.2.2.2, hq.1.1]
  · change ‖q.1 / seamZeroCornerScale q.2‖ < 2
    rw [norm_div, div_lt_iff₀ h]
    linarith [hq.2.2.2.1, hq.1.2]

private theorem fillChart_right (q : ℂ × ℂ) (hq : q ∈ zeroFillTarget) :
    seamZeroFillParameters (seamZeroFillCoordinates q) = q := by
  have h : Complex.sqrt (1 + (q.2 ^ 2 - 1)) = q.2 := by
    rw [show 1 + (q.2 ^ 2 - 1) = q.2 ^ 2 by ring, slit_sqrt_sq_of_re_pos hq.2.1]
  simp only [seamZeroFillParameters, seamZeroFillCoordinates, h,
    div_mul_cancel₀ _ (seamZeroCornerScale_ne_zero hq.2)]

private theorem fillChart_left (p : ℂ × ℂ) (hp : seamZeroFillParameters p ∈ zeroFillTarget) :
    seamZeroFillCoordinates (seamZeroFillParameters p) = p := by
  have h := seamZeroCornerScale_ne_zero hp.2
  simp [seamZeroFillParameters] at h
  simp [seamZeroFillCoordinates, seamZeroFillParameters, h]

/-- A chart in the actual filling coordinates, including the added core. -/
noncomputable def seamZeroFillChange : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := seamZeroFillParameters
  invFun := seamZeroFillCoordinates
  source := fillSet ∩ seamZeroFillParameters ⁻¹' zeroFillTarget
  target := zeroFillTarget
  map_source' _ hp := hp.2
  map_target' q hq := ⟨fillCoordinates_mem hq, by
    rw [mem_preimage, fillChart_right q hq]
    exact hq⟩
  left_inv' p hp := fillChart_left p hp.2
  right_inv' := fillChart_right
  open_source := fillParameters_smooth.continuousOn.isOpen_inter_preimage isOpen_fillSet
    isOpen_zeroFillTarget
  open_target := isOpen_zeroFillTarget
  continuousOn_toFun := fillParameters_smooth.continuousOn.mono inter_subset_left
  continuousOn_invFun := fillCoordinates_smooth.continuousOn

/-- The portion of the extended seam in the fill block is smooth at `α=0`. -/
theorem seamZeroFillChange_smooth :
    ContDiffOn ℝ ∞ seamZeroFillChange seamZeroFillChange.source ∧
    ContDiffOn ℝ ∞ seamZeroFillChange.symm seamZeroFillChange.target :=
  ⟨fillParameters_smooth.mono inter_subset_left, fillCoordinates_smooth⟩

/-- The lifted range of the chart in the filling piece. -/
theorem seamZeroFillChange_target : seamZeroFillChange.target =
    {q | q.1 ∈ seamZeroAnnulus ∧ q.2 ∈ seamZeroFillBase} := by
  simp [seamZeroFillChange, zeroFillTarget]

/-- The raw fill chart lies entirely in the actual fill block. -/
theorem seamZeroFillChange_subset : seamZeroFillChange.source ⊆ fillBlock := by
  rw [seamZeroFillChange]
  exact inter_subset_left

/-- Forward coordinate formula at the filled leg. -/
theorem seamZeroFillChange_apply (p : ℂ × ℂ) :
    seamZeroFillChange p = seamZeroFillParameters p := by
  rw [seamZeroFillChange]
  rfl

/-- Inverse coordinate formula at the filled leg. -/
theorem seamZeroFillChange_symm_apply (q : ℂ × ℂ) :
    seamZeroFillChange.symm q = seamZeroFillCoordinates q := by
  rw [seamZeroFillChange]
  rfl

end ExoticS4.KnotBar
