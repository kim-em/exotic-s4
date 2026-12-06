module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import ExoticS4.Lib.Annular.MeridionalCut
public import ExoticS4.Paper.Manifold.AnnularFaceCharts
public import TauCeti.Topology.Homotopy.AmbientIsotopyConj
public import TauCeti.Topology.Homotopy.Isotopy.Prod

/-!
# A supported front placement in the solid torus

For the front collar of F l.749–754 and X l.3201–3209, the affine
compression of the front input in `AnnularFaceCharts` extends to a
boundary-fixed ambient isotopy. Use rays from the point `-1` of the
transverse disk. A small patch around `3i/4` sees precisely the affine
compression, while the boundary and the inputs below height `1/4` stay
fixed. The same transverse motion on both meridional banks descends to
closure (F l.263–266, X l.4406–4408).
-/

public noncomputable section

namespace ExoticS4.AnnularFaceCharts

open Set TauCeti Topology
open scoped unitInterval
open ExoticS4.Annular.MeridionalCut (Disk SolidTorus)

/-- In the upper half plane, the ray through `z` from `-1` has this
horizontal displacement per unit height. The denominator is extended
continuously below the support of the motion. -/
@[expose] def frontRay (z : ℂ) : ℝ := (z.re + 1) / max z.im (1 / 4)

private def rayPoint (u v : ℝ) : ℂ := ⟨u * v - 1, v⟩

/-- The open front input patch contains the original front parallel at `3i/4`.
The ambient comparison agrees with the affine map on an open neighborhood
of every marked foot placed here. -/
@[expose] def FrontPatch (z : ℂ) : Prop :=
  5 / 4 < frontRay z ∧ frontRay z < 7 / 5 ∧ 7 / 10 < z.im ∧ z.im < 4 / 5

private theorem continuous_frontRay : Continuous frontRay :=
  (Complex.continuous_re.add_const 1).div (Complex.continuous_im.max continuous_const)
    (fun _ => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))

/-- The patch is open, so the affine comparison also specifies the normal
map near every marked input point. -/
theorem isOpen_frontPatch : IsOpen {z : ℂ | FrontPatch z} :=
  (isOpen_lt continuous_const continuous_frontRay).inter
    ((isOpen_lt continuous_frontRay continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

/-- The chart contains the front parallel used in the annular placement test. -/
theorem frontPatch_contains_parallel : FrontPatch (front 0 (1 / 4)) := by
  norm_num [FrontPatch, frontRay, front, boundaryHeight]

private def angularWeight (u : ℝ) : ℝ :=
  max 0 (min 1 (min (20 * (u - 6 / 5)) (10 * (3 / 2 - u))))

private def rayHeight (a v : ℝ) : ℝ :=
  min v (max ((1 - a / 2) * v)
    (max (v - a * (7 / 9) * (v - 1 / 4)) (v - a * 4 * (9 / 10 - v))))

private theorem rayHeight_strictMono {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    StrictMono (rayHeight a) := by
  intro x y hxy
  have h₁ : (1 - a / 2) * x < (1 - a / 2) * y :=
    mul_lt_mul_of_pos_left hxy (by linarith [ha.2])
  have h₂ : x - a * (7 / 9) * (x - 1 / 4) < y - a * (7 / 9) * (y - 1 / 4) := by
    nlinarith [mul_pos (show 0 < 1 - a * (7 / 9) by linarith [ha.2]) (sub_pos.mpr hxy)]
  have h₃ : x - a * 4 * (9 / 10 - x) < y - a * 4 * (9 / 10 - y) := by
    nlinarith [mul_pos (show 0 < 1 + a * 4 by linarith [ha.1]) (sub_pos.mpr hxy)]
  exact min_lt_min hxy (max_lt_max h₁ (max_lt_max h₂ h₃))

private theorem angularWeight_mem (u : ℝ) : angularWeight u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem angularWeight_zero {u : ℝ} (h : u ≤ 6 / 5 ∨ 3 / 2 ≤ u) :
    angularWeight u = 0 := by
  rcases h with h | h
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

private theorem angularWeight_one {u : ℝ} (hl : 5 / 4 ≤ u) (hh : u ≤ 7 / 5) :
    angularWeight u = 1 := by
  rw [angularWeight, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by norm_num)]

private theorem rayHeight_fixed {a v : ℝ} (ha : 0 ≤ a)
    (h : v ≤ 1 / 4 ∨ 9 / 10 ≤ v) : rayHeight a v = v := by
  rcases h with h | h
  · exact min_eq_left (((le_sub_self_iff _).2 (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr h))).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact min_eq_left (((le_sub_self_iff _).2 (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr h))).trans ((le_max_right _ _).trans (le_max_right _ _)))

private theorem rayHeight_zero (v : ℝ) : rayHeight 0 v = v := by simp [rayHeight]

private theorem rayHeight_affine {a v : ℝ} (ha : 0 ≤ a)
    (hl : 7 / 10 ≤ v) (hh : v ≤ 4 / 5) : rayHeight a v = (1 - a / 2) * v := by
  have h₀ : 0 ≤ v := by linarith
  have h₁ : v / 2 ≤ (7 / 9) * (v - 1 / 4) := by linarith
  have h₂ : v / 2 ≤ 4 * (9 / 10 - v) := by linarith
  have h₃ : (1 - a / 2) * v ≤ v := by nlinarith [mul_nonneg ha h₀]
  rw [rayHeight, max_eq_left (max_le
    (by nlinarith [mul_le_mul_of_nonneg_left h₁ ha])
    (by nlinarith [mul_le_mul_of_nonneg_left h₂ ha])), min_eq_right h₃]

private theorem continuous_rayHeight : Continuous (fun p : ℝ × ℝ => rayHeight p.1 p.2) := by
  fun_prop [rayHeight]

private theorem frontRay_rayPoint (u v : ℝ) (hv : 1 / 4 ≤ v) :
    frontRay (rayPoint u v) = u := by
  change (u * v - 1 + 1) / max v (1 / 4) = u
  rw [max_eq_left hv, sub_add_cancel, mul_div_cancel_right₀ _ (by linarith)]

private theorem rayPoint_frontRay (z : ℂ) (hz : 1 / 4 ≤ z.im) :
    rayPoint (frontRay z) z.im = z := by
  apply Complex.ext
  · change (z.re + 1) / max z.im (1 / 4) * z.im - 1 = z.re
    rw [max_eq_left hz, div_mul_cancel₀ _ (by linarith), add_sub_cancel_right]
  · rfl

/-- Transverse plane motion. On every participating ray it moves the point
along that ray, with a cutoff in the ray direction and at both ends. -/
def supportedFront (t : ℝ) (z : ℂ) : ℂ :=
  let u := frontRay z
  let v := rayHeight (t * angularWeight u) z.im
  z + (v - z.im) • (⟨u, 1⟩ : ℂ)

private theorem supportedFront_ray (t u v : ℝ) (hv : 1 / 4 ≤ v) :
    supportedFront t (rayPoint u v) = rayPoint u (rayHeight (t * angularWeight u) v) := by
  unfold supportedFront
  rw [frontRay_rayPoint u v hv]
  apply Complex.ext <;>
    simp only [rayPoint, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem continuous_supportedFront :
    Continuous (fun p : ℝ × ℂ => supportedFront p.1 p.2) := by
  unfold supportedFront
  have hu : Continuous (fun p : ℝ × ℂ => frontRay p.2) :=
    continuous_frontRay.comp continuous_snd
  have ha : Continuous (fun p : ℝ × ℂ => p.1 * angularWeight (frontRay p.2)) :=
    continuous_fst.mul ((by fun_prop [angularWeight] : Continuous angularWeight).comp hu)
  have hd := (continuous_rayHeight.comp (ha.prodMk (Complex.continuous_im.comp continuous_snd))).sub
    (Complex.continuous_im.comp continuous_snd)
  exact continuous_snd.add (hd.smul (Complex.equivRealProdCLM.symm.continuous.comp
    (hu.prodMk continuous_const)))

private theorem weight_mul_mem (t : I) (u : ℝ) : (t : ℝ) * angularWeight u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg t.property.1 (angularWeight_mem u).1,
    (mul_le_mul_of_nonneg_right t.property.2 (angularWeight_mem u).1).trans (by
      simpa only [one_mul] using (angularWeight_mem u).2)⟩

/-- The stationary inner and outer inputs stay fixed at every time. -/
theorem supportedFront_fixed_low (t : I) {z : ℂ} (hz : z.im ≤ 1 / 4) :
    supportedFront t z = z := by
  simp [supportedFront, rayHeight_fixed (weight_mul_mem t (frontRay z)).1 (Or.inl hz)]

private theorem supportedFront_fixed_high (t : I) {z : ℂ} (hz : 9 / 10 ≤ z.im) :
    supportedFront t z = z := by
  simp [supportedFront, rayHeight_fixed (weight_mul_mem t (frontRay z)).1 (Or.inr hz)]

private theorem supportedFront_fixed_ray (t : I) {z : ℂ}
    (hz : frontRay z ≤ 6 / 5 ∨ 3 / 2 ≤ frontRay z) : supportedFront t z = z := by
  simp [supportedFront, angularWeight_zero hz, rayHeight_zero]

/-- The restriction to the marked front patch is the original affine
motion, so its ordered normal marking is the positive dilation. -/
theorem supportedFront_eq_frontPlacement (t : I) {z : ℂ} (hz : FrontPatch z) :
    supportedFront t z = frontPlacement t z := by
  have h₀ : 1 / 4 ≤ z.im := by linarith [hz.2.2.1]
  have hu : frontRay z * z.im = z.re + 1 := by
    exact congrArg Complex.re (rayPoint_frontRay z h₀) |> fun h => by
      change frontRay z * z.im - 1 = z.re at h
      linarith
  have hv := rayHeight_affine (a := (t : ℝ)) t.property.1 hz.2.2.1.le hz.2.2.2.le
  apply Complex.ext <;>
    simp only [supportedFront, angularWeight_one hz.1.le hz.2.1.le, mul_one, hv, frontPlacement,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im,
      Complex.one_re, Complex.one_im, smul_eq_mul, mul_zero, sub_zero] <;>
    nlinarith [congrArg (fun x => (t : ℝ) * x) hu]

/-- The marked front placement has the derivative of a positive dilation
at every point of the patch (F l.749–754, 823–826). -/
theorem hasFDerivAt_supportedFront (t : I) {z : ℂ} (hz : FrontPatch z) :
    HasFDerivAt (supportedFront t) ((1 - (t : ℝ) / 2) • ContinuousLinearMap.id ℝ ℂ) z := by
  have ha : HasFDerivAt (frontPlacement t) ((1 - (t : ℝ) / 2) • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (1 - (t : ℝ) / 2)).sub_const
      (((t : ℝ) / 2 : ℝ) • (1 : ℂ))
  apply ha.congr_of_eventuallyEq
  filter_upwards [isOpen_frontPatch.mem_nhds hz] with w hw
  exact supportedFront_eq_frontPlacement t hw

/-- The comparison carries the ordered normal frame without an orientation flip
(F l.823–826). -/
theorem supportedFront_frame_det_pos (t : I) {z : ℂ} (hz : FrontPatch z) :
    0 < LinearMap.det (fderiv ℝ (supportedFront t) z).toLinearMap := by
  rw [(hasFDerivAt_supportedFront t hz).fderiv]
  exact frontPlacement_frame_det_pos t.property.2

private def InSupport (z : ℂ) : Prop :=
  frontRay z ∈ Ioo (6 / 5 : ℝ) (3 / 2) ∧ z.im ∈ Ioo (1 / 4 : ℝ) (9 / 10)

private theorem supportedFront_fixed (t : I) {z : ℂ} (hz : ¬ InSupport z) :
    supportedFront t z = z := by
  by_cases hl : z.im ≤ 1 / 4
  · exact supportedFront_fixed_low t hl
  by_cases hh : 9 / 10 ≤ z.im
  · exact supportedFront_fixed_high t hh
  apply supportedFront_fixed_ray t
  by_contra hr
  exact hz ⟨⟨lt_of_not_ge (fun h => hr (Or.inl h)), lt_of_not_ge (fun h => hr (Or.inr h))⟩,
    ⟨lt_of_not_ge hl, lt_of_not_ge hh⟩⟩

private theorem rayHeight_mem (t : I) (u : ℝ) {v : ℝ} (hv : v ∈ Ioo (1 / 4 : ℝ) (9 / 10)) :
    rayHeight ((t : ℝ) * angularWeight u) v ∈ Ioo (1 / 4 : ℝ) (9 / 10) := by
  have hweight := weight_mul_mem t u
  have hmono := rayHeight_strictMono hweight
  exact ⟨(rayHeight_fixed hweight.1 (Or.inl le_rfl)).symm.trans_lt (hmono hv.1),
    (hmono hv.2).trans_eq (rayHeight_fixed hweight.1 (Or.inr le_rfl))⟩

private theorem supportedFront_support {z : ℂ} (t : I) (hz : InSupport z) :
    InSupport (supportedFront t z) := by
  rw [← rayPoint_frontRay z hz.2.1.le, supportedFront_ray _ _ _ hz.2.1.le]
  have hv := rayHeight_mem t (frontRay z) hz.2
  exact ⟨(frontRay_rayPoint _ _ hv.1.le).symm ▸ hz.1, hv⟩

private theorem norm_rayPoint_lt_one {u v : ℝ} (hu : u ∈ Icc (6 / 5 : ℝ) (3 / 2))
    (hv : v ∈ Icc (1 / 4 : ℝ) (9 / 10)) : ‖rayPoint u v‖ < 1 := by
  have hu₂ := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
  have hbound : (9 / 10) * (u ^ 2 + 1) < 2 * u := by nlinarith [hu.2]
  have hvbound : v * (u ^ 2 + 1) < 2 * u :=
    (mul_le_mul_of_nonneg_right hv.2 (by positivity)).trans_lt hbound
  have hsq : Complex.normSq (rayPoint u v) < 1 := by
    change (u * v - 1) * (u * v - 1) + v * v < 1
    nlinarith only [mul_pos (show 0 < v by linarith [hv.1]) (sub_pos.mpr hvbound)]
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    simpa only [← Complex.normSq_eq_norm_sq, one_pow] using hsq)

private theorem norm_lt_one_of_support {z : ℂ} (hz : InSupport z) : ‖z‖ < 1 :=
  (rayPoint_frontRay z hz.2.1.le) ▸ norm_rayPoint_lt_one
    ⟨hz.1.1.le, hz.1.2.le⟩ ⟨hz.2.1.le, hz.2.2.le⟩

private theorem supportedFront_mem_disk (t : I) (z : Disk) :
    supportedFront t z.val ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hz : InSupport z.val
  · exact mem_closedBall_zero_iff.mpr (norm_lt_one_of_support (supportedFront_support t hz)).le
  · simpa only [supportedFront_fixed t hz] using z.property

private def diskSlice (t : I) (z : Disk) : Disk :=
  ⟨supportedFront t z.val, supportedFront_mem_disk t z⟩

private theorem diskSlice_injective (t : I) : Function.Injective (diskSlice t) := by
  intro z w heq
  have h := congrArg Subtype.val heq
  change supportedFront t z.val = supportedFront t w.val at h
  apply Subtype.ext
  by_cases hz : InSupport z.val
  · have hw : InSupport w.val := by
      by_contra hn
      exact hn (supportedFront_fixed t hn ▸ h ▸ supportedFront_support t hz)
    have ha : ∀ x : Disk, InSupport x.val →
        supportedFront t x.val = rayPoint (frontRay x.val)
          (rayHeight ((t : ℝ) * angularWeight (frontRay x.val)) x.val.im) := by
      intro x hx
      simpa only [rayPoint_frontRay x.val hx.2.1.le] using
        supportedFront_ray (t : ℝ) (frontRay x.val) x.val.im hx.2.1.le
    rw [ha z hz, ha w hw] at h
    have hu := congrArg frontRay h
    rw [frontRay_rayPoint _ _ (rayHeight_mem t _ hz.2).1.le,
      frontRay_rayPoint _ _ (rayHeight_mem t _ hw.2).1.le] at hu
    have hv := congrArg Complex.im h
    change rayHeight ((t : ℝ) * angularWeight (frontRay z.val)) z.val.im =
      rayHeight ((t : ℝ) * angularWeight (frontRay w.val)) w.val.im at hv
    rw [hu] at hv
    have him := (rayHeight_strictMono (weight_mul_mem t (frontRay w.val))).injective hv
    exact (rayPoint_frontRay z.val hz.2.1.le).symm.trans
      ((congrArg₂ rayPoint hu him).trans (rayPoint_frontRay w.val hw.2.1.le))
  · have hw : ¬ InSupport w.val := fun hw =>
      hz ((supportedFront_fixed t hz) ▸ h.symm ▸ supportedFront_support t hw)
    simpa only [supportedFront_fixed t hz, supportedFront_fixed t hw] using h

private theorem diskSlice_surjective (t : I) : Function.Surjective (diskSlice t) := by
  intro w
  by_cases hw : InSupport w.val
  · let u := frontRay w.val
    let a := (t : ℝ) * angularWeight u
    have ha := weight_mul_mem t u
    have hc : Continuous (rayHeight a) :=
      continuous_rayHeight.comp (continuous_const.prodMk continuous_id)
    have him : w.val.im ∈ Icc (rayHeight a (1 / 4)) (rayHeight a (9 / 10)) := by
      rw [rayHeight_fixed ha.1 (Or.inl le_rfl), rayHeight_fixed ha.1 (Or.inr le_rfl)]
      exact ⟨hw.2.1.le, hw.2.2.le⟩
    obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn him
    refine ⟨⟨rayPoint u v, mem_closedBall_zero_iff.mpr
      (norm_rayPoint_lt_one ⟨hw.1.1.le, hw.1.2.le⟩ hv).le⟩, Subtype.ext ?_⟩
    change supportedFront t (rayPoint u v) = w.val
    exact (supportedFront_ray _ _ _ hv.1).trans ((congrArg (rayPoint u) hvw).trans
      (rayPoint_frontRay w.val hw.2.1.le))
  · exact ⟨w, Subtype.ext (supportedFront_fixed t hw)⟩

/-- Boundary-fixed ambient isotopy extending the front motion on the marked
patch of the transverse disk (F l.749–754, X l.3201–3209). -/
def frontDiskIsotopy : AmbientIsotopy Disk where
  toContinuousMap := ⟨fun p => diskSlice p.1 p.2,
    (continuous_supportedFront.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩
  isHomeomorph_total' := by
    rw [isHomeomorph_iff_isEmbedding_surjective]
    have hcontinuous : Continuous (fun p : I × Disk => diskSlice p.1 p.2) :=
      (continuous_supportedFront.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    refine ⟨((continuous_fst.prodMk hcontinuous).isClosedEmbedding ?_).isEmbedding, ?_⟩
    · rintro ⟨t, z⟩ ⟨s, w⟩ h
      obtain rfl := congrArg Prod.fst h
      exact Prod.ext rfl (diskSlice_injective t (congrArg Prod.snd h))
    · rintro ⟨t, w⟩
      obtain ⟨z, hz⟩ := diskSlice_surjective t w
      exact ⟨(t, z), Prod.ext rfl hz⟩
  map_zero_left' z := Subtype.ext (by simp [diskSlice, supportedFront, rayHeight_zero])

/-- The isotopy leaves the outer boundary of the transverse disk fixed. -/
theorem frontDiskIsotopy_boundary (t : I) (z : Disk) (hz : ‖z.val‖ = 1) :
    frontDiskIsotopy.toContinuousMap (t, z) = z :=
  Subtype.ext (supportedFront_fixed t fun h => (norm_lt_one_of_support h).ne hz)

/-- The transverse isotopy fixes both stationary banks in the low region. -/
theorem frontDiskIsotopy_fixed_low (t : I) (z : Disk) (hz : z.val.im ≤ 1 / 4) :
    frontDiskIsotopy.toContinuousMap (t, z) = z :=
  Subtype.ext (supportedFront_fixed_low t hz)

/-- At all times the transverse isotopy acts on the marked front patch by the
specified affine map. The same equality holds in a neighborhood of its feet. -/
theorem frontDiskIsotopy_patch (t : I) (z : Disk) (hz : FrontPatch z.val) :
    (frontDiskIsotopy.toContinuousMap (t, z)).val = frontPlacement t z.val :=
  supportedFront_eq_frontPlacement t hz

private def diskHalfTurn : Disk ≃ₜ Disk where
  toFun z := ⟨-z.val, mem_closedBall_zero_iff.mpr (by
    simpa only [norm_neg] using mem_closedBall_zero_iff.mp z.property)⟩
  invFun z := ⟨-z.val, mem_closedBall_zero_iff.mpr (by
    simpa only [norm_neg] using mem_closedBall_zero_iff.mp z.property)⟩
  left_inv z := Subtype.ext (neg_neg z.val)
  right_inv z := Subtype.ext (neg_neg z.val)
  continuous_toFun := continuous_subtypeVal.neg.subtype_mk _
  continuous_invFun := continuous_subtypeVal.neg.subtype_mk _

/-- The back placement is the same motion seen on the reversed disk
(F l.745–747 and X l.3213–3214). -/
def backDiskIsotopy : AmbientIsotopy Disk := frontDiskIsotopy.conj diskHalfTurn

/-- The reflected bank reads the affine motion in its reversed normal chart. -/
theorem backDiskIsotopy_patch (t : I) (z : Disk) (hz : FrontPatch (-z.val)) :
    (backDiskIsotopy.toContinuousMap (t, z)).val = -frontPlacement t (-z.val) := by
  rw [backDiskIsotopy, AmbientIsotopy.conj_apply]
  exact congrArg Neg.neg (frontDiskIsotopy_patch t (diskHalfTurn.symm z) hz)

/-- The front motion acts uniformly in the longitude of the solid torus. -/
def frontSolidTorusIsotopy : AmbientIsotopy SolidTorus :=
  (AmbientIsotopy.refl Circle).prodCongr frontDiskIsotopy

/-- Both meridional banks carry the same transverse front motion. -/
def frontCutIsotopy : AmbientIsotopy (I × Disk) :=
  (AmbientIsotopy.refl I).prodCongr frontDiskIsotopy

open ExoticS4.Annular.MeridionalCut (close)

/-- The actual ambient motion descends through the two meridional banks
(F l.263–266, X l.4406–4408). -/
theorem frontIsotopy_close (t : I) (p : I × Disk) :
    close (frontCutIsotopy.toContinuousMap (t, p)) =
      frontSolidTorusIsotopy.toContinuousMap (t, close p) := by
  simp only [frontCutIsotopy, frontSolidTorusIsotopy, AmbientIsotopy.prodCongr_apply,
    AmbientIsotopy.refl_apply, ExoticS4.Annular.MeridionalCut.close, ContinuousMap.coe_mk]

/-- The comparison carries the whole cut support, hence the same marked
placement can be used on the two banks (F l.749–754, X l.4406–4408). -/
theorem frontIsotopy_cut_support (t : I) (L : Set SolidTorus) :
    close ⁻¹' ((fun p => frontSolidTorusIsotopy.toContinuousMap (t, p)) '' L) =
      (fun p => frontCutIsotopy.toContinuousMap (t, p)) '' (close ⁻¹' L) := by
  simpa only [frontCutIsotopy, frontSolidTorusIsotopy, AmbientIsotopy.prodCongr_apply,
    AmbientIsotopy.refl_apply, Prod.map, id_eq] using
    ExoticS4.Annular.MeridionalCut.preimage_close_placement
      (fun z => frontDiskIsotopy.toContinuousMap (t, z)) L

/-- Front transport of a meridional reading retains the signs of all its
bank traversals (X l.1752–1765 and 4406–4408). -/
theorem frontIsotopy_signedCrossing (t : I) {x y : Disk}
    (w : ExoticS4.Annular.MeridionalCut.ArcWalk Disk x y) :
    (w.place (frontDiskIsotopy.toContinuousMap.comp
      ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩)).signedCrossing =
      w.signedCrossing := w.signedCrossing_place _

end ExoticS4.AnnularFaceCharts
