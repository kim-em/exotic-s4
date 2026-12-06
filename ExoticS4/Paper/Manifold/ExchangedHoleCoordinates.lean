/-
Smooth slit coordinates for the two exchanged fiber holes.
-/
module

public import ExoticS4.Paper.Manifold.SeamSix

/-!
# Coordinates over the double cover of the base

Near the two exchanged holes, let `a = f² - 1` and let `s = f r(w) / √(1+a)`,
where `r(w)` is the smooth root of the base coordinate in the slit block.
The second coordinate retains the sheet, with `s² = w`. The first coordinate
is positive on each puncture meridian (X l.500–504).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- The punctured disk in the normal coordinate of the exchanged pair (X l.500–504). -/
@[expose] def exchangedDisk : TopologicalSpace.Opens ℂ := baseEndAnnulus 0

private theorem exchangedDisk_slit {a : ℂ} (ha : a ∈ exchangedDisk) :
    1 + a ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one <|
    lt_trans (by simpa [exchangedDisk, baseEndAnnulus] using ha.2)
      (by norm_num : (1 / 4 : ℝ) < 1)

private theorem exchangedDisk_root_ne {a : ℂ} (ha : a ∈ exchangedDisk) :
    Complex.sqrt (1 + a) ≠ 0 :=
  halfTurnRoot_ne_zero (Complex.slitPlane_ne_zero (exchangedDisk_slit ha))

/-- The local double-cover coordinates of X l.500–504. -/
@[expose] noncomputable def exchangedCoordinates (root : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ 2 - 1, p.1 * root p.2 / Complex.sqrt (1 + (p.1 ^ 2 - 1)))

/-- Recover the fiber in the corresponding slit (X l.500–504). -/
@[expose] noncomputable def exchangedCoordinatesInv (root : ℂ → ℂ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.2 / root (q.2 ^ 2) * Complex.sqrt (1 + q.1), q.2 ^ 2)

/-- Squaring the new base coordinate gives the original base coordinate. -/
theorem exchangedCoordinates_base_sq (root : ℂ → ℂ) (p : ℂ × ℂ)
    (ha : p.1 ^ 2 - 1 ∈ exchangedDisk) (hr : root p.2 ^ 2 = p.2) :
    (exchangedCoordinates root p).2 ^ 2 = p.2 := by
  simp only [exchangedCoordinates, div_pow, mul_pow, halfTurnRoot_sq, hr]
  rw [show 1 + (p.1 ^ 2 - 1) = p.1 ^ 2 by ring]
  exact mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero (by simpa using exchangedDisk_slit ha))

/-- Squaring the recovered fiber gives `1+a` in the normal coordinate. -/
theorem exchangedCoordinatesInv_fiber_sq (root : ℂ → ℂ) (q : ℂ × ℂ)
    (hs : q.2 ^ 2 ≠ 0) (hr : root (q.2 ^ 2) ^ 2 = q.2 ^ 2) :
    (exchangedCoordinatesInv root q).1 ^ 2 = 1 + q.1 := by
  simp [exchangedCoordinatesInv, div_pow, mul_pow, halfTurnRoot_sq, hr, hs]

/-- The two punctures mapped to zero are deleted, and the remaining disk avoids `y`. -/
theorem exchangedFiber_notMem {f : ℂ} (h : f ^ 2 - 1 ∈ exchangedDisk) : f ∉ punctures := by
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rintro (rfl | rfl | rfl) <;> norm_num [exchangedDisk, baseEndAnnulus] at h

variable (V : TopologicalSpace.Opens ℂ) (root : ℂ → ℂ)

private def exchangedSource : Set (ℂ × ℂ) :=
  {p | p.1 ^ 2 - 1 ∈ exchangedDisk ∧ p.2 ∈ V}

private def exchangedTarget : Set (ℂ × ℂ) :=
  {q | q.1 ∈ exchangedDisk ∧ q.2 ^ 2 ∈ V}

variable (hne : ∀ w ∈ V, w ≠ (0 : ℂ)) (hsq : ∀ w ∈ V, root w ^ 2 = w)
  (hroot : ContDiffOn ℝ ∞ root V)

include hne hsq in
private theorem exchanged_root_ne (w : ℂ) (hw : w ∈ V) : root w ≠ 0 :=
  fun h ↦ hne w hw ((hsq w hw).symm.trans (by simp [h]))

include hroot in
private theorem contDiffOn_exchangedCoordinates :
    ContDiffOn ℝ ∞ (exchangedCoordinates root) (exchangedSource V) :=
  let ha : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 ^ 2 - 1) :=
    (contDiff_fst.pow 2).sub contDiff_const
  let hb : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ 1 + (p.1 ^ 2 - 1)) (exchangedSource V) :=
    (contDiff_const.add ha).contDiffOn
  let hsqrt : ContDiffOn ℝ ∞ Complex.sqrt Complex.slitPlane :=
    fun _ hw ↦ (contDiffAt_halfTurnRoot hw).contDiffWithinAt
  let hr : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ root p.2) (exchangedSource V) :=
    hroot.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  let hf : ContDiffOn ℝ ∞ Prod.fst (exchangedSource V) := contDiff_fst.contDiffOn
  by
    change ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦
      (p.1 ^ 2 - 1, p.1 * root p.2 / Complex.sqrt (1 + (p.1 ^ 2 - 1)))) _
    simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_apply] using
      ha.contDiffOn.prodMk ((hf.mul hr).mul
        ((hsqrt.comp hb (fun _ hp ↦ exchangedDisk_slit hp.1)).inv
          (fun _ hp ↦ exchangedDisk_root_ne hp.1)))

include hne hsq hroot in
private theorem contDiffOn_exchangedCoordinatesInv :
    ContDiffOn ℝ ∞ (exchangedCoordinatesInv root) (exchangedTarget V) :=
  let hs : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ q.2 ^ 2) (exchangedTarget V) :=
    (contDiff_snd.pow 2).contDiffOn
  let ha : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ 1 + q.1) (exchangedTarget V) :=
    (contDiff_const.add contDiff_fst).contDiffOn
  let hsqrt : ContDiffOn ℝ ∞ Complex.sqrt Complex.slitPlane :=
    fun _ hw ↦ (contDiffAt_halfTurnRoot hw).contDiffWithinAt
  let hb : ContDiffOn ℝ ∞ Prod.snd (exchangedTarget V) := contDiff_snd.contDiffOn
  by
    change ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦
      (q.2 / root (q.2 ^ 2) * Complex.sqrt (1 + q.1), q.2 ^ 2)) _
    simpa only [div_eq_mul_inv, Pi.inv_apply, Function.comp_apply] using
      ((hb.mul ((hroot.comp hs (fun _ hp ↦ hp.2)).inv
        (fun q hq ↦ exchanged_root_ne V root hne hsq (q.2 ^ 2) hq.2))).mul
          (hsqrt.comp ha (fun _ hq ↦ exchangedDisk_slit hq.1))).prodMk hs

include hne hsq in
private theorem exchanged_left_inv (p : ℂ × ℂ) (hp : p ∈ exchangedSource V) :
    exchangedCoordinatesInv root (exchangedCoordinates root p) = p :=
  let hb := exchangedCoordinates_base_sq root p hp.1 (hsq p.2 hp.2)
  let hr := exchanged_root_ne V root hne hsq p.2 hp.2
  let hf := exchangedDisk_root_ne hp.1
  Prod.ext (by
    change (p.1 * root p.2 / Complex.sqrt (1 + (p.1 ^ 2 - 1))) /
      root ((exchangedCoordinates root p).2 ^ 2) * Complex.sqrt (1 + (p.1 ^ 2 - 1)) = p.1
    rw [hb]
    field_simp) hb

include hne hsq in
private theorem exchanged_right_inv (q : ℂ × ℂ) (hq : q ∈ exchangedTarget V) :
    exchangedCoordinates root (exchangedCoordinatesInv root q) = q :=
  let hf := exchangedCoordinatesInv_fiber_sq root q (hne (q.2 ^ 2) hq.2) (hsq (q.2 ^ 2) hq.2)
  let ha : (exchangedCoordinatesInv root q).1 ^ 2 - 1 = q.1 := by rw [hf]; ring
  let hr := exchanged_root_ne V root hne hsq (q.2 ^ 2) hq.2
  Prod.ext ha (by
    change (q.2 / root (q.2 ^ 2) * Complex.sqrt (1 + q.1)) * root (q.2 ^ 2) /
      Complex.sqrt (1 + ((exchangedCoordinatesInv root q).1 ^ 2 - 1)) = q.2
    rw [ha]
    field_simp [exchangedDisk_root_ne hq.1])

/-- The double-cover coordinates give an open partial homeomorphism on any slit with
smooth square root, in the orientation of X l.500–504. -/
noncomputable def exchangedChart : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := exchangedCoordinates root
  invFun := exchangedCoordinatesInv root
  source := exchangedSource V
  target := exchangedTarget V
  map_source' p hp := ⟨hp.1, exchangedCoordinates_base_sq root p hp.1 (hsq p.2 hp.2) ▸ hp.2⟩
  map_target' q hq := ⟨by
    rw [exchangedCoordinatesInv_fiber_sq root q (hne _ hq.2) (hsq _ hq.2)]
    simpa only [add_sub_cancel_left] using hq.1, hq.2⟩
  left_inv' := exchanged_left_inv V root hne hsq
  right_inv' := exchanged_right_inv V root hne hsq
  open_source := (exchangedDisk.isOpen.preimage ((continuous_fst.pow 2).sub continuous_const)).inter
    (V.isOpen.preimage continuous_snd)
  open_target := (exchangedDisk.isOpen.preimage continuous_fst).inter
    (V.isOpen.preimage (continuous_snd.pow 2))
  continuousOn_toFun := (contDiffOn_exchangedCoordinates V root hroot).continuousOn
  continuousOn_invFun := (contDiffOn_exchangedCoordinatesInv V root hne hsq hroot).continuousOn

/-- The source of the slit chart uses the projected slit coordinate (X l.500–504). -/
theorem exchangedChart_source : (exchangedChart V root hne hsq hroot).source =
    {p | p.1 ^ 2 - 1 ∈ exchangedDisk ∧ p.2 ∈ V} := by simp [exchangedChart, exchangedSource]

/-- The target of the slit chart uses the lifted slit coordinate (X l.500–504). -/
theorem exchangedChart_target : (exchangedChart V root hne hsq hroot).target =
    {q | q.1 ∈ exchangedDisk ∧ q.2 ^ 2 ∈ V} := by simp [exchangedChart, exchangedTarget]

/-- The forward map of the slit chart is the explicit double-cover coordinate. -/
theorem exchangedChart_apply (p : ℂ × ℂ) :
    exchangedChart V root hne hsq hroot p = exchangedCoordinates root p := by
  rw [exchangedChart]
  rfl

/-- The inverse slit chart recovers the coordinate on the selected sheet. -/
theorem exchangedChart_symm_apply (q : ℂ × ℂ) :
    (exchangedChart V root hne hsq hroot).symm q = exchangedCoordinatesInv root q := by
  rw [exchangedChart]
  rfl

/-- The double-cover coordinates are smooth in both directions (X l.500–504). -/
theorem exchangedChart_smooth :
    ContDiffOn ℝ ∞ (exchangedChart V root hne hsq hroot)
      (exchangedChart V root hne hsq hroot).source ∧
    ContDiffOn ℝ ∞ (exchangedChart V root hne hsq hroot).symm
      (exchangedChart V root hne hsq hroot).target :=
  ⟨contDiffOn_exchangedCoordinates V root hroot,
    contDiffOn_exchangedCoordinatesInv V root hne hsq hroot⟩

end ExoticS4.KnotBar
