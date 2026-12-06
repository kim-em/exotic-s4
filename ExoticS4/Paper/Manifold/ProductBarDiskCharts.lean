module

public import ExoticS4.Paper.Manifold.ProductBarDiskCut
import all ExoticS4.Paper.Manifold.ProductBarCore
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Meridian disk charts in the compact rounded bar

In mixed half-angle coordinates the core is `b² + t² ≤ 3/2 + a²`.
A varying radial rescaling identifies each section across the first strip
with the unit disk. Interchanging the torus coordinates gives the other
disk. This is the unshaved positive handlebody of X l.1477–1480, 1619–1620.
-/

public noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar

private abbrev F := ℝ × ℝ
private abbrev flat := 𝓘(ℝ, ℝ)
private abbrev triples := (flat.prod flat).prod flat
private def width := Real.sqrt (2 / 9)
private theorem width_pos : 0 < width := Real.sqrt_pos.mpr (by norm_num)
private theorem width_sq : width ^ 2 = 2 / 9 := Real.sq_sqrt (by norm_num)
private def radius (a : ℝ) := Real.sqrt (3 / 2 + a ^ 2)
private theorem radius_pos (a : ℝ) : 0 < radius a := Real.sqrt_pos.mpr (by positivity)
private theorem radius_sq (a : ℝ) : radius a ^ 2 = 3 / 2 + a ^ 2 := Real.sq_sqrt (by positivity)

private def straighten (p : ℂ × ℝ) : F × ℝ :=
  let a := width * p.2
  ((a, radius a * p.1.re), radius a * p.1.im)

private def unstraighten (q : F × ℝ) : ℂ × ℝ :=
  ((q.1.2 / radius q.1.1 : ℝ) + (q.2 / radius q.1.1 : ℝ) • Complex.I, q.1.1 / width)

private def rescale : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), triples⟯ F × ℝ where
  toFun := straighten
  invFun := unstraighten
  left_inv p := by
    ext <;> simp [straighten, unstraighten, mul_div_cancel_left₀, (radius_pos _).ne',
      width_pos.ne', Complex.real_smul]
  right_inv q := by
    ext <;> simp [straighten, unstraighten, mul_div_cancel₀, (radius_pos _).ne', width_pos.ne',
      Complex.real_smul]
  contMDiff_toFun := by
    have ha : ContDiff ℝ ∞ (fun p : ℂ × ℝ => width * p.2) := by fun_prop
    have hr : ContDiff ℝ ∞ (fun p : ℂ × ℝ => radius (width * p.2)) :=
      (contDiff_const.add (ha.pow 2)).sqrt (fun _ => (by positivity))
    exact (ha.contMDiff.prodMk (hr.mul (Complex.reCLM.contDiff.comp contDiff_fst)).contMDiff).prodMk
      (hr.mul (Complex.imCLM.contDiff.comp contDiff_fst)).contMDiff
  contMDiff_invFun := by
    have ha : ContMDiff triples flat ∞ (fun q : F × ℝ => q.1.1) := contMDiff_fst.comp contMDiff_fst
    have hr : ContMDiff triples flat ∞ (fun q : F × ℝ => radius q.1.1) :=
      (contMDiff_const.add (ha.pow 2)).sqrt (fun q =>
        (show 0 < 3 / 2 + q.1.1 ^ 2 by positivity).ne')
    have hC : ContMDiff flat 𝓘(ℝ, ℂ) ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff.contMDiff
    have hR := (contMDiff_snd.comp contMDiff_fst).div₀ hr (fun q => (radius_pos q.1.1).ne')
    have hI := contMDiff_snd.div₀ hr (fun q => (radius_pos q.1.1).ne')
    exact (contMDiff_prod_module_iff _).mpr ⟨(hC.comp hR).add (hI.smul contMDiff_const),
      ha.div_const _⟩

private def halfDiff : axis ≃ₘ⟮flat, 𝓡 1⟯ oppositeCircle where
  toEquiv := halfAngleHomeomorph.symm.toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff oppositeCircle _).mp fromHalfAngle_contMDiff
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff axis _).mp halfAngle_contMDiff

private def halfChart : PartialDiffeomorph flat (𝓡 1) ℝ Circle ∞ :=
  ((PartialDiffeomorph.subtypeVal flat ∞ axis ⟨⟨0, by
    exact ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_pos.mpr (by norm_num)⟩⟩⟩).symm.trans halfDiff.toPartialDiffeomorph).trans
      (PartialDiffeomorph.subtypeVal (𝓡 1) ∞ oppositeCircle ⟨halfDiff ⟨0, by
        exact ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_pos.mpr (by norm_num)⟩⟩⟩)

private theorem halfChart_source : halfChart.source = (axis : Set ℝ) := by
  simp [halfChart, Diffeomorph.toPartialDiffeomorph]

private theorem halfChart_apply {a : ℝ} (ha : a ∈ axis) :
    halfChart a = (fromHalfAngleCircle ⟨a, ha⟩).val := by
  simp [halfChart, PartialDiffeomorph.subtypeVal_symm_apply _ _ ha,
    Diffeomorph.toPartialDiffeomorph, halfDiff]
  rfl

private def antipodal : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun u := (-1) * u
  invFun u := (-1) * u
  left_inv u := by simp
  right_inv u := by simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- The first smooth ambient chart for a thickened coordinate disk of the
rounded handlebody (X l.1477–1480, 1619–1620). -/
def horizontalDiskChart : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) ambientModel (ℂ × ℝ) Ambient ∞ :=
  rescale.toPartialDiffeomorph.trans
    ((halfChart.prod (halfChart.trans antipodal.toPartialDiffeomorph)).prod
      (Diffeomorph.refl flat ℝ ∞).toPartialDiffeomorph)

private theorem horizontal_source_iff (p : ℂ × ℝ) :
    p ∈ horizontalDiskChart.source ↔ width * p.2 ∈ axis ∧ radius (width * p.2) * p.1.re ∈ axis := by
  simp [horizontalDiskChart, halfChart_source,
    Diffeomorph.toPartialDiffeomorph, rescale, straighten]

private theorem axis_of_sq_lt {x : ℝ} (h : x ^ 2 < 2) : x ∈ axis :=
  abs_lt.mp (abs_lt_of_sq_lt_sq (by rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    (Real.sqrt_nonneg 2))

private theorem axis_bound {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (width * s) ^ 2 ≤ 2 / 9 := by
  rw [mul_pow, width_sq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]

/-- The smooth chart extends past both ends and the entire lateral annulus of
the first disk thickening (X l.1477–1480). -/
theorem horizontalDiskChart_contains :
    closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ horizontalDiskChart.source := by
  rintro ⟨w, s⟩ ⟨hw, hs⟩
  have hr := axis_bound hs
  have hw' := (Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.mp hw)
  have hsq := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hw'
  rw [sq_abs, one_pow] at hsq
  apply (horizontal_source_iff _).mpr
  refine ⟨axis_of_sq_lt (hr.trans_lt (by norm_num)), axis_of_sq_lt ?_⟩
  change (radius (width * s) * w.re) ^ 2 < 2
  rw [mul_pow, radius_sq]
  nlinarith only [hr, mul_nonneg (by positivity : 0 ≤ 3 / 2 + (width * s) ^ 2)
    (sub_nonneg.mpr hsq)]

private theorem horizontal_apply (p : ℂ × ℝ) (hp : p ∈ horizontalDiskChart.source) :
    horizontalDiskChart p =
      (((fromHalfAngleCircle ⟨width * p.2, ((horizontal_source_iff p).mp hp).1⟩).val,
        -(fromHalfAngleCircle ⟨radius (width * p.2) * p.1.re,
          ((horizontal_source_iff p).mp hp).2⟩).val), radius (width * p.2) * p.1.im) := by
  simp only [horizontalDiskChart, PartialDiffeomorph.coe_trans, Function.comp_apply,
    PartialDiffeomorph.prod_apply]
  change ((halfChart (width * p.2), (-1) * halfChart (radius (width * p.2) * p.1.re)),
    radius (width * p.2) * p.1.im) = _
  rw [halfChart_apply ((horizontal_source_iff p).mp hp).1,
    halfChart_apply ((horizontal_source_iff p).mp hp).2, neg_one_mul]

/-- The radial coordinate is exactly the disk coordinate. In particular the
circle `‖w‖ = 1` parametrizes the lateral boundary (X l.1477–1480). -/
theorem horizontalDiskChart_equation (p : ℂ × ℝ) (hp : p ∈ horizontalDiskChart.source) :
    coreEquation (horizontalDiskChart p) = (3 / 2 + 2 / 9 * p.2 ^ 2) * (‖p.1‖ ^ 2 - 1) := by
  rw [horizontal_apply p hp]
  change (radius (width * p.2) * p.1.im) ^ 2 + 1 / 2 -
    (2 + ((width * p.2) ^ 2 - 1) + -((radius (width * p.2) * p.1.re) ^ 2 - 1)) = _
  simp only [mul_pow, radius_sq, width_sq, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem horizontal_longitude (p : ℂ × ℝ) (hp : p ∈ horizontalDiskChart.source) :
    ((horizontalDiskChart p).1.1 : ℂ).re = (width * p.2) ^ 2 - 1 := by
  rw [horizontal_apply p hp]
  rfl

private theorem exists_disk_preimage (q : Ambient) (hc : q ∈ roundedCore)
    (hx : (q.1.1 : ℂ).re ≤ -(7 / 9 : ℝ)) :
    ∃ p ∈ horizontalDiskChart.source, horizontalDiskChart p = q := by
  have he : q.2 ^ 2 + 1 / 2 - (2 + (q.1.1 : ℂ).re + (q.1.2 : ℂ).re) ≤ 0 := hc
  let u : oppositeCircle := ⟨q.1.1, fun h => by rw [h] at hx; norm_num at hx⟩
  let v : oppositeCircle := ⟨-q.1.2, fun h => by
    have hy := congrArg (fun c : Circle => (c : ℂ).re) h
    simp only [Circle.coe_neg, Complex.neg_re, Circle.coe_one, Complex.one_re] at hy
    linarith [sq_nonneg q.2]⟩
  let x := halfAngleHomeomorph u
  let y := halfAngleHomeomorph v
  let p := rescale.symm ((x.val, y.val), q.2)
  have hcoords : straighten p = ((x.val, y.val), q.2) := rescale.apply_symm_apply _
  have ha := congrArg (fun c : F × ℝ => c.1.1) hcoords
  have hb := congrArg (fun c : F × ℝ => c.1.2) hcoords
  have ht := congrArg Prod.snd hcoords
  change width * p.2 = x.val at ha
  change radius (width * p.2) * p.1.re = y.val at hb
  have hp := (horizontal_source_iff p).mpr ⟨ha ▸ x.property, hb ▸ y.property⟩
  refine ⟨p, hp, ?_⟩
  rw [horizontal_apply p hp]
  have hfirst : (⟨_, ((horizontal_source_iff p).mp hp).1⟩ : axis) = x := Subtype.ext ha
  have hsecond : (⟨_, ((horizontal_source_iff p).mp hp).2⟩ : axis) = y := Subtype.ext hb
  rw [hfirst, hsecond]
  exact Prod.ext (Prod.ext (congrArg Subtype.val (halfAngleHomeomorph.symm_apply_apply u))
    ((congrArg (fun c : oppositeCircle => -c.val) (halfAngleHomeomorph.symm_apply_apply v)).trans
      (neg_neg _))) ht

private theorem disk_range (q : Ambient) :
    q ∈ horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ↔
      q ∈ roundedCore ∧ (q.1.1 : ℂ).re ≤ -(7 / 9 : ℝ) := by
  constructor
  · rintro ⟨p, h, rfl⟩
    have hp := horizontalDiskChart_contains h
    refine ⟨?_, ?_⟩
    · change coreEquation _ ≤ 0
      rw [horizontalDiskChart_equation p hp]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp h.1) 2))
    · rw [horizontal_longitude p hp]
      linarith [axis_bound h.2]
  · rintro ⟨hc, hx⟩
    obtain ⟨p, hp, rfl⟩ := exists_disk_preimage q hc hx
    have hcore : coreEquation (horizontalDiskChart p) ≤ 0 := hc
    rw [horizontalDiskChart_equation p hp] at hcore
    rw [horizontal_longitude p hp, mul_pow, width_sq] at hx
    exact ⟨p, ⟨mem_closedBall_zero_iff.mpr (by
      have := nonpos_of_mul_nonpos_right hcore (by positivity)
      nlinarith [norm_nonneg p.1]), abs_le_of_sq_le_sq' (by linarith) zero_le_one⟩, rfl⟩

/-- The open thickening removes the strict longitude strip. Both end disks
remain after cutting (X l.1477–1480). -/
theorem horizontalDiskChart_open_strip (q : Ambient) :
    q ∈ horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) ↔
      q ∈ roundedCore ∧ (q.1.1 : ℂ).re < -(7 / 9 : ℝ) := by
  constructor
  · rintro ⟨p, h, rfl⟩
    have hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨h.1, h.2.1.le, h.2.2.le⟩
    refine ⟨((disk_range _).mp ⟨p, hp, rfl⟩).1, ?_⟩
    rw [horizontal_longitude p (horizontalDiskChart_contains hp), mul_pow, width_sq]
    nlinarith only [mul_pos (sub_pos.mpr h.2.2) (sub_pos.mpr h.2.1)]
  · rintro ⟨hc, hx⟩
    obtain ⟨p, hp, rfl⟩ := (disk_range q).mpr ⟨hc, hx.le⟩
    rw [horizontal_longitude p (horizontalDiskChart_contains hp), mul_pow, width_sq] at hx
    exact ⟨p, ⟨hp.1, abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith) zero_le_one)⟩, rfl⟩

private def swapAxes : Ambient ≃ₘ⟮ambientModel, ambientModel⟯ Ambient :=
  (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).prodCongr (Diffeomorph.refl flat ℝ ∞)

private theorem swap_core (q : Ambient) : swapAxes q ∈ roundedCore ↔ q ∈ roundedCore := by
  change q.2 ^ 2 + 1 / 2 - (2 + (q.1.2 : ℂ).re + (q.1.1 : ℂ).re) ≤ 0 ↔ _
  rw [add_right_comm]
  rfl

/-- The second disk chart is obtained by exchanging the circle coordinates
of the rounded torus (X l.1477–1480). -/
def verticalDiskChart : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) ambientModel (ℂ × ℝ) Ambient ∞ :=
  horizontalDiskChart.trans swapAxes.toPartialDiffeomorph

private theorem vertical_image (q : Ambient) (S : Set (ℂ × ℝ)) :
    q ∈ verticalDiskChart '' S ↔ swapAxes q ∈ horizontalDiskChart '' S :=
  ⟨fun ⟨p, hp, he⟩ => ⟨p, hp, congrArg swapAxes he⟩,
    fun ⟨p, hp, he⟩ => ⟨p, hp, congrArg swapAxes he⟩⟩

/-- Both smooth coordinate charts extend across their closed disk blocks
(X l.1477–1480). -/
theorem verticalDiskChart_contains :
    closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ verticalDiskChart.source :=
  fun p hp => ⟨horizontalDiskChart_contains hp, trivial⟩

/-- Both closed disk blocks lie in the compact rounded positive side
(X l.1477–1480, 1619–1620). -/
theorem coordinateDiskCharts_subset :
    horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ roundedCore ∧
    verticalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ roundedCore :=
  ⟨fun _ hp => ((disk_range _).mp hp).1, fun p hp =>
    (swap_core p).mp ((disk_range _).mp ((vertical_image p _).mp hp)).1⟩

/-- The closed disk thickenings are disjoint, including their end faces
(X l.1477–1480). -/
theorem coordinateDiskCharts_disjoint :
    Disjoint (horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (verticalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  refine disjoint_left.mpr fun q hx hy => ?_
  obtain ⟨hc, hu⟩ := (disk_range q).mp hx
  have hv := ((disk_range _).mp ((vertical_image q _).mp hy)).2
  change (q.1.2 : ℂ).re ≤ -(7 / 9 : ℝ) at hv
  change q.2 ^ 2 + 1 / 2 - (2 + (q.1.1 : ℂ).re + (q.1.2 : ℂ).re) ≤ 0 at hc
  linarith [sq_nonneg q.2]

/-- A disk block meets the rounded boundary precisely on its lateral annulus.
This parameter equality also applies after swapping the two circle coordinates
(X l.1477–1480). -/
theorem horizontalDiskChart_on_boundary_iff (p : ℂ × ℝ) (hp : p ∈ horizontalDiskChart.source) :
    coreEquation (horizontalDiskChart p) = 0 ↔ p.1 ∈ sphere (0 : ℂ) 1 := by
  rw [horizontalDiskChart_equation p hp, mul_eq_zero, or_iff_right (by positivity),
    sub_eq_zero, mem_sphere_zero_iff_norm]
  exact ⟨fun he => (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg p.1]),
    fun he => by simp [he]⟩

/-- The lateral annulus of the vertical disk has the same radial boundary
equation as the horizontal one (X l.1477–1480). -/
theorem verticalDiskChart_on_boundary_iff (p : ℂ × ℝ) (hp : p ∈ verticalDiskChart.source) :
    coreEquation (verticalDiskChart p) = 0 ↔ p.1 ∈ sphere (0 : ℂ) 1 := by
  have he : coreEquation (verticalDiskChart p) = coreEquation (horizontalDiskChart p) := by
    change _ ^ 2 + 1 / 2 - (2 + _ + _) = _ ^ 2 + 1 / 2 - (2 + _ + _)
    rw [add_right_comm (2 : ℝ)]
    rfl
  exact he ▸ horizontalDiskChart_on_boundary_iff p hp.1

/-- In the rounded model, excising the open interiors of the two actual smooth
disk blocks gives the clipped region in half-angle coordinates (X l.1477–1480). -/
theorem coordinateDiskCharts_cut :
    roundedCore \ (horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∪
      verticalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)) = diskCut := by
  ext q
  change (_ ∧ ¬ (_ ∨ _)) ↔ _ ∧ _ ∧ _
  rw [horizontalDiskChart_open_strip, vertical_image, horizontalDiskChart_open_strip, swap_core]
  change (_ ∧ ¬ ((_ ∧ (q.1.1 : ℂ).re < _) ∨ (_ ∧ (q.1.2 : ℂ).re < _))) ↔ _
  grind

/-- The complete disk cut in the compact rounded model of the positive
handlebody leaves a closed three-ball (X l.1477–1480, 1619–1620). -/
def coordinateDiskChartsCutBall :
    ↥(roundedCore \ (horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∪
      verticalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1))) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Homeomorph.setCongr coordinateDiskCharts_cut).trans diskCutHomeomorphBall

end ExoticS4.KnotBar.ProductBar
