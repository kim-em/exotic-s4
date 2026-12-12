import ExoticS4.Paper.Manifold.StripZeroNineJunction
import ExoticS4.Paper.Manifold.SeamZeroSlots

/-!
# The outgoing strip-zero cable lies in the fixed cuff

In the B chart the common section has orbit `1+a`, where `a` is the
original exchanged normal coordinate. This puts its C-end section in the
fixed outer cuff of the printed polygon (X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar CableBar

/-- Outgoing parameters at the positive half of the printed self cuff. -/
abbrev PrintedZeroExit := {p : Domain // ‖(p.2.1 : ℂ)-1‖ < 1 / 4}

local notation "Z" => seamZeroFilledChartIn seamZeroNormalDisk le_rfl

/-- The actual extended seam-zero coordinates at the physical B overlap. -/
def printedZeroBCoordinates (q : PrintedZeroExit) : ℂ × ℂ := Z (seamZeroPrintedCollar q.val)

private theorem extended_source (q : PrintedZeroExit) : seamZeroPrintedCollar q.val ∈ (Z).source := by
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply]
  let p := seamZeroPrintedDomain q.val
  have hp := (seamZeroBarCollar_source ▸ mem_univ p : p ∈ seamZeroBarCollar.source)
  exact (Z).map_target hp.2

private theorem extended_target (q : PrintedZeroExit) : (printedZeroBCoordinates q).1 ∈ seamZeroNormalDisk := by
  have h := (Z).map_source (extended_source q)
  rw [seamZeroFilledChartIn_target] at h
  exact h.1

theorem printedZeroBCoordinates_sheet (q : PrintedZeroExit) :
    (printedZeroBCoordinates q).2 = -(seamZeroPantsCycle q.val.2.1 : ℂ) := by
  unfold printedZeroBCoordinates
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply]
  exact congrArg Prod.snd (seamZeroBarCollar_coordinates (seamZeroPrintedDomain q.val))

private theorem b_chart_target (p : ℂ × ℂ) (ha : p.1 ∈ exchangedDisk)
    (hb : p.2^2 ∈ baseEndAnnulus 0) :
    (p.2 * Complex.sqrt (1+p.1),p.2^2) ∈ seamSixSet := by
  let v := p.2 * Complex.sqrt (1+p.1)
  have he : v^2 = (1+p.1)*p.2^2 := by dsimp [v]; rw [mul_pow,Complex.sq_sqrt,mul_comm]
  have hw : p.2^2 ≠ 0 := (baseEndAnnulus_zero_avoids hb).1
  have ha₀ : p.1 ≠ 0 := norm_pos_iff.mp (by simpa [exchangedDisk,baseEndAnnulus] using ha.1)
  have hr : ‖p.1‖ < 1 / 4 := by simpa [exchangedDisk,baseEndAnnulus] using ha.2
  have hnorm := norm_add_le (1 : ℂ) p.1
  rw [norm_one] at hnorm
  refine ⟨hb,?_,?_⟩
  · intro hn
    have hh := he.symm.trans hn
    have hz : p.1 * p.2^2 = 0 := by linear_combination hh
    exact (mul_ne_zero ha₀ hw) hz
  · change ‖v‖^2 < _
    rw [← norm_pow,he,norm_mul]
    exact mul_lt_mul_of_pos_right (by linarith : ‖1+p.1‖ < (3/2 : ℝ)^2) (norm_pos_iff.mpr hw)

/-- The B section orbit of the unique matched cable parameter is exactly
one plus the original native exchanged normal coordinate. -/
theorem printedZeroCableParameter_bOrbit (q : PrintedZeroExit) :
    sectionOrbit (reparametrizeB (printedZeroCableParameter q)).1.val =
      1 + (seamZeroOldCoordinates (printedZeroBCoordinates q)).1 := by
  let Q := printedZeroBCoordinates q
  let p := seamZeroOldCoordinates Q
  let u := printedZeroCableParameter q
  let v := seamSixProduct.symm (reparametrizeB u)
  have hb : p.2^2 ∈ baseEndAnnulus 0 := by
    change (printedZeroBCoordinates q).2^2 ∈ _
    rw [printedZeroBCoordinates_sheet,neg_sq]
    exact printedZero_pants_near_one_B _ q.property
  have hw := baseEndAnnulus_zero_avoids hb
  have hs₀ : Q.2 ≠ 0 := by
    intro h
    apply hw.1
    change Q.2^2 = 0
    rw [h,zero_pow (by decide : 2 ≠ 0)]
  have hs₁ : Q.2 ≠ 1 := by
    intro h
    apply hw.2
    change Q.2^2 = 1
    rw [h,one_pow]
  have hs₂ : Q.2 ≠ -1 := by
    intro h
    apply hw.2
    change Q.2^2 = 1
    rw [h,neg_sq,one_pow]
  have ha : p.1 ∈ exchangedDisk := seamZeroOld_mem_disk_of_normalDisk (extended_target q) hs₁
  let w := (p.2 * Complex.sqrt (1+p.1),p.2^2)
  have ht : w ∈ seamSixChart.target := seamSixChart_target_eq.symm ▸ b_chart_target p ha hb
  have hQ : seamSixChart.symm w = seamZeroPrintedCollar q.val :=
    (slotZeroSix_symm p ha hb).trans ((seamZeroFilledChartIn_symm_bundle le_rfl Q (extended_target q) hs₀ hs₁ hs₂).symm.trans
      ((Z).left_inv (extended_source q)))
  have hv : seamSixChart.symm v.val = seamZeroPrintedCollar q.val := printedZeroCableParameter_left q
  have hvt : v.val ∈ seamSixChart.target := by rw [seamSixChart_target_eq]; exact v.property
  have hev : v.val = w := seamSixChart.symm.injOn hvt ht (hv.trans hQ.symm)
  calc
    _ = sectionOrbit (seamSixProduct v).1.val := congrArg (fun x : LeftSection × LeftBand ↦ sectionOrbit x.1.val)
      (seamSixProduct.apply_symm_apply (reparametrizeB u)).symm
    _ = seamSixOrbit v.val := seamSixProduct_orbit v
    _ = 1+p.1 := hev ▸ slotZeroSix_leg p hs₀

/-- The common section of the physical strip-zero exit lies in the
specific fixed C cuff. Its outer depth is bounded by the B normal. -/
theorem printedZeroCableParameter_fixedCuff (q : PrintedZeroExit) :
    (printedZeroCableParameter q).1 ∈ cuffRegion fixedCuffBase ∧
      3 / 2 - ‖sectionOrbit (printedZeroCableParameter q).1.val - 1‖ ≤
        ‖(seamZeroOldCoordinates (printedZeroBCoordinates q)).1‖ := by
  let u := printedZeroCableParameter q
  let z := leftOrbitDisk (leftOrbitMap (reparametrizeB u).1)
  let a := (seamZeroOldCoordinates (printedZeroBCoordinates q)).1
  have hz : z.val = 1+a := printedZeroCableParameter_bOrbit q
  have hs : (printedZeroBCoordinates q).2 ≠ 1 := by
    rw [printedZeroBCoordinates_sheet]
    intro he
    have hb := printedZero_pants_near_one_B q.val.2.1 q.property
    have h := (baseEndAnnulus_zero_avoids hb).2
    exact h (by rw [← neg_sq,he,one_pow])
  have ha : a ∈ exchangedDisk := seamZeroOld_mem_disk_of_normalDisk (extended_target q) hs
  have hr : ‖a‖ < 1 / 4 := by simpa [exchangedDisk,baseEndAnnulus] using ha.2
  have hex : sectionEndExchange (reparametrizeB u).1 = u.1 := sectionEndExchange.apply_symm_apply _
  have horbit := congrArg Subtype.val (sectionEndExchange_orbit (reparametrizeB u).1)
  rw [hex] at horbit
  change sectionOrbit u.1.val = (swappedOrbitDisks z).val at horbit
  have h := swappedOrbitDisks_fixedCuff_depth z (by simpa only [hz,add_sub_cancel_left] using hr)
  rw [← horbit,hz,add_sub_cancel_left] at h
  exact ⟨⟨by linarith [h.2],by linarith [h.1]⟩,h.2⟩

/-- As the printed self exit tends to one, the selected C section tends to
the outside boundary. Both the B normal phase and its extended height may
vary without bounds. -/
theorem printedZeroCableParameter_depth_tendsto {ι : Type*} {l : Filter ι} (q : ι → PrintedZeroExit)
    (hz : Filter.Tendsto (fun j ↦ ((q j).val.2.1 : ℂ)) l (𝓝 1)) :
    Filter.Tendsto (fun j ↦ 3 / 2 - ‖sectionOrbit (printedZeroCableParameter (q j)).1.val - 1‖) l (𝓝 0) := by
  let z (j : ι) := seamZeroPantsCycle (q j).val.2.1
  let f (j : ι) := fiberSeamRadius (z j) (q j).val.2.2
  let Q (j : ι) := printedZeroBCoordinates (q j)
  have hy : Filter.Tendsto (fun j ↦ ((z j) : ℂ)) l (𝓝 0) := by
    simpa only [z,seamZeroPantsCycle_apply,Pi.div_def,sub_self,zero_div] using ((hz.sub_const 1).div hz (by norm_num))
  have htaper : Filter.Tendsto (fun j ↦ (1 / 16 : ℝ) * pantsTaper (z j)) l (𝓝 0) := by
    have := (contDiff_pantsTaper.continuous.continuousAt.tendsto.comp hy).const_mul (1/16 : ℝ)
    simpa [pantsTaper,sqNorm_eq] using this
  have hf : Filter.Tendsto f l (𝓝 0) := squeeze_zero
    (fun j ↦ (fiberSeamRadius_pos (z j).property _).le) (fun j ↦ (fiberSeamRadius_lt_bound (z j).property _).le) htaper
  have hbase : Filter.Tendsto (fun j ↦ ‖(-(z j : ℂ))-1‖^2) l (𝓝 1) := by
    simpa using ((hy.neg.sub_const 1).norm.pow 2)
  have hn : Filter.Tendsto (fun j ↦ seamZeroTaperRadius (‖(-(z j : ℂ))-1‖^2) (f j)) l (𝓝 0) := by
    have hh := hf.add ((hf.const_mul (2 : ℝ)).div (hbase.add hf) (by norm_num))
    simpa only [seamZeroTaperRadius,Pi.div_def,mul_zero,zero_div,add_zero] using hh
  have hQ : Filter.Tendsto (fun j ↦ (Q j).1) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply hn.congr
    intro j
    change _ = ‖((Z) (seamZeroPrintedCollar (q j).val)).1‖
    rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply,seamZeroBarCollar_coordinates]
    rw [norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,Real.norm_of_nonneg]
    · rfl
    · exact (seamZeroTaperRadius_bounds (sq_nonneg _) (fiberSeamRadius_pos (z j).property _)
      ((fiberSeamRadius_lt_bound (z j).property _).trans (by linarith [pantsTaper_lt_one (z j)]))).1.le
  have hS : Filter.Tendsto (fun j ↦ (Q j).2) l (𝓝 0) := by
    simpa only [Q,printedZeroBCoordinates_sheet,neg_zero] using hy.neg
  have hu := ((contDiff_seamZeroRadius.continuous.continuousAt.tendsto.comp hS).mul hQ)
  have ha : Filter.Tendsto (fun j ↦ ‖(seamZeroOldCoordinates (Q j)).1‖) l (𝓝 0) := by
    have hh := (((hu.const_add 1).pow 2).sub_const 1).norm
    simpa [seamZeroOldCoordinates] using hh
  apply squeeze_zero _ (fun j ↦ (printedZeroCableParameter_fixedCuff (q j)).2) ha
  exact fun j ↦ sub_nonneg.mpr (printedZeroCableParameter_fixedCuff (q j)).1.2.le

end ExoticS4.KnotBar
