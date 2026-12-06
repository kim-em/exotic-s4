import ExoticS4.Paper.Manifold.FourPlatPeripheral

/-!
# The inner lower cap of the four-plat

A horizontal oval whose real gates lie between the inner and outer strands
sweeps down along cap `23`. Below that cap it contracts in its final plane
(X l.926–930, l.947–950, l.1037–1039).
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- The separating gate between the two positive real strand coordinates
below the twist box (X l.947–950). -/
def lowerCapGate (h : ℝ) : ℝ :=
  Real.sqrt (15 / 32 + h / 2)

theorem lowerCapGate_pos {h : ℝ} (hh : -3 / 4 ≤ h) : 0 < lowerCapGate h :=
  Real.sqrt_pos.2 (by linarith)

theorem lowerCapGate_sq {h : ℝ} (hh : -3 / 4 ≤ h) :
    lowerCapGate h ^ 2 = 15 / 32 + h / 2 :=
  Real.sq_sqrt (by linarith)

private theorem strand_height_of_gate {h : ℝ} {z : Circle} (hh : -3 / 4 ≤ h)
    (hz : (strand z).2 = h) (he : (z : ℂ).re ^ 2 = lowerCapGate h ^ 2) :
    h = 33 / 32 := by
  have hc : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = h at hz
  rw [lowerCapGate_sq hh] at he
  have hi : (z : ℂ).im = 1 / 8 := by linarith
  rw [hi] at hc
  linarith

/-- Neither real gate meets the four-plat strand at any height through the lower
caps. Substitution in the strand equation would place that point at height
`33/32`, above the twist box (X l.926–930, l.947–950). -/
theorem lowerCapGate_clear {h : ℝ} {z : Circle} (hh : -3 / 4 ≤ h)
    (ht : h ≤ 3 / 4) (hz : (strand z).2 = h) :
    (z : ℂ).re ^ 2 ≠ lowerCapGate h ^ 2 :=
  fun he ↦ (by norm_num : ¬ (33 / 32 : ℝ) ≤ 3 / 4)
    ((strand_height_of_gate hh hz he) ▸ ht)

/-- The entire interval between the gates is free below cap `23`
(X l.926–930, l.1037–1039). -/
theorem lowerCapFloor_clear {z : Circle} (hz : (strand z).2 = -3 / 4) :
    lowerCapGate (-3 / 4) < |(z : ℂ).re| := by
  by_contra! he
  have hr := (sq_le_sq₀ (abs_nonneg (z : ℂ).re)
    (lowerCapGate_pos le_rfl).le).2 he
  rw [sq_abs, lowerCapGate_sq le_rfl] at hr
  have hc : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
  have hi : (z : ℂ).im ≤ 1 := (Complex.im_le_norm _).trans_eq (Circle.norm_coe z)
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 = -3 / 4 at hz
  have hpos : 0 ≤ (z : ℂ).im := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hpos]

/-- Coordinates of the oval surrounding the two middle strands (X l.947–950).
It starts on the positive imaginary axis and runs counterclockwise. -/
def lowerCapOvalCoord (h : ℝ) (u : Circle) : ℂ :=
  ⟨-lowerCapGate h * (u : ℂ).im, (1 / 8) * (u : ℂ).re⟩

private theorem lowerCapOvalCoord_continuous :
    Continuous (fun p : ℝ × Circle ↦ lowerCapOvalCoord p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : ℝ × Circle ↦
      (-lowerCapGate p.1 * (p.2 : ℂ).im, (1 / 8) * (p.2 : ℂ).re)) from by
        unfold lowerCapGate
        fun_prop)

private theorem chart_mem {w : ℂ} {h : ℝ} (hc : (w, h) ∉ range strand)
    (hj : (w, h) ∉ range crossing) : chart (w, h) ∈ LinkComplement := by
  intro he
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp he
  fin_cases i
  · exact hc ⟨z, chart_embedding.isEmbedding.injective hz⟩
  · exact hj ⟨z, chart_embedding.isEmbedding.injective hz⟩

private theorem oval_avoids_strand {h : ℝ} (hh : -3 / 4 ≤ h) (ht : h ≤ 3 / 4) (u : Circle) :
    (lowerCapOvalCoord h u, h) ∉ range strand := by
  rintro ⟨z, hz⟩
  have hh' : (strand z).2 = h := congrArg Prod.snd hz
  have hw := (lowerStrand_real (hh'.trans_le ht)).symm.trans (congrArg Prod.fst hz)
  have hx : (z : ℂ).re = -lowerCapGate h * (u : ℂ).im := congrArg Complex.re hw
  have hy : (0 : ℝ) = (1 / 8) * (u : ℂ).re := congrArg Complex.im hw
  have hr : (u : ℂ).re = 0 := by linarith
  have hc : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  have hu : (u : ℂ).im ^ 2 = 1 := by simpa [hr] using hc
  exact lowerCapGate_clear hh ht hh' (by rw [hx, mul_pow, hu, mul_one, neg_sq])

private theorem crossing_avoided_by_height {w : ℂ} {h : ℝ} (hh : h ≠ 0) :
    (w, h) ∉ range crossing :=
  fun ⟨_z, hz⟩ ↦ hh (congrArg Prod.snd hz).symm

/-- Heights in the lower-cap sweep below the crossing circle (X l.947–950). -/
abbrev LowerCapHeight := Icc (-3 / 4 : ℝ) (-1 / 12)

/-- The inner lower-cap sweep through the actual complement (X l.926–930). -/
def lowerCapOval : C(LowerCapHeight × Circle, LinkComplement) :=
  ⟨fun p ↦ ⟨chart (lowerCapOvalCoord p.1 p.2, p.1),
    chart_mem (oval_avoids_strand p.1.property.1 (by linarith [p.1.property.2]) p.2)
      (crossing_avoided_by_height (by linarith [p.1.property.2]))⟩,
    (chart_embedding.contMDiff.continuous.comp ((lowerCapOvalCoord_continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_subtypeVal.comp continuous_fst))).subtype_mk _⟩

/-- The horizontal circle at the given height in the lower-cap sweep
(X l.926–930, l.1037–1039). -/
def lowerCapOvalAt (h : LowerCapHeight) : C(Circle, LinkComplement) :=
  lowerCapOval.comp ⟨fun u ↦ (h, u), continuous_const.prodMk continuous_id⟩

private def floorHeight : LowerCapHeight := ⟨-3 / 4, le_rfl, by norm_num⟩

private theorem scaled_floor_avoids_strand (s : I) (u : Circle) :
    ((s : ℝ) • lowerCapOvalCoord (-3 / 4) u, -3 / 4) ∉ range strand := by
  rintro ⟨z, hz⟩
  have hfloor := lowerCapFloor_clear (congrArg Prod.snd hz)
  have hu : |(u : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u)
  have hheight : (strand z).2 = -3 / 4 := congrArg Prod.snd hz
  have hx := congrArg Complex.re
    ((lowerStrand_real (by linarith)).symm.trans (congrArg Prod.fst hz))
  simp only [Complex.ofReal_re, Complex.smul_re, smul_eq_mul] at hx
  change (z : ℂ).re = (s : ℝ) * (-lowerCapGate (-3 / 4) * (u : ℂ).im) at hx
  rw [hx, abs_mul, abs_mul, abs_of_nonneg s.property.1, abs_neg,
    abs_of_nonneg (lowerCapGate_pos le_rfl).le] at hfloor
  exact hfloor.not_ge (by
    calc
      _ ≤ (s : ℝ) * (lowerCapGate (-3 / 4) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu (lowerCapGate_pos le_rfl).le) s.property.1
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_of_le_one_left (lowerCapGate_pos le_rfl).le s.property.2)

private def floorContraction : C(I × Circle, LinkComplement) :=
  ⟨fun p ↦ ⟨chart (((unitInterval.symm p.1 : I) : ℝ) • lowerCapOvalCoord (-3 / 4) p.2, -3 / 4),
    chart_mem (scaled_floor_avoids_strand (unitInterval.symm p.1) p.2)
      (crossing_avoided_by_height (by norm_num))⟩,
    (chart_embedding.contMDiff.continuous.comp
      (((continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
        (lowerCapOvalCoord_continuous.comp (continuous_const.prodMk continuous_snd))).prodMk
          continuous_const)).subtype_mk _⟩

private def floorContract : (lowerCapOvalAt floorHeight).Homotopy
    (ContinuousMap.const Circle (floorContraction (1, 1))) where
  toFun := floorContraction
  continuous_toFun := floorContraction.continuous
  map_zero_left u := by
    apply Subtype.ext
    change chart (((unitInterval.symm (0 : I) : I) : ℝ) •
      lowerCapOvalCoord (-3 / 4) u, -3 / 4) = chart (lowerCapOvalCoord (-3 / 4) u, -3 / 4)
    simp
  map_one_left u := by
    apply Subtype.ext
    change chart (((unitInterval.symm (1 : I) : I) : ℝ) •
      lowerCapOvalCoord (-3 / 4) u, -3 / 4) =
        chart (((unitInterval.symm (1 : I) : I) : ℝ) •
          lowerCapOvalCoord (-3 / 4) 1, -3 / 4)
    simp

private def heightPath (h : LowerCapHeight) : Path h floorHeight where
  toFun t := ⟨(1 - (t : ℝ)) * (h : ℝ) + (t : ℝ) * (-3 / 4), by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
        (sub_nonneg.mpr h.property.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
        (sub_nonneg.mpr h.property.2), mul_nonneg t.property.1
          (show 0 ≤ (-1 / 12 : ℝ) - (-3 / 4) by norm_num)]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [floorHeight])

private def ovalSweep (h : LowerCapHeight) :
    (lowerCapOvalAt h).Homotopy (lowerCapOvalAt floorHeight) where
  toFun p := lowerCapOval (heightPath h p.1, p.2)
  continuous_toFun := lowerCapOval.continuous.comp
    (((heightPath h).continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left u := congrArg (fun y ↦ lowerCapOval (y, u)) (heightPath h).source
  map_one_left u := congrArg (fun y ↦ lowerCapOval (y, u)) (heightPath h).target

/-- The based oval around strands `23` is null on the lower side of the crossing
circle (X l.926–930, l.1037–1039). -/
theorem lowerCapOval_null (h : LowerCapHeight) :
    pathClass (Circle.expLoop.map (lowerCapOvalAt h).continuous) = 1 := by
  let hom := (ovalSweep h).trans floorContract
  have ht := Path.Homotopic.map_trans_evalAt hom Circle.expLoop
  have he : Circle.expLoop.map (ContinuousMap.const Circle (floorContraction (1, 1))).continuous =
      Path.refl (floorContraction (1, 1)) := by
    apply Path.ext
    rfl
  rw [he] at ht
  exact (conjPath_eq_of_homotopic ht).symm.trans (map_one (PathGroup.conjPath (hom.evalAt 1)))

end

end ExoticS4.KnotBar.Satellite.FourPlat
