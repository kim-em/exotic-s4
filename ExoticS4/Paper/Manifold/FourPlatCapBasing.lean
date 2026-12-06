import ExoticS4.Paper.Manifold.FourPlatTwistBox

/-!
# Basing the upper caps of the four-plat

The arcs above the first slice join `12` and `34`. In model coordinates their
projections lie in the real intervals between the corresponding punctures.
The two enclosing meridian products therefore contract by lifting their
boundaries over the caps (X l.926–930, l.947–950, l.1034–1035).
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

private theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z

private theorem upperStrand_coordinates (z : Circle) (h : 1 ≤ (strand z).2) :
    strand z = (((z : ℂ).re : ℂ), (strand z).2) ∧
      (z : ℂ).re ∈ Icc (-1) (-Real.sqrt (15 / 16)) ∪ Icc (Real.sqrt (15 / 16)) 1 := by
  let s := (z : ℂ).im
  let x := (z : ℂ).re
  have hcircle : x ^ 2 + s ^ 2 = 1 := circle_sq z
  have hh : 1 ≤ 2 * x ^ 2 - 1 + s / 2 := h
  have hprod : 0 ≤ s * (1 / 4 - s) := by nlinarith
  have hs : 0 ≤ s ∧ s ≤ 1 / 4 := by
    rcases mul_nonneg_iff.mp hprod with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
  have hxs : 15 / 16 ≤ x ^ 2 := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 16)
  have hnr := Real.sqrt_nonneg (15 / 16 : ℝ)
  refine ⟨?_, ?_⟩
  · exact Prod.ext (by simp [strand, turn_low (show (z : ℂ).im ≤ 1 / 4 from hs.2)]) rfl
  · change x ∈ _
    rcases le_or_gt x 0 with hx | hx
    · have hl : (-x) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith
      have hu : Real.sqrt (15 / 16) ^ 2 ≤ (-x) ^ 2 := by nlinarith
      have hl' := (sq_le_sq₀ (neg_nonneg.mpr hx) zero_le_one).mp hl
      have hu' := (sq_le_sq₀ hnr (neg_nonneg.mpr hx)).mp hu
      exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨(sq_le_sq₀ hnr hx.le).mp (by linarith),
        (sq_le_sq₀ hx.le zero_le_one).mp (by nlinarith)⟩

private def capFootprint : Set ℂ :=
  Complex.ofReal '' (Icc (-1) (-(1 / 2)) ∪ Icc (1 / 2) 1)

private abbrev CapClear := ↥(capFootprintᶜ)
private abbrev ModelPlane := ↥((range boxModelPuncture)ᶜ)

private theorem puncture_in_capFootprint (i : Fin 4) : boxModelPuncture i ∈ capFootprint := by
  fin_cases i
  · exact ⟨-1, Or.inl ⟨le_rfl, by norm_num⟩, by norm_num [boxModelPuncture]⟩
  · exact ⟨-(1 / 2), Or.inl ⟨by norm_num, le_rfl⟩, by norm_num [boxModelPuncture]⟩
  · exact ⟨1 / 2, Or.inr ⟨le_rfl, by norm_num⟩, by norm_num [boxModelPuncture]⟩
  · exact ⟨1, Or.inr ⟨by norm_num, le_rfl⟩, by norm_num [boxModelPuncture]⟩

private def capClearInModel : C(CapClear, ModelPlane) :=
  ContinuousMap.inclusion (fun _ h ⟨i, hi⟩ ↦ h (hi ▸ puncture_in_capFootprint i))

private def topReal (x : ℝ) : ℝ := (twistBoxPlane 0 (x : ℂ)).re

private theorem topReal_continuous : Continuous topReal :=
  Complex.continuous_re.comp ((twistBoxPlane 0).continuous.comp Complex.continuous_ofReal)

private theorem top_parameters :
    outerParameter (twistBoxHeight 0) = 0 ∧ innerParameter (twistBoxHeight 0) = 1 / 4 := by
  change (1 - Real.sqrt (33 - 32 * (1 - (0 : ℝ) / 4))) / 8 = 0 ∧
    (1 + Real.sqrt (33 - 32 * (1 - (0 : ℝ) / 4))) / 8 = 1 / 4
  norm_num

private theorem topReal_punctures :
    topReal (-1) = -1 ∧ topReal (-(1 / 2)) = -Real.sqrt (15 / 16) ∧
      topReal (1 / 2) = Real.sqrt (15 / 16) ∧ topReal 1 = 1 := by
  have hp (i : Fin 4) := congrArg Complex.re (twistBoxPlane_apply_puncture 0 i)
  have hs : innerPhase (twistBoxHeight 0) = 1 := turn_low top_parameters.2.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [topReal, boxModelPuncture, twistPuncture, outerRadius, top_parameters.1] using hp 0
  · have h := hp 1
    norm_num [topReal, boxModelPuncture, twistPuncture, innerRadius, top_parameters.2, hs] at h ⊢
    exact h
  · have h := hp 2
    norm_num [topReal, boxModelPuncture, twistPuncture, innerRadius, top_parameters.2, hs] at h ⊢
    exact h
  · simpa [topReal, boxModelPuncture, twistPuncture, outerRadius, top_parameters.1] using hp 3


private theorem topReal_range_of_mem {x : ℝ}
    (hx : x ∈ Icc (-1) (-Real.sqrt (15 / 16)) ∪ Icc (Real.sqrt (15 / 16)) 1) :
    ∃ y ∈ capFootprint, twistBoxPlane 0 y = (x : ℂ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := topReal_punctures
  have h (a b : ℝ) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (-1) (-(1 / 2)) ∪ Icc (1 / 2) 1)
      (hx : x ∈ Icc (topReal a) (topReal b)) : ∃ y ∈ capFootprint,
        twistBoxPlane 0 y = (x : ℂ) := by
    obtain ⟨y, hy, hxy⟩ := intermediate_value_Icc hab topReal_continuous.continuousOn hx
    exact ⟨y, ⟨y, hs hy, rfl⟩, Complex.ext hxy (twistBoxPlane_top_real y)⟩
  rcases hx with hx | hx
  · exact h (-1) (-(1 / 2)) (by norm_num) (fun _ hy ↦ Or.inl hy) (by rwa [h₁, h₂])
  · exact h (1 / 2) 1 (by norm_num) (fun _ hy ↦ Or.inr hy) (by rwa [h₃, h₄])

private theorem height_lt_two (z : Circle) : (strand z).2 < 2 := by
  have hc := circle_sq z
  change 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 < 2
  nlinarith [sq_nonneg ((z : ℂ).im - 1 / 8)]

private theorem upperChart_mem (t : I) (z : CapClear) :
    chart (twistBoxPlane 0 z, 1 + (t : ℝ)) ∈ LinkComplement := by
  change chart (twistBoxPlane 0 z, 1 + (t : ℝ)) ∉ ⋃ i, range (fun q : Circle ↦ link i q)
  intro h
  obtain ⟨i, q, hq⟩ := mem_iUnion.mp h
  fin_cases i
  · have he : strand q = (twistBoxPlane 0 z, 1 + (t : ℝ)) :=
      chart_embedding.isEmbedding.injective hq
    obtain ⟨hr, hx⟩ := upperStrand_coordinates q (by rw [he]; linarith [t.property.1])
    obtain ⟨y, hy, heq⟩ := topReal_range_of_mem hx
    have hfirst : ((q : ℂ).re : ℂ) = twistBoxPlane 0 z :=
      (congrArg Prod.fst hr).symm.trans (congrArg Prod.fst he)
    exact z.property ((twistBoxPlane 0).injective (heq.trans hfirst) ▸ hy)
  · have he : crossing q = (twistBoxPlane 0 z, 1 + (t : ℝ)) :=
      chart_embedding.isEmbedding.injective hq
    have hs : (0 : ℝ) = 1 + (t : ℝ) := congrArg Prod.snd he
    linarith [t.property.1]

private def upperChart : C(I × CapClear, LinkComplement) :=
  ⟨fun p ↦ ⟨chart (twistBoxPlane 0 p.2, 1 + (p.1 : ℝ)), upperChart_mem p.1 p.2⟩,
    (chart_embedding.contMDiff.continuous.comp
      (((twistBoxPlane 0).continuous.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        (continuous_const.add (continuous_subtypeVal.comp continuous_fst)))).subtype_mk _⟩

private theorem aboveChart_mem (z : ℂ) : chart (twistBoxPlane 0 z, 2) ∈ LinkComplement := by
  change chart (twistBoxPlane 0 z, 2) ∉ ⋃ i, range (fun q : Circle ↦ link i q)
  intro h
  obtain ⟨i, q, hq⟩ := mem_iUnion.mp h
  fin_cases i
  · have he : strand q = (twistBoxPlane 0 z, 2) := chart_embedding.isEmbedding.injective hq
    exact (height_lt_two q).ne (congrArg Prod.snd he)
  · have he : crossing q = (twistBoxPlane 0 z, 2) := chart_embedding.isEmbedding.injective hq
    exact (by norm_num : (0 : ℝ) ≠ 2) (congrArg Prod.snd he)

private def aboveChart : C(ℂ, LinkComplement) :=
  ⟨fun z ↦ ⟨chart (twistBoxPlane 0 z, 2), aboveChart_mem z⟩,
    (chart_embedding.contMDiff.continuous.comp
      ((twistBoxPlane 0).continuous.prodMk continuous_const)).subtype_mk _⟩

private def upperSweep : ((twistBoxLevel 0).comp capClearInModel).Homotopy
    (aboveChart.comp ⟨Subtype.val, continuous_subtypeVal⟩) where
  toFun := upperChart
  continuous_toFun := upperChart.continuous
  map_zero_left z := by
    apply Subtype.ext
    change chart (twistBoxPlane 0 z, 1 + (0 : ℝ)) =
      chart (twistBoxPlane 0 z, 1 - (0 : ℝ) / 4)
    norm_num
  map_one_left z := by
    apply Subtype.ext
    change chart (twistBoxPlane 0 z, 1 + (1 : ℝ)) = chart (twistBoxPlane 0 z, 2)
    norm_num

private theorem mem_capClear_of_re_zero {z : ℂ} (hz : z.re = 0) : z ∈ capFootprintᶜ := by
  rintro ⟨y, hy, rfl⟩
  rcases hy with hy | hy <;> change y = 0 at hz <;> linarith [hy.1, hy.2]

private def capEllipseCoord (u : Circle) : ℂ :=
  ⟨-2 * (u : ℂ).im, (5 / 8) * (u : ℂ).re⟩

private theorem capEllipse_mem (u : Circle) : capEllipseCoord u ∈ capFootprintᶜ := by
  rintro ⟨y, hy, he⟩
  have hre : y = -2 * (u : ℂ).im := congrArg Complex.re he
  have him : 0 = (5 / 8) * (u : ℂ).re := congrArg Complex.im he
  have hu : (u : ℂ).re = 0 := by linarith
  have hc := circle_sq u
  rw [hu] at hc
  have h : (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 := by
    apply sq_eq_one_iff.mp
    nlinarith
  rcases hy with hy | hy <;> rcases h with h | h <;> linarith [hy.1, hy.2]

private def capEllipse : C(Circle, CapClear) :=
  ⟨fun u ↦ ⟨capEllipseCoord u, capEllipse_mem u⟩,
    (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun u : Circle ↦ (-2 * (u : ℂ).im, (5 / 8) * (u : ℂ).re)) by
        fun_prop)).subtype_mk _⟩

private theorem capEllipse_end (u : Circle) (hu : (u : ℂ).im = 0) :
    capClearInModel (capEllipse u) = twistBoxInnerBoundary u := by
  apply Subtype.ext
  change capEllipseCoord u = ((5 / 8 : ℝ) • Complex.I) * (u : ℂ)
  apply Complex.ext <;> simp [capEllipseCoord, Complex.mul_re, Complex.mul_im,
    Complex.real_smul, hu]

private theorem capEllipse_start : capClearInModel (capEllipse 1) = twistBoxInnerAnnularBase :=
  capEllipse_end 1 (by simp)

private theorem capEllipse_bottom : capClearInModel (capEllipse (-1)) = twistBoxInnerBoundary (-1) :=
  capEllipse_end (-1) (by simp)

private def capChord : Path (capEllipse (-1)) (capEllipse 1) where
  toFun t := ⟨twistBoxDiameter t, mem_capClear_of_re_zero (by
    change (((2 * (t : ℝ) - 1) * (5 / 8 : ℝ)) • Complex.I).re = 0
    simp [Complex.real_smul])⟩
  continuous_toFun := (continuous_subtypeVal.comp twistBoxDiameter.continuous).subtype_mk _
  source' := Subtype.ext (congrArg (Subtype.val : ModelPlane → ℂ) (twistBoxDiameter.source.trans capEllipse_bottom.symm))
  target' := Subtype.ext (congrArg (Subtype.val : ModelPlane → ℂ) (twistBoxDiameter.target.trans capEllipse_start.symm))

private def capPairLoop (left : Bool) : Path (capEllipse 1) (capEllipse 1) :=
  if left then (twistBoxLeftHalfCircle.map capEllipse.continuous).trans capChord
  else capChord.symm.trans (twistBoxRightHalfCircle.map capEllipse.continuous)

/-- The common basepoint on the first physical slice, outside the twisting annulus
(X l.947–950, l.1034–1035). -/
abbrev capTwistBase : LinkComplement := twistBoxLevel 0 twistBoxAnnularBase

private def upperIncoming : Path capTwistBase (twistBoxLevel 0 twistBoxInnerAnnularBase) :=
  twistBoxIncomingBasing.map (twistBoxLevel 0).continuous

/-- The vertical approach point above the actual two caps, over the common diameter
(X l.926–930, l.1034–1035). -/
def upperCapBase : LinkComplement := aboveChart (capEllipse 1)

private def capTrack : Path (twistBoxLevel 0 twistBoxInnerAnnularBase) upperCapBase :=
  (upperSweep.evalAt (capEllipse 1)).cast
    (congrArg (twistBoxLevel 0) capEllipse_start.symm) rfl

/-- The vertical cap whisker followed by the incoming radial arc in reverse. Its target
is the fixed annular base on the first actual twist-box slice (X l.947–950, l.1034–1035). -/
def upperCapToTwist : Path upperCapBase capTwistBase := (upperIncoming.trans capTrack).symm

/-- The counterclockwise circuit over a cap, in the plane above both strand maxima.
The Boolean selects cap `12` when true and cap `34` otherwise (X l.926–930, l.1034). -/
def upperCapBoundary (left : Bool) : Path upperCapBase upperCapBase :=
  (capPairLoop left).map (aboveChart.comp ⟨Subtype.val, continuous_subtypeVal⟩).continuous

private def capPairAtInner (left : Bool) :
    Path (twistBoxLevel 0 twistBoxInnerAnnularBase) (twistBoxLevel 0 twistBoxInnerAnnularBase) :=
  ((capPairLoop left).map ((twistBoxLevel 0).comp capClearInModel).continuous).cast
    (congrArg (twistBoxLevel 0) capEllipse_start.symm)
    (congrArg (twistBoxLevel 0) capEllipse_start.symm)

private theorem capPairAtInner_transport (left : Bool) :
    PathGroup.conjPath capTrack (pathClass (upperCapBoundary left)) =
      pathClass (capPairAtInner left) := by
  have h := (Path.Homotopic.map_trans_evalAt upperSweep (capPairLoop left)).pathCast
    (congrArg (twistBoxLevel 0) capEllipse_start.symm) rfl
  rw [Path.cast_trans _ _ _ (congrArg (twistBoxLevel 0) capEllipse_start.symm),
    Path.cast_trans _ _ _ rfl, Path.cast_rfl_rfl] at h
  exact conjPath_eq_of_homotopic h

private theorem upperCapBoundary_null (left : Bool) : pathClass (upperCapBoundary left) = 1 := by
  have h := SimplyConnectedSpace.paths_homotopic
    ((capPairLoop left).map (continuous_subtypeVal : Continuous (Subtype.val : CapClear → ℂ)))
    (Path.refl _)
  have hg := (pathClass_eq (h.map aboveChart)).trans
    (by rw [Path.map_refl, pathClass_refl])
  change pathClass ((capPairLoop left).map
    (aboveChart.comp ⟨Subtype.val, continuous_subtypeVal⟩).continuous) = 1
  simpa only [Path.map_map] using hg

private def atInner (γ : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase) :
    Path (twistBoxLevel 0 twistBoxInnerAnnularBase) (twistBoxLevel 0 twistBoxInnerAnnularBase) :=
  γ.map (twistBoxLevel 0).continuous

private def atTwist (γ : Path (twistBoxLevel 0 twistBoxInnerAnnularBase)
    (twistBoxLevel 0 twistBoxInnerAnnularBase)) : Path capTwistBase capTwistBase :=
  (upperIncoming.trans γ).trans upperIncoming.symm

/-- The positive meridian of strand 1, tracing the wide left semicircle and returning
by the short left semicircle. The region between the arcs contains just the outer
left puncture (X l.947–950, l.1034). -/
def upperMeridian₁ : Path capTwistBase capTwistBase :=
  atTwist ((capPairAtInner true).trans (atInner twistBoxLeftDiskLoop).symm)

/-- The positive meridian of strand 2, with the common incoming whisker
(X l.947–950, l.1034). -/
def upperMeridian₂ : Path capTwistBase capTwistBase := atTwist (atInner twistBoxLeftDiskLoop)

/-- The positive meridian of strand 3, with the common incoming whisker
(X l.947–950, l.1034). -/
def upperMeridian₃ : Path capTwistBase capTwistBase := atTwist (atInner twistBoxRightDiskLoop)

/-- The positive meridian of strand 4, tracing the reverse short right semicircle
and the wide right semicircle around the outer right puncture (X l.947–950, l.1034). -/
def upperMeridian₄ : Path capTwistBase capTwistBase :=
  atTwist ((atInner twistBoxRightDiskLoop).symm.trans (capPairAtInner false))

/-- The actual cap sweep transports the two positive puncture loops, in their slice order,
to the cap boundary at the upper basepoint (X l.926–930, l.947–950, l.1034). -/
theorem upperCap_transport (left : Bool) :
    PathGroup.conjPath upperCapToTwist.symm (pathClass (upperCapBoundary left)) =
      if left then pathClass upperMeridian₁ * pathClass upperMeridian₂
      else pathClass upperMeridian₃ * pathClass upperMeridian₄ := by
  rw [upperCapToTwist, Path.symm_symm, PathGroup.conjPath_trans, capPairAtInner_transport]
  cases left <;>
    simp [upperMeridian₁, upperMeridian₂, upperMeridian₃, upperMeridian₄, atTwist,
      ← PathGroup.conjPath_pathClass, pathClass_trans, pathClass_symm, mul_assoc]

/-- With counterclockwise slice orientation the two meridians joined by the
actual cap `12` are inverse in path order (X l.926–930, l.1034). -/
theorem upperCap_meridian₁ : pathClass upperMeridian₁ = (pathClass upperMeridian₂)⁻¹ := by
  have h := upperCap_transport true
  rw [upperCapBoundary_null, map_one, ite_eq_left rfl] at h
  exact mul_eq_one_iff_eq_inv.mp h.symm

/-- With the same slice orientation the cap `34` gives the second inverse
relation (X l.926–930, l.1034). -/
theorem upperCap_meridian₄ : pathClass upperMeridian₄ = (pathClass upperMeridian₃)⁻¹ := by
  have h := upperCap_transport false
  rw [upperCapBoundary_null, map_one, ite_eq_right Bool.false_ne_true] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The wide counterclockwise left arch in the punctured model plane (X l.947–950). -/
def leftCapArch : Path twistBoxInnerAnnularBase (twistBoxInnerBoundary (-1)) :=
  (twistBoxLeftHalfCircle.map (capClearInModel.comp capEllipse).continuous).cast
    capEllipse_start.symm capEllipse_bottom.symm

/-- The wide left arch crosses the real axis at model coordinate `-2` (X l.947–950). -/
theorem leftCapArch_apply (t : I) :
    (leftCapArch t : ℂ) =
      ⟨-2 * (twistBoxLeftHalfCircle t : ℂ).im,
        (5 / 8) * (twistBoxLeftHalfCircle t : ℂ).re⟩ := rfl

/-- The outside strand 1 meridian before changing the model basepoint.
The return arc follows the inner circle in reverse (X l.947–950, l.1034). -/
def leftCapOuterMeridian : Path twistBoxInnerAnnularBase twistBoxInnerAnnularBase :=
  leftCapArch.trans (twistBoxLeftHalfCircle.map twistBoxInnerBoundary.continuous).symm

/-- The outside meridian stays at radius at least `5/8` in the model plane (X l.947–950). -/
theorem leftCapOuterMeridian_norm (t : I) : 5 / 8 ≤ ‖(leftCapOuterMeridian t : ℂ)‖ := by
  rw [leftCapOuterMeridian, Path.trans_apply]
  split_ifs with ht
  · rw [leftCapArch_apply]
    let q : I := ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hc := circle_sq (twistBoxLeftHalfCircle q)
    change (5 / 8 : ℝ) ^ 2 ≤ ((-2) * (twistBoxLeftHalfCircle q : ℂ).im) *
      ((-2) * (twistBoxLeftHalfCircle q : ℂ).im) +
      ((5 / 8) * (twistBoxLeftHalfCircle q : ℂ).re) *
      ((5 / 8) * (twistBoxLeftHalfCircle q : ℂ).re)
    nlinarith [sq_nonneg (twistBoxLeftHalfCircle q : ℂ).im]
  · change 5 / 8 ≤ ‖((5 / 8 : ℝ) • Complex.I) * (↑(twistBoxLeftHalfCircle _) : ℂ)‖
    rw [norm_mul, Circle.norm_coe, mul_one, norm_smul, Complex.norm_I, mul_one]
    norm_num

/-- The model left cap circuit decomposes into the outside and inside positive meridians
at the common chord basepoint (X l.947–950, l.1034). -/
theorem leftCapOuterMeridian_product :
    pathClass (leftCapArch.trans twistBoxDiameter) =
      pathClass leftCapOuterMeridian * pathClass twistBoxLeftDiskLoop := by
  rw [← pathClass_trans]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [leftCapOuterMeridian, twistBoxLeftDiskLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk (twistBoxLeftHalfCircle.map twistBoxInnerBoundary.continuous)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The normalized left cap circuit bounds in the actual upper cap (X l.926–930, l.1034). -/
theorem leftCapArch_diameter_null :
    pathClass ((leftCapArch.trans twistBoxDiameter).map (twistBoxLevel 0).continuous) = 1 := by
  have h := capPairAtInner_transport true
  rw [upperCapBoundary_null, map_one] at h
  have he : (leftCapArch.trans twistBoxDiameter).map (twistBoxLevel 0).continuous =
      capPairAtInner true := by
    apply Path.ext
    funext t
    simp only [capPairAtInner, capPairLoop, ite_true, Path.map_coe, Function.comp_apply, Path.cast_coe, Path.trans_apply]
    split_ifs <;> rfl
  rw [he, ← h]

end

end ExoticS4.KnotBar.Satellite.FourPlat
