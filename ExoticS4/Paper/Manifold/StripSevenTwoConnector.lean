import ExoticS4.Paper.Manifold.SeamFiveStripRadialEscape

/-!
# The outgoing 5|0 slot of polygon-zero strip 7

The stationary fiber and base at the exit lift to the p sheet of the
exchanged-hole chart. Its normal coordinate provides an explicit radial
path to the actual tapered seam-zero collar at the next interface
(X l.500–519, 589–605, 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar

local notation "Z" => seamZeroFilledChartIn seamZeroNormalDisk le_rfl

/-- The negative root of the physical stationary base. -/
def sheet (d : Domain) : ℂ := -Complex.sqrt (seamFiveCoord d).2

/-- Extended seam-zero normal coordinate of the stationary point on the p sheet. -/
def normal (d : Domain) : ℂ := (-(seamFiveCoord d).1 - 1) / seamZeroRadius (sheet d)

private theorem base_mem (d : Domain) : (seamFiveCoord d).2 ∈ baseEndAnnulus 1 := by
  have ht := seamFiveImage_subset_target (seamFiveCoord_mem d)
  rw [seamFiveChart_target] at ht
  exact ht.2

private theorem sheet_sq (d : Domain) : sheet d ^ 2 = (seamFiveCoord d).2 := by
  rw [sheet,neg_sq,Complex.sq_sqrt]

/-- The selected base square root has negative real part. -/
theorem sheet_re (d : Domain) : (sheet d).re < 0 := by
  rw [sheet,Complex.neg_re,neg_lt_zero]
  apply (Complex.sqrt_re_pos_iff _).mpr
  exact Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (baseEndAnnulus_one_re (base_mem d)))

private theorem sheet_avoids (d : Domain) : sheet d ≠ 0 ∧ sheet d ≠ 1 ∧ sheet d ≠ -1 := by
  have h := baseEndAnnulus_one_avoids (base_mem d)
  have he := sheet_sq d
  constructor
  · intro hn
    exact h.1 (by simpa only [hn,zero_pow (by decide : 2 ≠ 0)] using he.symm)
  constructor
  · intro hn
    exact h.2 (by simpa only [hn,one_pow] using he.symm)
  · intro hn
    exact h.2 (by simpa only [hn,neg_sq,one_pow] using he.symm)

/-- The physical entry lies off the deleted exchanged fiber puncture. -/
theorem normal_ne_zero (d : Domain) : normal d ≠ 0 := by
  apply div_ne_zero _ (seamZeroRadius_ne_zero (sheet_avoids d).2.1)
  intro he
  have hh : (seamFiveCoord d).1 = -1 := by linear_combination -he
  exact (seamFiveCoord_mem d).1 (by simp [hh,punctures])

/-- Incoming seam-five parameters lying in the extended normal disk of seam zero. -/
abbrev Entry := {d : Domain // ‖normal d‖ < 5}

private theorem normal_mem (d : Entry) : normal d.val ∈ seamZeroNormalDisk :=
  ⟨norm_pos_iff.mpr (normal_ne_zero d.val),d.property⟩

private theorem normalDisk_eq_stationary (d : Domain) {n : ℂ} (hn : n ∈ seamZeroNormalDisk) :
    (Z).symm (n,sheet d) = seamFiveChart.symm (-(1 + seamZeroRadius (sheet d) * n),(seamFiveCoord d).2) := by
  let q := (n,sheet d)
  have hs := sheet_avoids d
  rw [seamZeroFilledChartIn_symm_bundle le_rfl _ hn hs.1 hs.2.1 hs.2.2]
  have hbase : (seamZeroOldCoordinates q).2 ^ 2 ∈ baseEndAnnulus 1 :=
    (sheet_sq d).symm ▸ base_mem d
  rw [slotZeroFive_symm _ (seamZeroOld_mem_disk_of_normalDisk hn hs.2.1) hbase (sheet_re d),
    seamZeroOld_sqrt_of_normalDisk hn]
  exact congrArg seamFiveChart.symm (Prod.ext rfl (sheet_sq d))

/-- On the physical overlap the incoming seam-five endpoint equals the point
with the computed negative root and extended normal coordinate of seam zero. -/
theorem entry_eq (d : Entry) : (Z).symm (normal d.val, sheet d.val) = seamFiveCollar d.val := by
  rw [normalDisk_eq_stationary d.val (normal_mem d)]
  apply (congrArg seamFiveChart.symm _).trans (congrArg seamFiveChart.symm (seamFiveParam_apply d.val).symm)
  refine Prod.ext ?_ rfl
  change -(1 + seamZeroRadius (sheet d.val) * normal d.val) = (seamFiveCoord d.val).1
  rw [normal,mul_div_cancel₀ _ (seamZeroRadius_ne_zero (sheet_avoids d.val).2.1)]
  ring

private def phase (d : Domain) : Circle := PantsShear.circlePhase (normal d) (normal_ne_zero d)

private def pants (d : Domain) : ↥PantsShear.pants :=
  ⟨-sheet d, by
    refine ⟨neg_ne_zero.mpr (sheet_avoids d).1,fun he ↦ (sheet_avoids d).2.2 ?_⟩
    linear_combination -he⟩

/-- Native receiving seam-zero collar parameter. The circle phase is the
computed extended normal direction and the lifted pants coordinate is `-s`. -/
def target (d : Domain) (level : ℝ) : Domain := (phase d, pants d, level)

/-- Native seam-zero radius at the chosen receiving height on the negative sheet. -/
def receivingRadius (d : Domain) (level : ℝ) : ℝ :=
  seamZeroTaperRadius (‖sheet d - 1‖ ^ 2) (fiberSeamRadius (pants d) level)

/-- The receiving radius stays in the punctured extended normal disk. -/
theorem receivingRadius_mem (d : Domain) (level : ℝ) : receivingRadius d level ∈ Ioo (0 : ℝ) 5 := by
  have hl := fiberSeamRadius_lt_bound (pants d).property level
  have hu : fiberSeamRadius (pants d) level < 1 := by linarith [pantsTaper_lt_one (pants d)]
  have he := seamZeroTaperRadius_bounds (sq_nonneg ‖sheet d-1‖)
    (fiberSeamRadius_pos (pants d).property level) hu
  exact ⟨he.1,he.2.trans (by norm_num)⟩

private def coords (d : Entry) (level : ℝ) (t : I) : ℂ × ℂ :=
  ((AffineMap.lineMap ‖normal d.val‖ (receivingRadius d.val level) (t : ℝ) : ℂ) * (phase d.val : ℂ),
    sheet d.val)

private theorem coords_mem (d : Entry) (level : ℝ) (t : I) : coords d level t ∈ (Z).target := by
  rw [seamZeroFilledChartIn_target]
  have hr := (convex_Ioo (0 : ℝ) 5).lineMap_mem (normal_mem d) (receivingRadius_mem d.val level) t.property
  have hs := sheet_avoids d.val
  refine ⟨?_,hs.1,hs.2.2,fun he ↦ (hs.2.1 he).elim⟩
  change 0 < ‖(_ : ℂ) * (phase d.val : ℂ)‖ ∧ ‖(_ : ℂ) * (phase d.val : ℂ)‖ < 5
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Circle.norm_coe,mul_one,Set.mem_Ioo] using hr

private theorem coords_zero (d : Entry) (level : ℝ) : coords d level 0 = (normal d.val, sheet d.val) := by
  have hh : (‖normal d.val‖ : ℂ) * (phase d.val : ℂ) = normal d.val :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (normal_ne_zero _)))
  simp only [coords,Set.Icc.coe_zero,AffineMap.lineMap_apply_zero,hh]

private theorem coords_one (d : Entry) (level : ℝ) : coords d level 1 = Z (seamZeroBarCollar (target d.val level)) := by
  rw [seamZeroBarCollar_coordinates]
  simp [coords, receivingRadius, target, pants]

/-- At fixed lifted base and normal phase, join the physical seam-five
endpoint to the actual tapered seam-zero collar at the indicated height. -/
def path (d : Entry) (level : ℝ) : Path (seamFiveCollar d.val) (seamZeroBarCollar (target d.val level)) where
  toFun t := (Z).symm (coords d level t)
  continuous_toFun := by
    have hline (a b : ℝ) : Continuous (fun t : I ↦ AffineMap.lineMap a b (t : ℝ)) := by
      simp only [AffineMap.lineMap_apply_ring]
      fun_prop
    have hc : Continuous (coords d level) :=
      ((Complex.continuous_ofReal.comp (hline ‖normal d.val‖ (receivingRadius d.val level))).mul_const (phase d.val : ℂ)).prodMk
        (continuous_const (y := sheet d.val))
    exact (Z).continuousOn_symm.comp_continuous hc (coords_mem d level)
  source' := (congrArg (Z).symm (coords_zero d level)).trans (entry_eq d)
  target' := by
    rw [coords_one]
    apply (Z).left_inv
    have hm : target d.val level ∈ seamZeroBarCollar.source := seamZeroBarCollar_source ▸ mem_univ _
    exact (Z).map_target hm.2

/-- The native normal coordinate of each crossing point varies linearly
in radius at fixed lifted base and phase. -/
theorem path_coordinates (d : Entry) (level : ℝ) (t : I) :
    (Z) (path d level t) =
      ((AffineMap.lineMap ‖normal d.val‖ (receivingRadius d.val level) (t : ℝ) : ℂ) * ((target d.val level).1 : ℂ),
        sheet d.val) :=
  (Z).right_inv (coords_mem d level t)

/-- Every crossing point lies in the source of the extended seam-zero coordinates. -/
theorem path_mem_extended (d : Entry) (level : ℝ) (t : I) : path d level t ∈ (Z).source :=
  (Z).map_target (coords_mem d level t)

/-- Physical stationary fiber coordinate of a point on the radial crossing. -/
def stationaryFiber (d : Entry) (level : ℝ) (t : I) : ℂ :=
  -(1 + seamZeroRadius (sheet d.val) * (coords d level t).1)

/-- The explicit stationary fiber stays in the punctured disk about `-1`,
and together with the unchanged base represents the actual crossing point. -/
theorem path_stationary_coordinates (d : Entry) (level : ℝ) (t : I) :
    let f := stationaryFiber d level t
    ‖f + 1‖ < 1 / 20 ∧ (f,(seamFiveCoord d.val).2) ∈ seamFiveChart.target ∧
      path d level t = seamFiveChart.symm (f,(seamFiveCoord d.val).2) := by
  let n := (coords d level t).1
  have hn : n ∈ seamZeroNormalDisk := (seamZeroFilledChartIn_target _ ▸ coords_mem d level t).1
  let u := seamZeroRadius (sheet d.val) * n
  let f := -(1 + u)
  have hu : ‖u‖ < 1 / 20 := seamZero_small_normal_disk hn
  have hf : ‖f + 1‖ < 1 / 20 := by simpa only [show f + 1 = -u by dsimp [f]; ring, norm_neg] using hu
  have hne : u ≠ 0 := mul_ne_zero (seamZeroRadius_ne_zero (sheet_avoids d.val).2.1) (norm_pos_iff.mp hn.1)
  have hneg : f.re < 0 := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm u)).1
    dsimp only [f, Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  change ‖f+1‖ < 1/20 ∧ (f,(seamFiveCoord d.val).2) ∈ seamFiveChart.target ∧ _ = _
  refine ⟨hf,?_,normalDisk_eq_stationary d.val hn⟩
  rw [seamFiveChart_target]
  refine ⟨⟨?_,?_⟩,base_mem d.val⟩
  · intro hm
    rcases (show f = -1 ∨ f = 1 ∨ f = 3 by simpa [punctures] using hm) with h | h | h
    · exact hne (by dsimp only [f] at h; linear_combination -h)
    · rw [h] at hneg
      norm_num at hneg
    · rw [h] at hneg
      norm_num at hneg
  · have hh := (abs_le.mp (Complex.abs_re_le_norm (f - 2))).1
    norm_num [Complex.sub_re] at hh
    change 2 < ‖f - 2‖
    linarith

/-- Every interpolated point has a native stationary representative, with
unchanged physical base and fiber within the punctured disk about `-1`. -/
theorem path_stationary (d : Entry) (level : ℝ) (t : I) :
    ∃ f : ℂ, ‖f + 1‖ < 1 / 20 ∧ (f,(seamFiveCoord d.val).2) ∈ seamFiveChart.target ∧
      path d level t = seamFiveChart.symm (f,(seamFiveCoord d.val).2) :=
  ⟨_,path_stationary_coordinates d level t⟩

private theorem coord_continuous : Continuous seamFiveCoord :=
  seamFiveParam_smooth.continuous.congr fun d ↦ seamFiveParam_apply d

theorem continuous_sheet : Continuous sheet := by
  apply continuous_iff_continuousAt.mpr
  intro d
  have hr := baseEndAnnulus_one_re (base_mem d)
  have hc : ContinuousAt Complex.sqrt (seamFiveCoord d).2 :=
    (contDiffAt_halfTurnRoot (Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr))).continuousAt
  have hb : ContinuousAt (fun p : Domain ↦ (seamFiveCoord p).2) d := coord_continuous.snd.continuousAt
  have hh : ContinuousAt (fun p : Domain ↦ Complex.sqrt ((seamFiveCoord p).2)) d :=
    ContinuousAt.comp (g := Complex.sqrt) (f := fun p : Domain ↦ (seamFiveCoord p).2) hc hb
  exact hh.neg

theorem continuous_normal : Continuous normal :=
  ((coord_continuous.fst.neg).sub continuous_const).div
    (contDiff_seamZeroRadius.continuous.comp continuous_sheet) (fun d ↦ seamZeroRadius_ne_zero (sheet_avoids d).2.1)

/-- The physical entry condition defines an open subset of seam-five parameters. -/
theorem isOpen_entry : IsOpen {d : Domain | ‖normal d‖ < 5} :=
  isOpen_lt continuous_normal.norm continuous_const

private theorem phase_continuous : Continuous (fun d : Domain ↦ (phase d : ℂ)) :=
  continuous_normal.div (Complex.continuous_ofReal.comp continuous_normal.norm)
    (fun d ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (normal_ne_zero d)))

private theorem receivingRadius_continuous : Continuous (fun p : Domain × ℝ ↦ receivingRadius p.1 p.2) := by
  have ha : Continuous (fun p : Domain × ℝ ↦ ‖sheet p.1 - 1‖ ^ 2) :=
    ((continuous_sheet.comp continuous_fst).sub continuous_const).norm.pow _
  have ht : Continuous (fun p : Domain × ℝ ↦ fiberSeamRadius ((pants p.1) : ℂ) p.2) :=
    (continuous_const.mul (contDiff_unitSigmoid.continuous.comp continuous_snd)).mul
      (contDiff_pantsTaper.continuous.comp (continuous_sheet.comp continuous_fst).neg)
  exact contDiffOn_seamZeroTaperRadius.continuousOn.comp_continuous (ha.prodMk ht) fun p ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (fiberSeamRadius_pos (pants p.1).property p.2)

/-- The connector varies jointly continuously in the incoming physical
parameters, receiving height, and interpolation time. -/
theorem continuous_path :
    Continuous (fun p : (Entry × ℝ) × I ↦ path p.1.1 p.1.2 p.2) := by
  have hd : Continuous (fun p : (Entry × ℝ) × I ↦ p.1.1.val) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have hl : Continuous (fun p : (Entry × ℝ) × I ↦ p.1.2) := continuous_snd.comp continuous_fst
  have ht : Continuous (fun p : (Entry × ℝ) × I ↦ (p.2 : ℝ)) := continuous_subtypeVal.comp continuous_snd
  have hr : Continuous (fun p : (Entry × ℝ) × I ↦ receivingRadius p.1.1.val p.1.2) :=
    Continuous.comp (g := fun w : Domain × ℝ ↦ receivingRadius w.1 w.2)
      (f := fun p : (Entry × ℝ) × I ↦ (p.1.1.val,p.1.2)) receivingRadius_continuous (hd.prodMk hl)
  have h0 : Continuous (fun p : (Entry × ℝ) × I ↦ ‖normal p.1.1.val‖) := (continuous_normal.comp hd).norm
  have hline : Continuous (fun p : (Entry × ℝ) × I ↦
      AffineMap.lineMap ‖normal p.1.1.val‖ (receivingRadius p.1.1.val p.1.2) (p.2 : ℝ)) := by
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop (disch := assumption)
  have hc : Continuous (fun p : (Entry × ℝ) × I ↦ coords p.1.1 p.1.2 p.2) :=
    ((Complex.continuous_ofReal.comp hline).mul (phase_continuous.comp hd)).prodMk
      (continuous_sheet.comp hd)
  change Continuous (fun p : (Entry × ℝ) × I ↦ (Z).symm (coords p.1.1 p.1.2 p.2))
  exact ContinuousOn.comp_continuous (g := (Z).symm)
    (f := fun p : (Entry × ℝ) × I ↦ coords p.1.1 p.1.2 p.2) (Z).continuousOn_symm hc
    (fun p ↦ coords_mem p.1.1 p.1.2 p.2)

/-- Native seam-five base tends to the missing value when its pants coordinate tends to one. -/
theorem base_tendsto {ι : Type*} {l : Filter ι} (d : ι → Domain)
    (h : Tendsto (fun j ↦ ((d j).2.1 : ℂ)) l (𝓝 1)) :
    Tendsto (fun j ↦ (seamFiveCoord (d j)).2) l (𝓝 1) := by
  have hn := (h.sub_const 1).norm
  simp only [sub_self,norm_zero] at hn
  have ht := hn.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with j hj
  rw [dist_eq_norm]
  have hr := baseSeamRadius_pos (d j).2.1.property (d j).2.2
  have he : ‖(seamFiveCoord (d j)).2 - 1‖ = baseSeamRadius (d j).2.1 (d j).2.2 := by
    simp [seamFiveCoord,Real.norm_of_nonneg hr.le]
  rw [he]
  have hb := baseSeamRadius_lt_bound (d j).2.1.property (d j).2.2
  have hu := pantsTaper_le_sub_one_sq ((d j).2.1 : ℂ)
  have hp := pantsTaper_nonneg ((d j).2.1 : ℂ)
  change ‖((d j).2.1 : ℂ) - 1‖ ^ 2 < ε at hj
  linarith

private theorem sheet_at_one {ι : Type*} {l : Filter ι} {w : ι → ℂ} (h : Tendsto w l (𝓝 1)) :
    Tendsto (fun j ↦ -Complex.sqrt (w j)) l (𝓝 (-1)) := by
  have hc : ContinuousAt Complex.sqrt 1 :=
    (contDiffAt_halfTurnRoot (show (1 : ℂ) ∈ Complex.slitPlane from Or.inl (by norm_num))).continuousAt
  have hs : Tendsto (fun j ↦ Complex.sqrt (w j)) l (𝓝 (Complex.sqrt 1)) := hc.tendsto.comp h
  rw [Complex.sqrt_one] at hs
  exact hs.neg

/-- Along native pants approaching one, the stationary fiber approaches the physical puncture `-1`. -/
theorem fiber_at_one {ι : Type*} {l : Filter ι} {z : ι → ℂ} (h : Tendsto z l (𝓝 1)) :
    Tendsto (fun j ↦ seamFiveFiberMap (z j)) l (𝓝 (-1)) := by
  have ho : ContinuousAt outerFiberMap 1 := contDiffOn_outerFiberMap.continuousOn.continuousAt
    (isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 by norm_num))
  have hf : ContinuousAt seamFiveFiberMap 1 := continuousAt_const.sub ho
  have he : seamFiveFiberMap 1 = -1 := by norm_num [seamFiveFiberMap,outerFiberMap]
  rw [← he]
  exact hf.tendsto.comp h

private theorem normal_at_mark {ι : Type*} {l : Filter ι} {f s : ι → ℂ}
    (hf : Tendsto f l (𝓝 (-1))) (hs : Tendsto s l (𝓝 (-1))) :
    Tendsto (fun j ↦ (-(f j) - 1) / seamZeroRadius (s j)) l (𝓝 0) := by
  have hn : Tendsto (fun j ↦ -(f j) - 1) l (𝓝 0) := by
    simpa only [neg_neg,sub_self] using hf.neg.sub_const 1
  have hr : Tendsto (fun j ↦ seamZeroRadius (s j)) l (𝓝 (seamZeroRadius (-1))) :=
    contDiff_seamZeroRadius.continuous.continuousAt.tendsto.comp hs
  have hh : Tendsto (fun j ↦ (-(f j) - 1) / seamZeroRadius (s j)) l (𝓝 (0 / seamZeroRadius (-1))) :=
    hn.div hr (seamZeroRadius_ne_zero (by norm_num : (-1 : ℂ) ≠ 1))
  simpa only [zero_div] using hh

/-- At the stationary pants cusp about one, the negative lifted base
approaches −1 and the extended seam-zero normal tends to zero. -/
theorem sheet_normal_tendsto {ι : Type*} {l : Filter ι} (d : ι → Domain)
    (h : Tendsto (fun j ↦ ((d j).2.1 : ℂ)) l (𝓝 1)) :
    Tendsto (fun j ↦ sheet (d j)) l (𝓝 (-1)) ∧ Tendsto (fun j ↦ normal (d j)) l (𝓝 0) := by
  have hs : Tendsto (fun j ↦ sheet (d j)) l (𝓝 (-1)) :=
    sheet_at_one (w := fun j ↦ (seamFiveCoord (d j)).2) (base_tendsto d h)
  have hf : Tendsto (fun j ↦ (seamFiveCoord (d j)).1) l (𝓝 (-1)) :=
    fiber_at_one (z := fun j ↦ ((d j).2.1 : ℂ)) h
  exact ⟨hs, normal_at_mark (f := fun j ↦ (seamFiveCoord (d j)).1) (s := fun j ↦ sheet (d j)) hf hs⟩

/-- Along every actual polygon-zero strip-7 exit family tending to the inner
cap radius, the receiving seam-zero chart condition eventually holds. -/
theorem eventually_stripSevenExit_entry {ι : Type*} {l : Filter ι}
    (s : ι → CableBar.cuffRegion CableBar.fixedCuffBase) (h : ι → CableBar.Band) (a b : ℤ)
    (hd : Tendsto (fun j ↦ CableBar.cuffDepth (s j)) l (𝓝 0)) :
    ∀ᶠ j in l, ‖normal (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j))‖ < 5 := by
  have hn := (sheet_normal_tendsto _ (FourBarAttachment.polygonZeroStripSevenExit_tendsto_one s h a b hd)).2.norm
  rw [norm_zero] at hn
  exact hn.eventually_lt_const (by norm_num)

private theorem uniform_depth {X : Type*} (δ : X → ℝ) (P : X → Prop)
    (hδ : ∀ x, 0 < δ x) (he : ∀ᶠ x in comap δ (𝓝 0), P x) :
    ∃ ε > 0, ∀ x, δ x < ε → P x := by
  obtain ⟨U,hU,hsub⟩ := he
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,hε,fun x hx ↦ hsub (show x ∈ δ ⁻¹' U from hs ?_)⟩
  change dist (δ x) 0 < ε
  simpa only [Real.dist_eq,sub_zero,abs_of_pos (hδ x)] using hx

/-- There is a single positive cuff depth on which all section angles
and all bands of the strip-seven exits enter the receiving chart. -/
theorem exists_stripSevenExit_entry_depth (a b : ℤ) :
    ∃ ε > 0, ∀ (s : CableBar.cuffRegion CableBar.fixedCuffBase) (h : CableBar.Band), CableBar.cuffDepth s < ε →
      ‖normal (FourBarAttachment.polygonZeroStripSevenExit a b s h)‖ < 5 := by
  let δ (p : CableBar.cuffRegion CableBar.fixedCuffBase × CableBar.Band) := CableBar.cuffDepth p.1
  let P (p : CableBar.cuffRegion CableBar.fixedCuffBase × CableBar.Band) :=
    ‖normal (FourBarAttachment.polygonZeroStripSevenExit a b p.1 p.2)‖ < 5
  have he : ∀ᶠ p in comap δ (𝓝 0), P p :=
    eventually_stripSevenExit_entry (l := comap δ (𝓝 0)) Prod.fst Prod.snd a b tendsto_comap
  obtain ⟨ε,hε,hs⟩ := uniform_depth δ P (fun p ↦ (CableBar.cuffDepth_bounds p.1).1) he
  exact ⟨ε,hε,fun s h hh ↦ hs (s,h) hh⟩

end ExoticS4.KnotBar.StripSevenTwoConnector


namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "T" => threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "A" => CableHandleAttachment.handlesMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
local notation "C₂" => barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "C₄" => barZeroThreeBasedCover H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "ov" => barOverlapImage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "outgoing" => polygonZeroStripSevenExit (a₄₅ 1) (b₄₅ 1)

/-- The physical connector from the strip-7 exit on seam five to the
seam-zero collar in the 03 overlap, on the open incoming chart. -/
def polygonZeroSevenToTwo (s : cuffRegion fixedCuffBase) (h : Band) (level : ℝ)
    (he : ‖StripSevenTwoConnector.normal (outgoing s h)‖ < 5) :
    Path (j (seamFiveCollar (outgoing s h))) (j (seamZeroBarCollar (StripSevenTwoConnector.target (outgoing s h) level))) :=
  (StripSevenTwoConnector.path ⟨outgoing s h,he⟩ level).map (j).continuous

local notation "connector" => polygonZeroSevenToTwo H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The actual endpoints land in the two bar overlap components for the
consecutive polygon-zero passages, and all intervening points lie in the core. -/
theorem polygonZeroSevenToTwo_placement (s : cuffRegion fixedCuffBase) (h : Band) (level : ℝ)
    (he : ‖StripSevenTwoConnector.normal (outgoing s h)‖ < 5) :
    j (seamFiveCollar (outgoing s h)) ∈ ov (s.val,h) (stripBar 7) (stripSides 7 false).2 ∧
    j (seamZeroBarCollar (StripSevenTwoConnector.target (outgoing s h) level)) ∈
      ov (s.val,h) (stripBar 2) (stripSides 2 true).1 ∧
    ∀ t, connector s h level he t ∈ range j := by
  let d := outgoing s h
  let p := StripSevenTwoConnector.target d level
  refine ⟨?_, ?_,fun t ↦ mem_range_self (StripSevenTwoConnector.path ⟨d,he⟩ level t)⟩
  · let u := BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂ (seamFiveCollar d)
    have hm : u ∈ (C₂).overlaps.regions 1 := ⟨d,rfl⟩
    exact ⟨⟨u,hm⟩,congrArg ((T).comp A) (OpenGlue.inl_eq_inr ((C₂).overlaps.region_subset_source 1 hm)).symm⟩
  · let u := CableHandleAttachment.coreMap H₁₂ roundedProductBarPiece a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars (seamZeroBarCollar p)
    have hm : u ∈ (C₄ (s.val,h)).overlaps.regions 0 := ⟨p,rfl⟩
    exact ⟨⟨u,hm⟩, (OpenGlue.inl_eq_inr ((C₄ (s.val,h)).overlaps.region_subset_source 0 hm)).symm⟩

/-- With basing tails in the original core, this actual inter-strip
connector contributes the identity to the polygon word. -/
theorem polygonZeroSevenToTwo_reading (s : cuffRegion fixedCuffBase) (h : Band) (level : ℝ)
    (he : ‖StripSevenTwoConnector.normal (outgoing s h)‖ < 5)
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0)
    (α : Path (j oBase) (j (seamFiveCollar (outgoing s h))))
    (β : Path (j oBase) (j (seamZeroBarCollar (StripSevenTwoConnector.target (outgoing s h) level))))
    (hα : ∀ t, α t ∈ range j) (hβ : ∀ t, β t ∈ range j) :
    toLoop (Path.Homotopic.Quotient.mk α ▷ Path.Homotopic.Quotient.mk (connector s h level he) ▷
      (Path.Homotopic.Quotient.mk β).symm) = 1 :=
  coreConnector_reading H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val,h) h₁₂ h₄₅ h₀₃ α _ β hα
    (polygonZeroSevenToTwo_placement _ _ _ _ _ _ _ _ s h level he).2.2 hβ

end ExoticS4.KnotBar.FourBarAttachment
