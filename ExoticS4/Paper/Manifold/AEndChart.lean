/-
The global framed A-end chart in the corner-filled bundle.
-/
module

public import ExoticS4.Paper.Manifold.AEndBlockCharts

/-!
# Seam 3 in the actual slit gluing

The global coordinates are `(a,w)`, where the pure half-turn's fiber
coordinate on a slit is `g = 1 + a √w`. The punctures become `a = 0` and
`a² w = 4`; the full range has `1 < ‖w‖`. The original bundle's two slit
blocks have these coordinates by the exact equations of X l.473–504.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- Read the corner-filled atlas on its underlying open-gluing type. -/
local instance aEndOSpaceCharted : ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

/-- Use the smooth structure of the corner-filled atlas on the open gluing. -/
local instance aEndOSpaceManifold : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

/-- The framed isotopy obtained by integrating the finite disk comparison and
correcting its endpoint (X l.492–504). -/
def aEndFramedIsotopy : AEndFramedIsotopy :=
  Classical.choice nonempty_aEndFramedIsotopy

/-- The entire pure half-turn collar, with the three finite punctures expressed
in base-root coordinates (X l.492–504). -/
def aEndModelRegion : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | 1 < ‖p.2‖ ∧ p.1 ≠ 0 ∧ p.1 ^ 2 * p.2 ≠ 4},
    (isOpen_lt continuous_const continuous_snd.norm).inter
      ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun ((continuous_fst.pow 2).mul continuous_snd) continuous_const))⟩

/-- The right half-twist fixes the first puncture and exchanges the other two. -/
theorem rightHalfTwist_punctures :
    rightHalfTwist (-1) = -1 ∧ rightHalfTwist 1 = 3 ∧ rightHalfTwist 3 = 1 := by
  unfold rightHalfTwist twistProfile
  refine ⟨twist_of_ge 2 _ twistProfile_lt (by norm_num), ?_, ?_⟩
  · rw [twist_of_le 2 _ twistProfile_lt (by norm_num), Complex.exp_pi_mul_I]
    norm_num
  · rw [twist_of_le 2 _ twistProfile_lt (by norm_num), Complex.exp_pi_mul_I]
    norm_num

private theorem rightTwist_notMem_iff (z : ℂ) :
    rightHalfTwist z ∉ punctures ↔ z ∉ punctures := by
  obtain ⟨hp, hq, hy⟩ := rightHalfTwist_punctures
  have hinj : Function.Injective rightHalfTwist := twist_injective 2 Real.pi twistProfile
  constructor
  · intro h hz
    apply h
    rcases (show z = -1 ∨ z = 1 ∨ z = 3 by simpa [punctures] using hz) with rfl | rfl | rfl
    all_goals simp [punctures, hp, hq, hy]
  · intro h hz
    apply h
    simp only [punctures, mem_insert_iff, mem_singleton_iff] at hz ⊢
    rcases hz with h' | h' | h'
    · exact Or.inl (hinj (h'.trans hp.symm))
    · exact Or.inr (Or.inr (hinj (h'.trans hy.symm)))
    · exact Or.inr (Or.inl (hinj (h'.trans hq.symm)))

private theorem halfTwist_neg_notMem_iff (z : ℂ) :
    halfTwist (-1) z ∉ punctures ↔ z ∉ punctures := by
  refine ⟨fun h => ?_, halfTwist_notMem (.inr rfl)⟩
  simpa only [halfTwist, neg_one_mul, one_mul, twist_twist_neg] using halfTwist_notMem (.inl rfl) h

private theorem fullTwist_neg_notMem_iff (z : ℂ) :
    fullTwist (-1) z ∉ punctures ↔ z ∉ punctures := by
  refine ⟨fun h => ?_, fullTwist_notMem (.inr rfl)⟩
  simpa only [fullTwist, neg_one_mul, one_mul, twist_twist_neg] using fullTwist_notMem (.inl rfl) h

private theorem framed_notMem_iff (K : AEndFramedIsotopy) (s : ℝ) (z : ℂ) :
    K.motion.atTime s z ∉ punctures ↔ z ∉ punctures := by
  constructor
  · intro h hz
    exact h ((K.fixed s z hz).symm ▸ hz)
  · intro h hz
    have he := K.fixed s (K.motion.atTime s z) hz
    exact h ((K.motion.atTime s).injective he ▸ hz)

private theorem aEndFirstSector_notMem (K : AEndFramedIsotopy) (w g : ℂ) :
    aEndFirstSector K w g ∉ punctures ↔ g ∉ punctures := by
  unfold aEndFirstSector
  split <;> simp only [aEndReturn, halfTwist_neg_notMem_iff, fullTwist_neg_notMem_iff,
    rightTwist_notMem_iff, framed_notMem_iff]

private theorem aEndSecondSector_notMem (K : AEndFramedIsotopy) (w g : ℂ) :
    aEndSecondSector K w g ∉ punctures ↔ g ∉ punctures := by
  unfold aEndSecondSector
  split <;> simp only [aEndReturn, halfTwist_neg_notMem_iff, fullTwist_neg_notMem_iff,
    rightTwist_notMem_iff, framed_notMem_iff]

private theorem aEnd_affine_notMem {a r w : ℂ} (hr : r ^ 2 = w) (hw : w ≠ 0) :
    1 + a * r ∉ punctures ↔ a ≠ 0 ∧ a ^ 2 * w ≠ 4 := by
  have hr' : r ≠ 0 := fun h => hw (hr.symm.trans (by simp [h]))
  have hpow : a ^ 2 * w = 4 ↔ a * r = 2 ∨ a * r = -2 := by
    rw [← hr, ← mul_pow, show (4 : ℂ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  have hp : 1 + a * r = -1 ↔ a * r = -2 := by
    constructor <;> intro h <;> linear_combination h
  have hq : 1 + a * r = 1 ↔ a = 0 := by
    have he : 1 + a * r = 1 ↔ a * r = 0 := by
      constructor <;> intro h <;> linear_combination h
    rw [he, mul_eq_zero, or_iff_left hr']
  have hy : 1 + a * r = 3 ↔ a * r = 2 := by
    constructor <;> intro h <;> linear_combination h
  simp only [punctures, mem_insert_iff, mem_singleton_iff, hp, hq, hy, ne_eq, hpow]
  tauto

/-- The two sector charts restricted to the original punctured bundle blocks. -/
def aEndBlockAChart (K : AEndFramedIsotopy) : OpenPartialHomeomorph blockA (ℂ × ℂ) :=
  (aEndFirstCoordinates K).subtypeRestr inferInstance

/-- The A-end coordinates restricted to the second punctured slit block. -/
def aEndBlockBChart (K : AEndFramedIsotopy) : OpenPartialHomeomorph blockB (ℂ × ℂ) :=
  (aEndSecondCoordinates K).subtypeRestr inferInstance

theorem aEndBlockAChart_source (K : AEndFramedIsotopy) (x : blockA) :
    x ∈ (aEndBlockAChart K).source ↔ 1 < ‖(x : ℂ × ℂ).2‖ := by
  rw [aEndBlockAChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
  change (x : ℂ × ℂ) ∈ (aEndFirstCoordinates K).target ↔ _
  exact ((aEndFirstCoordinates_target K _).trans (and_iff_left x.property.2))

theorem aEndBlockBChart_source (K : AEndFramedIsotopy) (x : blockB) :
    x ∈ (aEndBlockBChart K).source ↔ 1 < ‖(x : ℂ × ℂ).2‖ := by
  rw [aEndBlockBChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
  change (x : ℂ × ℂ) ∈ (aEndSecondCoordinates K).target ↔ _
  exact ((aEndSecondCoordinates_target K _).trans (and_iff_left x.property.2))

theorem aEndBlockAChart_target (K : AEndFramedIsotopy) (p : ℂ × ℂ) :
    p ∈ (aEndBlockAChart K).target ↔ p ∈ aEndModelRegion ∧ p.2 ∈ baseA := by
  rw [aEndBlockAChart, OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    blockA.openPartialHomeomorphSubtypeCoe_target, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h, ha⟩
    obtain ⟨hr, hb⟩ := (aEndFirstCoordinates_target K p).1 h
    rw [aEndFirstCoordinates_symm K h] at ha
    have hp := (aEndFirstSector_notMem K _ _).1 ha.1
    exact ⟨⟨hr, (aEnd_affine_notMem (aEndLeftRoot_sq p.2)
      (norm_pos_iff.mp (by linarith))).1 hp⟩, hb⟩
  · rintro ⟨⟨hr, h⟩, hb⟩
    have ht := (aEndFirstCoordinates_target K p).2 ⟨hr, hb⟩
    refine ⟨ht, ?_⟩
    rw [aEndFirstCoordinates_symm K ht]
    exact ⟨(aEndFirstSector_notMem K _ _).2 ((aEnd_affine_notMem (aEndLeftRoot_sq p.2)
      (norm_pos_iff.mp (by linarith))).2 h), hb⟩

theorem aEndBlockBChart_target (K : AEndFramedIsotopy) (p : ℂ × ℂ) :
    p ∈ (aEndBlockBChart K).target ↔ p ∈ aEndModelRegion ∧ p.2 ∈ baseB := by
  rw [aEndBlockBChart, OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    blockB.openPartialHomeomorphSubtypeCoe_target, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h, ha⟩
    obtain ⟨hr, hb⟩ := (aEndSecondCoordinates_target K p).1 h
    rw [aEndSecondCoordinates_symm K h] at ha
    have hp := (aEndSecondSector_notMem K _ _).1 ha.1
    exact ⟨⟨hr, (aEnd_affine_notMem (aEndSecondRoot_sq p.2)
      (norm_pos_iff.mp (by linarith))).1 hp⟩, hb⟩
  · rintro ⟨⟨hr, h⟩, hb⟩
    have ht := (aEndSecondCoordinates_target K p).2 ⟨hr, hb⟩
    refine ⟨ht, ?_⟩
    rw [aEndSecondCoordinates_symm K ht]
    exact ⟨(aEndSecondSector_notMem K _ _).2 ((aEnd_affine_notMem (aEndSecondRoot_sq p.2)
      (norm_pos_iff.mp (by linarith))).2 h), hb⟩

private theorem aEndBlockA_base (K : AEndFramedIsotopy) {x : blockA}
    (hx : x ∈ (aEndBlockAChart K).source) :
    (aEndBlockAChart K x).2 = (x : ℂ × ℂ).2 := by
  have hx' : (x : ℂ × ℂ) ∈ (aEndFirstCoordinates K).source := by
    simpa only [aEndBlockAChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have h := (aEndFirstCoordinates K).map_source hx'
  have he := (aEndFirstCoordinates_symm K h).symm.trans ((aEndFirstCoordinates K).left_inv hx')
  have hsecond := congrArg (Prod.snd : ℂ × ℂ → ℂ) he
  exact hsecond

private theorem aEndBlockB_base (K : AEndFramedIsotopy) {x : blockB}
    (hx : x ∈ (aEndBlockBChart K).source) :
    (aEndBlockBChart K x).2 = (x : ℂ × ℂ).2 := by
  have hx' : (x : ℂ × ℂ) ∈ (aEndSecondCoordinates K).source := by
    simpa only [aEndBlockBChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  have h := (aEndSecondCoordinates K).map_source hx'
  have he := (aEndSecondCoordinates_symm K h).symm.trans ((aEndSecondCoordinates K).left_inv hx')
  have hsecond := congrArg (Prod.snd : ℂ × ℂ → ℂ) he
  exact hsecond

theorem aEndBlock_agree (K : AEndFramedIsotopy) (x : blockA)
    (hx : x ∈ bundleGlue.source) (ha : x ∈ (aEndBlockAChart K).source)
    (_hb : bundleGlue x ∈ (aEndBlockBChart K).source) :
    aEndBlockAChart K x = aEndBlockBChart K (bundleGlue x) := by
  let p := aEndBlockAChart K x
  have hw : p.2 = (x : ℂ × ℂ).2 := aEndBlockA_base K ha
  have ha' : (x : ℂ × ℂ) ∈ (aEndFirstCoordinates K).source := by
    simpa only [aEndBlockAChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using ha
  have hA : p ∈ (aEndFirstCoordinates K).target := (aEndFirstCoordinates K).map_source ha'
  have hB : p ∈ (aEndSecondCoordinates K).target := by
    apply (aEndSecondCoordinates_target K p).2
    rw [hw]
    exact ⟨(aEndBlockAChart_source K x).1 ha,
      (mem_baseA_and_baseB.mpr hx.2).2⟩
  have hAx : (aEndFirstCoordinates K).symm p = (x : ℂ × ℂ) :=
    (aEndFirstCoordinates K).left_inv ha'
  have hBx : (aEndSecondCoordinates K).symm p = (bundleGlue x : ℂ × ℂ) := by
    rw [aEndSecondCoordinates_symm K hB, bundleGlue_apply hx, ← hAx,
      aEndFirstCoordinates_symm K hA]
    exact Prod.ext (aEndSector_agree K (hw.symm ▸ hx.2.2) (hw.symm ▸ hx.2.1) p.1).symm rfl
  change p = aEndSecondCoordinates K (bundleGlue x : ℂ × ℂ)
  rw [← hBx, (aEndSecondCoordinates K).right_inv hB]

theorem aEndBlock_inj (K : AEndFramedIsotopy) (x : blockA)
    (ha : x ∈ (aEndBlockAChart K).source) (y : blockB) (hb : y ∈ (aEndBlockBChart K).source)
    (he : aEndBlockAChart K x = aEndBlockBChart K y) :
    x ∈ bundleGlue.source ∧ bundleGlue x = y := by
  have hw : (x : ℂ × ℂ).2 = (y : ℂ × ℂ).2 :=
    (aEndBlockA_base K ha).symm.trans ((congrArg Prod.snd he).trans (aEndBlockB_base K hb))
  have hs : x ∈ bundleGlue.source :=
    ⟨x.property.1, mem_baseA_and_baseB.mp ⟨x.property.2, hw ▸ y.property.2⟩⟩
  have hc : bundleGlue x ∈ (aEndBlockBChart K).source := by
    rw [aEndBlockBChart_source]
    simpa only [bundleGlue_apply hs] using (aEndBlockAChart_source K x).1 ha
  exact ⟨hs, (aEndBlockBChart K).injOn hc hb ((aEndBlock_agree K x hs ha hc).symm.trans he)⟩

/-- The common coordinates across all four overlaps of the original bundle. -/
def aEndBundleChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph (aEndBlockAChart aEndFramedIsotopy)
    (aEndBlockBChart aEndFramedIsotopy)
    (aEndBlock_agree aEndFramedIsotopy) (aEndBlock_inj aEndFramedIsotopy)

/-- Throughout the bundle chart the second coordinate is the original base. -/
theorem aEndBundleChart_snd {x : BundleSpace} (hx : x ∈ aEndBundleChart.source) :
    (aEndBundleChart x).2 = BundleSpace.proj x := by
  rw [aEndBundleChart, OpenGlue.partialHomeomorph_source] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have hchart : aEndBundleChart (OpenGlue.inl bundleGlue p) = (aEndBlockAChart aEndFramedIsotopy) p :=
      OpenGlue.partialHomeomorph_inl _ _ (aEndBlock_agree aEndFramedIsotopy) (aEndBlock_inj aEndFramedIsotopy) hp
    rw [hchart]
    exact aEndBlockA_base _ hp
  · have hchart : aEndBundleChart (OpenGlue.inr bundleGlue p) = (aEndBlockBChart aEndFramedIsotopy) p :=
      OpenGlue.partialHomeomorph_inr _ _ (aEndBlock_agree aEndFramedIsotopy) (aEndBlock_inj aEndFramedIsotopy) hp
    rw [hchart]
    exact aEndBlockB_base _ hp

/-- The actual global A-end chart in `OSpace`, including both fixed holes
and both branches of the exchanged hole (X l.492–504). -/
def aEndChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans aEndBundleChart

theorem aEndBundleChart_target : aEndBundleChart.target = aEndModelRegion := by
  rw [aEndBundleChart, OpenGlue.partialHomeomorph_target]
  ext p
  rw [mem_union, aEndBlockAChart_target, aEndBlockBChart_target, ← and_or_left]
  refine and_iff_left_of_imp fun hp => ?_
  have hw := hp.1
  have h01 : p.2 ≠ 0 ∧ p.2 ≠ 1 := by
    constructor <;> intro he <;> norm_num [he] at hw
  rw [← mem_union, baseA_union_baseB]
  exact h01

theorem aEndChart_target : aEndChart.target = aEndModelRegion := by
  simpa only [aEndChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ] using
    aEndBundleChart_target

private theorem aEndBundleChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      aEndBundleChart aEndBundleChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ aEndBundleChart.symm aEndBundleChart.target := by
  let hA := aEndFirstCoordinates_smooth aEndFramedIsotopy
  let hB := aEndSecondCoordinates_smooth aEndFramedIsotopy
  exact ⟨OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
      ((aEndFirstCoordinates _).contMDiffOn_subtypeRestr inferInstance hA.1.contMDiffOn)
      ((aEndSecondCoordinates _).contMDiffOn_subtypeRestr inferInstance hB.1.contMDiffOn),
    OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _
      ((aEndFirstCoordinates _).contMDiffOn_subtypeRestr_symm inferInstance hA.2.contMDiffOn)
      ((aEndSecondCoordinates _).contMDiffOn_subtypeRestr_symm inferInstance hB.2.contMDiffOn)⟩

/-- The global chart and its inverse are smooth in the existing four-manifold
atlas (X l.492–504). -/
theorem aEndChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ aEndChart aEndChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ aEndChart.symm aEndChart.target := by
  refine ⟨aEndBundleChart_smooth.1.comp' contMDiffOn_bundleInclusion_symm, ?_⟩
  have h : aEndChart.target = aEndBundleChart.target :=
    aEndChart_target.trans aEndBundleChart_target.symm
  rw [h]
  exact (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
    OSpace.contMDiffOn_fillGlue_symm).contMDiff.comp_contMDiffOn aEndBundleChart_smooth.2

end ExoticS4.KnotBar
