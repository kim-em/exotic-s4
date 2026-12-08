/-
The two node slots across the original slit-block bundle.
-/
module

public import ExoticS4.Paper.Manifold.NodeSlotCoordinates
public import ExoticS4.Paper.Manifold.SeamSeven

/-!
# The node slots `4|6` and `5|7`

The two angular chart formulas glue across each entire node annulus. The
annuli extend from the outer part of the rigid rotating disk to the inner part
of the stationary region. Both charts have a full product range in the
corner-filled manifold (X l.505–511, 537–539).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- The underlying corner gluing uses the `OSpace` atlas. -/
noncomputable local instance nodeSlotsChartedSpace : ChartedSpace (ℂ × ℂ) (OpenGlue fillGlue) :=
  inferInstanceAs (ChartedSpace (ℂ × ℂ) OSpace)

/-- The underlying corner gluing has the `OSpace` smooth structure. -/
local instance nodeSlotsIsManifold : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue fillGlue) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace)

/-- The part of the first base slit over a given node annulus. -/
noncomputable def nodeSlotBaseA (b : ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨baseA ∩ baseEndAnnulus b, isOpen_baseA.inter (baseEndAnnulus b).isOpen⟩

/-- The part of the second base slit over a given node annulus. -/
noncomputable def nodeSlotBaseB (b : ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨baseB ∩ baseEndAnnulus b, isOpen_baseB.inter (baseEndAnnulus b).isOpen⟩

private noncomputable def nodeBlock (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (c : ℂ) (V : TopologicalSpace.Opens ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ V) :
    OpenPartialHomeomorph B (ℂ × ℂ) :=
  (nodeFrameChart c V θ h).subtypeRestr inferInstance

private theorem nodeBlock_apply (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (c : ℂ) (V : TopologicalSpace.Opens ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ V) (x : B) :
    nodeBlock B c V θ h x = nodeFrame c θ x := by
  change nodeFrameChart c V θ h x = _
  rw [nodeFrameChart_apply]

private theorem nodeBlock_source (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (c : ℂ) (V : TopologicalSpace.Opens ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ V) (x : B) :
    x ∈ (nodeBlock B c V θ h).source ↔
      (x : ℂ × ℂ).1 ∈ nodeAnnulus c ∧ (x : ℂ × ℂ).2 ∈ V := by
  rw [nodeBlock, OpenPartialHomeomorph.subtypeRestr_source, nodeFrameChart_source]
  rfl

private theorem nodeBlock_target (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (c : ℂ) (V : TopologicalSpace.Opens ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ V)
    (hB : ((nodeAnnulus c : Set ℂ) ×ˢ (V : Set ℂ)) ⊆ B) :
    (nodeBlock B c V θ h).target = (nodeAnnulus c : Set ℂ) ×ˢ (V : Set ℂ) := by
  let e := nodeFrameChart c V θ h
  rw [← nodeFrameChart_target c V θ h]
  apply subset_antisymm (e.subtypeRestr_target_subset _) ?_
  intro q hq
  have hs : e.symm q ∈ B := hB (by simpa only [e, nodeFrameChart_source] using e.map_target hq)
  exact (e.right_inv hq) ▸ e.map_subtype_source (inferInstance : Nonempty B)
    (x := ⟨e.symm q, hs⟩) (e.map_target hq)

private theorem nodeBlock_smooth (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (c : ℂ) (V : TopologicalSpace.Opens ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ V) :
    let e := nodeBlock B c V θ h
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target :=
  let e := nodeFrameChart c V θ h
  let hs := nodeFrameChart_smooth c V θ h
  ⟨e.contMDiffOn_subtypeRestr inferInstance hs.1.contMDiffOn,
    e.contMDiffOn_subtypeRestr_symm inferInstance hs.2.contMDiffOn⟩

private noncomputable def frameA (c b : ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ (nodeSlotBaseA b)) :
    OpenPartialHomeomorph blockA (ℂ × ℂ) := nodeBlock blockA c (nodeSlotBaseA b) θ h

private noncomputable def frameB (c b : ℂ) (θ : ℂ → ℝ) (h : ContDiffOn ℝ ∞ θ (nodeSlotBaseB b)) :
    OpenPartialHomeomorph blockB (ℂ × ℂ) := nodeBlock blockB c (nodeSlotBaseB b) θ h

variable (c b : ℂ) (θA θB : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ θA (nodeSlotBaseA b)) (hB : ContDiffOn ℝ ∞ θB (nodeSlotBaseB b))
  (hFrame : ∀ {f w : ℂ}, w ∈ baseEndAnnulus b → w.im ≠ 0 →
    nodeFrame c θA (f, w) = nodeFrame c θB (pw (-1) w f, w))

include hA hB hFrame in
private theorem node_agree (x : blockA) (hx : x ∈ bundleGlue.source)
    (h₁ : x ∈ (frameA c b θA hA).source) (_h₂ : bundleGlue x ∈ (frameB c b θB hB).source) :
    frameA c b θA hA x = frameB c b θB hB (bundleGlue x) := by
  rw [frameA, frameB, nodeBlock_apply, nodeBlock_apply, bundleGlue_apply hx]
  exact hFrame ((nodeBlock_source blockA c (nodeSlotBaseA b) θA hA x).1 h₁).2.2 hx.2.2

include hA hB hFrame in
private theorem node_inj (x : blockA) (hx : x ∈ (frameA c b θA hA).source)
    (y : blockB) (hy : y ∈ (frameB c b θB hB).source)
    (h : frameA c b θA hA x = frameB c b θB hB y) :
    x ∈ bundleGlue.source ∧ bundleGlue x = y := by
  have hp := (nodeBlock_source blockA c (nodeSlotBaseA b) θA hA x).1 hx
  have hw : (x : ℂ × ℂ).2 = (y : ℂ × ℂ).2 := by
    simpa only [frameA, frameB, nodeBlock_apply, nodeFrame] using congrArg Prod.snd h
  have hx' : x ∈ bundleGlue.source := ⟨x.property.1,
    mem_baseA_and_baseB.1 ⟨x.property.2, hw ▸ y.property.2⟩⟩
  have hg : bundleGlue x ∈ (frameB c b θB hB).source := by
    apply (nodeBlock_source blockB c (nodeSlotBaseB b) θB hB (bundleGlue x)).2
    have he : nodeFrame c θA x = nodeFrame c θB (bundleGlue x) := by
      rw [bundleGlue_apply hx']
      exact hFrame hp.2.2 hx'.2.2
    have hr := congrArg (fun p : ℂ × ℂ ↦ ‖p.1 - c‖) he
    simp only [nodeFrame_radius] at hr
    refine ⟨?_, (bundleGlue x).property.2, ?_⟩
    · change (5 / 4 : ℝ) < ‖((bundleGlue x : blockB) : ℂ × ℂ).1 - c‖ ∧ _
      rw [← hr]
      exact hp.1
    · rw [BundleSpace.bundleGlue_apply_snd hx']
      exact hp.2.2
  exact ⟨hx', (frameB c b θB hB).injOn hg hy
    ((node_agree c b θA θB hA hB hFrame x hx' hx hg).symm.trans h)⟩

include hA hB hFrame in
private noncomputable def nodeBundleChart : OpenPartialHomeomorph BundleSpace (ℂ × ℂ) :=
  OpenGlue.partialHomeomorph (frameA c b θA hA) (frameB c b θB hB)
    (node_agree c b θA θB hA hB hFrame) (node_inj c b θA θB hA hB hFrame)

private theorem nodeAnnulus_avoids {c : ℂ} (hc : c = 0 ∨ c = 2) {f : ℂ}
    (hf : f ∈ nodeAnnulus c) : f ∉ punctures := by
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rcases hc with rfl | rfl <;> rintro (rfl | rfl | rfl) <;> norm_num [nodeAnnulus] at hf

include hA hB hFrame in
private theorem nodeBundleChart_target (hc : c = 0 ∨ c = 2)
    (hb : ∀ w ∈ baseEndAnnulus b, w ≠ 0 ∧ w ≠ 1) :
    (nodeBundleChart c b θA θB hA hB hFrame).target =
      (nodeAnnulus c : Set ℂ) ×ˢ (baseEndAnnulus b : Set ℂ) := by
  have ha' : ((nodeAnnulus c : Set ℂ) ×ˢ (nodeSlotBaseA b : Set ℂ)) ⊆ blockA :=
    fun _ hp ↦ ⟨nodeAnnulus_avoids hc hp.1, hp.2.1⟩
  have hb' : ((nodeAnnulus c : Set ℂ) ×ˢ (nodeSlotBaseB b : Set ℂ)) ⊆ blockB :=
    fun _ hp ↦ ⟨nodeAnnulus_avoids hc hp.1, hp.2.1⟩
  rw [nodeBundleChart, OpenGlue.partialHomeomorph_target, frameA, frameB,
    nodeBlock_target _ _ _ _ _ ha', nodeBlock_target _ _ _ _ _ hb']
  ext p
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.2⟩) (fun h ↦ ⟨h.1, h.2.2⟩), fun h ↦
    ((Set.ext_iff.mp baseA_union_baseB p.2).2 (hb _ h.2)).elim
      (fun ha ↦ .inl ⟨h.1, ha, h.2⟩) (fun hb ↦ .inr ⟨h.1, hb, h.2⟩)⟩

include hA hB hFrame in
private theorem nodeBundleChart_smooth :
    let e := nodeBundleChart c b θA θB hA hB hFrame
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target :=
  let ha := nodeBlock_smooth blockA c (nodeSlotBaseA b) θA hA
  let hb := nodeBlock_smooth blockB c (nodeSlotBaseB b) θB hB
  ⟨OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _ ha.1 hb.1,
    OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
      BundleSpace.contMDiffOn_bundleGlue_symm _ _ _ _ ha.2 hb.2⟩

include hA hB hFrame in
private theorem nodeBundleChart_apply_A (x : blockA)
    (ha : (x : ℂ × ℂ).1 ∈ nodeAnnulus c) (hw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus b) :
    nodeBundleChart c b θA θB hA hB hFrame (OpenGlue.inl bundleGlue x) = nodeFrame c θA x := by
  have hx : x ∈ (frameA c b θA hA).source :=
    (nodeBlock_source blockA c (nodeSlotBaseA b) θA hA x).2 ⟨ha, x.property.2, hw⟩
  exact (OpenGlue.partialHomeomorph_inl _ _ _ _ hx).trans
    (nodeBlock_apply blockA c (nodeSlotBaseA b) θA hA x)

include hA hB hFrame in
private theorem nodeBundleChart_apply_B (x : blockB)
    (ha : (x : ℂ × ℂ).1 ∈ nodeAnnulus c) (hw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus b) :
    nodeBundleChart c b θA θB hA hB hFrame (OpenGlue.inr bundleGlue x) = nodeFrame c θB x := by
  have hx : x ∈ (frameB c b θB hB).source :=
    (nodeBlock_source blockB c (nodeSlotBaseB b) θB hB x).2 ⟨ha, x.property.2, hw⟩
  exact (OpenGlue.partialHomeomorph_inr _ _ _ _ hx).trans
    (nodeBlock_apply blockB c (nodeSlotBaseB b) θB hB x)

include hA hB hFrame in
private theorem nodeBundleChart_symm_coordinates (U : TopologicalSpace.Opens (ℂ × ℂ))
    (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f) (q : ℂ × ℂ)
    (hw : q.2 ∈ baseEndAnnulus b) (hbase : q.2 ≠ 0 ∧ q.2 ≠ 1)
    (ha : q.1 ∈ nodeAnnulus c) (hf : q.1 ∉ punctures) (hU : q ∈ U) (z : ℂ × ℂ)
    (hzA : nodeFrame c θA q = z) (hzB : nodeFrame c θB q = z) :
    (nodeBundleChart c b θA θB hA hB hFrame).symm z = (stationaryRegionChart U hfix).symm q := by
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).2 hbase with ha' | hb'
  · let x : blockA := ⟨q, hf, ha'⟩
    have hx : x ∈ (frameA c b θA hA).source :=
      (nodeBlock_source blockA c (nodeSlotBaseA b) θA hA x).2 ⟨ha, ha', hw⟩
    have he : frameA c b θA hA x = z := by
      rw [frameA, nodeBlock_apply]
      exact hzA
    have ht : z ∈ (frameA c b θA hA).target := he ▸ (frameA c b θA hA).map_source hx
    have hi : (frameA c b θA hA).symm z = x := he ▸ (frameA c b θA hA).left_inv hx
    calc
      _ = OpenGlue.inl bundleGlue ((frameA c b θA hA).symm z) :=
        OpenGlue.partialHomeomorph_symm_left _ _ _ _ ht
      _ = _ := by rw [hi, stationaryRegionChart_symm_of_mem_baseA U hfix q hf ha' hU]
  · let x : blockB := ⟨q, hf, hb'⟩
    have hx : x ∈ (frameB c b θB hB).source :=
      (nodeBlock_source blockB c (nodeSlotBaseB b) θB hB x).2 ⟨ha, hb', hw⟩
    have he : frameB c b θB hB x = z := by
      rw [frameB, nodeBlock_apply]
      exact hzB
    have ht : z ∈ (frameB c b θB hB).target := he ▸ (frameB c b θB hB).map_source hx
    have hi : (frameB c b θB hB).symm z = x := he ▸ (frameB c b θB hB).left_inv hx
    calc
      _ = OpenGlue.inr bundleGlue ((frameB c b θB hB).symm z) :=
        OpenGlue.partialHomeomorph_symm_right _ _ _ _ ht
      _ = _ := by rw [hi, stationaryRegionChart_symm_of_mem_baseB U hfix q hf hb' hU]

private theorem nodeAngleBA_smooth : ContDiffOn ℝ ∞ (fun w : ℂ ↦ Complex.arg w / 2) (nodeSlotBaseA 0) :=
  let h : ContDiffOn ℝ ∞ Complex.arg (nodeSlotBaseA 0) :=
    contDiffOn_nodeArg.mono fun _ hw ↦ baseA_mem_halfTurnSlit hw.1
  h.div_const 2

private theorem nodeAngleBB_smooth :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ oppositeNodeArg w / 2) (nodeSlotBaseB 0) :=
  let h : ContDiffOn ℝ ∞ oppositeNodeArg (nodeSlotBaseB 0) :=
    contDiffOn_oppositeNodeArg.mono fun _ hw ↦ baseB_mem_halfTurnSlit hw.1 hw.2
  h.div_const 2

private theorem nodeAngleCA_smooth :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ oppositeNodeArg (w - 1)) (nodeSlotBaseA 1) := by
  apply contDiffOn_oppositeNodeArg.comp (contDiff_id.sub contDiff_const).contDiffOn
  intro w hw
  change -(w - 1) ∈ Complex.slitPlane
  rcases hw.1 with h | h
  · exact .inr (by simpa only [Complex.neg_im, Complex.sub_im, Complex.one_im, sub_zero,
      neg_ne_zero] using h)
  · apply Or.inl
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
    linarith [h.2]

private theorem nodeAngleCB_smooth :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ Complex.arg (w - 1)) (nodeSlotBaseB 1) := by
  apply contDiffOn_nodeArg.comp (contDiff_id.sub contDiff_const).contDiffOn
  intro w hw
  change w - 1 ∈ Complex.slitPlane
  rcases hw.1.2 with h | h | h
  · exact .inr (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using h)
  · linarith [baseEndAnnulus_one_re hw.2]
  · exact .inl (by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr h)

private noncomputable def slotFourSixBundleChart :=
  nodeBundleChart 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth (fun h hn ↦ nodeFrameB_agree h hn)

private noncomputable def slotFiveSevenBundleChart :=
  nodeBundleChart 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth (fun h hn ↦ nodeFrameC_agree h hn)

/-- The smooth node coordinates at `4|6` (X l.509, 537–539). -/
noncomputable def slotFourSixChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans slotFourSixBundleChart

/-- The smooth node coordinates at `5|7` (X l.509, 537–539). -/
noncomputable def slotFiveSevenChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  bundleOpenInclusion.symm.trans slotFiveSevenBundleChart

/-- Read the inverse B-node frame in the first bundle slit (X l.505–511, 789–790). -/
theorem slotFourSixChart_symm_ptA {q : ℂ × ℂ} (hf : q.1 ∈ nodeAnnulus 0)
    (hw : q.2 ∈ nodeSlotBaseA 0) :
    slotFourSixChart.symm q = bundleOpenInclusion
      (ptA (nodeFrame 0 (fun w ↦ -(Complex.arg w / 2)) q)) := by
  let e := nodeFrameChart 0 (nodeSlotBaseA 0) _ nodeAngleBA_smooth
  have hq : q ∈ e.target := by
    dsimp only [e]
    rw [nodeFrameChart_target]
    exact ⟨hf, hw⟩
  have hq' := e.map_target hq
  dsimp only [e] at hq'
  rw [nodeFrameChart_source] at hq'
  let x : blockA := ⟨e.symm q, nodeAnnulus_avoids (.inl rfl) hq'.1, hq'.2.1⟩
  have hFrame : nodeFrame 0 (fun w ↦ Complex.arg w / 2) x.val = q := by
    rw [← nodeFrameChart_apply 0 (nodeSlotBaseA 0) _ nodeAngleBA_smooth]
    exact e.right_inv hq
  have he : slotFourSixBundleChart (OpenGlue.inl bundleGlue x) = q :=
    (nodeBundleChart_apply_A 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
      (fun h hn ↦ nodeFrameB_agree h hn) x hq'.1 hq'.2.2).trans hFrame
  have hx : OpenGlue.inl bundleGlue x ∈ slotFourSixBundleChart.source := by
    rw [slotFourSixBundleChart, nodeBundleChart, OpenGlue.partialHomeomorph_source]
    exact .inl ⟨x, (nodeBlock_source blockA 0 (nodeSlotBaseA 0) _ nodeAngleBA_smooth x).2
      hq', rfl⟩
  rw [← nodeFrameChart_symm_apply _ _ _ nodeAngleBA_smooth]
  change bundleOpenInclusion (slotFourSixBundleChart.symm q) = bundleOpenInclusion (ptA x.val)
  apply congrArg bundleOpenInclusion
  exact (congrArg slotFourSixBundleChart.symm he.symm).trans
    ((slotFourSixBundleChart.left_inv hx).trans (ptA_of_mem x.property).symm)

/-- The C node is covered by the two actual slit-block representatives.
Changing from slit to node coordinates preserves the base coordinate. -/
theorem slotFiveSevenChart_source_cases {x : OSpace} (hx : x ∈ slotFiveSevenChart.source) :
    (∃ p : blockA, (p.val.1 ∈ nodeAnnulus 2 ∧ p.val.2 ∈ baseEndAnnulus 1) ∧
      bundleOpenInclusion (OpenGlue.inl bundleGlue p) = x ∧ (slotFiveSevenChart x).2 = p.val.2) ∨
    (∃ p : blockB, (p.val.1 ∈ nodeAnnulus 2 ∧ p.val.2 ∈ baseEndAnnulus 1) ∧
      bundleOpenInclusion (OpenGlue.inr bundleGlue p) = x ∧ (slotFiveSevenChart x).2 = p.val.2) := by
  let y := bundleOpenInclusion.symm x
  have hy : y ∈ slotFiveSevenBundleChart.source := hx.2
  have he : bundleOpenInclusion y = x := bundleOpenInclusion.right_inv hx.1
  rw [slotFiveSevenBundleChart, nodeBundleChart, OpenGlue.partialHomeomorph_source] at hy
  rcases hy with ⟨p, hp, hpy⟩ | ⟨p, hp, hpy⟩
  · have hm := (nodeBlock_source blockA 2 (nodeSlotBaseA 1) _ nodeAngleCA_smooth p).1 hp
    refine .inl ⟨p, ⟨hm.1, hm.2.2⟩, (congrArg bundleOpenInclusion hpy).trans he, ?_⟩
    change (slotFiveSevenBundleChart y).2 = _
    rw [← hpy]
    have hread := nodeBundleChart_apply_A 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
      (fun h hn ↦ nodeFrameC_agree h hn) p hm.1 hm.2.2
    exact (congrArg Prod.snd hread).trans rfl
  · have hm := (nodeBlock_source blockB 2 (nodeSlotBaseB 1) _ nodeAngleCB_smooth p).1 hp
    refine .inr ⟨p, ⟨hm.1, hm.2.2⟩, (congrArg bundleOpenInclusion hpy).trans he, ?_⟩
    change (slotFiveSevenBundleChart y).2 = _
    rw [← hpy]
    have hread := nodeBundleChart_apply_B 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
      (fun h hn ↦ nodeFrameC_agree h hn) p hm.1 hm.2.2
    exact (congrArg Prod.snd hread).trans rfl

/-- The B node has a slit-independent product range. -/
theorem slotFourSixChart_target : slotFourSixChart.target =
    (nodeAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) := by
  simp only [slotFourSixChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ]
  rw [slotFourSixBundleChart]
  exact nodeBundleChart_target 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
    (fun h hn ↦ nodeFrameB_agree h hn) (.inl rfl) (fun _ ↦ baseEndAnnulus_zero_avoids)

/-- The C node has a slit-independent product range. -/
theorem slotFiveSevenChart_target : slotFiveSevenChart.target =
    (nodeAnnulus 2 : Set ℂ) ×ˢ (baseEndAnnulus 1 : Set ℂ) := by
  simp only [slotFiveSevenChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, bundleInclusion_source, preimage_univ, inter_univ]
  rw [slotFiveSevenBundleChart]
  exact nodeBundleChart_target 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
    (fun h hn ↦ nodeFrameC_agree h hn) (.inr rfl) (fun _ ↦ baseEndAnnulus_one_avoids)

/-- On the stationary side the B node is exactly the seam 4 chart. -/
theorem slotFourSixChart_symm_outer {q : ℂ × ℂ} (ha : q.1 ∈ nodeAnnulus 0)
    (hq : q ∈ seamFourRegion) : slotFourSixChart.symm q = seamFourChart.symm q := by
  apply congrArg bundleOpenInclusion
  exact nodeBundleChart_symm_coordinates 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
    (fun h hn ↦ nodeFrameB_agree h hn) seamFourRegion seamFourRegion_fixed q hq.2
    (baseEndAnnulus_zero_avoids hq.2) ha (nodeAnnulus_avoids (.inl rfl) ha) hq
    q (nodeFrame_outer _ (by simpa only [sub_zero] using hq.1.le))
    (nodeFrame_outer _ (by simpa only [sub_zero] using hq.1.le))

/-- On the stationary side the C node is exactly the seam 5 chart. -/
theorem slotFiveSevenChart_symm_outer {q : ℂ × ℂ} (ha : q.1 ∈ nodeAnnulus 2)
    (hq : q ∈ seamFiveRegion) : slotFiveSevenChart.symm q = seamFiveChart.symm q := by
  apply congrArg bundleOpenInclusion
  exact nodeBundleChart_symm_coordinates 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
    (fun h hn ↦ nodeFrameC_agree h hn) seamFiveRegion seamFiveRegion_fixed q hq.2
    (baseEndAnnulus_one_avoids hq.2) ha (nodeAnnulus_avoids (.inr rfl) ha) hq q (nodeFrame_outer _ hq.1.le) (nodeFrame_outer _ hq.1.le)

/-- On the rotating side the actual C node and seam-seven product charts
identify the same point after rotation by the base phase, on either slit. -/
theorem slotFiveSevenChart_symm_inner {p : ℂ × ℂ} (ha : p.1 ∈ nodeAnnulus 2)
    (hp : p ∈ seamSevenRegion) :
    slotFiveSevenChart.symm (2 + (p.1 - 2) * ((p.2 - 1) / (‖p.2 - 1‖ : ℂ)), p.2) =
      seamSevenProductChart.symm p := by
  apply congrArg bundleOpenInclusion
  have he := nodeFrameC_inner_coordinates (baseEndAnnulus_one_avoids hp.2).2 hp.1.le
  exact nodeBundleChart_symm_coordinates 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
    (fun h hn ↦ nodeFrameC_agree h hn) seamSevenRegion seamSevenRegion_fixed p hp.2
    (baseEndAnnulus_one_avoids hp.2) ha (nodeAnnulus_avoids (.inr rfl) ha) hp _ he.2 he.1

/-- In the first slit the inner B-node coordinates agree with the rotating
seam after multiplying the fiber coordinate by `√|w|`. -/
theorem slotFourSixChart_innerA (x : blockA) (ha : (x : ℂ × ℂ).1 ∈ nodeAnnulus 0)
    (hw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus 0) (hf : ‖(x : ℂ × ℂ).1‖ < 3 / 2) :
    let y := bundleOpenInclusion (OpenGlue.inl bundleGlue x)
    seamSixChart y = ((Real.sqrt ‖(x : ℂ × ℂ).2‖ : ℂ) * (slotFourSixChart y).1, (x : ℂ × ℂ).2) := by
  have h6 : x ∈ seamSixBlockAChart.source := (seamSixBlockAChart_source x).2 ⟨hf, hw⟩
  have h₁ : seamSixBundleChart (OpenGlue.inl bundleGlue x) = seamSixBlockAChart x :=
    OpenGlue.partialHomeomorph_inl _ _ _ _ h6
  have h₂ := nodeBundleChart_apply_A 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
    (fun h hn ↦ nodeFrameB_agree h hn) x ha hw
  have hbase : bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inl bundleGlue x)) =
      OpenGlue.inl bundleGlue x :=
    bundleOpenInclusion.left_inv (by rw [bundleInclusion_source]; exact Set.mem_univ _)
  simp only [seamSixChart, slotFourSixChart, OpenPartialHomeomorph.trans_apply,
    hbase, slotFourSixBundleChart]
  rw [h₁, h₂, seamSixBlockAChart_apply,
    nodeFrameB_innerA (baseEndAnnulus_zero_avoids hw).1 hf.le]

/-- The same agreement on the opposite slit over B. -/
theorem slotFourSixChart_innerB (x : blockB) (ha : (x : ℂ × ℂ).1 ∈ nodeAnnulus 0)
    (hw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus 0) (hf : ‖(x : ℂ × ℂ).1‖ < 3 / 2) :
    let y := bundleOpenInclusion (OpenGlue.inr bundleGlue x)
    seamSixChart y = ((Real.sqrt ‖(x : ℂ × ℂ).2‖ : ℂ) * (slotFourSixChart y).1, (x : ℂ × ℂ).2) := by
  have h6 : x ∈ seamSixBlockBChart.source := (seamSixBlockBChart_source x).2 ⟨hf, hw⟩
  have h₁ : seamSixBundleChart (OpenGlue.inr bundleGlue x) = seamSixBlockBChart x :=
    OpenGlue.partialHomeomorph_inr _ _ _ _ h6
  have h₂ := nodeBundleChart_apply_B 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
    (fun h hn ↦ nodeFrameB_agree h hn) x ha hw
  have hbase : bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inr bundleGlue x)) =
      OpenGlue.inr bundleGlue x :=
    bundleOpenInclusion.left_inv (by rw [bundleInclusion_source]; exact Set.mem_univ _)
  simp only [seamSixChart, slotFourSixChart, OpenPartialHomeomorph.trans_apply,
    hbase, slotFourSixBundleChart]
  rw [h₁, h₂, seamSixBlockBChart_apply,
    nodeFrameB_innerB (baseEndAnnulus_zero_avoids hw).1 hf.le]

/-- The inverse B node chart and the inverse half-turn chart agree after the
positive radial rescaling on the inner node annulus (X l.509, 537–539). -/
theorem slotFourSixChart_symm_inner {q : ℂ × ℂ} (ha : q.1 ∈ nodeAnnulus 0)
    (hf : ‖q.1‖ < 3 / 2) (hw : q.2 ∈ baseEndAnnulus 0) :
    slotFourSixChart.symm q =
      seamSixChart.symm ((Real.sqrt ‖q.2‖ : ℂ) * q.1, q.2) := by
  have ht : q ∈ slotFourSixChart.target := by
    rw [slotFourSixChart_target]
    exact ⟨ha, hw⟩
  have hbt : q ∈ slotFourSixBundleChart.target := ht.1
  rw [slotFourSixBundleChart, nodeBundleChart, OpenGlue.partialHomeomorph_target] at hbt
  let z := ((Real.sqrt ‖q.2‖ : ℂ) * q.1, q.2)
  rcases hbt with hA | hB
  · let e := frameA 0 0 (fun w ↦ Complex.arg w / 2) nodeAngleBA_smooth
    let x := e.symm q
    have hx := e.map_target hA
    have hx' := (nodeBlock_source blockA 0 (nodeSlotBaseA 0) _ nodeAngleBA_smooth x).mp hx
    have he : nodeFrame 0 (fun w ↦ Complex.arg w / 2) x = q :=
      (nodeBlock_apply blockA 0 (nodeSlotBaseA 0) _ nodeAngleBA_smooth x).symm.trans
        (e.right_inv hA)
    have hwx := congrArg Prod.snd he
    change (x : ℂ × ℂ).2 = q.2 at hwx
    have hr := nodeFrame_radius 0 (fun w ↦ Complex.arg w / 2) (x : ℂ × ℂ)
    simp only [he, sub_zero] at hr
    have hx6 := (seamSixBlockAChart_source x).mpr ⟨hr ▸ hf, hx'.2.2⟩
    have hz : seamSixBlockAChart x = z := by
      change seamSixBlockAChart x = ((Real.sqrt ‖q.2‖ : ℂ) * q.1, q.2)
      rw [seamSixBlockAChart_apply, ← hwx, ← he]
      exact Prod.ext (nodeFrameB_innerA (baseEndAnnulus_zero_avoids hx'.2.2).1
        (hr ▸ hf.le)).symm rfl
    have ht6 := hz ▸ seamSixBlockAChart.map_source hx6
    have hi6 : seamSixBlockAChart.symm z = x := hz ▸ seamSixBlockAChart.left_inv hx6
    have hnode : slotFourSixBundleChart.symm q = OpenGlue.inl bundleGlue x :=
      OpenGlue.partialHomeomorph_symm_left _ _
        (node_agree 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
          (fun h hn ↦ nodeFrameB_agree h hn))
        (node_inj 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth (fun h hn ↦ nodeFrameB_agree h hn))
        hA
    have hseam : seamSixBundleChart.symm z = OpenGlue.inl bundleGlue x :=
      (OpenGlue.partialHomeomorph_symm_left _ _ seamSix_agree seamSix_inj ht6).trans
        (congrArg (OpenGlue.inl bundleGlue) hi6)
    exact congrArg bundleOpenInclusion (hnode.trans hseam.symm)
  · let e := frameB 0 0 (fun w ↦ oppositeNodeArg w / 2) nodeAngleBB_smooth
    let x := e.symm q
    have hx := e.map_target hB
    have hx' := (nodeBlock_source blockB 0 (nodeSlotBaseB 0) _ nodeAngleBB_smooth x).mp hx
    have he : nodeFrame 0 (fun w ↦ oppositeNodeArg w / 2) x = q :=
      (nodeBlock_apply blockB 0 (nodeSlotBaseB 0) _ nodeAngleBB_smooth x).symm.trans
        (e.right_inv hB)
    have hwx := congrArg Prod.snd he
    change (x : ℂ × ℂ).2 = q.2 at hwx
    have hr := nodeFrame_radius 0 (fun w ↦ oppositeNodeArg w / 2) (x : ℂ × ℂ)
    simp only [he, sub_zero] at hr
    have hx6 := (seamSixBlockBChart_source x).mpr ⟨hr ▸ hf, hx'.2.2⟩
    have hz : seamSixBlockBChart x = z := by
      change seamSixBlockBChart x = ((Real.sqrt ‖q.2‖ : ℂ) * q.1, q.2)
      rw [seamSixBlockBChart_apply, ← hwx, ← he]
      exact Prod.ext (nodeFrameB_innerB (baseEndAnnulus_zero_avoids hx'.2.2).1
        (hr ▸ hf.le)).symm rfl
    have ht6 := hz ▸ seamSixBlockBChart.map_source hx6
    have hi6 : seamSixBlockBChart.symm z = x := hz ▸ seamSixBlockBChart.left_inv hx6
    have hnode : slotFourSixBundleChart.symm q = OpenGlue.inr bundleGlue x :=
      OpenGlue.partialHomeomorph_symm_right _ _
        (node_agree 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
          (fun h hn ↦ nodeFrameB_agree h hn))
        (node_inj 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth (fun h hn ↦ nodeFrameB_agree h hn))
        hB
    have hseam : seamSixBundleChart.symm z = OpenGlue.inr bundleGlue x :=
      (OpenGlue.partialHomeomorph_symm_right _ _ seamSix_agree seamSix_inj ht6).trans
        (congrArg (OpenGlue.inr bundleGlue) hi6)
    exact congrArg bundleOpenInclusion (hnode.trans hseam.symm)


/-- The actual C-node projection reads the reciprocal outer coordinate of the
rotating disk in the first slit, up to the positive base radius. -/
theorem slotFiveSevenChart_innerA (x : blockA) (ha : (x : ℂ × ℂ).1 ∈ nodeAnnulus 2)
    (hw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus 1) (hf : ‖(x : ℂ × ℂ).1 - 2‖ ≤ 3 / 2) :
    nodeOuterCoordinate 2 1 1
      (slotFiveSevenChart (bundleOpenInclusion (OpenGlue.inl bundleGlue x))) =
      (‖(x : ℂ × ℂ).2 - 1‖ : ℂ) / ((x : ℂ × ℂ).1 - 2) := by
  have h := nodeBundleChart_apply_A 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
    (fun h hn ↦ nodeFrameC_agree h hn) x ha hw
  have hbase : bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inl bundleGlue x)) =
      OpenGlue.inl bundleGlue x :=
    bundleOpenInclusion.left_inv (by rw [bundleInclusion_source]; exact Set.mem_univ _)
  simp only [slotFiveSevenChart, OpenPartialHomeomorph.trans_apply,
    hbase, slotFiveSevenBundleChart]
  rw [h]
  exact (nodeFrameC_inner (baseEndAnnulus_one_avoids hw).2 hf).2

/-- The actual C-node projection reads the same outer coordinate in the second slit. -/
theorem slotFiveSevenChart_innerB (x : blockB) (ha : (x : ℂ × ℂ).1 ∈ nodeAnnulus 2)
    (hw : (x : ℂ × ℂ).2 ∈ baseEndAnnulus 1) (hf : ‖(x : ℂ × ℂ).1 - 2‖ ≤ 3 / 2) :
    nodeOuterCoordinate 2 1 1
      (slotFiveSevenChart (bundleOpenInclusion (OpenGlue.inr bundleGlue x))) =
      (‖(x : ℂ × ℂ).2 - 1‖ : ℂ) / ((x : ℂ × ℂ).1 - 2) := by
  have h := nodeBundleChart_apply_B 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
    (fun h hn ↦ nodeFrameC_agree h hn) x ha hw
  have hbase : bundleOpenInclusion.symm (bundleOpenInclusion (OpenGlue.inr bundleGlue x)) =
      OpenGlue.inr bundleGlue x :=
    bundleOpenInclusion.left_inv (by rw [bundleInclusion_source]; exact Set.mem_univ _)
  simp only [slotFiveSevenChart, OpenPartialHomeomorph.trans_apply,
    hbase, slotFiveSevenBundleChart]
  rw [h]
  exact (nodeFrameC_inner (baseEndAnnulus_one_avoids hw).2 hf).1

private theorem nodeChart_smooth
    (e : OpenPartialHomeomorph BundleSpace (ℂ × ℂ))
    (h : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target) :
    let E := bundleOpenInclusion.symm.trans e
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ E E.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ E.symm E.target :=
  ⟨h.1.comp' contMDiffOn_bundleInclusion_symm,
    (OpenGlue.isLocalDiffeomorph_inl OSpace.contMDiffOn_fillGlue
      OSpace.contMDiffOn_fillGlue_symm).contMDiff.contMDiffOn.comp' h.2⟩

/-- The B node chart and its inverse are smooth. -/
theorem slotFourSixChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFourSixChart slotFourSixChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFourSixChart.symm slotFourSixChart.target :=
  nodeChart_smooth _ (nodeBundleChart_smooth 0 0 _ _ nodeAngleBA_smooth nodeAngleBB_smooth
    (fun h hn ↦ nodeFrameB_agree h hn))

/-- The C node chart and its inverse are smooth. -/
theorem slotFiveSevenChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFiveSevenChart slotFiveSevenChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFiveSevenChart.symm slotFiveSevenChart.target :=
  nodeChart_smooth _ (nodeBundleChart_smooth 2 1 _ _ nodeAngleCA_smooth nodeAngleCB_smooth
    (fun h hn ↦ nodeFrameC_agree h hn))

end ExoticS4.KnotBar
