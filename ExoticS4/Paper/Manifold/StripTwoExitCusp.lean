import ExoticS4.Paper.Manifold.StripTwoExternalEntry

/-!
# The outgoing exterior cusp of polygon-zero strip two

Reflecting across the exterior cuff carries every approaching family to
the same cuff from the opposite pants. Its normalized coordinate escapes
to infinity. The existing seam-three marking sends that end to the native
puncture at one (X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.GenusTwoMarking

private theorem away_self_punctures (M : GenusTwoMarking) (i : Fin 2) {z : ℂ} (hz : z ∈ PantsShear.pants)
    (he : (M.pantsChart i).symm z ∈ (M.cuffCollar 2).target) : 1/4 ≤ ‖z‖ ∧ 1/4 ≤ ‖z-1‖ := by
  let C := M.cuffCollar i.castSucc
  have hdis := disjoint_left.mp (M.disjoint_cuffCollars (by fin_cases i <;> decide : 2 ≠ i.castSucc)) he
  have hmiss (S : Set (Circle × ℝ)) : (M.pantsChart i).symm z ∉ C '' S := by
    rintro ⟨q,_,hq⟩
    exact hdis (hq ▸ C.map_source (M.cuffCollar_source i.castSucc ▸ mem_univ q))
  constructor
  · apply le_of_not_gt
    intro h
    apply hmiss (univ ×ˢ Ioo (-1 : ℝ) 0)
    rw [← M.pants_zero_end_eq_self_half i]
    exact ⟨z,⟨hz,h⟩,rfl⟩
  · apply le_of_not_gt
    intro h
    apply hmiss (univ ×ˢ Ioo (0 : ℝ) 1)
    rw [← M.pants_one_end_eq_self_half i]
    exact ⟨z,⟨hz,h⟩,rfl⟩

/-- Approaching the exterior cuff in a marked pants forces the native
pants norm to infinity, uniformly in angle. -/
theorem pants_norm_atTop_of_near_external {ι : Type*} {l : Filter ι} (M : GenusTwoMarking) (i : Fin 2)
    (z : ι → ℂ) (hz : ∀ j, z j ∈ PantsShear.pants)
    (hnear : ∀ U : Set M.carrier, IsOpen U → range (M.cuff 2) ⊆ U →
      ∀ᶠ j in l, (M.pantsChart i).symm (z j) ∈ U) : Tendsto (fun j ↦ ‖z j‖) l atTop := by
  let P := M.pantsChart i
  have hc : range (M.cuff 2) ⊆ (M.cuffCollar 2).target := by
    rintro _ ⟨u,rfl⟩
    rw [← M.cuffCollar_zero 2 u]
    exact (M.cuffCollar 2).map_source (M.cuffCollar_source 2 ▸ mem_univ _)
  have he := hnear _ (M.cuffCollar 2).open_target hc
  apply tendsto_atTop.mpr
  intro R
  let K := (Metric.closedBall (0 : ℂ) R ∩ {w : ℂ | 1/4 ≤ ‖w‖}) ∩ {w : ℂ | 1/4 ≤ ‖w-1‖}
  have hk : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have htarget : K ⊆ P.target := by
    intro w hw
    rw [M.pants_target]
    constructor
    · rintro rfl
      have hh : (1/4 : ℝ) ≤ ‖(0 : ℂ)‖ := hw.1.2
      norm_num at hh
    · rintro rfl
      have hh : (1/4 : ℝ) ≤ ‖(1 : ℂ)-1‖ := hw.2
      norm_num at hh
  have hcomp := hk.image_of_continuousOn (P.continuousOn_symm.mono htarget)
  have havoid : range (M.cuff 2) ⊆ (P.symm '' K)ᶜ := by
    rintro _ ⟨u,rfl⟩ ⟨w,hw,heq⟩
    have hp : M.cuff 2 u ∈ P.source := heq ▸ P.map_target (htarget hw)
    have hu : M.cuff 2 u ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source := by
      fin_cases i
      · exact Or.inl hp
      · exact Or.inr hp
    rw [M.pants_complement] at hu
    exact hu (mem_iUnion_of_mem 2 (mem_range_self u))
  filter_upwards [hnear _ hcomp.isClosed.isOpen_compl havoid,he] with j hj hj'
  apply le_of_not_gt
  intro hlt
  have hs := away_self_punctures M i (hz j) hj'
  exact hj ⟨z j,⟨⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hlt.le,hs.1⟩,hs.2⟩,rfl⟩

end ExoticS4.KnotBar.GenusTwoMarking

namespace ExoticS4.KnotBar.ExternalCuffTraversal

open BarPantsCollar

/-- Every reflected family whose first-side pants escapes to infinity also
escapes to infinity in the second-side pants. -/
theorem exit_norm_tendsto_atTop {ι : Type*} {l : Filter ι} (H : KnotBarPiece) (a b c d : ℤ)
    (e : ι → Entry H) (h : Tendsto (fun j ↦ ‖((e j).val.2.1 : ℂ)‖) l atTop) :
    Tendsto (fun j ↦ ‖((exit H a b c d (e j)).2.1 : ℂ)‖) l atTop := by
  let M := H.space.boundary
  let C := M.cuffCollar 2
  have hc := C.isOpenEmbedding (M.cuffCollar_source 2)
  apply M.pants_norm_atTop_of_near_external 1 _ (fun j ↦ (exit H a b c d (e j)).2.1.property)
  intro U hU hcu
  let refl (q : Circle × ℝ) := (q.1,-q.2)
  let V := C '' ((C ∘ refl) ⁻¹' U)
  have hr : Continuous refl := continuous_fst.prodMk continuous_snd.neg
  have hopen : IsOpen V := hc.isOpenMap _ (hU.preimage (hc.continuous.comp hr))
  have hcov : range (M.cuff 2) ⊆ V := by
    rintro _ ⟨u,rfl⟩
    refine ⟨(u,0),?_,M.cuffCollar_zero 2 u⟩
    change C (u,-(0:ℝ)) ∈ U
    rw [neg_zero,M.cuffCollar_zero]
    exact hcu (mem_range_self u)
  have hh := M.pants_infty_eventually_near_external 0 (fun j ↦ ((e j).val.2.1 : ℂ))
    (fun j ↦ (e j).val.2.1.property) h V hopen hcov
  filter_upwards [hh] with j hj
  obtain ⟨u,v,_,hin,hout⟩ := exit_cuff_coordinates H a b c d (e j)
  obtain ⟨q,hq,heq⟩ := hj
  have hparam : q = (u,v) := hc.injective (heq.trans hin.symm)
  rw [← hout]
  rw [hparam] at hq
  exact hq

/-- The existing seam-three change of coordinates sends the exit to one
in its native punctured plane. -/
theorem exit_native_tendsto_one {ι : Type*} {l : Filter ι} (H : KnotBarPiece) (a b c d : ℤ)
    (e : ι → Entry H) (h : Tendsto (fun j ↦ ‖((e j).val.2.1 : ℂ)‖) l atTop) :
    Tendsto (fun j ↦ (barZeroThreePantsSwap (exit H a b c d (e j)).2.1 : ℂ)) l (𝓝 1) := by
  let z (j : ι) := (exit H a b c d (e j)).2.1
  have hz : Tendsto (fun j ↦ ‖(z j : ℂ)‖) l atTop := exit_norm_tendsto_atTop H a b c d e h
  have hs : Tendsto (fun j ↦ ‖(z j : ℂ)-1‖) l atTop := by
    apply tendsto_atTop.mpr
    intro R
    filter_upwards [tendsto_atTop.mp hz (R+1)] with j hj
    have htr := norm_add_le ((z j : ℂ)-1) 1
    rw [sub_add_cancel,norm_one] at htr
    linarith
  have hinv := tendsto_inv_atTop_zero.comp hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hinv.eventually_lt_const hε] with j hj
  rw [dist_eq_norm]
  change ‖(z j : ℂ) / (z j - 1) - 1‖ < ε
  have heq : (z j : ℂ) / (z j - 1) - 1 = ((z j : ℂ)-1)⁻¹ := by
    field_simp [sub_ne_zero.mpr (z j).property.2]
    ring
  rw [heq,norm_inv]
  exact hj

end ExoticS4.KnotBar.ExternalCuffTraversal

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar CableBar

/-- At the physical strip-seven inputs, the far endpoint of the strip-two
traversal approaches the puncture `(0,4)` in the actual seam-three
normal-disc and orbit coordinates. Bands, heights, phases, and all four
endpoint shear exponents are arbitrary. -/
theorem stripTwo_exit_aEnd_coordinates {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (e : ι → ExternalCuffTraversal.Entry H)
    (he : ∀ j, (e j).val = normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j))
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) (A B : Fin 2 → ℤ) :
    let q (j : ι) := ExternalCuffTraversal.exit H (A 0) (B 0) (A 1) (B 1) (e j)
    Tendsto (fun j ↦ aEndDiscProductChart (aEndChart (barZeroThreeMarkedSeamPair.chart (.inr (q j)))))
      l (𝓝 ((0,4) : ℂ × ℂ)) := by
  intro q
  let z (j : ι) := barZeroThreePantsSwap (q j).2.1
  let v (j : ι) := barZeroThreeHeight - Real.exp (-(q j).2.2)
  have he' : Tendsto (fun j ↦ ‖((e j).val.2.1 : ℂ)‖) l atTop := by
    simpa only [he] using normalizedTarget_norm_tendsto_atTop s h level a b hd
  have hz : Tendsto (fun j ↦ (z j : ℂ)) l (𝓝 1) :=
    ExternalCuffTraversal.exit_native_tendsto_one H (A 0) (B 0) (A 1) (B 1) e he'
  have hats : Tendsto (fun j ↦ ‖(z j : ℂ)-1‖^2) l (𝓝 0) := by
    simpa using (hz.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm.pow 2
  have hrad : Tendsto (fun j ↦ (fiberSeamRadius (z j) (v j) : ℂ) * ((q j).1 : ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hats
    intro j
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (fiberSeamRadius_pos (z j).property (v j))]
    have h₁ := fiberSeamRadius_lt_bound (z j).property (v j)
    have h₂ := pantsTaper_le_sub_one_sq (z j)
    have h₃ := sq_nonneg ‖(z j : ℂ)-1‖
    linarith
  have hsecond : Tendsto (fun j ↦ (4 : ℂ) * (z j : ℂ)) l (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℂ))).mul hz
  apply (hrad.prodMk_nhds hsecond).congr
  intro j
  rw [barZeroThreeMarkedSeamPair_inr,seamThreeBarCollar_coordinates]
  rfl

/-- The outgoing seam-three points also escape in the global base of the
original corner-filled space. -/
theorem stripTwo_exit_base_atTop {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (e : ι → ExternalCuffTraversal.Entry H)
    (he : ∀ j, (e j).val = normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j))
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) (A B : Fin 2 → ℤ) :
    let q (j : ι) := ExternalCuffTraversal.exit H (A 0) (B 0) (A 1) (B 1) (e j)
    Tendsto (fun j ↦ ‖filledBase (barZeroThreeMarkedSeamPair.chart (.inr (q j)))‖) l atTop := by
  intro q
  let x (j : ι) := barZeroThreeMarkedSeamPair.chart (.inr (q j))
  let r (j : ι) := ‖filledBase (x j)‖
  have hx (j : ι) : x j ∈ aEndChart.source := by
    dsimp only [x]
    rw [barZeroThreeMarkedSeamPair_inr]
    exact ((mem_seamThreeBarCollar_target _).mp
      (seamThreeBarCollar.map_source (seamThreeBarCollar_source ▸ mem_univ _))).1
  have heq (j : ι) : ‖(aEndDiscProductChart (aEndChart (x j))).1‖ = (Real.sqrt (r j))⁻¹ := by
    have hm := aEndChart.map_source (hx j)
    rw [aEndChart_target] at hm
    rw [aEndDiscProductChart_radius _ hm,
      aEndChart_snd_eq_filledBase (hx j)]
  have hcoord : Tendsto (fun j ↦ aEndDiscProductChart (aEndChart (x j))) l (𝓝 ((0,4) : ℂ × ℂ)) :=
    stripTwo_exit_aEnd_coordinates H s h level a b e he hd A B
  have hnorm := ((continuous_fst.tendsto ((0,4) : ℂ × ℂ)).comp hcoord).norm
  have hr : Tendsto (fun j ↦ (Real.sqrt (r j))⁻¹) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [← heq,Function.comp_apply,norm_zero] using hnorm
    · exact .of_forall fun j ↦ inv_pos.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr (filledBase_ne_zero _)))
  have ht := tendsto_inv_nhdsGT_zero.comp hr
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [tendsto_atTop.mp ht (max R 1)] with j hj
  change (Real.sqrt (r j))⁻¹⁻¹ ≥ max R 1 at hj
  rw [inv_inv] at hj
  have hsq := Real.sq_sqrt (norm_nonneg (filledBase (x j)))
  change (Real.sqrt (r j))^2 = r j at hsq
  change R ≤ r j
  nlinarith [le_max_left R 1,le_max_right R 1,sq_nonneg (Real.sqrt (r j)-1)]

end ExoticS4.KnotBar.StripSevenTwoConnector
