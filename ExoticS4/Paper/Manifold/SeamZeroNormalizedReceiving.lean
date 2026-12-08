import ExoticS4.Paper.Manifold.SeamZeroPrintedCycle
import ExoticS4.Paper.Manifold.SeamZeroFiveCuff

/-!
# The external cuff in the printed-order receiving chart

On the physical 5|0 crossing the native seam-zero pants approaches one.
Its printed-order coordinate is the reciprocal of one minus that
parameter. It therefore approaches the external marked cuff from the
first pants, for all choices of phases, bands and height (X l.589–605,
640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.GenusTwoMarking

/-- In either marked pants, points escaping to infinity eventually lie in
every neighborhood of the external marked circle, uniformly in angle. -/
theorem pants_infty_eventually_near_external {ι : Type*} {l : Filter ι} (M : GenusTwoMarking) (i : Fin 2)
    (z : ι → ℂ) (hz : ∀ j, z j ∈ PantsShear.pants) (h : Tendsto (fun j ↦ ‖z j‖) l atTop)
    (U : Set M.carrier) (hU : IsOpen U) (hcuff : range (M.cuff 2) ⊆ U) :
    ∀ᶠ j in l, (M.pantsChart i).symm (z j) ∈ U := by
  let C := M.cuffCollar i.castSucc
  let V := C '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  let P := M.pantsChart i
  have hV : IsOpen V := (C.isOpenEmbedding (M.cuffCollar_source i.castSucc)).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hself : range (M.cuff i.castSucc) ⊆ V := by
    rintro _ ⟨u,rfl⟩
    exact ⟨(u,0),⟨trivial,by norm_num,by norm_num⟩,M.cuffCollar_zero i.castSucc u⟩
  let other := (M.torusRegion i.rev : Set M.carrier)
  have hside : Disjoint (M.torusRegion i : Set M.carrier) other := by
    fin_cases i
    · exact M.disjoint_torusRegions
    · exact M.disjoint_torusRegions.symm
  have hcov : (range (M.cuff 2))ᶜ = (M.torusRegion i : Set M.carrier) ∪ other := by
    fin_cases i
    · exact M.external_complement
    · exact M.external_complement.trans (union_comm _ _)
  let K := (U ∪ other ∪ V)ᶜ
  have hK : IsCompact K := ((hU.union (M.torusRegion i.rev).isOpen).union hV).isClosed_compl.isCompact
  have hkp : K ⊆ P.source := by
    intro x hx
    have hc : x ∈ (range (M.cuff 2))ᶜ := fun hmem ↦ hx (.inl (.inl (hcuff hmem)))
    rw [hcov] at hc
    have hown := hc.resolve_right fun ho ↦ hx (.inl (.inr ho))
    rw [M.torusRegion_eq] at hown
    exact hown.resolve_right fun hmem ↦ hx (.inr (hself hmem))
  obtain ⟨R,hR⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn (P.continuousOn.mono hkp))
  filter_upwards [tendsto_atTop.mp h (max R 2 + 1)] with j hj
  let x := P.symm (z j)
  have ht : z j ∈ P.target := M.pants_target i ▸ hz j
  have hp : x ∈ P.source := P.map_target ht
  have ht0 : x ∈ (M.torusRegion i : Set M.carrier) := M.torusRegion_eq i ▸ Or.inl hp
  by_contra hn
  have hkv : x ∉ V := by
    rintro ⟨⟨u,v⟩,huv,he⟩
    have hsmall := M.selfCuff_native_norm_le_two i huv.2 (hz j) he
    linarith [le_max_right R 2]
  have hk : x ∈ K := by
    rintro ((hu | ho) | hv)
    · exact hn hu
    · exact disjoint_left.mp hside ht0 ho
    · exact hkv hv
  have hb := hR ⟨x,hk,show ‖P x‖ = ‖z j‖ from congrArg norm (P.right_inv ht)⟩
  linarith [le_max_left R 2]

end ExoticS4.KnotBar.GenusTwoMarking

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar CableBar

/-- The physical receiving parameter expressed in the printed order, with
unchanged normal phase and collar height. -/
def normalizedTarget (d : Domain) (level : ℝ) : Domain := seamZeroPrintedDomain.symm (target d level)

theorem normalizedTarget_physical (d : Domain) (level : ℝ) :
    seamZeroPrintedCollar (normalizedTarget d level) = seamZeroBarCollar (target d level) :=
  seamZeroPrintedCollar_symmDomain _

/-- The normalized pants coordinate of the actual physical strip-seven
exit escapes to infinity for arbitrary bands and heights. -/
theorem normalizedTarget_norm_tendsto_atTop {ι : Type*} {l : Filter ι} (s : ι → cuffRegion fixedCuffBase)
    (h : ι → Band) (level : ι → ℝ) (a b : ℤ) (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    Tendsto (fun j ↦ ‖((normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)).2.1 : ℂ)‖)
      l atTop := by
  let d (j : ι) := FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)
  let z (j : ι) := (target (d j) (level j)).2.1
  have hz : Tendsto (fun j ↦ (z j : ℂ)) l (𝓝 1) := target_pants_tendsto_one s h level a b hd
  have hr : Tendsto (fun j ↦ ‖1-(z j : ℂ)‖) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun j ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (z j).property.2.symm)⟩
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x := (1 : ℂ))).sub hz).norm
  apply (tendsto_inv_nhdsGT_zero.comp hr).congr
  intro j
  change ‖1-(z j : ℂ)‖⁻¹ = ‖(seamZeroPantsCycle.symm (z j) : ℂ)‖
  rw [seamZeroPantsCycle_symm_apply,one_div,norm_inv]

/-- In the printed-order chart the actual receiving points approach the
external circle, and eventually miss both complete self collars. -/
theorem normalizedTarget_approaches_external {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    let M := H.space.boundary
    let d (j : ι) := normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)
    let p (j : ι) := (M.pantsChart 0).symm ((d j).2.1 : ℂ)
    (∀ U : Set M.carrier, IsOpen U → range (M.cuff 2) ⊆ U → ∀ᶠ j in l, p j ∈ U) ∧
      (∀ᶠ j in l, ∀ i : Fin 2, p j ∉ (M.cuffCollar i.castSucc).target) := by
  dsimp only
  let M := H.space.boundary
  let d (j : ι) := normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)
  have hnear := M.pants_infty_eventually_near_external 0 (fun j ↦ ((d j).2.1 : ℂ)) (fun j ↦ (d j).2.1.property)
    (normalizedTarget_norm_tendsto_atTop s h level a b hd)
  refine ⟨hnear,?_⟩
  have hm : range (M.cuff 2) ⊆ (M.cuffCollar 2).target := by
    rintro _ ⟨u,rfl⟩
    rw [← M.cuffCollar_zero 2 u]
    exact (M.cuffCollar 2).map_source (M.cuffCollar_source 2 ▸ mem_univ _)
  filter_upwards [hnear _ (M.cuffCollar 2).open_target hm] with j hj
  intro i
  exact disjoint_left.mp (M.disjoint_cuffCollars (by fin_cases i <;> decide : 2 ≠ i.castSucc)) hj

end ExoticS4.KnotBar.StripSevenTwoConnector
