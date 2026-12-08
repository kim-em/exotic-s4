import ExoticS4.Paper.Manifold.StripSevenTwoConnector

/-!
# The current receiving cuff at the physical 0|5 slot

The lifted base on the p sheet tends to −1, and the receiving seam-zero
collar uses its negative as its native pants coordinate. This identifies
the end of the marked boundary approached in the current bar-03 model.
The external bar match in Table 2 pairs 0:5 with 3:0
(X l.589–605, 640–648).
-/

set_option autoImplicit false

open Set Filter Topology

namespace ExoticS4.KnotBar

/-- Two candidate changes of the first bar-03 pants coordinate, in
homogeneous coordinates `[x:y]`. On the affine chart they are
`z/(z−1)` and `(z−1)/z`. The current native punctures zero, one,
infinity correspond to the physical seam-zero legs 6, 5, 3. Thus
the first map gives the order 6, 3, 5 and the second gives 3, 6, 5.
Both place the external leg 5 at infinity. The second also preserves
the order of the two self legs printed for bar 03 in Table 2. -/
theorem seamZero_candidate_cusp_images :
    let swap (z : ℂ × ℂ) := (z.1, z.1 - z.2)
    let cycle (z : ℂ × ℂ) := (z.1 - z.2, z.1)
    (swap (0,1) = (0,-1) ∧ swap (1,1) = (1,0) ∧ swap (1,0) = (1,1)) ∧
      (cycle (0,1) = (-1,0) ∧ cycle (1,1) = (0,1) ∧ cycle (1,0) = (1,1)) := by
  norm_num

end ExoticS4.KnotBar

namespace ExoticS4.KnotBar.GenusTwoMarking

/-- Approaching the pants puncture at one forces the boundary points into
every neighborhood of the entire marked self circle, uniformly in angle. -/
theorem pants_one_eventually_near_self {ι : Type*} {l : Filter ι} (M : GenusTwoMarking) (i : Fin 2)
    (z : ι → ℂ) (hz : ∀ j, z j ∈ PantsShear.pants) (h : Tendsto z l (𝓝 1))
    (U : Set M.carrier) (hU : IsOpen U) (hcuff : range (M.cuff i.castSucc) ⊆ U) :
    ∀ᶠ j in l, (M.pantsChart i).symm (z j) ∈ U := by
  let C := M.cuffCollar i.castSucc
  let P := M.pantsChart i
  have hc := C.isOpenEmbedding (M.cuffCollar_source i.castSucc)
  let A : Set (Circle × ℝ) := (univ ×ˢ Icc 0 1) ∩ C ⁻¹' Uᶜ
  have hA : IsCompact A := (isCompact_univ.prod isCompact_Icc).inter_right (hU.isClosed_compl.preimage hc.continuous)
  have ha : MapsTo C A P.source := by
    intro q hq
    apply M.selfCollar_mem_pants
    intro he
    have hh := hq.2
    exact hh (hcuff ⟨q.1,by rw [← M.cuffCollar_zero i.castSucc q.1]; exact congrArg C (Prod.ext rfl he.symm)⟩)
  have hp := hA.image_of_continuousOn (P.continuousOn.comp hc.continuous.continuousOn ha)
  have hone : (1 : ℂ) ∉ (fun q ↦ P (C q)) '' A := by
    rintro ⟨q,hq,he⟩
    have hmem : P (C q) ∈ PantsShear.pants := M.pants_target i ▸ P.map_source (ha hq)
    exact hmem.2 he
  have hdis : ∀ᶠ j in l, z j ∉ (fun q ↦ P (C q)) '' A := h (hp.isClosed.isOpen_compl.mem_nhds hone)
  filter_upwards [hdis,Metric.tendsto_nhds.mp h (1/4) (by norm_num)] with j hj hball
  have hx : P.symm (z j) ∈ C '' (univ ×ˢ Ioo 0 1) := by
    rw [← M.pants_one_end_eq_self_half i]
    exact ⟨z j,⟨hz j,by simpa only [dist_eq_norm] using hball⟩,rfl⟩
  obtain ⟨q,hq,he⟩ := hx
  by_contra hn
  apply hj
  refine ⟨q,⟨⟨trivial,hq.2.1.le,hq.2.2.le⟩,show C q ∉ U from he ▸ hn⟩,?_⟩
  change P (C q) = z j
  rw [he,P.right_inv (M.pants_target i ▸ hz j)]

end ExoticS4.KnotBar.GenusTwoMarking

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar CableBar

/-- The receiving pants coordinate of the actual 5|0 crossing tends to one
for arbitrary exit phases, band choices and receiving levels. -/
theorem target_pants_tendsto_one {ι : Type*} {l : Filter ι} (s : ι → cuffRegion fixedCuffBase)
    (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    Tendsto (fun j ↦ ((target (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)).2.1 : ℂ))
      l (𝓝 1) := by
  let d (j : ι) := FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)
  have hs := (sheet_normal_tendsto d (FourBarAttachment.polygonZeroStripSevenExit_tendsto_one s h a b hd)).1.neg
  rw [neg_neg] at hs
  exact hs

/-- Under the current first-side bar-03 marking, the physical receiving
points approach cuff 0 and eventually miss even the open collar of cuff 2. -/
theorem target_approaches_first_self_cuff {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    let M := H.space.boundary
    let d (j : ι) := target (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)
    let p (j : ι) := (M.pantsChart 0).symm ((d j).2.1 : ℂ)
    (∀ U : Set M.carrier, IsOpen U → range (M.cuff 0) ⊆ U → ∀ᶠ j in l, p j ∈ U) ∧
      ∀ᶠ j in l, p j ∉ (M.cuffCollar 2).target := by
  dsimp only
  let M := H.space.boundary
  let d (j : ι) := target (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j)
  have hnear := M.pants_one_eventually_near_self 0 (fun j ↦ ((d j).2.1 : ℂ)) (fun j ↦ (d j).2.1.property)
    (target_pants_tendsto_one s h level a b hd)
  refine ⟨hnear,?_⟩
  have hh : range (M.cuff 0) ⊆ (M.cuffCollar 0).target := by
    rintro _ ⟨u,rfl⟩
    rw [← M.cuffCollar_zero 0 u]
    exact (M.cuffCollar 0).map_source (M.cuffCollar_source 0 ▸ mem_univ _)
  have hc := hnear _ (M.cuffCollar 0).open_target hh
  exact hc.mono fun _ hi ↦ Set.disjoint_left.mp (M.disjoint_cuffCollars (by decide : (0 : Fin 3) ≠ 2)) hi

end ExoticS4.KnotBar.StripSevenTwoConnector
