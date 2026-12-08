import ExoticS4.Paper.Manifold.MarkedPantsSelfCusp

/-!
# Radial behavior at a marked pants self cuff

As an incoming pants point tends to zero, its transverse self-collar coordinate
tends to zero uniformly in angle. Conversely, native pants representatives
in a bounded region tend to the two punctures as the transverse coordinate
tends to zero (X l.618–623, 640–648).
-/

set_option autoImplicit false

open Set Filter Topology

namespace ExoticS4.KnotBar.GenusTwoMarking

variable (M : GenusTwoMarking) (i : Fin 2)

local notation "C" => M.cuffCollar i.castSucc
local notation "P" => M.pantsChart i

/-- At the zero pants cusp the transverse coordinate of the self cuff
tends to zero for arbitrary angular phases. -/
theorem selfCuff_depth_tendsto_of_pants_zero {ι : Type*} {l : Filter ι}
    (z : ι → ℂ) (u : ι → Circle) (v : ι → ℝ)
    (hz : ∀ j, z j ∈ PantsShear.pants) (hv : ∀ j, v j ∈ Ioo (-1 : ℝ) 0)
    (he : ∀ j, C (u j, v j) = (P).symm (z j)) (h : Tendsto z l (𝓝 0)) :
    Tendsto v l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A : Set (Circle × ℝ) := univ ×ˢ Icc (-1) (-ε)
  have hc := ((C).isOpenEmbedding (M.cuffCollar_source i.castSucc)).continuous
  have hcA : MapsTo C A (P).source := by
    intro q hq
    exact M.selfCollar_mem_pants i q.1 q.2 (by have := hq.2.2; linarith)
  have hk : IsCompact ((fun q : Circle × ℝ ↦ P (C q)) '' A) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn ((P).continuousOn.comp hc.continuousOn hcA)
  have hzero : (0 : ℂ) ∉ (fun q : Circle × ℝ ↦ P (C q)) '' A := by
    rintro ⟨q,hq,heq⟩
    have hm : P (C q) ∈ PantsShear.pants := M.pants_target i ▸ (P).map_source (hcA hq)
    exact hm.1 heq
  filter_upwards [h (hk.isClosed.isOpen_compl.mem_nhds hzero)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_neg (hv j).2]
  by_contra! hbad
  apply hj
  refine ⟨(u j,v j), ⟨trivial,(hv j).1.le,by linarith⟩, ?_⟩
  change P (C (u j, v j)) = z j
  rw [he, (P).right_inv (M.pants_target i ▸ hz j)]

/-- Pants representatives of the unit self half-annuli are bounded on
both sides of the central cuff. -/
theorem selfCuff_native_norm_le_two {u : Circle} {v : ℝ} {z : ℂ}
    (hv : v ∈ Ioo (-1 : ℝ) 1) (hz : z ∈ PantsShear.pants)
    (he : C (u,v) = (P).symm z) : ‖z‖ ≤ 2 := by
  have ht : z ∈ (P).target := M.pants_target i ▸ hz
  rcases lt_trichotomy v 0 with h | rfl | h
  · have hm : (P).symm z ∈ C '' (univ ×ˢ Ioo (-1) 0) := ⟨_,⟨trivial,hv.1,h⟩,he⟩
    rw [← M.pants_zero_end_eq_self_half i] at hm
    obtain ⟨w,hw,heq⟩ := hm
    have := (P).symm.injOn (show w ∈ (P).target from M.pants_target i ▸ hw.1) ht heq
    have hn : ‖w‖ < 1 / 4 := hw.2
    simpa only [this] using hn.le.trans (by norm_num : (1 / 4 : ℝ) ≤ 2)
  · have hs := (P).map_target ht
    have hm : (P).symm z ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source := by
      fin_cases i
      · exact Or.inl hs
      · exact Or.inr hs
    rw [M.pants_complement] at hm
    exact (hm (mem_iUnion.mpr ⟨i.castSucc,u,((M.cuffCollar_zero i.castSucc u).symm.trans he)⟩)).elim
  · have hm : (P).symm z ∈ C '' (univ ×ˢ Ioo 0 1) := ⟨_,⟨trivial,h,hv.2⟩,he⟩
    rw [← M.pants_one_end_eq_self_half i] at hm
    obtain ⟨w,hw,heq⟩ := hm
    have hew := (P).symm.injOn (show w ∈ (P).target from M.pants_target i ▸ hw.1) ht heq
    have hn : ‖w - 1‖ < 1 / 4 := hw.2
    have hb := norm_add_le (w - 1) (1 : ℂ)
    rw [sub_add_cancel,norm_one] at hb
    rw [← hew]
    linarith

/-- Native bounded pants coordinates above a self-cuff family approach
the set of its two punctures when the transverse coordinates vanish. -/
theorem selfCuff_puncture_distance_tendsto {ι : Type*} {l : Filter ι}
    (z : ι → ℂ) (u : ι → Circle) (v : ι → ℝ) (R : ℝ)
    (hz : ∀ᶠ j in l, z j ∈ PantsShear.pants ∧ ‖z j‖ ≤ R ∧ v j ∈ Icc (-1 : ℝ) 1 ∧
      C (u j, v j) = (P).symm (z j)) (h : Tendsto v l (𝓝 0)) :
    Tendsto (fun j ↦ min ‖z j‖ ‖z j - 1‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := (Metric.closedBall (0 : ℂ) R \ Metric.ball 0 ε) \ Metric.ball 1 ε
  have hk : IsCompact K := ((isCompact_closedBall _ _).diff Metric.isOpen_ball).diff Metric.isOpen_ball
  have hK : K ⊆ (P).target := by
    rw [M.pants_target]
    intro x hx
    refine ⟨fun h₀ ↦ hx.1.2 ?_, fun h₁ ↦ hx.2 ?_⟩
    · simpa only [h₀, Metric.mem_ball, dist_self] using hε
    · simpa only [h₁, Metric.mem_ball, dist_self] using hε
  have hp := hk.image_of_continuousOn ((P).continuousOn_symm.mono hK)
  let A : Set (Circle × ℝ) := (univ ×ˢ Icc (-1) 1) ∩ C ⁻¹' ((P).symm '' K)
  have hc := ((C).isOpenEmbedding (M.cuffCollar_source i.castSucc)).continuous
  have hA : IsCompact A := (isCompact_univ.prod isCompact_Icc).inter_right (hp.isClosed.preimage hc)
  have hzero : (0 : ℝ) ∉ Prod.snd '' A := by
    rintro ⟨⟨a,t⟩,⟨_,x,hx,he⟩,rfl⟩
    have hs := (P).map_target (hK hx)
    have hcut : (P).symm x ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source := by
      fin_cases i
      · exact Or.inl hs
      · exact Or.inr hs
    rw [M.pants_complement] at hcut
    apply hcut
    exact mem_iUnion.mpr ⟨i.castSucc, a, ((M.cuffCollar_zero i.castSucc a).symm.trans he.symm)⟩
  filter_upwards [hz, h ((hA.image continuous_snd).isClosed.isOpen_compl.mem_nhds hzero)] with j hj hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (norm_nonneg _) (norm_nonneg _))]
  by_contra! hbad
  apply hv
  refine ⟨(u j,v j), ⟨⟨trivial,hj.2.2.1⟩, z j, ?_, hj.2.2.2.symm⟩, rfl⟩
  rcases le_min_iff.mp hbad with ⟨h₀,h₁⟩
  simpa only [K, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero, not_lt] using
    And.intro (And.intro hj.2.1 h₀) h₁

end ExoticS4.KnotBar.GenusTwoMarking
