import ExoticS4.Paper.Manifold.BarZeroThreeSeparation
import ExoticS4.Paper.Manifold.StripTwoExitCusp

/-!
# The closing 3|0 interface at the A end

The printed strip-zero entrance and the strip-two exit approach the same
two punctures in the physical A-end disc-product chart. Inside any small
punctured product they can be joined in the original core, for each
sufficiently deep choice of parameters (X l.589–605 and 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar CableBar

private theorem printed_base (p : Domain) :
    filledBase (seamZeroPrintedCollar p) = (seamZeroPantsCycle p.2.1 : ℂ)^2 := by
  rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply]
  exact seamZeroBarCollar_filledBase (seamZeroPrintedDomain p)

/-- The printed zero-pants entrance escapes along the A-end base. -/
theorem printedZeroEntry_base_atTop {ι : Type*} {l : Filter ι} (p : ι → Domain)
    (hz : Tendsto (fun j ↦ ((p j).2.1 : ℂ)) l (𝓝 0)) :
    Tendsto (fun j ↦ ‖filledBase (seamZeroPrintedCollar (p j))‖) l atTop := by
  let z (j : ι) := ((p j).2.1 : ℂ)
  have ht : Tendsto (fun j ↦ ‖z j / (z j-1)‖^2) l (𝓝[>]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun j ↦ sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (p j).2.1.property.1
      (sub_ne_zero.mpr (p j).2.1.property.2)))⟩
    simpa [z] using ((hz.div (hz.sub_const 1) (by norm_num)).norm.pow 2)
  apply (tendsto_inv_nhdsGT_zero.comp ht).congr
  intro j
  rw [printed_base,norm_pow]
  erw [seamZeroPantsCycle_apply,norm_div]
  simp only [Function.comp_apply,z,norm_div]
  rw [← inv_pow,inv_div]

/-- At the strip-zero entrance the normal disc tends to zero and the
orbit invariant tends to the exchanged puncture four in the actual chart. -/
theorem printedZeroEntry_aEnd_coordinates {ι : Type*} {l : Filter ι} (p : ι → Domain)
    (hz : Tendsto (fun j ↦ ((p j).2.1 : ℂ)) l (𝓝 0)) :
    Tendsto (fun j ↦ aEndDiscProductChart (aEndChart (seamZeroPrintedCollar (p j))))
      l (𝓝 ((0,4) : ℂ × ℂ)) := by
  let x (j : ι) := seamZeroPrintedCollar (p j)
  let r (j : ι) := ‖filledBase (x j)‖
  let u (j : ι) := aEndDiscProductChart (aEndChart (x j))
  have hr : Tendsto r l atTop := printedZeroEntry_base_atTop p hz
  have hs : ∀ᶠ j in l, x j ∈ aEndChart.source := (hr.eventually_gt_atTop 1).mono fun j h ↦
    (mem_aEndChart_source_iff _).mpr h
  have hfst : Tendsto (fun j ↦ (u j).1) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsmall : Tendsto (fun j ↦ ‖((p j).2.1 : ℂ) / (((p j).2.1 : ℂ)-1)‖) l (𝓝 0) := by
      simpa using (hz.div (hz.sub_const 1) (by norm_num)).norm
    apply hsmall.congr'
    filter_upwards [hs] with j hj
    have hm := aEndChart.map_source hj
    rw [aEndChart_target] at hm
    dsimp only [u]
    rw [aEndDiscProductChart_radius _ hm,aEndChart_snd_eq_filledBase hj]
    change _ = (Real.sqrt ‖filledBase (seamZeroPrintedCollar (p j))‖)⁻¹
    rw [printed_base,norm_pow,Real.sqrt_sq (norm_nonneg _)]
    erw [seamZeroPantsCycle_apply]
    simp [inv_div]
  obtain ⟨C,hC,h⟩ := seamZeroBarCollar_invariant_bound
  have hb : ∀ᶠ j in l, ‖(u j).2-4‖ ≤ C*(r j)⁻¹ := by
    filter_upwards [hr.eventually_gt_atTop 256] with j hj
    have hx : x j = seamZeroBarCollar (seamZeroPrintedDomain (p j)) := by
      change seamZeroPrintedCollar _ = _
      rw [seamZeroPrintedCollar,OpenPartialHomeomorph.trans_apply]
      rfl
    have hj' : 256 < ‖filledBase (seamZeroBarCollar (seamZeroPrintedDomain (p j)))‖ := by rw [← hx]; exact hj
    have he := h (seamZeroPrintedDomain (p j)) hj'
    rw [← hx] at he
    change r j * ‖(u j).2-4‖ ≤ C at he
    rw [← div_eq_mul_inv,le_div_iff₀ (by linarith : 0 < r j),mul_comm]
    exact he
  have hzero : Tendsto (fun j ↦ C*(r j)⁻¹) l (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp hr).const_mul C
  have hδ := squeeze_zero' (.of_forall fun j ↦ norm_nonneg ((u j).2-4)) hb hzero
  have hsecond : Tendsto (fun j ↦ (u j).2) l (𝓝 4) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simpa only [dist_eq_norm] using hδ.eventually_lt_const hε
  exact hfst.prodMk_nhds hsecond

/-- The actual A-end chart recording the normal disc and orbit together. -/
def aEndNodeProductChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) := aEndChart.trans aEndDiscProductChart

/-- The two punctured disks at the node in the physical coordinate chart. -/
def aEndNodeBox (r : ℝ) : Set (ℂ × ℂ) :=
  (ball 0 r \ {0}) ×ˢ (ball 4 r \ {4})

private theorem product_source {x : OSpace} (h : x ∈ aEndChart.source) : x ∈ aEndNodeProductChart.source := by
  refine ⟨h,?_⟩
  change aEndChart x ∈ aEndModelRegion
  have ht := aEndChart.map_source h
  rw [aEndChart_target] at ht
  exact ht

private theorem box_target {r : ℝ} (hr : r ≤ 1) :
    aEndNodeBox r ⊆ aEndNodeProductChart.target := by
  intro q hq
  have hzero : q.2 ≠ 0 := by
    intro he
    have hh := hq.2.1
    rw [Metric.mem_ball,dist_eq_norm,he] at hh
    norm_num at hh
    linarith
  have ht : q ∈ aEndDiscProductChart.target := ⟨⟨ball_subset_ball hr hq.1.1,hq.1.2⟩,
    fun h ↦ (Set.mem_insert_iff.mp h).elim hzero hq.2.2⟩
  exact ⟨ht,aEndChart_target.symm ▸ aEndDiscProductChart.map_target ht⟩

/-- Any two physical points in the small punctured product can be joined
inside that same product in the original core. -/
theorem exists_aEnd_core_connector {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {x y : OSpace}
    (hx : x ∈ aEndChart.source) (hy : y ∈ aEndChart.source)
    (hX : aEndNodeProductChart x ∈ aEndNodeBox r) (hY : aEndNodeProductChart y ∈ aEndNodeBox r) :
    ∃ γ : Path x y, ∀ t, γ t ∈ aEndChart.source ∧ aEndNodeProductChart (γ t) ∈ aEndNodeBox r := by
  have hpc (z : ℂ) : IsPathConnected (ball z r \ {z}) :=
    TauCeti.isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) z hr
  let _ : PathConnectedSpace ↥(aEndNodeBox r) := isPathConnected_iff_pathConnectedSpace.mp ((hpc 0).prod (hpc 4))
  let p := PathConnectedSpace.somePath (⟨aEndNodeProductChart x,hX⟩ : aEndNodeBox r) ⟨aEndNodeProductChart y,hY⟩
  let f (z : aEndNodeBox r) := aEndNodeProductChart.symm z.val
  have hf : Continuous f := aEndNodeProductChart.continuousOn_symm.comp_continuous continuous_subtypeVal
    (fun z ↦ box_target hr₁ z.property)
  refine ⟨(p.map hf).cast (aEndNodeProductChart.left_inv (product_source hx)).symm
    (aEndNodeProductChart.left_inv (product_source hy)).symm,fun t ↦ ?_⟩
  have ht := box_target hr₁ (p t).property
  exact ⟨(aEndNodeProductChart.map_target ht).1,
    (aEndNodeProductChart.right_inv ht).symm ▸ (p t).property⟩

private theorem eventually_mem_box {ι : Type*} {l : Filter ι} (x : ι → OSpace) {r : ℝ} (hr : 0 < r)
    (hx : Tendsto (fun j ↦ ‖filledBase (x j)‖) l atTop)
    (hc : Tendsto (fun j ↦ aEndNodeProductChart (x j)) l (𝓝 ((0,4) : ℂ × ℂ))) :
    ∀ᶠ j in l, x j ∈ aEndChart.source ∧ aEndNodeProductChart (x j) ∈ aEndNodeBox r := by
  have hf := (continuous_fst.tendsto ((0,4) : ℂ × ℂ)).comp hc
  have hg := (continuous_snd.tendsto ((0,4) : ℂ × ℂ)).comp hc
  filter_upwards [hx.eventually_gt_atTop 1,hf (ball_mem_nhds 0 hr),hg (ball_mem_nhds 4 hr)] with j hj h₀ h₄
  have h := (mem_aEndChart_source_iff _).mpr hj
  have hm := aEndNodeProductChart.map_source (product_source h)
  have he : aEndNodeProductChart (x j) ∈ aEndDiscProductChart.target := hm.1
  refine ⟨h,⟨h₀,he.1.2⟩,h₄,?_⟩
  intro hh
  exact he.2 (Set.mem_insert_of_mem _ hh)

namespace StripSevenTwoConnector

/-- At sufficiently deep physical parameters the actual exterior-strip
endpoint connects back to the printed self-cuff entrance inside any
prescribed small A-end box. This supplies a pointwise core connector. -/
theorem eventually_exists_closing_core_connector {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (e : ι → ExternalCuffTraversal.Entry H)
    (he : ∀ j, (e j).val = normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j))
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) (A B : Fin 2 → ℤ)
    (p : ι → Domain) (hz : Tendsto (fun j ↦ ((p j).2.1 : ℂ)) l (𝓝 0)) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    let q (j : ι) := ExternalCuffTraversal.exit H (A 0) (B 0) (A 1) (B 1) (e j)
    ∀ᶠ j in l, ∃ γ : Path (barZeroThreeMarkedSeamPair.chart (.inr (q j))) (seamZeroPrintedCollar (p j)),
      ∀ t, γ t ∈ aEndChart.source ∧ aEndNodeProductChart (γ t) ∈ aEndNodeBox r := by
  intro q
  let x (j : ι) := barZeroThreeMarkedSeamPair.chart (.inr (q j))
  let y (j : ι) := seamZeroPrintedCollar (p j)
  have hx := eventually_mem_box x hr (stripTwo_exit_base_atTop H s h level a b e he hd A B)
    (stripTwo_exit_aEnd_coordinates H s h level a b e he hd A B)
  have hy := eventually_mem_box y hr (printedZeroEntry_base_atTop p hz) (printedZeroEntry_aEnd_coordinates p hz)
  filter_upwards [hx,hy] with j h₁ h₂
  exact exists_aEnd_core_connector hr hr₁ h₁.1 h₂.1 h₁.2 h₂.2

end StripSevenTwoConnector

end ExoticS4.KnotBar
