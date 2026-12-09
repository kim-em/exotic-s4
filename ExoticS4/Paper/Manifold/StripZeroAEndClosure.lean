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

/-- Around every pair of endpoints of the physical A-end node, one can
choose the entire joining arc continuously in both endpoints and time.
All the arcs remain in the prescribed punctured product of disks. -/
theorem exists_aEnd_local_closing_family {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (x y : ℂ × ℂ)
    (hx : x ∈ aEndNodeBox r) (hy : y ∈ aEndNodeBox r) :
    ∃ δ > 0, ∃ F : C((↥(ball x δ) × ↥(ball y δ)) × I, OSpace),
      ∀ p, F (p,0) = aEndNodeProductChart.symm p.1.val ∧ F (p,1) = aEndNodeProductChart.symm p.2.val ∧
        ∀ t, F (p,t) ∈ aEndChart.source ∧ aEndNodeProductChart (F (p,t)) ∈ aEndNodeBox r := by
  have hpc (z : ℂ) : IsPathConnected (ball z r \ {z}) :=
    TauCeti.isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) z hr
  let _ : PathConnectedSpace ↥(aEndNodeBox r) := isPathConnected_iff_pathConnectedSpace.mp ((hpc 0).prod (hpc 4))
  let p := PathConnectedSpace.somePath (⟨x,hx⟩ : aEndNodeBox r) ⟨y,hy⟩
  let γ (t : I) := (p t).val
  have hγ : Continuous γ := continuous_subtypeVal.comp p.continuous
  have hopen : IsOpen (aEndNodeBox r) := (isOpen_ball.sdiff isClosed_singleton).prod (isOpen_ball.sdiff isClosed_singleton)
  obtain ⟨δ,hδ,hs⟩ := (isCompact_range hγ).exists_thickening_subset_open hopen (range_subset_iff.mpr fun t ↦ (p t).property)
  let P := ↥(ball x δ) × ↥(ball y δ)
  let shift (q : P) (t : I) := (1 - (t : ℝ)) • (q.1.val - x) + (t : ℝ) • (q.2.val - y)
  let z (w : P × I) := γ w.2 + shift w.1 w.2
  have hz : Continuous z := by dsimp only [z,shift,P]; fun_prop
  have hm (w : P × I) : z w ∈ aEndNodeBox r := by
    apply hs
    apply Metric.mem_thickening_iff.mpr
    refine ⟨γ w.2,mem_range_self w.2,?_⟩
    rw [dist_eq_norm]
    change ‖γ w.2 + shift w.1 w.2 - γ w.2‖ < δ
    rw [add_sub_cancel_left]
    have h₀ : ‖w.1.1.val - x‖ < δ := by simpa only [Metric.mem_ball,dist_eq_norm] using w.1.1.property
    have h₁ : ‖w.1.2.val - y‖ < δ := by simpa only [Metric.mem_ball,dist_eq_norm] using w.1.2.property
    have hnow := norm_add_le ((1 - (w.2 : ℝ)) • (w.1.1.val - x)) ((w.2 : ℝ) • (w.1.2.val - y))
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr w.2.property.2),
      Real.norm_of_nonneg w.2.property.1] at hnow
    apply lt_of_le_of_lt hnow
    have hh := max_lt h₀ h₁
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖w.1.1.val-x‖ ‖w.1.2.val-y‖) (sub_nonneg.mpr w.2.property.2),
      mul_le_mul_of_nonneg_left (le_max_right ‖w.1.1.val-x‖ ‖w.1.2.val-y‖) w.2.property.1]
  let F : C(P × I,OSpace) := ⟨fun w ↦ aEndNodeProductChart.symm (z w),
    aEndNodeProductChart.continuousOn_symm.comp_continuous hz (fun w ↦ box_target hr₁ (hm w))⟩
  refine ⟨δ,hδ,F,fun q ↦ ⟨?_,?_,?_⟩⟩
  · have h : γ 0 = x := congrArg Subtype.val p.source
    apply congrArg aEndNodeProductChart.symm
    simp [z,shift,h]
  · have h : γ 1 = y := congrArg Subtype.val p.target
    apply congrArg aEndNodeProductChart.symm
    simp [z,shift,h]
  · intro t
    have ht := box_target hr₁ (hm (q,t))
    exact ⟨(aEndNodeProductChart.map_target ht).1,(aEndNodeProductChart.right_inv ht).symm ▸ hm (q,t)⟩

/-- A local family of closing paths for independently varying endpoints
in the physical core, with all times inside the specified A-end box. -/
def HasLocalAEndClosingFamily (r : ℝ) (x y : OSpace) : Prop :=
  ∃ U V : Set OSpace, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      ∃ F : C((U × V) × I,OSpace), ∀ p, F (p,0) = p.1.val ∧ F (p,1) = p.2.val ∧
        ∀ t, F (p,t) ∈ aEndChart.source ∧ aEndNodeProductChart (F (p,t)) ∈ aEndNodeBox r

/-- Around any two physical endpoints in the node box, the closing arcs
vary continuously with the original core points, on open neighborhoods
in the original four-dimensional space. -/
theorem exists_aEnd_closing_family_at {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {x y : OSpace}
    (hx : x ∈ aEndChart.source) (hy : y ∈ aEndChart.source)
    (hX : aEndNodeProductChart x ∈ aEndNodeBox r) (hY : aEndNodeProductChart y ∈ aEndNodeBox r) :
    HasLocalAEndClosingFamily r x y := by
  let chart := aEndNodeProductChart
  obtain ⟨δ,hδ,F,hF⟩ := exists_aEnd_local_closing_family hr hr₁ (chart x) (chart y) hX hY
  let U (m : OSpace) := chart.source ∩ chart ⁻¹' ball (chart m) δ
  have ho (m : OSpace) : IsOpen (U m) := chart.isOpen_inter_preimage isOpen_ball
  let c (m : OSpace) (v : U m) : ball (chart m) δ := ⟨chart v.val,v.property.2⟩
  have hc (m : OSpace) : Continuous (c m) :=
    (chart.continuousOn.comp_continuous continuous_subtypeVal (fun v ↦ v.property.1)).subtype_mk _
  let f (p : U x × U y) := (c x p.1,c y p.2)
  have hf : Continuous f := ((hc x).comp continuous_fst).prodMk ((hc y).comp continuous_snd)
  let G : C(((U x) × (U y)) × I,OSpace) := ⟨fun w ↦ F (f w.1,w.2),
    F.continuous.comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨U x,U y,ho x,⟨product_source hx,show chart x ∈ ball (chart x) δ from mem_ball_self hδ⟩,ho y,⟨product_source hy,show chart y ∈ ball (chart y) δ from mem_ball_self hδ⟩,
    G,fun p ↦ ?_⟩
  obtain ⟨h₀,h₁,hw⟩ := hF (f p)
  exact ⟨h₀.trans (chart.left_inv p.1.property.1),h₁.trans (chart.left_inv p.2.property.1),hw⟩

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

/-- The actual strip-two exit and incoming printed strip-zero endpoint
eventually admit jointly continuous local closing arcs in every prescribed
node box, including independent perturbations of both physical endpoints. -/
theorem eventually_hasLocalAEndClosingFamily {ι : Type*} {l : Filter ι} (H : KnotBarPiece)
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (a b : ℤ)
    (e : ι → ExternalCuffTraversal.Entry H)
    (he : ∀ j, (e j).val = normalizedTarget (FourBarAttachment.polygonZeroStripSevenExit a b (s j) (h j)) (level j))
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) (A B : Fin 2 → ℤ)
    (p : ι → Domain) (hz : Tendsto (fun j ↦ ((p j).2.1 : ℂ)) l (𝓝 0)) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    let q (j : ι) := ExternalCuffTraversal.exit H (A 0) (B 0) (A 1) (B 1) (e j)
    ∀ᶠ j in l, HasLocalAEndClosingFamily r (barZeroThreeMarkedSeamPair.chart (.inr (q j))) (seamZeroPrintedCollar (p j)) := by
  intro q
  let x (j : ι) := barZeroThreeMarkedSeamPair.chart (.inr (q j))
  let y (j : ι) := seamZeroPrintedCollar (p j)
  have hx := eventually_mem_box x hr (stripTwo_exit_base_atTop H s h level a b e he hd A B)
    (stripTwo_exit_aEnd_coordinates H s h level a b e he hd A B)
  have hy := eventually_mem_box y hr (printedZeroEntry_base_atTop p hz) (printedZeroEntry_aEnd_coordinates p hz)
  filter_upwards [hx,hy] with j h₁ h₂
  exact exists_aEnd_closing_family_at hr hr₁ h₁.1 h₂.1 h₁.2 h₂.2

end StripSevenTwoConnector

end ExoticS4.KnotBar
