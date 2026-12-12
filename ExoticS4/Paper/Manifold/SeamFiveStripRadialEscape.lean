import ExoticS4.Paper.Manifold.MarkedPantsSelfCuspEscape
import ExoticS4.Paper.Manifold.SeamFiveStripTraversal
import ExoticS4.Paper.Manifold.FourBarNodeEndpointEscape
import ExoticS4.Paper.Manifold.StationaryNodeSlit

/-!
# Radial escape of the polygon-zero self passage

The physical strip-7 paths preserve their outward height. In the native
pants overlap their transverse self-cuff coordinates shrink uniformly over
the crossing time, so that the stationary seam radius tends to zero
(X l.618–623, 640–648, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

open BarPantsCollar

/-- The entire native seam-five chart misses the open filling summand. -/
theorem seamFiveChart_symm_notMem_fill (q : ℂ × ℂ) (ht : q ∈ seamFiveChart.target) :
    seamFiveChart.symm q ∉ range (OpenGlue.inr fillGlue) := by
  have hm := seamFiveChart_target ▸ ht
  have hfar : 5 / 4 < ‖q.1 - 2‖ := (by norm_num : (5 / 4 : ℝ) < 2).trans hm.1.2
  change q ∈ (stationaryRegionOSpaceChart seamFiveRegion seamFiveRegion_fixed).target at ht
  rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target] at ht
  rintro ⟨y,hy⟩
  have hsrc := (OpenGlue.inl_eq_inr_iff.mp hy.symm).1
  change (stationaryRegionChart seamFiveRegion seamFiveRegion_fixed).symm q ∈ fillGlue.source at hsrc
  rcases (Set.ext_iff.mp baseA_union_baseB q.2).mpr ht.2.2 with hA | hB
  · rw [stationaryRegionChart_symm_of_mem_baseA _ _ q ht.1 hA ht.2.1] at hsrc
    have hc := fillA_source_of_inl_mem hsrc
    exact not_fill_of_far_fiber hfar hc.2.1 hc.2.2
  · rw [stationaryRegionChart_symm_of_mem_baseB _ _ q ht.1 hB ht.2.1] at hsrc
    have hc := fillB_source_of_inr_mem hsrc
    exact not_fill_of_far_fiber hfar hc.2.1 hc.2.2

private theorem seamFive_misses_fill (d : Domain) :
    seamFiveCollar d ∉ range (OpenGlue.inr fillGlue) := by
  have he := congrArg seamFiveChart.symm (seamFiveParam_apply d).symm
  exact he ▸ seamFiveChart_symm_notMem_fill _ (seamFiveImage_subset_target (seamFiveCoord_mem d))

private theorem seamFive_base_dist (d : Domain) :
    dist (filledBase (seamFiveCollar d)) 1 = baseSeamRadius d.2.1 d.2.2 := by
  have he : seamFiveChart.symm (seamFiveCoord d) = seamFiveCollar d :=
    congrArg seamFiveChart.symm (seamFiveParam_apply d).symm
  rw [← he, seamFiveChart, filledBase_stationary_symm _ _ (seamFiveImage_subset_target (seamFiveCoord_mem d)), dist_eq_norm]
  simp [seamFiveCoord, Real.norm_of_nonneg (baseSeamRadius_pos d.2.1.property d.2.2).le]

/-- Native seam-five representatives escape the physical corner when their
pants coordinates approach the two finite punctures, at arbitrary heights. -/
theorem seamFive_no_limit_at_pants_punctures {ι : Type*} {l : Filter ι} [NeBot l] (d : ι → Domain)
    (h : Tendsto (fun j ↦ min ‖((d j).2.1 : ℂ)‖ ‖((d j).2.1 : ℂ) - 1‖) l (𝓝 0)) :
    ∀ x, ¬ Tendsto (fun j ↦ seamFiveCollar (d j)) l (𝓝 x) := by
  apply no_limit_at_missing_base_one _ (.of_forall fun j ↦ seamFive_misses_fill (d j))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs := h.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hs
  filter_upwards [hs.eventually_lt_const hε] with j hj
  rw [seamFive_base_dist]
  have hb := baseSeamRadius_lt_bound (d j).2.1.property (d j).2.2
  have ht := pantsTaper_nonneg ((d j).2.1 : ℂ)
  have hl : pantsTaper (d j).2.1 ≤ (min ‖((d j).2.1 : ℂ)‖ ‖((d j).2.1 : ℂ) - 1‖) ^ 2 := by
    rcases le_total ‖((d j).2.1 : ℂ)‖ ‖((d j).2.1 : ℂ) - 1‖ with h₀ | h₁
    · rw [min_eq_left h₀]
      exact pantsTaper_le_norm_sq _
    · rw [min_eq_right h₁]
      exact pantsTaper_le_sub_one_sq _
  change (min ‖((d j).2.1 : ℂ)‖ ‖((d j).2.1 : ℂ) - 1‖) ^ 2 < ε at hj
  linarith

end ExoticS4.KnotBar

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar

private abbrev K := roundedProductBarPiece
private abbrev M := roundedProductBarPiece.space.boundary

private theorem scale_bound (t : I) : |1 - 2 * (t : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩

private theorem moving_tendsto {ι : Type*} {l : Filter ι} (t : ι → I) (v : ι → ℝ)
    (h : Tendsto v l (𝓝 0)) : Tendsto (fun j ↦ (1 - 2 * (t j : ℝ)) * v j) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with j hj
  rw [Real.dist_eq, sub_zero, abs_mul]
  exact ((mul_le_mul_of_nonneg_right (scale_bound _) (abs_nonneg _)).trans_eq (one_mul _)).trans_lt
    (by simpa only [Real.dist_eq, sub_zero] using hj)

local notation "native" => SelfCuffTraversal.path K 1

/-- At every time for which the physical bar passage has a seam-five
representative, its pants coordinate approaches the two punctures as the
incoming depth vanishes. The crossing time and both section phases may vary. -/
theorem polygonZeroStripSeven_puncture_distance {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (t : ι → I) (a b : ℤ) (d : ι → Domain)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0))
    (hm : ∀ᶠ j in l, native a b (polygonZeroStripSevenEntry (s j) (h j)) (t j) = collar K 1 a b (d j)) :
    Tendsto (fun j ↦ min ‖((d j).2.1 : ℂ)‖ ‖((d j).2.1 : ℂ) - 1‖) l (𝓝 0) := by
  let e (j : ι) := polygonZeroStripSevenEntry (s j) (h j)
  choose u v hv he hp using fun j ↦ SelfCuffTraversal.exists_path_cuff_coordinates K 1 a b (e j)
  have hz : Tendsto (fun j ↦ ((e j).val.2.1 : ℂ)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd.eventually_lt_const hε] with j hj
    simpa only [dist_eq_norm, sub_zero, e, polygonZeroStripSevenEntry, outerCableSeamFiveParameter_norm] using hj
  have hdepth := M.selfCuff_depth_tendsto_of_pants_zero 1 _ u v (fun j ↦ (e j).val.2.1.property) hv he hz
  let w (j : ι) := (1 - 2 * (t j : ℝ)) * v j
  apply M.selfCuff_puncture_distance_tendsto 1 _ u w 2 _ (moving_tendsto t v hdepth)
  filter_upwards [hm] with j hj
  change native a b (e j) (t j) = _ at hj
  rw [hp j (t j)] at hj
  have hc : M.cuffCollar (1 : Fin 2).castSucc (u j,w j) = (M.pantsChart 1).symm ((d j).2.1 : ℂ) :=
    congrArg Prod.fst (K.space.isOpenEmbedding_collar.injective (congrArg Prod.snd hj))
  have hb : |w j| < 1 := by
    dsimp only [w]
    rw [abs_mul, abs_of_neg (hv j).2]
    have hn := mul_le_mul_of_nonneg_right (scale_bound (t j)) (neg_nonneg.mpr (hv j).2.le)
    rw [one_mul] at hn
    linarith [(hv j).1]
  exact ⟨(d j).2.1.property, M.selfCuff_native_norm_le_two 1 (abs_lt.mp hb) (d j).2.1.property hc,
    ⟨(abs_lt.mp hb).1.le,(abs_lt.mp hb).2.le⟩,hc⟩

/-- The exit of the self passage approaches the specific seam-five cusp
at one for every incoming family whose cuff depth tends to zero. -/
theorem polygonZeroStripSevenExit_tendsto_one {ι : Type*} {l : Filter ι}
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (a b : ℤ)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    Tendsto (fun j ↦ ((polygonZeroStripSevenExit a b (s j) (h j)).2.1 : ℂ)) l (𝓝 1) := by
  let d (j : ι) := polygonZeroStripSevenExit a b (s j) (h j)
  have hc := polygonZeroStripSeven_puncture_distance s h (fun _ ↦ 1) a b d hd
    (.of_forall fun j ↦ (native a b (polygonZeroStripSevenEntry (s j) (h j))).target)
  have he (j : ι) : ‖((d j).2.1 : ℂ) - 1‖ ≤ ‖((d j).2.1 : ℂ)‖ := by
    have hh : ‖((d j).2.1 : ℂ) - 1‖ < 1 / 4 := polygonZeroStripSevenExit_pants a b (s j) (h j)
    have ht := norm_sub_le ((d j).2.1 : ℂ) (((d j).2.1 : ℂ) - 1)
    rw [sub_sub_cancel,norm_one] at ht
    linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc.eventually_lt_const hε] with j hj
  simpa only [dist_eq_norm, min_eq_right (he j), d] using hj

private theorem native_escape {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (t : ι → I) (a b : ℤ)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) :
    ∀ y, ¬ Tendsto (fun j ↦ native a b (polygonZeroStripSevenEntry (s j) (h j)) (t j)) l (𝓝 y) := by
  let e (j : ι) := polygonZeroStripSevenEntry (s j) (h j)
  choose u v _ _ hp using fun j ↦ SelfCuffTraversal.exists_path_cuff_coordinates K 1 a b (e j)
  have ht : Tendsto (fun j ↦ (e j).val.2.2) l atTop := outerCableStationaryHeight_tendsto_atTop s hd
  intro y hy
  have hπ := continuous_snd.continuousAt.tendsto.comp hy
  have hr (R : ℝ) : y.2 ∈ K.space.collar '' {z | R ≤ z.2} := by
    apply (roundedEnd_isClosed_ray R).mem_of_tendsto hπ
    filter_upwards [tendsto_atTop.mp ht R] with j hj
    change (native a b (e j) (t j)).2 ∈ _
    rw [hp]
    exact ⟨_,hj,rfl⟩
  obtain ⟨z,_,he⟩ := hr 0
  obtain ⟨w,hw,he'⟩ := hr (z.2+1)
  have hwz := congrArg Prod.snd (K.space.isOpenEmbedding_collar.injective (he'.trans he.symm))
  change z.2+1 ≤ w.2 at hw
  linarith

private theorem native_ne_seamFour (s : cuffRegion fixedCuffBase) (h : Band) (t : I)
    (a b a' b' : ℤ) (d : Domain) :
    native a b (polygonZeroStripSevenEntry s h) t ≠ collar K 0 a' b' d := by
  obtain ⟨u,v,_,_,hp⟩ := SelfCuffTraversal.exists_path_cuff_coordinates K 1 a b (polygonZeroStripSevenEntry s h)
  let w := (1 - 2 * (t : ℝ)) * v
  have h₁ : M.cuffCollar (1 : Fin 2).castSucc (u,w) ∈ M.torusRegion 1 := by
    change _ ∈ (M.torusRegion 1 : Set M.carrier)
    rw [M.torusRegion_eq]
    by_cases hw : w = 0
    · exact Or.inr ⟨u,by rw [hw,M.cuffCollar_zero]⟩
    · exact Or.inl (M.selfCollar_mem_pants 1 u w hw)
  have h₀ : (M.pantsChart 0).symm (d.2.1 : ℂ) ∈ M.torusRegion 0 := by
    change _ ∈ (M.torusRegion 0 : Set M.carrier)
    rw [M.torusRegion_eq]
    exact Or.inl ((M.pantsChart 0).map_target (M.pants_target 0 ▸ d.2.1.property))
  intro he
  rw [hp] at he
  have hh : M.cuffCollar (1 : Fin 2).castSucc (u,w) = (M.pantsChart 0).symm (d.2.1 : ℂ) :=
    congrArg Prod.fst (K.space.isOpenEmbedding_collar.injective (congrArg Prod.snd he))
  exact Set.disjoint_left.mp M.disjoint_torusRegions h₀ (hh ▸ h₁)

private theorem escape_inl {ι : Type*} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {l : Filter ι}
    (e : OpenPartialHomeomorph X Y) (f : ι → X) (hf : ∀ x, ¬ Tendsto f l (𝓝 x))
    (hm : ¬ ∀ᶠ j in l, f j ∈ e.source) : ∀ y : OpenGlue e, ¬ Tendsto (fun j ↦ OpenGlue.inl e (f j)) l (𝓝 y) := by
  intro y hy
  obtain ⟨x|x,rfl⟩ := OpenGlue.mk_surjective y
  · exact hf x (OpenGlue.isOpenEmbedding_inl.isEmbedding.tendsto_nhds_iff.mpr hy)
  · apply hm
    have hc : ∀ᶠ j in l, OpenGlue.inl e (f j) ∈ range (OpenGlue.inr e) :=
      hy (OpenGlue.isOpenEmbedding_inr.isOpen_range.mem_nhds (mem_range_self x))
    exact hc.mono fun j ⟨z,hz⟩ ↦ (OpenGlue.inl_eq_inr_iff.mp hz.symm).1

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "j₁" => BarAttachment.coreMap barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "S" => barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
local notation "j₂" => twoHandleCoreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅
local notation "e₂" => BarAttachment.attachment S K a₄₅ b₄₅
local notation "e₃" => CableHandleAttachment.attachment H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
local notation "j₃" => CableHandleAttachment.coreMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "bar" => barFortyFiveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "strip" => polygonZeroStripSeven H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- All times of the physical reversed strip-7 traversal escape the
complete four-bar space as the incoming cuff depth tends to zero. -/
theorem polygonZeroStripSeven_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (t : ι → I)
    (hd : Tendsto (fun i ↦ cuffDepth (s i)) l (𝓝 0)) :
    ∀ x, ¬ Tendsto (fun i ↦ strip (s i) (h i) (t i)) l (𝓝 x) := by
  classical
  let f (i : ι) := native (a₄₅ 1) (b₄₅ 1) (polygonZeroStripSevenEntry (s i) (h i)) (t i)
  have hn := native_escape s h t (a₄₅ 1) (b₄₅ 1) hd
  change ∀ x, ¬ Tendsto (fun i ↦ bar (f i)) l (𝓝 x)
  by_cases hm : ∀ᶠ i in l, ∃ d : Domain, f i = collar K 1 (a₄₅ 1) (b₄₅ 1) d
  · obtain ⟨_,d₀,_⟩ := hm.exists
    let d (i : ι) := if he : ∃ q, f i = collar K 1 (a₄₅ 1) (b₄₅ 1) q then he.choose else d₀
    have he : ∀ᶠ i in l, f i = collar K 1 (a₄₅ 1) (b₄₅ 1) (d i) :=
      hm.mono fun i hi ↦ by simpa only [d,dite_eq_left hi] using hi.choose_spec
    have ho := seamFive_no_limit_at_pants_punctures d (polygonZeroStripSeven_puncture_distance s h t _ _ d hd he)
    have hbar : ∀ y, ¬ Tendsto (fun i ↦ collar K 1 (a₄₅ 1) (b₄₅ 1) (d i)) l (𝓝 y) :=
      fun y hy ↦ hn y (hy.congr' (he.mono fun _ hi ↦ hi.symm))
    intro x hx
    apply seamFive_no_fourBar_limit H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ d ho hbar x
    exact hx.congr' (he.mono fun i hi ↦ (congrArg bar hi).trans (seamFive_core_bar _ _ _ _ _ _ _ _ (d i)).symm)
  · have extract (i : ι) (x) (hx : OpenGlue.inl e₂ x = OpenGlue.inr e₂ (f i)) :
        ∃ d : Domain, f i = collar K 1 (a₄₅ 1) (b₄₅ 1) d := by
      obtain ⟨d|d,_,he⟩ := (core_eq_bar_iff S K a₄₅ b₄₅ _ _).mp hx
      · exact (native_ne_seamFour (s i) (h i) (t i) _ _ _ _ d he.symm).elim
      · exact ⟨d,he.symm⟩
    let g (i : ι) := OpenGlue.inr e₂ (f i)
    have hg : ∀ y, ¬ Tendsto g l (𝓝 y) := by
      intro y hy
      obtain ⟨x|x,rfl⟩ := OpenGlue.mk_surjective y
      · apply hm
        have hc : ∀ᶠ i in l, g i ∈ range (OpenGlue.inl e₂) :=
          hy (OpenGlue.isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self x))
        exact hc.mono fun i ⟨z,hz⟩ ↦ extract i z hz
      · exact hn x (OpenGlue.isOpenEmbedding_inr.isEmbedding.tendsto_nhds_iff.mpr hy)
    have h₃ : ∀ y, ¬ Tendsto (fun i ↦ OpenGlue.inl e₃ (g i)) l (𝓝 y) := by
      apply escape_inl _ _ hg
      intro he
      apply hm
      filter_upwards [he] with i hi
      rw [CableHandleAttachment.attachment_source] at hi
      obtain ⟨x,_,hx⟩ := hi
      exact extract i (j₁ x) hx
    apply escape_inl _ _ h₃
    intro he
    apply hm
    filter_upwards [he] with i hi
    rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at hi
    obtain ⟨p,hp⟩ := hi
    change j₃ (barZeroThreeMarkedSeamPair.chart p) = OpenGlue.inl e₃ (g i) at hp
    exact extract i (j₁ (barZeroThreeMarkedSeamPair.chart p)) (OpenGlue.inl_injective hp)

/-- The strip-7 portion of an attachment has no graph limit at inner
radius one half for any cap map with the actual radial coordinate. -/
theorem polygonZeroStripSeven_inner_notMem_closure
    (h : cuffRegion fixedCuffBase × I → Band) (cap : cuffRegion fixedCuffBase × I → PolygonCap.Cap)
    (hr : ∀ p, ‖((cap p).2 : ℂ)‖ = 1 / 2 + 2 * cuffDepth p.1)
    (x : Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃) (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x, z) ∉ closure (range fun p : cuffRegion fixedCuffBase × I ↦ (strip p.1 (h p) p.2, cap p)) := by
  apply cuffDepth_inner_notMem_closure _ _ cap hr x z hz
  intro l hl hd
  exact polygonZeroStripSeven_no_limit H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ Prod.fst h Prod.snd hd

end ExoticS4.KnotBar.FourBarAttachment
