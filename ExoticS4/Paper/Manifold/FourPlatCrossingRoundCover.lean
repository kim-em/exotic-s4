import ExoticS4.Paper.Manifold.FourPlatCrossingRoundComponents
import Mathlib.Analysis.Convex.Contractible

/-!
# An open cover of each crossing half by two contractible sets

A continuous width shrinks to zero along the deleted arcs. The two
transverse regions with this variable width have contractible product
coordinates. Their overlap is the planar cut times an open interval.
-/

open TauCeti Set Topology
open scoped Function unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem round_directed_involutive (b : Bool) (x : ℝ) :
    directed b (directed b x) = x := by cases b <;> simp [directed]

private theorem round_directed_zero (b : Bool) : directed b 0 = 0 := by
  cases b <;> simp [directed]

private theorem continuous_round_directed (b : Bool) : Continuous (directed b) := by
  cases b
  · exact continuous_neg
  · exact continuous_id

/-- The unclipped planar base is a Euclidean closed half-space. -/
def roundBaseProduct (b : Bool) : roundBase b ≃ₜ ℝ × Ici (0 : ℝ) where
  toFun u := (u.val.1, ⟨directed b (roundHeight u.val) - cutoff, mem_Ici.mpr (sub_nonneg.mpr (show cutoff ≤ directed b (roundHeight u.val) from u.property))⟩)
  invFun v := ⟨(v.1, 2 * (directed b (v.2.val + cutoff) - 2 * v.1 ^ 2 + 1)), by
    have he : roundHeight (v.1,2*(directed b (v.2.val+cutoff)-2*v.1^2+1)) =
        directed b (v.2.val + cutoff) := by
      unfold roundHeight
      dsimp
      ring
    change cutoff ≤ directed b (roundHeight _)
    rw [he,round_directed_involutive]
    exact le_add_of_nonneg_left v.2.property⟩
  left_inv u := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change 2 * (directed b (directed b (roundHeight u.val) - cutoff + cutoff) -
      2 * u.val.1^2 + 1) = u.val.2
    rw [sub_add_cancel,round_directed_involutive,roundHeight]
    ring
  right_inv v := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change directed b (roundHeight (v.1,2*(directed b (v.2.val+cutoff)-2*v.1^2+1))) -
      cutoff = v.2.val
    have he : roundHeight (v.1,2*(directed b (v.2.val+cutoff)-2*v.1^2+1)) =
        directed b (v.2.val + cutoff) := by
      unfold roundHeight
      dsimp
      ring
    rw [he,round_directed_involutive,add_sub_cancel_right]
  continuous_toFun := by
    have hr : Continuous (fun u : roundBase b ↦ roundHeight u.val) := by
      unfold roundHeight; fun_prop
    exact (continuous_fst.comp continuous_subtypeVal).prodMk
      ((((continuous_round_directed b).comp hr).sub continuous_const).subtype_mk _)
  continuous_invFun := by
    have hr : Continuous (fun v : ℝ × Ici (0:ℝ) ↦ directed b (v.2.val + cutoff)) :=
      (continuous_round_directed b).comp
      ((continuous_subtypeVal.comp continuous_snd : Continuous (fun v : ℝ × Ici (0:ℝ) ↦
        v.2.val)).add continuous_const)
    exact (show Continuous (fun v : ℝ × Ici (0:ℝ) ↦
      (v.1,2*(directed b (v.2.val+cutoff)-2*v.1^2+1))) by fun_prop).subtype_mk _

/-- Width of the transverse overlap, which vanishes exactly on the deleted circle. -/
def roundGap (u : ℝ × ℝ) : ℝ := |roundRadius u - 1|

private theorem continuous_roundGap : Continuous roundGap := by
  unfold roundGap roundRadius
  fun_prop

private theorem roundGap_pos {u : ℝ × ℝ} : 0 < roundGap u ↔ roundRadius u ≠ 1 := by
  simp [roundGap,abs_pos,sub_ne_zero]

private theorem roundGap_zero {u : ℝ × ℝ} : roundGap u = 0 ↔ roundRadius u = 1 := by
  simp [roundGap,sub_eq_zero]

/-- The two open pieces distinguish positive or negative transverse direction. -/
def roundCover (b side : Bool) : Set (roundHalf b) :=
  {q | 0 < directed side q.val.1 + roundGap q.val.2}

theorem isOpen_roundCover (b side : Bool) : IsOpen (roundCover b side) :=
  isOpen_lt continuous_const
    (((continuous_round_directed side).comp (continuous_fst.comp continuous_subtypeVal)).add
      (continuous_roundGap.comp (continuous_snd.comp continuous_subtypeVal)))

theorem roundCover_union (b : Bool) : roundCover b true ∪ roundCover b false = univ := by
  apply eq_univ_of_forall
  intro q
  change 0 < q.val.1 + roundGap q.val.2 ∨ 0 < -q.val.1 + roundGap q.val.2
  have hn : 0 ≤ roundGap q.val.2 := abs_nonneg _
  rcases q.property.2 with hy | hg
  · rcases hy.lt_or_gt with h | h
    · right; linarith
    · left; linarith
  · have hp := roundGap_pos.2 (show roundRadius q.val.2 ≠ 1 from hg)
    rcases le_total 0 q.val.1 with h | h
    · left; linarith
    · right; linarith

/-- The full open piece has unrestricted planar base and one positive real factor. -/
def roundCoverProduct (b side : Bool) : roundCover b side ≃ₜ Ioi (0 : ℝ) × roundBase b where
  toFun q := (⟨directed side q.val.val.1 + roundGap q.val.val.2,q.property⟩,
    ⟨q.val.val.2,q.val.property.1⟩)
  invFun v := ⟨⟨(directed side (v.1.val - roundGap v.2.val),v.2.val),v.2.property,by
    by_cases h : roundRadius v.2.val = 1
    · left
      rw [roundGap_zero.2 h,sub_zero]
      intro he
      have hh := congrArg (directed side) he
      rw [round_directed_involutive,round_directed_zero] at hh
      exact v.1.property.ne' hh
    · exact Or.inr h⟩,by
    change 0 < directed side (directed side (v.1.val - roundGap v.2.val)) + roundGap v.2.val
    rw [round_directed_involutive,sub_add_cancel]
    exact v.1.property⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change directed side (directed side q.val.val.1 + roundGap q.val.val.2 -
      roundGap q.val.val.2) = q.val.val.1
    rw [add_sub_cancel_right,round_directed_involutive]
  right_inv v := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change directed side (directed side (v.1.val - roundGap v.2.val)) +
      roundGap v.2.val = v.1.val
    rw [round_directed_involutive,sub_add_cancel]
  continuous_toFun := by
    have hq : Continuous (fun q : roundCover b side ↦ q.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact ((((continuous_round_directed side).comp (continuous_fst.comp hq)).add
      (continuous_roundGap.comp (continuous_snd.comp hq))).subtype_mk _).prodMk
      ((continuous_snd.comp hq).subtype_mk _)
  continuous_invFun := by
    have h₂ : Continuous (fun v : Ioi (0:ℝ) × roundBase b ↦ v.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((((continuous_round_directed side).comp ((continuous_subtypeVal.comp
      continuous_fst).sub (continuous_roundGap.comp h₂))).prodMk h₂).subtype_mk _).subtype_mk _

theorem roundCover_contractible (b side : Bool) : ContractibleSpace (roundCover b side) := by
  let : ContractibleSpace (Ioi (0:ℝ)) :=
    (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,by norm_num⟩
  let : ContractibleSpace (Ici (0:ℝ)) :=
    (convex_Ici (0:ℝ)).contractibleSpace ⟨0,mem_Ici.mpr le_rfl⟩
  let : ContractibleSpace (univ : Set ℝ) :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).contractibleSpace ⟨0,mem_univ _⟩
  let : ContractibleSpace ℝ :=
    (Homeomorph.Set.univ ℝ).symm.contractibleSpace
  let : ContractibleSpace (roundBase b) := (roundBaseProduct b).contractibleSpace
  exact (roundCoverProduct b side).contractibleSpace

/-- The actual intersection of the two transverse open regions. -/
abbrev roundIntersection (b : Bool) : Set (roundHalf b) :=
  roundCover b true ∩ roundCover b false

private theorem intersection_bounds (b : Bool) (q : roundIntersection b) :
    -roundGap q.val.val.2 < q.val.val.1 ∧ q.val.val.1 < roundGap q.val.val.2 := by
  have hp : 0 < q.val.val.1 + roundGap q.val.val.2 := q.property.1
  have hn : 0 < -q.val.val.1 + roundGap q.val.val.2 := q.property.2
  constructor <;> linarith

private theorem intersection_gap_pos (b : Bool) (q : roundIntersection b) :
    0 < roundGap q.val.val.2 := by
  have h := intersection_bounds b q
  linarith [h.1,h.2]

/-- Divide transverse position by the positive overlap width. -/
def roundIntersectionProduct (b : Bool) : roundIntersection b ≃ₜ
    Ioo (-1 : ℝ) 1 × roundCut b where
  toFun q := (⟨q.val.val.1 / roundGap q.val.val.2,by
    have hg := intersection_gap_pos b q
    obtain ⟨hl,hu⟩ := intersection_bounds b q
    refine ⟨(lt_div_iff₀ hg).2 ?_,(div_lt_iff₀ hg).2 ?_⟩ <;> simpa⟩,
    ⟨q.val.val.2,q.val.property.1,roundGap_pos.1 (intersection_gap_pos b q)⟩)
  invFun v := ⟨⟨(v.1.val * roundGap v.2.val,v.2.val),v.2.property.1,Or.inr v.2.property.2⟩,by
    have hg := roundGap_pos.2 v.2.property.2
    have hl := mul_lt_mul_of_pos_right v.1.property.1 hg
    have hu := mul_lt_mul_of_pos_right v.1.property.2 hg
    change 0 < v.1.val * roundGap v.2.val + roundGap v.2.val ∧
      0 < -(v.1.val * roundGap v.2.val) + roundGap v.2.val
    constructor <;> linarith⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change q.val.val.1 / roundGap q.val.val.2 * roundGap q.val.val.2 = q.val.val.1
    exact div_mul_cancel₀ _ (intersection_gap_pos b q).ne'
  right_inv v := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change v.1.val * roundGap v.2.val / roundGap v.2.val = v.1.val
    exact mul_div_cancel_right₀ _ (roundGap_pos.2 v.2.property.2).ne'
  continuous_toFun := by
    have hq : Continuous (fun q : roundIntersection b ↦ q.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (((continuous_fst.comp hq).div (continuous_roundGap.comp (continuous_snd.comp hq))
      (fun q ↦ (intersection_gap_pos b q).ne')).subtype_mk _).prodMk
      ((continuous_snd.comp hq).subtype_mk _)
  continuous_invFun := by
    have h₂ : Continuous (fun v : Ioo (-1:ℝ) 1 × roundCut b ↦ v.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact (((((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_roundGap.comp h₂)).prodMk h₂).subtype_mk _).subtype_mk _)

/-- The three original planar marks on the actual transverse overlap. -/
def roundHalfMark (b : Bool) (i : Fin 3) : roundHalf b :=
  ⟨(0,roundCutMark b i),(roundCutMark_mem b i).1,Or.inr (roundCutMark_mem b i).2⟩

theorem roundHalfMark_inter (b : Bool) (i : Fin 3) :
    roundHalfMark b i ∈ roundIntersection b := by
  have h := roundGap_pos.2 (roundCutMark_mem b i).2
  change (0 < 0 + roundGap (roundCutMark b i)) ∧ (0 < -0 + roundGap (roundCutMark b i))
  simpa using And.intro h h

private theorem roundIntersectionProduct_mark (b : Bool) (i : Fin 3) :
    roundIntersectionProduct b ⟨roundHalfMark b i,roundHalfMark_inter b i⟩ =
      (⟨0,by norm_num⟩, ⟨roundCutMark b i,roundCutMark_mem b i⟩) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (0 : ℝ) / roundGap (roundCutMark b i) = 0
  exact zero_div _

/-- Each overlap component is represented by its prescribed planar mark. -/
theorem roundIntersection_join_mark (b : Bool) (q : roundIntersection b) :
    ∃ i, JoinedIn (roundIntersection b) q.val (roundHalfMark b i) := by
  let e := roundIntersectionProduct b
  let i := roundCutComponent b (e q).2
  let k := (⟨0,by norm_num⟩ : Ioo (-1:ℝ) 1)
  have hc : IsPathConnected (Ioo (-1:ℝ) 1) :=
    (convex_Ioo (-1:ℝ) 1).isPathConnected ⟨0,by norm_num⟩
  let : PathConnectedSpace (Ioo (-1:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp hc
  have jp : Joined (e q).1 k := ⟨PathConnectedSpace.somePath _ _⟩
  have jc : Joined (e q).2 (⟨roundCutMark b i,roundCutMark_mem b i⟩ : roundCut b) :=
    (roundCut_join_mark b (e q).2).joined_subtype
  have he : Joined (e q) (e ⟨roundHalfMark b i,roundHalfMark_inter b i⟩) := by
    change Joined (e q) (roundIntersectionProduct b ⟨roundHalfMark b i,_⟩)
    rw [roundIntersectionProduct_mark]
    exact ⟨jp.somePath.prod jc.somePath⟩
  have h := he.map e.symm.continuous
  exact ⟨i,(joinedIn_iff_joined q.property (roundHalfMark_inter b i)).2
    (by simpa only [Homeomorph.symm_apply_apply] using h)⟩

/-- Continuous label of a component of the transverse intersection. -/
def roundIntersectionComponent (b : Bool) (q : roundIntersection b) : Fin 3 :=
  roundCutComponent b (roundIntersectionProduct b q).2

theorem continuous_roundIntersectionComponent (b : Bool) :
    Continuous (roundIntersectionComponent b) :=
  (continuous_roundCutComponent b).comp
    (continuous_snd.comp (roundIntersectionProduct b).continuous)

@[simp]
theorem roundIntersectionComponent_mark (b : Bool) (i : Fin 3) :
    roundIntersectionComponent b ⟨roundHalfMark b i,roundHalfMark_inter b i⟩ = i := by
  unfold roundIntersectionComponent
  rw [roundIntersectionProduct_mark,roundCutComponent_mark]

/-- The selected component, as an open subset of the full strict half. -/
def roundOverlapRegion (b : Bool) (i : Fin 3) : Set (roundHalf b) :=
  {q | ∃ h : q ∈ roundIntersection b, roundIntersectionComponent b ⟨q,h⟩ = i}

theorem roundOverlapRegion_subset (b : Bool) (i : Fin 3) :
    roundOverlapRegion b i ⊆ roundIntersection b := fun _ h ↦ h.choose

theorem roundOverlapRegion_disjoint (b : Bool) :
    Pairwise (Disjoint on roundOverlapRegion b) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro q ⟨h,hi⟩ ⟨_,hj⟩
  exact hij (hi.symm.trans hj)

theorem isOpen_roundOverlapRegion (b : Bool) (i : Fin 3) :
    IsOpen (roundOverlapRegion b i) := by
  have hopen : IsOpen (roundIntersection b) :=
    (isOpen_roundCover b true).inter (isOpen_roundCover b false)
  have hc : IsOpen ((roundIntersectionComponent b) ⁻¹' ({i} : Set (Fin 3))) :=
    (continuous_roundIntersectionComponent b).isOpen_preimage _ (isOpen_discrete _)
  convert hopen.isOpenMap_subtypeVal _ hc using 1
  ext q
  exact ⟨fun ⟨h,hi⟩ ↦ ⟨⟨q,h⟩,hi,rfl⟩,fun ⟨x,hx,hq⟩ ↦ ⟨hq ▸ x.property,by simpa [← hq] using hx⟩⟩

theorem roundHalfMark_region (b : Bool) (i : Fin 3) : roundHalfMark b i ∈ roundOverlapRegion b i :=
  ⟨roundHalfMark_inter b i,roundIntersectionComponent_mark b i⟩

theorem roundOverlapRegion_join_mark (b : Bool) (i : Fin 3) (q : roundOverlapRegion b i) :
    JoinedIn (roundOverlapRegion b i) q.val (roundHalfMark b i) := by
  obtain ⟨hx,hi⟩ := q.property
  obtain ⟨j,hj⟩ := roundIntersection_join_mark b ⟨q.val,hx⟩
  let γ : Path (⟨q.val,hx⟩ : roundIntersection b)
      ⟨roundHalfMark b j,roundHalfMark_inter b j⟩ := hj.joined_subtype.somePath
  have hc := (continuous_roundIntersectionComponent b).comp γ.continuous
  have he (t : I) : roundIntersectionComponent b (γ t) = i := by
    have hh := TotallyDisconnectedSpace.eq_of_continuous
      (roundIntersectionComponent b ∘ γ) hc t 0
    simpa only [Function.comp_apply,Path.source,hi] using hh
  have hij : j = i := by simpa only [Path.target,roundIntersectionComponent_mark] using he 1
  subst j
  refine ⟨γ.map continuous_subtypeVal,?_⟩
  intro t
  exact ⟨(γ t).property,he t⟩

theorem roundOverlapRegion_pathConnected (b : Bool) (i : Fin 3) :
    PathConnectedSpace (roundOverlapRegion b i) := by
  refine ⟨⟨⟨roundHalfMark b i,roundHalfMark_region b i⟩⟩,fun q r ↦ ?_⟩
  exact (roundOverlapRegion_join_mark b i q).joined_subtype.trans
    (roundOverlapRegion_join_mark b i r).joined_subtype.symm

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
