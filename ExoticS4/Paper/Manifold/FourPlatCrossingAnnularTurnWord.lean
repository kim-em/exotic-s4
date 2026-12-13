import ExoticS4.Paper.Manifold.FourPlatCrossingSliceLabels
import Mathlib.Topology.Subpath

/-!
# The oriented inner annular turn in both crossing groups

The actual positive annular circle passes through the left and right inner
real gaps. These gaps have different labels in the upper half and the same
label in the lower half. A subpath decomposition therefore computes its word.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def turnR (h : Height) : ℝ := Real.sqrt (sliceAnnulusRadiusSq h 1)
private def leftTime : I := ⟨1/4,by norm_num,by norm_num⟩
private def rightTime : I := ⟨3/4,by norm_num,by norm_num⟩

private theorem turnR_pos (h : Height) : 0 < turnR h :=
  Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos h 1)

private theorem turnR_between (h : Height) : inner h < turnR h ∧ turnR h < outer h := by
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have he : turnR h ^ 2 = h.val/2+3/8 := by
    unfold turnR
    rw [Real.sq_sqrt (sliceAnnulusRadiusSq_pos h 1).le]
    change h.val/2+7/16-1/16 = _
    ring
  refine ⟨(sq_lt_sq₀ hi.le (turnR_pos h).le).1 ?_,
    (sq_lt_sq₀ (turnR_pos h).le (hi.trans hio).le).1 ?_⟩
  · rw [he]
    exact inner_sq_lt_fixedDisk h
  · rw [he]
    linarith [fixedAnnulus_lt_outer_sq h]

/-- The actual positive annular circle as a path in the chosen round crossing half. -/
def roundAnnularCircle (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundSliceLevel b h hh (sliceAnnularPoint h (1,1)))
      (roundSliceLevel b h hh (sliceAnnularPoint h (1,1))) :=
  (sliceAnnularInnerLoop h).map (roundSliceLevel b h hh).continuous

private theorem roundAnnularCircle_coordinates (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    (roundAnnularCircle b h hh t).val =
      (turnR h * Real.cos (2*Real.pi*t.val),
        realRoundPoint h (-(turnR h * Real.sin (2*Real.pi*t.val)))) := by
  change (((turnR h : ℂ) * Complex.I * (Circle.expLoop t : ℂ)).im,
    realRoundPoint h (((turnR h : ℂ) * Complex.I * (Circle.expLoop t : ℂ)).re)) = _
  rw [Circle.expLoop_apply,Circle.coe_exp,Complex.exp_mul_I]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,zero_sub,
    add_zero,zero_add]

private theorem roundAnnularCircle_left (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) :
    (roundAnnularCircle b h hh leftTime).val = (0,realRoundPoint h (-turnR h)) := by
  rw [roundAnnularCircle_coordinates]
  have he : 2*Real.pi*leftTime.val = Real.pi/2 := by change 2*Real.pi*(1/4)=_; ring
  rw [he,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one]

private theorem roundAnnularCircle_right (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) :
    (roundAnnularCircle b h hh rightTime).val = (0,realRoundPoint h (turnR h)) := by
  rw [roundAnnularCircle_coordinates]
  have he : 2*Real.pi*rightTime.val = Real.pi/2 + Real.pi := by
    change 2*Real.pi*(3/4)=_
    ring
  rw [he,Real.cos_add_pi,Real.sin_add_pi,Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp

private theorem roundCover_of_weak_sign (b side : Bool) (q : roundHalf b)
    (h : 0 ≤ directed side q.val.1) : q ∈ roundCover b side := by
  by_cases hz : q.val.1 = 0
  · have hn : roundRadius q.val.2 ≠ 1 := q.property.2.resolve_left (by simp [hz])
    have hg : 0 < roundGap q.val.2 := abs_pos.mpr (sub_ne_zero.mpr hn)
    exact add_pos_of_nonneg_of_pos h hg
  · have hp : 0 < directed side q.val.1 := by
      refine lt_of_le_of_ne h ?_
      cases side
      · intro he
        exact hz (by linarith [show 0 = -q.val.1 from he])
      · exact fun he ↦ hz he.symm
    exact add_pos_of_pos_of_nonneg hp (abs_nonneg _)

private theorem roundAnnular_first_bank (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) (ht : t ≤ leftTime) :
    roundAnnularCircle b h hh t ∈ roundCover b true := by
  apply roundCover_of_weak_sign
  change 0 ≤ (roundAnnularCircle b h hh t).val.1
  rw [roundAnnularCircle_coordinates]
  apply mul_nonneg (turnR_pos h).le
  apply Real.cos_nonneg_of_mem_Icc
  have hpi := Real.pi_pos
  have ht' : t.val ≤ 1/4 := ht
  exact ⟨by nlinarith [t.property.1],by nlinarith⟩

private theorem roundAnnular_middle_bank (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) (htl : leftTime ≤ t) (htr : t ≤ rightTime) :
    roundAnnularCircle b h hh t ∈ roundCover b false := by
  apply roundCover_of_weak_sign
  change 0 ≤ -(roundAnnularCircle b h hh t).val.1
  rw [roundAnnularCircle_coordinates]
  apply neg_nonneg.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (turnR_pos h).le
  have hpi := Real.pi_pos
  have htl' : 1/4 ≤ t.val := htl
  have htr' : t.val ≤ 3/4 := htr
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

private theorem roundAnnular_final_bank (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (t : I) (ht : rightTime ≤ t) :
    roundAnnularCircle b h hh t ∈ roundCover b true := by
  apply roundCover_of_weak_sign
  change 0 ≤ (roundAnnularCircle b h hh t).val.1
  rw [roundAnnularCircle_coordinates]
  apply mul_nonneg (turnR_pos h).le
  rw [← Real.cos_sub_two_pi]
  apply Real.cos_nonneg_of_mem_Icc
  have hpi := Real.pi_pos
  have ht' : 3/4 ≤ t.val := ht
  exact ⟨by nlinarith,by nlinarith [t.property.2]⟩

private theorem turnLeft_inter (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundAnnularCircle b h hh leftTime ∈ roundIntersection b :=
  ⟨roundAnnular_first_bank b h hh _ le_rfl,
    roundAnnular_middle_bank b h hh _ le_rfl (by change (1:ℝ)/4 ≤ 3/4; norm_num)⟩

private theorem turnRight_inter (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundAnnularCircle b h hh rightTime ∈ roundIntersection b :=
  ⟨roundAnnular_final_bank b h hh _ le_rfl,
    roundAnnular_middle_bank b h hh _ (by change (1:ℝ)/4 ≤ 3/4; norm_num) le_rfl⟩

private theorem turnReal_inside (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (x : ℝ) (hx : inner h < |x| ∧ |x| < outer h)
    (hn : |x| ≠ inner h ∧ |x| ≠ outer h) :
    roundCutComponent b (realRoundCut b h hh x hn) =
      if b then (if x < 0 then 0 else 1) else 2 := by
  cases b
  · rw [realRoundCut_lower]
    simp [hx.1.not_gt,hx.2.not_gt]
  · rw [realRoundCut_upper]
    simp [hx.1,hx.2]

private theorem turnLeft_label (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundIntersectionComponent b ⟨_,turnLeft_inter b h hh⟩ = if b then 0 else 2 := by
  have hr := turnR_between h
  have ha : inner h < |-turnR h| ∧ |-turnR h| < outer h := by
    simpa [abs_of_pos (turnR_pos h)] using hr
  let hn : |-turnR h| ≠ inner h ∧ |-turnR h| ≠ outer h := ⟨ha.1.ne',ha.2.ne⟩
  have he : ((roundIntersectionProduct b ⟨_,turnLeft_inter b h hh⟩).2 : roundCut b) =
      realRoundCut b h hh (-turnR h) hn :=
    Subtype.ext (congrArg Prod.snd (roundAnnularCircle_left b h hh))
  unfold roundIntersectionComponent
  rw [he,turnReal_inside b h hh (-turnR h) ha hn]
  simp [turnR_pos h]

private theorem turnRight_label (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundIntersectionComponent b ⟨_,turnRight_inter b h hh⟩ = if b then 1 else 2 := by
  have hr := turnR_between h
  have ha : inner h < |turnR h| ∧ |turnR h| < outer h := by
    simpa [abs_of_pos (turnR_pos h)] using hr
  let hn : |turnR h| ≠ inner h ∧ |turnR h| ≠ outer h := ⟨ha.1.ne',ha.2.ne⟩
  have he : ((roundIntersectionProduct b ⟨_,turnRight_inter b h hh⟩).2 : roundCut b) =
      realRoundCut b h hh (turnR h) hn :=
    Subtype.ext (congrArg Prod.snd (roundAnnularCircle_right b h hh))
  unfold roundIntersectionComponent
  rw [he,turnReal_inside b h hh (turnR h) ha hn]
  simp [(turnR_pos h).not_gt]

private theorem path_three {X : Type} [TopologicalSpace X] {a c : X}
    (γ : Path a c) (s t : I) :
    (((γ.subpath 0 s).cast γ.source.symm rfl).trans
      ((γ.subpath s t).trans ((γ.subpath t 1).cast rfl γ.target.symm))).Homotopic γ := by
  have ha := (Path.Homotopic.refl (γ.subpath 0 s)).hcomp
    (Path.Homotopic.subpath_trans_subpath γ s t 1)
  have hc := (ha.trans (Path.Homotopic.subpath_trans_subpath γ 0 s 1)).pathCast
    γ.source.symm γ.target.symm
  rw [Path.subpath_zero_one,Path.cast_trans _ _ _ rfl,Path.cast_trans _ _ _ rfl] at hc
  change (((γ.subpath 0 s).cast γ.source.symm rfl).trans
      ((γ.subpath s t).trans ((γ.subpath t 1).cast rfl γ.target.symm))).Homotopic _ at hc
  have he : (γ.cast γ.source γ.target).cast γ.source.symm γ.target.symm = γ := Path.ext rfl
  rwa [he] at hc

private def turnLeftRegion (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundOverlapRegion b (if b then 0 else 2) :=
  ⟨_,turnLeft_inter b h hh,turnLeft_label b h hh⟩

private def turnRightRegion (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundOverlapRegion b (if b then 1 else 2) :=
  ⟨_,turnRight_inter b h hh,turnRight_label b h hh⟩

private theorem leftTime_le_rightTime : leftTime ≤ rightTime := by
  change (1:ℝ)/4 ≤ 3/4
  norm_num

private theorem firstArc_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : (roundAnnularCircle b h hh).subpath 0 leftTime t ∈ roundCover b true := by
  have hm : ((roundAnnularCircle b h hh).subpath 0 leftTime) t ∈
      range (((roundAnnularCircle b h hh).subpath 0 leftTime) : I → roundHalf b) :=
    mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ (zero_le : 0 ≤ leftTime)] at hm
  obtain ⟨s,hs,he⟩ := hm
  rw [← he]
  exact roundAnnular_first_bank b h hh s hs.2

private theorem middleArc_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : (roundAnnularCircle b h hh).subpath leftTime rightTime t ∈ roundCover b false := by
  have hm : ((roundAnnularCircle b h hh).subpath leftTime rightTime) t ∈
      range (((roundAnnularCircle b h hh).subpath leftTime rightTime) : I → roundHalf b) :=
    mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ leftTime_le_rightTime] at hm
  obtain ⟨s,hs,he⟩ := hm
  rw [← he]
  exact roundAnnular_middle_bank b h hh s hs.1 hs.2

private theorem lastArc_mem (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (t : I) : (roundAnnularCircle b h hh).subpath rightTime 1 t ∈ roundCover b true := by
  have hm : ((roundAnnularCircle b h hh).subpath rightTime 1) t ∈
      range (((roundAnnularCircle b h hh).subpath rightTime 1) : I → roundHalf b) :=
    mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one rightTime)] at hm
  obtain ⟨s,hs,he⟩ := hm
  rw [← he]
  exact roundAnnular_final_bank b h hh s hs.1

/-- The base of the exact positive annular circle lies in the positive transverse piece. -/
def roundAnnularBase (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    roundCover b true :=
  ⟨roundSliceLevel b h hh (sliceAnnularPoint h (1,1)),by
    rw [← (roundAnnularCircle b h hh).source]
    exact roundAnnular_first_bank b h hh 0 (zero_le : 0 ≤ leftTime)⟩

private def turnLeftPoint (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (side : Bool) : roundCover b side :=
  ⟨roundAnnularCircle b h hh leftTime,by
    cases side
    · exact (turnLeft_inter b h hh).2
    · exact (turnLeft_inter b h hh).1⟩

private def turnRightPoint (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (side : Bool) : roundCover b side :=
  ⟨roundAnnularCircle b h hh rightTime,by
    cases side
    · exact (turnRight_inter b h hh).2
    · exact (turnRight_inter b h hh).1⟩

private def firstArc (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (roundAnnularBase b h hh) (turnLeftPoint b h hh true) :=
  (restrictPath ((roundAnnularCircle b h hh).subpath 0 leftTime) (roundCover b true)
    (firstArc_mem b h hh)).cast (Subtype.ext (roundAnnularCircle b h hh).source.symm) rfl

private def middleArc (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (turnLeftPoint b h hh false) (turnRightPoint b h hh false) :=
  restrictPath ((roundAnnularCircle b h hh).subpath leftTime rightTime) (roundCover b false)
    (middleArc_mem b h hh)

private def lastArc (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    Path (turnRightPoint b h hh true) (roundAnnularBase b h hh) :=
  (restrictPath ((roundAnnularCircle b h hh).subpath rightTime 1) (roundCover b true)
    (lastArc_mem b h hh)).cast rfl (Subtype.ext (roundAnnularCircle b h hh).target.symm)

private theorem lastArc_map (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    (Path.Homotopic.Quotient.mk (lastArc b h hh)).map (into (roundCover b true)) =
      Path.Homotopic.Quotient.mk (((roundAnnularCircle b h hh).subpath rightTime 1).cast
        rfl (roundAnnularCircle b h hh).target.symm) := by
  rw [← Path.Homotopic.Quotient.mk_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem annularCircle_split (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    (Path.Homotopic.Quotient.mk (firstArc b h hh)).map (into (roundCover b true)) ▷
      (Path.Homotopic.Quotient.mk (middleArc b h hh)).map (into (roundCover b false)) ▷
      (Path.Homotopic.Quotient.mk (lastArc b h hh)).map (into (roundCover b true)) =
        Path.Homotopic.Quotient.mk (roundAnnularCircle b h hh) := by
  let γ := roundAnnularCircle b h hh
  have hfirst : (Path.Homotopic.Quotient.mk (firstArc b h hh)).map
      (into (roundCover b true)) =
      Path.Homotopic.Quotient.mk ((γ.subpath 0 leftTime).cast γ.source.symm rfl) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hmiddle : (Path.Homotopic.Quotient.mk (middleArc b h hh)).map
      (into (roundCover b false)) = Path.Homotopic.Quotient.mk (γ.subpath leftTime rightTime) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  rw [hfirst, hmiddle, lastArc_map, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.mpr (path_three γ leftTime rightTime)

/-- The positive annular loop with an arbitrary basing in the positive transverse piece. -/
def roundAnnularTurn (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundAnnularBase b h hh)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  toLoop (l.map (into (roundCover b true)) ▷
    Path.Homotopic.Quotient.mk (roundAnnularCircle b h hh) ▷
    (l.map (into (roundCover b true))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The positive inner annular turn reads the left real gap then the inverse right gap. -/
theorem roundAnnularTurn_word (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundAnnularBase b h hh)) :
    roundAnnularTurn b h hh l =
      (roundStar b).stableLetter () (if b then 0 else 2) *
        ((roundStar b).stableLetter () (if b then 1 else 2))⁻¹ := by
  let f := Path.Homotopic.Quotient.mk (firstArc b h hh)
  let d := Path.Homotopic.Quotient.mk (middleArc b h hh)
  let k := Path.Homotopic.Quotient.mk (lastArc b h hh)
  have hword := roundPassage_eq b (turnLeftRegion b h hh) (turnRightRegion b h hh)
    (l ▷ f) d (l ▷ k.symm)
  refine Eq.trans ?_ hword
  apply toPathClass_injective
  have hsplit : f.map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) ▷
      k.map (into (roundCover b true)) = Path.Homotopic.Quotient.mk (roundAnnularCircle b h hh) :=
    annularCircle_split b h hh
  change toPathClass (roundAnnularTurn b h hh l) =
    (l ▷ f).map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) ▷
      ((l ▷ k.symm).map (into (roundCover b true))).symm
  simp only [roundAnnularTurn,toPathClass_toLoop,map_trans,map_rev,rev_trans,rev_rev,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← hsplit]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The physical positive innermost turn reads the left generator times the inverse right generator
above the crossing, and is trivial below it. -/
theorem roundAnnularTurn_words (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (l : Arrow (roundStar b).center (roundAnnularBase b h hh)) :
    roundAnnularTurn b h hh l = if b then
      (roundStar b).stableLetter () 0 * ((roundStar b).stableLetter () 1)⁻¹ else 1 := by
  rw [roundAnnularTurn_word]
  have hp : (roundStar false).stableLetter () 2 = 1 := (roundStar false).stableLetter_preferred ()
  cases b <;> simp [hp] <;> rfl

/-- The point on the positive real axis of the inner boundary (paper X, lines 947–955). -/
def annularRightSlice (h : Height) : Slice h :=
  sliceAnnularPoint h (1, Circle.expLoop rightTime)

theorem annularRightSlice_re (h : Height) :
    (annularRightSlice h).val = (Real.sqrt (h.val / 2 + 3 / 8) : ℂ) := by
  have he : 2 * Real.pi * rightTime.val = Real.pi / 2 + Real.pi := by
    change 2 * Real.pi * (3 / 4) = _
    ring
  have hr : sliceAnnulusRadiusSq h 1 = h.val / 2 + 3 / 8 := by
    change h.val / 2 + 7 / 16 - 1 / 16 = _
    ring
  change ((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I *
    (Circle.expLoop rightTime : ℂ) = _
  rw [hr, Circle.expLoop_apply, Circle.coe_exp, Complex.exp_mul_I, he,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [mul_assoc, Complex.I_mul_I]

theorem annularRightSlice_normSq (h : Height) :
    Complex.normSq (annularRightSlice h).val = h.val / 2 + 3 / 8 := by
  have hp : 0 ≤ h.val / 2 + 3 / 8 := by linarith [inner_sq_lt_fixedDisk h, sq_nonneg (inner h)]
  rw [annularRightSlice_re, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hp]

/-- The right endpoint in the negative transverse open piece (paper X, lines 947–955). -/
def roundAnnularRightBase (h : Height) (hh : cutoff ≤ directed true h.val) :
    roundCover true false :=
  turnRightPoint true h hh false

private def annularParam (h : Height) (hh : cutoff ≤ directed true h.val) :
    C(Circle, roundHalf true) :=
  (roundSliceLevel true h hh).comp ((sliceAnnularPoint h).comp
    ⟨fun z ↦ (1, z), continuous_const.prodMk continuous_id⟩)

private def annularRightParam (h : Height) (hh : cutoff ≤ directed true h.val) :
    C(Circle, roundHalf true) :=
  (annularParam h hh).comp
    ⟨fun z ↦ Circle.expLoop rightTime * z, continuous_const.mul continuous_id⟩

private theorem annularRightParam_one (h : Height) (hh : cutoff ≤ directed true h.val) :
    (roundAnnularRightBase h hh).val = annularRightParam h hh 1 := by
  change annularParam h hh (Circle.expLoop rightTime) =
    annularParam h hh (Circle.expLoop rightTime * 1)
  rw [mul_one]

/-- The positive inner circle starting at the right real point (paper X, lines 947–955). -/
def roundAnnularRightCircle (h : Height) (hh : cutoff ≤ directed true h.val) :
    Path (roundAnnularRightBase h hh).val (roundAnnularRightBase h hh).val :=
  (Circle.expLoop.map (annularRightParam h hh).continuous).cast
    (annularRightParam_one h hh) (annularRightParam_one h hh)

/-- The round coordinates of the circuit starting at the right real point. -/
theorem roundAnnularRightCircle_coordinates (h : Height) (hh : cutoff ≤ directed true h.val)
    (t : I) :
    (roundAnnularRightCircle h hh t).val =
      let w := (annularRightSlice h).val * (Circle.expLoop t : ℂ)
      (w.im, realRoundPoint h w.re) := by
  have he : (sliceAnnularPoint h (1, Circle.expLoop rightTime * Circle.expLoop t)).val =
      (annularRightSlice h).val * (Circle.expLoop t : ℂ) := by
    change (turnR h : ℂ) * Complex.I * ((Circle.expLoop rightTime * Circle.expLoop t : Circle) : ℂ)
      = (turnR h : ℂ) * Complex.I * (Circle.expLoop rightTime : ℂ) * (Circle.expLoop t : ℂ)
    rw [Circle.coe_mul, mul_assoc ((turnR h : ℂ) * Complex.I)]
  exact congrArg (fun w : ℂ ↦ (w.im, realRoundPoint h w.re)) he

set_option backward.isDefEq.respectTransparency false in
private theorem roundAnnularRightCircle_class (h : Height) (hh : cutoff ≤ directed true h.val) :
    Path.Homotopic.Quotient.mk (roundAnnularRightCircle h hh) =
      (Path.Homotopic.Quotient.mk (lastArc true h hh)).map (into (roundCover true true)) ▷
      Path.Homotopic.Quotient.mk (roundAnnularCircle true h hh) ▷
      ((Path.Homotopic.Quotient.mk (lastArc true h hh)).map
        (into (roundCover true true))).symm := by
  let p := (Circle.expLoop.subpath rightTime 1).cast rfl Circle.expLoop.target.symm
  let F : (annularRightParam h hh).Homotopy (annularParam h hh) :=
    { toFun := fun tz ↦ annularParam h hh (p tz.1 * tz.2)
      continuous_toFun := (annularParam h hh).continuous.comp
        ((p.continuous.comp continuous_fst).mul continuous_snd)
      map_zero_left := fun z ↦ by
        change annularParam h hh (p 0 * z) = annularParam h hh (Circle.expLoop rightTime * z)
        rw [p.source]
      map_one_left := fun z ↦ by
        change annularParam h hh (p 1 * z) = annularParam h hh z
        rw [p.target, one_mul] }
  have hs := (Path.Homotopic.map_trans_evalAt F Circle.expLoop).pathCast
    (annularRightParam_one h hh) rfl
  let k : Path (roundAnnularRightBase h hh).val (roundAnnularBase true h hh).val :=
    ((roundAnnularCircle true h hh).subpath rightTime 1).cast rfl
      (roundAnnularCircle true h hh).target.symm
  have he : (F.evalAt 1).cast (annularRightParam_one h hh) rfl = k := by
    apply Path.ext
    funext t
    change annularParam h hh (p t * 1) = annularParam h hh (p t)
    rw [mul_one]
  rw [Path.cast_trans _ _ _ (annularRightParam_one h hh), Path.cast_trans _ _ _ rfl, he] at hs
  change ((roundAnnularRightCircle h hh).trans k).Homotopic
    (k.trans (roundAnnularCircle true h hh)) at hs
  have eq := Path.Homotopic.Quotient.eq.mpr hs
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at eq
  rw [lastArc_map]
  have eq' := congrArg (fun c ↦ c ▷ (Path.Homotopic.Quotient.mk k).symm) eq
  simpa [k, Path.Homotopic.Quotient.trans_assoc] using eq'

set_option backward.isDefEq.respectTransparency false in
/-- The positive inner annular circle, starting at its right endpoint with any whisker in the
negative transverse piece, represents the inverse right letter followed by the left letter
(paper X, lines 947–955 and 1034–1039). -/
theorem roundAnnularRightCircle_word (h : Height) (hh : cutoff ≤ directed true h.val)
    (l : Arrow ((roundStar true).sideBasepoint ()) (roundAnnularRightBase h hh)) :
    toLoop (l.map (into (roundCover true false)) ▷
      Path.Homotopic.Quotient.mk (roundAnnularRightCircle h hh) ▷
      (l.map (into (roundCover true false))).symm) =
      ((roundStar true).stableLetter () 1)⁻¹ * (roundStar true).stableLetter () 0 := by
  let f := Path.Homotopic.Quotient.mk (firstArc true h hh)
  let d := Path.Homotopic.Quotient.mk (middleArc true h hh)
  let k := Path.Homotopic.Quotient.mk (lastArc true h hh)
  have hw := roundPositivePassage_eq true (turnRightRegion true h hh) (turnLeftRegion true h hh)
    l (k ▷ f) (l ▷ d.symm)
  refine Eq.trans ?_ hw
  apply toPathClass_injective
  simp only [toPathClass_toLoop, roundAnnularRightCircle_class, ← annularCircle_split true h hh]
  simp [f, d, k, map_trans, map_rev, Path.Homotopic.Quotient.trans_assoc]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
