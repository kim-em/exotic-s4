import ExoticS4.Paper.Manifold.FourPlatCrossingSliceTransport
import Mathlib.Topology.Subpath

/-!
# Small physical meridians fixed by angular untwisting

Each strand puncture has arbitrarily small original-complex-coordinate
neighborhoods which lie in its prescribed side of the crossing circle,
contain only that puncture, and are pointwise fixed by the angular
untwisting. The neighborhood therefore supports an actual oriented
meridian both before and after the slice coordinate change.
-/

open TauCeti Set Topology Metric Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The four physical punctures in left-to-right order. -/
def slicePuncture (h : Height) (i : Fin 4) : ℂ :=
  ((![-outer h,-inner h,inner h,outer h] : Fin 4 → ℝ) i : ℝ)

/-- The indicated puncture is on the original plotted strand. -/
theorem slicePuncture_mem (h : Height) (i : Fin 4) :
    slicePuncture h i ∈ strandSlice h.val := by
  fin_cases i <;> simp [slicePuncture,strandSlice_eq]

/-- Inside for the two negative punctures and outside for the two positive punctures. -/
def originalPunctureSide (i : Fin 4) : Set ℂ :=
  if i.val < 2 then ball (-1 : ℂ) 1 else (closedBall (-1 : ℂ) 1)ᶜ

private theorem isOpen_originalPunctureSide (i : Fin 4) :
    IsOpen (originalPunctureSide i) := by
  unfold originalPunctureSide
  split
  · exact isOpen_ball
  · exact isClosed_closedBall.isOpen_compl

theorem slicePuncture_mem_side (h : Height) (i : Fin 4) :
    slicePuncture h i ∈ originalPunctureSide i := by
  fin_cases i
  · have hm : ((-(outer h) : ℝ) : ℂ) ∈ ball (-1 : ℂ) 1 ∩ strandSlice h.val := by
      rw [inside_punctures]
      simp
    exact hm.1
  · have hm : ((-(inner h) : ℝ) : ℂ) ∈ ball (-1 : ℂ) 1 ∩ strandSlice h.val := by
      rw [inside_punctures]
      simp
    exact hm.1
  · have hm : (inner h : ℂ) ∈ (closedBall (-1 : ℂ) 1)ᶜ ∩ strandSlice h.val := by
      rw [outside_punctures]
      simp
    exact hm.1
  · have hm : (outer h : ℂ) ∈ (closedBall (-1 : ℂ) 1)ᶜ ∩ strandSlice h.val := by
      rw [outside_punctures]
      simp
    exact hm.1

private def fixedAngularRegion (h : Height) : Set ℂ :=
  {z | normSq z < h.val/2+3/8 ∨ h.val/2+7/16 < normSq z}

private theorem isOpen_fixedAngularRegion (h : Height) : IsOpen (fixedAngularRegion h) :=
  (isOpen_lt Complex.continuous_normSq continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_normSq)

private theorem slicePuncture_mem_fixed (h : Height) (i : Fin 4) :
    slicePuncture h i ∈ fixedAngularRegion h := by
  have ha := inner_sq_lt_fixedDisk h
  have hc := fixedAnnulus_lt_outer_sq h
  rw [pow_two] at ha hc
  fin_cases i <;>
    simp [slicePuncture,fixedAngularRegion,Complex.normSq_ofReal] <;> tauto

/-- A local physical ball centered at the indicated puncture, within its actual overlap component. -/
structure StrandMeridianBall (h : Height) (i : Fin 4) where
  /-- Radius in the original horizontal complex coordinate. -/
  radius : ℝ
  radius_pos : 0 < radius
  side : ball (slicePuncture h i) radius ⊆ originalPunctureSide i
  fixed : ∀ w ∈ ball (slicePuncture h i) radius, planarize (w,h.val) = (w,h.val)
  only_puncture :
    ∀ w ∈ ball (slicePuncture h i) radius, w ∈ strandSlice h.val → w = slicePuncture h i

/-- Every physical puncture has such a ball, with radius below any positive bound. -/
theorem exists_strandMeridianBall (h : Height) (i : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : StrandMeridianBall h i, B.radius < ε := by
  let p := slicePuncture h i
  let bad := strandSlice h.val \ {p}
  have hbad : IsClosed bad := ((strandSlice_finite h.val).subset sdiff_subset).isClosed
  let U := (originalPunctureSide i ∩ fixedAngularRegion h) ∩ badᶜ
  have hU : IsOpen U :=
    ((isOpen_originalPunctureSide i).inter (isOpen_fixedAngularRegion h)).inter hbad.isOpen_compl
  have hp : p ∈ U := ⟨⟨slicePuncture_mem_side h i,slicePuncture_mem_fixed h i⟩,by
    simp [bad]⟩
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hU p hp
  let r := min d ε / 2
  have hr : 0 < r := half_pos (lt_min hd hε)
  have hrd : r ≤ d := by
    have hc := min_le_left d ε
    dsimp [r]
    linarith
  have hre : r < ε := by
    have hc := min_le_right d ε
    dsimp [r]
    linarith
  have hsub' : ball p r ⊆ U := (ball_subset_ball hrd).trans hsub
  refine ⟨⟨r,hr,fun w hw ↦ (hsub' hw).1.1,?_,?_⟩,hre⟩
  · intro w hw
    exact planarize_slice_fixed w h.val
      ((hsub' hw).1.2.elim (fun h ↦ Or.inl (le_of_lt h)) (fun h ↦ Or.inr (le_of_lt h)))
  · intro w hw hs
    by_contra he
    exact (hsub' hw).2 ⟨hs,he⟩

namespace StrandMeridianBall

variable {h : Height} {i : Fin 4}

/-- The positively oriented circle of radius half the chosen physical ball. -/
def meridianCoord (B : StrandMeridianBall h i) (z : Circle) : ℂ :=
  slicePuncture h i + (B.radius/2 : ℝ) * (z : ℂ)

theorem meridianCoord_ball (B : StrandMeridianBall h i) (z : Circle) :
    B.meridianCoord z ∈ ball (slicePuncture h i) B.radius := by
  rw [mem_ball,dist_eq_norm,meridianCoord,add_sub_cancel_left,norm_mul,Circle.norm_coe,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (half_pos B.radius_pos).le]
  linarith [B.radius_pos]

private theorem meridianCoord_mem (B : StrandMeridianBall h i) (z : Circle) :
    B.meridianCoord z ∈ (strandSlice h.val)ᶜ := by
  intro hz
  have he := B.only_puncture (B.meridianCoord z) (B.meridianCoord_ball z) hz
  have hn : ‖B.meridianCoord z - slicePuncture h i‖ = B.radius/2 := by
    rw [meridianCoord,add_sub_cancel_left,norm_mul,Circle.norm_coe,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (half_pos B.radius_pos).le]
  rw [he,sub_self,norm_zero] at hn
  linarith [B.radius_pos]

/-- The local physical meridian takes values in the original horizontal complement. -/
def meridian (B : StrandMeridianBall h i) : C(Circle,Slice h) where
  toFun z := ⟨B.meridianCoord z,meridianCoord_mem B z⟩
  continuous_toFun := (continuous_const.add
    (continuous_const.mul continuous_subtypeVal)).subtype_mk _

theorem meridian_in_side (B : StrandMeridianBall h i) (z : Circle) :
    (B.meridian z).val ∈ originalPunctureSide i :=
  B.side (B.meridianCoord_ball z)

theorem meridian_planarize (B : StrandMeridianBall h i) (z : Circle) :
    planarize ((B.meridian z).val,h.val) = ((B.meridian z).val,h.val) :=
  B.fixed _ (B.meridianCoord_ball z)

/-- The actual local loop with one positive angular turn. -/
def meridianLoop (B : StrandMeridianBall h i) : Path (B.meridian 1) (B.meridian 1) :=
  Circle.expLoop.map B.meridian.continuous

/-- The full local loop is fixed pointwise by the original angular untwisting. -/
theorem meridianLoop_planarize (B : StrandMeridianBall h i) (t : unitInterval) :
    planarize ((B.meridianLoop t).val,h.val) = ((B.meridianLoop t).val,h.val) :=
  B.meridian_planarize (Circle.expLoop t)

/-- The round loop coming from this actual small physical meridian. -/
def roundMeridian (B : StrandMeridianBall h i) (b : Bool) (hh : cutoff ≤ directed b h.val) :
    Path (roundSliceLevel b h hh (B.meridian 1)) (roundSliceLevel b h hh (B.meridian 1)) :=
  B.meridianLoop.map (roundSliceLevel b h hh).continuous

private theorem roundMeridian_coords (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    (B.roundMeridian b hh t).val =
      (B.radius/2 * Real.sin (2*Real.pi*t.val),realRoundPoint h
        ((slicePuncture h i).re + B.radius/2 * Real.cos (2*Real.pi*t.val))) := by
  have him : (slicePuncture h i).im = 0 := Complex.ofReal_im _
  change (((slicePuncture h i) + (B.radius/2 : ℝ) * (Circle.expLoop t : ℂ)).im,
    realRoundPoint h (((slicePuncture h i) + (B.radius/2 : ℝ) * (Circle.expLoop t : ℂ)).re)) = _
  rw [Circle.expLoop_apply,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_zero,mul_one,zero_add,
    add_zero,sub_zero,him]

private def halfTime : I := ⟨1/2,by norm_num,by norm_num⟩

private abbrev leftReal (B : StrandMeridianBall h i) : ℝ :=
  (slicePuncture h i).re - B.radius/2

private abbrev rightReal (B : StrandMeridianBall h i) : ℝ :=
  (slicePuncture h i).re + B.radius/2

private theorem roundMeridian_left (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) :
    (B.roundMeridian b hh halfTime).val = (0,realRoundPoint h B.leftReal) := by
  rw [roundMeridian_coords]
  have he : 2*Real.pi*halfTime.val = Real.pi := by change 2*Real.pi*(1/2)=_; ring
  rw [he,Real.sin_pi,Real.cos_pi,mul_zero,mul_neg_one]
  rfl

private theorem roundMeridian_right (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) :
    (B.roundMeridian b hh 0).val = (0,realRoundPoint h B.rightReal) := by
  rw [roundMeridian_coords]
  simp

private theorem roundMeridian_above (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) (ht : t ≤ halfTime) :
    B.roundMeridian b hh t ∈ roundCover b true := by
  let q := B.roundMeridian b hh t
  change 0 < q.val.1 + roundGap q.val.2
  have hs : Real.sin (2*Real.pi*t.val) ≥ 0 := by
    have hu : t.val ≤ 1/2 := ht
    refine Real.sin_nonneg_of_mem_Icc ⟨?_,by nlinarith [Real.pi_pos]⟩
    exact mul_nonneg (by positivity) t.property.1
  have hy : 0 ≤ q.val.1 := by
    rw [show q.val = _ from roundMeridian_coords B b hh t]
    exact mul_nonneg (half_pos B.radius_pos).le hs
  by_cases he : q.val.1 = 0
  · have hg : 0 < roundGap q.val.2 := abs_pos.mpr
      (sub_ne_zero.mpr (q.property.2.resolve_left (by simp [he])))
    exact add_pos_of_nonneg_of_pos hy hg
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hy (fun he' ↦ he he'.symm)) (abs_nonneg _)

private theorem roundMeridian_below (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) (ht : halfTime ≤ t) :
    B.roundMeridian b hh t ∈ roundCover b false := by
  let q := B.roundMeridian b hh t
  change 0 < -q.val.1 + roundGap q.val.2
  have hs : Real.sin (2*Real.pi*t.val) ≤ 0 := by
    have hu : 1/2 ≤ t.val := ht
    have he : 2*Real.pi*t.val = (2*Real.pi*t.val - Real.pi) + Real.pi := by ring
    rw [he,Real.sin_add_pi]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos,t.property.2]⟩)
  have hy : q.val.1 ≤ 0 := by
    rw [show q.val = _ from roundMeridian_coords B b hh t]
    exact mul_nonpos_of_nonneg_of_nonpos (half_pos B.radius_pos).le hs
  by_cases he : q.val.1 = 0
  · have hg : 0 < roundGap q.val.2 := abs_pos.mpr
      (sub_ne_zero.mpr (q.property.2.resolve_left (by simp [he])))
    exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr hy) hg
  · exact add_pos_of_pos_of_nonneg (neg_pos.mpr (lt_of_le_of_ne hy he)) (abs_nonneg _)

private def gapAt (h : Height) (x : ℝ) (j : Fin 5) : Prop :=
  (![x < -outer h,-outer h < x ∧ x < -inner h,-inner h < x ∧ x < inner h,
    inner h < x ∧ x < outer h,outer h < x] : Fin 5 → Prop) j

private def gapLabel (b : Bool) (j : Fin 5) : Fin 3 :=
  if b then (![2,0,2,1,2] : Fin 5 → Fin 3) j else (![0,2,1,2,0] : Fin 5 → Fin 3) j

private theorem gapAt_label (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (x : ℝ) (hn : |x| ≠ inner h ∧ |x| ≠ outer h) (j : Fin 5)
    (hg : gapAt h x j) :
    roundCutComponent b (realRoundCut b h hh x hn) = gapLabel b j := by
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have ho := hi.trans hio
  cases b
  · rw [realRoundCut_lower]
    fin_cases j
    · have hga : x < -outer h := hg
      have hp : outer h < |x| := by rw [abs_of_neg (by linarith)]; linarith
      simp [gapLabel,hp]
    · have hga : -outer h < x ∧ x < -inner h := hg
      have hp : inner h < |x| ∧ |x| < outer h := by
        rw [abs_of_neg (by linarith [hga.2])]
        constructor <;> linarith [hga.1,hga.2]
      simp [gapLabel,hp.1.not_gt,hp.2.not_gt]
    · have hga : -inner h < x ∧ x < inner h := hg
      have hp : |x| < inner h := abs_lt.mpr hga
      simp [gapLabel,hp,(hp.trans hio).not_gt]
    · have hga : inner h < x ∧ x < outer h := hg
      have hp : inner h < |x| ∧ |x| < outer h := by rwa [abs_of_pos (hi.trans hga.1)]
      simp [gapLabel,hp.1.not_gt,hp.2.not_gt]
    · have hga : outer h < x := hg
      have hp : outer h < |x| := by rwa [abs_of_pos (ho.trans hga)]
      simp [gapLabel,hp]
  · rw [realRoundCut_upper]
    fin_cases j
    · have hga : x < -outer h := hg
      have hp : outer h < |x| := by rw [abs_of_neg (by linarith)]; linarith
      simp [gapLabel,hp.not_gt]
    · have hga : -outer h < x ∧ x < -inner h := hg
      have hx : x < 0 := by linarith [hga.2]
      have hp : inner h < |x| ∧ |x| < outer h := by
        rw [abs_of_neg hx]
        constructor <;> linarith [hga.1,hga.2]
      simp [gapLabel,hp.1,hp.2,hx]
    · have hga : -inner h < x ∧ x < inner h := hg
      have hp : |x| < inner h := abs_lt.mpr hga
      simp [gapLabel,hp.not_gt]
    · have hga : inner h < x ∧ x < outer h := hg
      have hx := hi.trans hga.1
      have hp : inner h < |x| ∧ |x| < outer h := by rwa [abs_of_pos hx]
      simp [gapLabel,hp.1,hp.2,hx.not_gt]
    · have hga : outer h < x := hg
      have hp : outer h < |x| := by rwa [abs_of_pos (ho.trans hga)]
      simp [gapLabel,hp.not_gt]

private theorem leftReal_gap (B : StrandMeridianBall h i)
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    gapAt h B.leftReal i.castSucc := by
  have hr := B.radius_pos
  have ha := hsmall.trans_le (min_le_left (inner h) (outer h-inner h))
  have hb := hsmall.trans_le (min_le_right (inner h) (outer h-inner h))
  fin_cases i
  · change -outer h - B.radius/2 < -outer h
    linarith
  · change -outer h < -inner h - B.radius/2 ∧ -inner h-B.radius/2 < -inner h
    constructor <;> linarith
  · change -inner h < inner h-B.radius/2 ∧ inner h-B.radius/2 < inner h
    constructor <;> linarith
  · change inner h < outer h-B.radius/2 ∧ outer h-B.radius/2 < outer h
    constructor <;> linarith

private theorem rightReal_gap (B : StrandMeridianBall h i)
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    gapAt h B.rightReal i.succ := by
  have hr := B.radius_pos
  have ha := hsmall.trans_le (min_le_left (inner h) (outer h-inner h))
  have hb := hsmall.trans_le (min_le_right (inner h) (outer h-inner h))
  fin_cases i
  · change -outer h < -outer h+B.radius/2 ∧ -outer h+B.radius/2 < -inner h
    constructor <;> linarith
  · change -inner h < -inner h+B.radius/2 ∧ -inner h+B.radius/2 < inner h
    constructor <;> linarith
  · change inner h < inner h+B.radius/2 ∧ inner h+B.radius/2 < outer h
    constructor <;> linarith
  · change outer h < outer h+B.radius/2
    linarith

private theorem leftReal_avoids (B : StrandMeridianBall h i) :
    |B.leftReal| ≠ inner h ∧ |B.leftReal| ≠ outer h := by
  have he : (B.leftReal : ℂ) = (B.meridian (-1 : Circle)).val := by
    change (((slicePuncture h i).re - B.radius/2 : ℝ) : ℂ) = _
    have hc : ((slicePuncture h i).re : ℂ) = slicePuncture h i := by
      unfold slicePuncture
      rw [Complex.ofReal_re]
    push_cast
    rw [hc]
    simp [meridian,meridianCoord,sub_eq_add_neg]
  have hn := (B.meridian (-1 : Circle)).property
  rw [← he] at hn
  exact not_or.mp (fun h' ↦ hn ((real_mem_strandSlice_iff h B.leftReal).2 h'))

private theorem rightReal_avoids (B : StrandMeridianBall h i) :
    |B.rightReal| ≠ inner h ∧ |B.rightReal| ≠ outer h := by
  have he : (B.rightReal : ℂ) = (B.meridian 1).val := by
    change (((slicePuncture h i).re + B.radius/2 : ℝ) : ℂ) = _
    have hc : ((slicePuncture h i).re : ℂ) = slicePuncture h i := by
      unfold slicePuncture
      rw [Complex.ofReal_re]
    push_cast
    rw [hc]
    simp [meridian,meridianCoord]
  have hn := (B.meridian 1).property
  rw [← he] at hn
  exact not_or.mp (fun h' ↦ hn ((real_mem_strandSlice_iff h B.rightReal).2 h'))

private theorem halfTime_nonneg : 0 ≤ halfTime := by change (0:ℝ) ≤ 1/2; norm_num
private theorem halfTime_le_one : halfTime ≤ 1 := by change (1:ℝ)/2 ≤ 1; norm_num

private theorem roundMeridian_end (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) :
    B.roundMeridian b hh 0 = B.roundMeridian b hh 1 :=
  (B.roundMeridian b hh).source.trans (B.roundMeridian b hh).target.symm

private theorem localLeft_inter (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) :
    B.roundMeridian b hh halfTime ∈ roundIntersection b :=
  ⟨roundMeridian_above B b hh _ le_rfl,roundMeridian_below B b hh _ le_rfl⟩

private theorem localRight_inter (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) :
    B.roundMeridian b hh 0 ∈ roundIntersection b :=
  ⟨roundMeridian_above B b hh 0 halfTime_nonneg,
    (roundMeridian_end B b hh).symm ▸ roundMeridian_below B b hh 1 halfTime_le_one⟩

private theorem localLeft_label (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val)
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    roundIntersectionComponent b ⟨_,localLeft_inter B b hh⟩ = gapLabel b i.castSucc := by
  let q := realRoundCut b h hh B.leftReal (leftReal_avoids B)
  have he : (roundIntersectionProduct b ⟨_,localLeft_inter B b hh⟩).2 = q :=
    Subtype.ext (congrArg Prod.snd (roundMeridian_left B b hh))
  unfold roundIntersectionComponent
  rw [he]
  exact gapAt_label b h hh B.leftReal (leftReal_avoids B) _ (leftReal_gap B hsmall)

private theorem localRight_label (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val)
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    roundIntersectionComponent b ⟨_,localRight_inter B b hh⟩ = gapLabel b i.succ := by
  let q := realRoundCut b h hh B.rightReal (rightReal_avoids B)
  have he : (roundIntersectionProduct b ⟨_,localRight_inter B b hh⟩).2 = q :=
    Subtype.ext (congrArg Prod.snd (roundMeridian_right B b hh))
  unfold roundIntersectionComponent
  rw [he]
  exact gapAt_label b h hh B.rightReal (rightReal_avoids B) _ (rightReal_gap B hsmall)

/-- The base of this actual meridian lies in the positive transverse piece. -/
def roundMeridianBase (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) : roundCover b true :=
  ⟨_,(localRight_inter B b hh).1⟩

private def localLeftPoint (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (side : Bool) : roundCover b side :=
  ⟨B.roundMeridian b hh halfTime,by
    cases side
    · exact (localLeft_inter B b hh).2
    · exact (localLeft_inter B b hh).1⟩

private def localRightPoint (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) : roundCover b false :=
  ⟨_,(localRight_inter B b hh).2⟩

private theorem localFirst_mem (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    (B.roundMeridian b hh).subpath 0 halfTime t ∈ roundCover b true := by
  have hm : (B.roundMeridian b hh).subpath 0 halfTime t ∈
      range (((B.roundMeridian b hh).subpath 0 halfTime) : I → roundHalf b) := mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ halfTime_nonneg] at hm
  obtain ⟨s,hs,he⟩ := hm
  rw [← he]
  exact roundMeridian_above B b hh s hs.2

private theorem localSecond_mem (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    (B.roundMeridian b hh).subpath halfTime 1 t ∈ roundCover b false := by
  have hm : (B.roundMeridian b hh).subpath halfTime 1 t ∈
      range (((B.roundMeridian b hh).subpath halfTime 1) : I → roundHalf b) := mem_range_self t
  rw [Path.range_subpath_of_le _ _ _ halfTime_le_one] at hm
  obtain ⟨s,hs,he⟩ := hm
  rw [← he]
  exact roundMeridian_below B b hh s hs.1

private def localFirst (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) : Path (B.roundMeridianBase b hh) (localLeftPoint B b hh true) :=
  restrictPath ((B.roundMeridian b hh).subpath 0 halfTime) (roundCover b true)
    (localFirst_mem B b hh)

private def localSecond (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) : Path (localLeftPoint B b hh false) (localRightPoint B b hh) :=
  (restrictPath ((B.roundMeridian b hh).subpath halfTime 1) (roundCover b false)
    (localSecond_mem B b hh)).cast rfl (Subtype.ext (roundMeridian_end B b hh))

/-- The actual, positively oriented, small physical meridian with its tail in the positive piece. -/
def basedRoundMeridian (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (l : Arrow (roundStar b).center (B.roundMeridianBase b hh)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  let γ := B.roundMeridian b hh
  let α := l.map (into (roundCover b true))
  toLoop (α ▷ Path.Homotopic.Quotient.mk (γ.cast γ.source γ.source) ▷ α.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Each physical local meridian has the adjacent-gap word with a tail in the positive bank. -/
private theorem basedRoundMeridian_word (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (l : Arrow (roundStar b).center (B.roundMeridianBase b hh))
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    B.basedRoundMeridian b hh l =
      (roundStar b).stableLetter () (gapLabel b i.castSucc) *
        ((roundStar b).stableLetter () (gapLabel b i.succ))⁻¹ := by
  let γ := B.roundMeridian b hh
  let q : roundOverlapRegion b (gapLabel b i.castSucc) :=
    ⟨_,localLeft_inter B b hh,localLeft_label B b hh hsmall⟩
  let r : roundOverlapRegion b (gapLabel b i.succ) :=
    ⟨_,localRight_inter B b hh,localRight_label B b hh hsmall⟩
  let f := Path.Homotopic.Quotient.mk (localFirst B b hh)
  let d := Path.Homotopic.Quotient.mk (localSecond B b hh)
  have hw := roundPassage_eq b q r (l ▷ f) d l
  refine Eq.trans ?_ hw
  apply toPathClass_injective
  have hf : f.map (into (roundCover b true)) = Path.Homotopic.Quotient.mk
      (γ.subpath 0 halfTime) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hd : d.map (into (roundCover b false)) = Path.Homotopic.Quotient.mk
      ((γ.subpath halfTime 1).cast rfl (roundMeridian_end B b hh)) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have hs : f.map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) =
      Path.Homotopic.Quotient.mk (γ.cast γ.source γ.source) := by
    rw [hf,hd,← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.Quotient.eq.mpr
    have H := (Path.Homotopic.subpath_trans_subpath γ 0 halfTime 1).pathCast
      rfl (roundMeridian_end B b hh)
    rw [Path.cast_trans _ _ _ rfl,Path.cast_rfl_rfl,Path.subpath_zero_one] at H
    exact H
  change toPathClass (B.basedRoundMeridian b hh l) =
    (l ▷ f).map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) ▷
      (l.map (into (roundCover b true))).symm
  simp only [basedRoundMeridian,toPathClass_toLoop,map_trans,Path.Homotopic.Quotient.trans_assoc]
  let α := l.map (into (roundCover b true))
  change α ▷ Path.Homotopic.Quotient.mk (γ.cast γ.source γ.source) ▷ α.symm =
    α ▷ f.map (into (roundCover b true)) ▷ d.map (into (roundCover b false)) ▷ α.symm
  rw [← hs,Path.Homotopic.Quotient.trans_assoc]

/-- Above the crossing the local positive meridians, in real order, read
`g₀⁻¹, g₀, g₁⁻¹, g₁`. -/
theorem basedRoundMeridian_upper (B : StrandMeridianBall h i)
    (hh : cutoff ≤ directed true h.val)
    (l : Arrow (roundStar true).center (B.roundMeridianBase true hh))
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    B.basedRoundMeridian true hh l =
      ![((roundStar true).stableLetter () 0)⁻¹,(roundStar true).stableLetter () 0,
        ((roundStar true).stableLetter () 1)⁻¹,(roundStar true).stableLetter () 1] i := by
  rw [basedRoundMeridian_word B true hh l hsmall]
  have hp : (roundStar true).stableLetter () 2 = 1 := (roundStar true).stableLetter_preferred ()
  fin_cases i <;> simp [gapLabel,hp] <;> rfl

/-- Below the crossing the local positive meridians, in real order, read
`g₀, g₁⁻¹, g₁, g₀⁻¹`. -/
theorem basedRoundMeridian_lower (B : StrandMeridianBall h i)
    (hh : cutoff ≤ directed false h.val)
    (l : Arrow (roundStar false).center (B.roundMeridianBase false hh))
    (hsmall : B.radius < min (inner h) (outer h - inner h)) :
    B.basedRoundMeridian false hh l =
      ![(roundStar false).stableLetter () 0,((roundStar false).stableLetter () 1)⁻¹,
        (roundStar false).stableLetter () 1,((roundStar false).stableLetter () 0)⁻¹] i := by
  rw [basedRoundMeridian_word B false hh l hsmall]
  have hp : (roundStar false).stableLetter () 2 = 1 := (roundStar false).stableLetter_preferred ()
  fin_cases i <;> simp [gapLabel,hp] <;> rfl

/-- The actual native local loop is exactly the one read in the round half. -/
theorem nativeMeridian_round (B : StrandMeridianBall h i) (b : Bool)
    (hh : cutoff ≤ directed b h.val) (t : I) :
    heightHalfRound b (nativeSliceInclusion b h hh (B.meridianLoop t)) =
      B.roundMeridian b hh t := by
  rw [heightHalfRound_nativeSliceInclusion]
  have he : slicePlanarAuto h (B.meridianLoop t) = B.meridianLoop t := by
    apply Subtype.ext
    change slicePlanarHomeo h.val (B.meridianLoop t).val = (B.meridianLoop t).val
    rw [slicePlanarHomeo_apply,B.meridianLoop_planarize t]
  rw [he]
  rfl

end StrandMeridianBall
end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
