import ExoticS4.Paper.Manifold.FourPlatCrossingSliceOrder
import ExoticS4.Paper.Manifold.FourPlatCrossingTransversePassages

/-!
# The five real gaps in the native crossing slices

Read the horizontal slice in the plane obtained by untwisting.
The upper labels, from left to right, are `2,0,2,1,2`.
The corresponding lower labels are `0,2,1,2,0`.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem sliceTurnParam_real' (h x : ℝ) :
    sliceTurnParam h (x : ℂ) = 2 * (h - 2 * x ^ 2 + 1) := by
  simp [sliceTurnParam,Complex.normSq_ofReal,sq]

/-- The round planar coordinate along the real axis of an unchanged height slice. -/
def realRoundPoint (h : Height) (x : ℝ) : ℝ × ℝ :=
  (x,sliceTurnParam h.val (x : ℂ))

@[simp]
theorem realRoundPoint_height (h : Height) (x : ℝ) :
    roundHeight (realRoundPoint h x) = h.val := by
  change 2*x^2-1+sliceTurnParam h.val (x : ℂ)/2 = h.val
  rw [sliceTurnParam_real']
  ring

private theorem realRound_radius_eq (h : Height) (x : ℝ) :
    roundRadius (realRoundPoint h x) = 1 ↔ |x| = inner h ∨ |x| = outer h := by
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have ho := hi.trans hio
  change x^2+sliceTurnParam h.val (x : ℂ)^2 = 1 ↔ _
  rw [← sub_eq_zero,slice_radius_factor,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  have ha : x^2 = inner h^2 ↔ |x| = inner h := by
    rw [← sq_eq_sq₀ (abs_nonneg x) hi.le,sq_abs]
  have hb : x^2 = outer h^2 ↔ |x| = outer h := by
    rw [← sq_eq_sq₀ (abs_nonneg x) ho.le,sq_abs]
  simp [ha,hb]

/-- The excluded real points are the four actual signed inner and outer radii. -/
theorem real_mem_strandSlice_iff (h : Height) (x : ℝ) :
    (x : ℂ) ∈ strandSlice h.val ↔ |x| = inner h ∨ |x| = outer h := by
  obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
  have ho := hi.trans hio
  rw [strandSlice_eq h]
  constructor
  · intro hm
    simp only [mem_insert_iff,mem_singleton_iff,Complex.ofReal_inj] at hm
    rcases hm with he | he | he | he
    · exact Or.inr (by rw [he,abs_neg,abs_of_pos ho])
    · exact Or.inl (by rw [he,abs_neg,abs_of_pos hi])
    · exact Or.inl (by rw [he,abs_of_pos hi])
    · exact Or.inr (by rw [he,abs_of_pos ho])
  · rintro (ha | hb)
    · rcases abs_choice x with hp | hn
      · have hc : x = inner h := hp.symm.trans ha
        simp [hc]
      · have hc : x = -inner h := by linarith
        simp [hc]
    · rcases abs_choice x with hp | hn
      · have hc : x = outer h := hp.symm.trans hb
        simp [hc]
      · have hc : x = -outer h := by linarith
        simp [hc]

/-- The straight horizontal slice, in the round half-space coordinates. -/
def roundSliceLevel (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    C(Slice h,roundHalf b) where
  toFun w := ⟨(w.val.im,realRoundPoint h w.val.re),by
    refine ⟨?_,?_⟩
    · change cutoff ≤ directed b (roundHeight (realRoundPoint h w.val.re))
      rwa [realRoundPoint_height]
    · by_cases hi : w.val.im = 0
      · right
        intro he
        have hr := (realRound_radius_eq h w.val.re).1 he
        have hw : w.val = (w.val.re : ℂ) := Complex.ext rfl (by simpa using hi)
        exact w.property (hw.symm ▸ (real_mem_strandSlice_iff h w.val.re).2 hr)
      · exact Or.inl hi⟩
  continuous_toFun := by
    have hc : Continuous (realRoundPoint h) := by
      unfold realRoundPoint
      simp only [sliceTurnParam_real']
      fun_prop
    exact (((Complex.continuous_im.comp continuous_subtypeVal).prodMk
      (hc.comp (Complex.continuous_re.comp continuous_subtypeVal))).subtype_mk _)

/-- The real point corresponding to a gap in either selected height half. -/
def realRoundCut (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) (x : ℝ)
    (hx : |x| ≠ inner h ∧ |x| ≠ outer h) : roundCut b :=
  ⟨realRoundPoint h x,by
    constructor
    · change cutoff ≤ directed b (roundHeight (realRoundPoint h x))
      rwa [realRoundPoint_height]
    · exact fun he ↦ ((realRound_radius_eq h x).1 he).elim hx.1 hx.2⟩

private theorem realRound_lt_one (h : Height) (x : ℝ) :
    roundRadius (realRoundPoint h x) < 1 ↔ inner h < |x| ∧ |x| < outer h :=
  slice_radius_lt_one_iff h x

private theorem realRound_param_inner (h : Height) {x : ℝ} (hx : |x| < inner h) :
    0 < (realRoundPoint h x).2 := by
  have hi := (inner_outer_bounds h).1
  have hs := (sq_lt_sq₀ (abs_nonneg x) hi.le).2 hx
  rw [sq_abs] at hs
  change 0 < sliceTurnParam h.val (x : ℂ)
  rw [sliceTurnParam_real']
  linarith [inner_sq_lt_fixedDisk h]

private theorem realRound_param_outer (h : Height) {x : ℝ} (hx : outer h < |x|) :
    (realRoundPoint h x).2 < 0 := by
  have hw := (strand_windows h).2.2.1
  have hb := (sq_lt_sq₀ (show (0:ℝ) ≤ 3/4 by norm_num) (abs_nonneg x)).2 (hw.trans hx)
  rw [sq_abs] at hb
  change sliceTurnParam h.val (x : ℂ) < 0
  rw [sliceTurnParam_real']
  norm_num at hb
  linarith [h.property.2]

/-- Explicit upper labels on all five real gaps of the unrotated slice. -/
theorem realRoundCut_upper (h : Height) (hh : cutoff ≤ directed true h.val) (x : ℝ)
    (hx : |x| ≠ inner h ∧ |x| ≠ outer h) :
    roundCutComponent true (realRoundCut true h hh x hx) =
      if inner h < |x| ∧ |x| < outer h then (if x < 0 then 0 else 1) else 2 := by
  rw [roundCutComponent_upper]
  change (if roundRadius (realRoundPoint h x) < 1 then (if x < 0 then 0 else 1) else 2) = _
  by_cases hg : inner h < |x| ∧ |x| < outer h
  · rw [ite_eq_left hg,ite_eq_left ((realRound_lt_one h x).2 hg)]
  · rw [ite_eq_right hg,ite_eq_right (fun hr ↦ hg ((realRound_lt_one h x).1 hr))]

/-- Explicit lower labels on all five real gaps of the unrotated slice. -/
theorem realRoundCut_lower (h : Height) (hh : cutoff ≤ directed false h.val) (x : ℝ)
    (hx : |x| ≠ inner h ∧ |x| ≠ outer h) :
    roundCutComponent false (realRoundCut false h hh x hx) =
      if outer h < |x| then 0 else if |x| < inner h then 1 else 2 := by
  rw [roundCutComponent_lower]
  change (if 1 < roundRadius (realRoundPoint h x) then
    (if (realRoundPoint h x).2 < 0 then 0 else 1) else 2) = _
  have hn := (realRoundCut false h hh x hx).property.2
  change roundRadius (realRoundPoint h x) ≠ 1 at hn
  by_cases ho : outer h < |x|
  · have hnot : ¬roundRadius (realRoundPoint h x) < 1 := fun k ↦
      (not_lt_of_ge ho.le) ((realRound_lt_one h x).1 k).2
    have hr := lt_of_le_of_ne (le_of_not_gt hnot) hn.symm
    rw [ite_eq_left ho,ite_eq_left hr,ite_eq_left (realRound_param_outer h ho)]
  · rw [ite_eq_right ho]
    by_cases hi : |x| < inner h
    · have hnot : ¬roundRadius (realRoundPoint h x) < 1 := fun k ↦
        (not_lt_of_ge hi.le) ((realRound_lt_one h x).1 k).1
      have hr := lt_of_le_of_ne (le_of_not_gt hnot) hn.symm
      rw [ite_eq_left hi,ite_eq_left hr,ite_eq_right (not_lt_of_ge (realRound_param_inner h hi).le)]
    · have ha : inner h < |x| := lt_of_le_of_ne (le_of_not_gt hi) hx.1.symm
      have hb : |x| < outer h := lt_of_le_of_ne (le_of_not_gt ho) hx.2
      have hr := (realRound_lt_one h x).2 ⟨ha,hb⟩
      rw [ite_eq_right hi,ite_eq_right (not_lt_of_ge hr.le)]

/-- The gap point regarded as a point of the transverse intersection. -/
def realRoundOverlap (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (x : ℝ) (hx : |x| ≠ inner h ∧ |x| ≠ outer h) :
    roundOverlapRegion b (roundCutComponent b (realRoundCut b h hh x hx)) := by
  let u := realRoundCut b h hh x hx
  let q : roundHalf b := ⟨(0,u.val),u.property.1,Or.inr u.property.2⟩
  have hp : 0 < roundGap u.val := by
    exact abs_pos.mpr (sub_ne_zero.mpr u.property.2)
  have hq : q ∈ roundIntersection b := by
    change (0 < 0 + roundGap u.val) ∧ (0 < -0 + roundGap u.val)
    simpa using And.intro hp hp
  exact ⟨q,hq,rfl⟩

private abbrev realCoverPoint (b side : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (x : ℝ) (hx : |x| ≠ inner h ∧ |x| ≠ outer h) : roundCover b side :=
  ⟨(realRoundOverlap b h hh x hx).val,
    by
      have hq := roundOverlapRegion_subset b _ (realRoundOverlap b h hh x hx).property
      cases side
      · exact hq.2
      · exact hq.1⟩

private def sliceArcHorizontal (a c : ℝ) (t : I) : ℝ := a + t.val*(c-a)

private def sliceArcBump (ε : ℝ) (t : I) : ℝ := ε*t.val*(1-t.val)

private theorem roundArc_nonzero (ε : ℝ) (hε : 0 < ε) (t : I)
    (h0 : t ≠ 0) (h1 : t ≠ 1) : 0 < sliceArcBump ε t := by
  have ht0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he ↦ h0 (Subtype.ext he.symm))
  have ht1 : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ h1 (Subtype.ext he))
  exact mul_pos (mul_pos hε ht0) (sub_pos.mpr ht1)

private def roundArcPoint (h : Height) (side : Bool) (a c ε : ℝ) (t : I) :
    ℝ × (ℝ × ℝ) :=
  (directed side (sliceArcBump ε t),realRoundPoint h (sliceArcHorizontal a c t))

private theorem roundArcPoint_zero (h : Height) (side : Bool) (a c ε : ℝ) :
    roundArcPoint h side a c ε 0 = (0,realRoundPoint h a) := by
  cases side <;> simp [roundArcPoint,directed,sliceArcBump,sliceArcHorizontal]

private theorem roundArcPoint_one (h : Height) (side : Bool) (a c ε : ℝ) :
    roundArcPoint h side a c ε 1 = (0,realRoundPoint h c) := by
  cases side <;> simp [roundArcPoint,directed,sliceArcBump,sliceArcHorizontal]

private theorem continuous_roundArcPoint (h : Height) (side : Bool) (a c ε : ℝ) :
    Continuous (roundArcPoint h side a c ε) := by
  unfold roundArcPoint realRoundPoint sliceArcBump sliceArcHorizontal
  simp only [sliceTurnParam_real']
  cases side <;> simp only [directed,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

/-- A signed transverse arc in a straight horizontal slice, with prescribed real gap endpoints. -/
def roundSliceArc (b side : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (a c ε : ℝ) (hε : 0 < ε) (ha : |a| ≠ inner h ∧ |a| ≠ outer h)
    (hc : |c| ≠ inner h ∧ |c| ≠ outer h) :
    Path (realCoverPoint b side h hh a ha) (realCoverPoint b side h hh c hc) := by
  let f := roundArcPoint h side a c ε
  have hf : Continuous f := continuous_roundArcPoint h side a c ε
  have hmem (t : I) : f t ∈ roundHalf b := by
    by_cases h0 : t = 0
    · subst t
      change roundArcPoint h side a c ε 0 ∈ _
      rw [roundArcPoint_zero]
      exact (realRoundOverlap b h hh a ha).val.property
    by_cases h1 : t = 1
    · subst t
      change roundArcPoint h side a c ε 1 ∈ _
      rw [roundArcPoint_one]
      exact (realRoundOverlap b h hh c hc).val.property
    refine ⟨?_,Or.inl ?_⟩
    · change cutoff ≤ directed b (roundHeight (realRoundPoint h _))
      simpa only [realRoundPoint_height] using hh
    · have hp := roundArc_nonzero ε hε t h0 h1
      change directed side (sliceArcBump ε t) ≠ 0
      cases side
      · exact (neg_lt_zero.mpr hp).ne
      · exact hp.ne'
  have hopen (t : I) : (⟨f t,hmem t⟩ : roundHalf b) ∈ roundCover b side := by
    by_cases h0 : t = 0
    · subst t
      have he : (⟨f 0,hmem 0⟩ : roundHalf b) = (realCoverPoint b side h hh a ha).val := by
        apply Subtype.ext
        exact roundArcPoint_zero h side a c ε
      rw [he]
      exact (realCoverPoint b side h hh a ha).property
    by_cases h1 : t = 1
    · subst t
      have he : (⟨f 1,hmem 1⟩ : roundHalf b) = (realCoverPoint b side h hh c hc).val := by
        apply Subtype.ext
        exact roundArcPoint_one h side a c ε
      rw [he]
      exact (realCoverPoint b side h hh c hc).property
    have hp := roundArc_nonzero ε hε t h0 h1
    have hd : directed side (directed side (sliceArcBump ε t)) = sliceArcBump ε t := by
      cases side <;> simp [directed]
    change 0 < directed side (directed side (sliceArcBump ε t)) +
      roundGap (realRoundPoint h (sliceArcHorizontal a c t))
    rw [hd]
    exact add_pos_of_pos_of_nonneg hp (abs_nonneg _)
  exact
    { toFun := fun t ↦ ⟨⟨f t,hmem t⟩,hopen t⟩
      continuous_toFun := (hf.subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext (roundArcPoint_zero h side a c ε))
      target' := Subtype.ext (Subtype.ext (roundArcPoint_one h side a c ε)) }

/-- Crossing below the planar axis from the first gap to the second, then returning
above the axis, reads the indicated ordered pair of stable letters. -/
theorem roundSliceArc_passage (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (a c ε : ℝ) (hε : 0 < ε) (ha : |a| ≠ inner h ∧ |a| ≠ outer h)
    (hc : |c| ≠ inner h ∧ |c| ≠ outer h)
    (tail : Arrow (roundStar b).center (realCoverPoint b true h hh a ha)) :
    roundPassage b (realRoundOverlap b h hh a ha) (realRoundOverlap b h hh c hc) tail
      (Path.Homotopic.Quotient.mk (roundSliceArc b false h hh a c ε hε ha hc))
      (tail ▷ Path.Homotopic.Quotient.mk (roundSliceArc b true h hh a c ε hε ha hc)) =
      (roundStar b).stableLetter () (roundCutComponent b (realRoundCut b h hh a ha)) *
        ((roundStar b).stableLetter () (roundCutComponent b (realRoundCut b h hh c hc)))⁻¹ :=
  roundPassage_eq b _ _ _ _ _

private def gapMid (h : Height) : ℝ := (inner h + outer h)/2

private theorem gapMid_between (h : Height) : inner h < gapMid h ∧ gapMid h < outer h := by
  obtain ⟨_,hio,_⟩ := inner_outer_bounds h
  unfold gapMid
  constructor <;> linarith

private theorem gapMid_pos (h : Height) : 0 < gapMid h :=
  (inner_outer_bounds h).1.trans (gapMid_between h).1

/-- One point in each of the five real gaps, ordered from left to right. -/
def realGapMark (h : Height) : Fin 5 → ℝ :=
  ![-1,-gapMid h,0,gapMid h,1]

theorem realGapMark_avoids_punctures (h : Height) (i : Fin 5) :
    |realGapMark h i| ≠ inner h ∧ |realGapMark h i| ≠ outer h := by
  obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
  have hm := gapMid_between h
  have hp := gapMid_pos h
  fin_cases i <;> simp [realGapMark,abs_of_pos hp] <;> constructor <;> linarith

/-- The five gap labels in the original positive-height half. -/
theorem realGapMark_upper (h : Height) (hh : cutoff ≤ directed true h.val) (i : Fin 5) :
    roundCutComponent true
      (realRoundCut true h hh (realGapMark h i) (realGapMark_avoids_punctures h i)) =
      (![2,0,2,1,2] : Fin 5 → Fin 3) i := by
  rw [realRoundCut_upper]
  obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
  have hm := gapMid_between h
  have hp := gapMid_pos h
  fin_cases i <;>
    simp [realGapMark,abs_of_pos hp,hi.not_gt,ho.not_gt,hm.1,hm.2,hp.not_gt,hp]

/-- The five gap labels in the original negative-height half. -/
theorem realGapMark_lower (h : Height) (hh : cutoff ≤ directed false h.val) (i : Fin 5) :
    roundCutComponent false
      (realRoundCut false h hh (realGapMark h i) (realGapMark_avoids_punctures h i)) =
      (![0,2,1,2,0] : Fin 5 → Fin 3) i := by
  rw [realRoundCut_lower]
  obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
  have hm := gapMid_between h
  have hp := gapMid_pos h
  have hopen := hi.trans hio
  fin_cases i <;>
    simp [realGapMark,abs_of_pos hp,hi,ho,hm.1.not_gt,hm.2.not_gt,hopen.not_gt]

/-- The counterclockwise round meridian between consecutive real gap marks,
with the positive-side basing chosen in the contractible open piece. -/
def roundGapMeridian (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val)
    (i : Fin 4) (ε : ℝ) (hε : 0 < ε) : Loops (roundHalf b) (roundHalfMark b 2) := by
  let a := realGapMark h i.castSucc
  let c := realGapMark h i.succ
  let ha := realGapMark_avoids_punctures h i.castSucc
  let hc := realGapMark_avoids_punctures h i.succ
  let : ContractibleSpace (roundCover b true) := roundCover_contractible b true
  let l : Arrow (roundStar b).center (realCoverPoint b true h hh a ha) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
      (X := roundCover b true) (roundStar b).center _)
  let d := Path.Homotopic.Quotient.mk (roundSliceArc b false h hh a c ε hε ha hc)
  let k := l ▷ Path.Homotopic.Quotient.mk (roundSliceArc b true h hh a c ε hε ha hc)
  exact roundPassage b (realRoundOverlap b h hh a ha) (realRoundOverlap b h hh c hc) l d k

set_option backward.isDefEq.respectTransparency false in
/-- All four adjacent-gap meridians in the upper half, in left-to-right order. -/
theorem roundGapMeridian_upper (h : Height) (hh : cutoff ≤ directed true h.val)
    (i : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    roundGapMeridian true h hh i ε hε =
      ![((roundStar true).stableLetter () 0)⁻¹,(roundStar true).stableLetter () 0,
        ((roundStar true).stableLetter () 1)⁻¹,(roundStar true).stableLetter () 1] i := by
  dsimp only [roundGapMeridian]
  rw [roundSliceArc_passage,realGapMark_upper,realGapMark_upper]
  have hp : (roundStar true).stableLetter () 2 = 1 := (roundStar true).stableLetter_preferred ()
  fin_cases i <;> simp [hp]

set_option backward.isDefEq.respectTransparency false in
/-- All four adjacent-gap meridians in the lower half, in left-to-right order. -/
theorem roundGapMeridian_lower (h : Height) (hh : cutoff ≤ directed false h.val)
    (i : Fin 4) (ε : ℝ) (hε : 0 < ε) :
    roundGapMeridian false h hh i ε hε =
      ![(roundStar false).stableLetter () 0,((roundStar false).stableLetter () 1)⁻¹,
        (roundStar false).stableLetter () 1,((roundStar false).stableLetter () 0)⁻¹] i := by
  dsimp only [roundGapMeridian]
  rw [roundSliceArc_passage,realGapMark_lower,realGapMark_lower]
  have hp : (roundStar false).stableLetter () 2 = 1 := (roundStar false).stableLetter_preferred ()
  fin_cases i <;> simp [hp]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
