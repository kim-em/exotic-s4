import ExoticS4.Paper.Manifold.FourPlatCrossingPlanarHalf
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-!
# Move the actual crossing overlap to either cutoff slice

The actual band coordinates move every point along its fixed horizontal
coordinate in the straightened chart. The motion stays in the original
crossing overlap, preserves the inside and outside components, and ends
in the desired strict height half.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Extract the original band height of an overlap point. -/
def overlapHeight (x : crossingOverlap) : Height :=
  ⟨x.val.val.2,by
    have hx : |x.val.val.2| < 1 / 12 := x.property.1
    exact ⟨by linarith [(abs_lt.mp hx).1],(abs_lt.mp hx).2⟩⟩

/-- The selected cutoff height in the actual crossing band. -/
def cutoffHeight (b : Bool) : Height :=
  ⟨directed b cutoff,by cases b <;> norm_num [directed,cutoff]⟩

/-- The cutoff height lies in the chosen height half (X, lines 947–955). -/
theorem cutoffHeight_le (b : Bool) : cutoff ≤ directed b (cutoffHeight b).val := by
  cases b <;> norm_num [cutoffHeight, directed, cutoff]

private def interpolateHeight (q : I × crossingOverlap) (h : Height) : Height :=
  ⟨(1 - q.1.val) * (overlapHeight q.2).val + q.1.val * h.val,
    (convex_Ioo (-1/12 : ℝ) (1/12)) (overlapHeight q.2).property h.property
      (sub_nonneg.mpr q.1.property.2) q.1.property.1 (by ring)⟩

/-- Transport the horizontal coordinate by the exact band chart. -/
def shiftHorizontal (x : crossingOverlap) (h : Height) : ℂ :=
  (bandStraighten.symm (h,(bandStraighten (overlapHeight x,x.val.val.1)).2)).2

private theorem shiftHorizontal_image (x : crossingOverlap) (h : Height) :
    (bandStraighten (h,shiftHorizontal x h)).2 =
      (bandStraighten (overlapHeight x,x.val.val.1)).2 := by
  have he := congrArg Prod.snd
    (bandStraighten.apply_symm_apply (h,(bandStraighten (overlapHeight x,x.val.val.1)).2))
  exact he

private theorem shiftHorizontal_initial (x : crossingOverlap) :
    shiftHorizontal x (overlapHeight x) = x.val.val.1 := by
  exact congrArg Prod.snd
    (bandStraighten.symm_apply_apply (overlapHeight x,x.val.val.1))

private theorem shiftHorizontal_no_strand (x : crossingOverlap) (h : Height) :
    shiftHorizontal x h ∉ strandSlice h.val := by
  intro hh
  have he := (bandStraighten_strandSlice h _).2 hh
  rw [shiftHorizontal_image] at he
  obtain ⟨z,hz⟩ := (bandStraighten_strandSlice (overlapHeight x) _).1 he
  exact x.val.property (Or.inl ⟨z,hz⟩)

private theorem shiftHorizontal_no_circle (x : crossingOverlap) (h : Height) :
    ‖shiftHorizontal x h + 1‖ ≠ 1 := by
  intro hh
  have he := (bandStraighten_norm_one_iff h _).2 hh
  rw [shiftHorizontal_image] at he
  exact x.property.2 ((bandStraighten_norm_one_iff (overlapHeight x) _).1 he)

private def shiftPoint (x : crossingOverlap) (h : Height) : ChartLinkComplement :=
  ⟨(shiftHorizontal x h,h.val),by
    rintro (⟨z,hz⟩ | ⟨z,hz⟩)
    · exact shiftHorizontal_no_strand x h ⟨z,hz⟩
    · have he : (z : ℂ) - 1 = shiftHorizontal x h := congrArg Prod.fst hz
      exact shiftHorizontal_no_circle x h (by rw [← he,sub_add_cancel,Circle.norm_coe])⟩

private theorem shiftPoint_mem (x : crossingOverlap) (h : Height) :
    shiftPoint x h ∈ crossingOverlap :=
  ⟨by
    change |h.val| < 1 / 12
    exact abs_lt.mpr ⟨by linarith [h.property.1],h.property.2⟩,
    shiftHorizontal_no_circle x h⟩

private theorem continuous_shiftHorizontal : Continuous
    (fun p : crossingOverlap × Height ↦ shiftHorizontal p.1 p.2) := by
  have hx : Continuous (fun x : crossingOverlap ↦ x.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have h₀ : Continuous overlapHeight := (continuous_snd.comp hx).subtype_mk _
  have hs : Continuous (fun x : crossingOverlap ↦
      (bandStraighten (overlapHeight x,x.val.val.1)).2) :=
    continuous_snd.comp (bandStraighten.continuous.comp (h₀.prodMk (continuous_fst.comp hx)))
  exact continuous_snd.comp (bandStraighten.symm.continuous.comp
    (continuous_snd.prodMk (hs.comp continuous_fst)))

/-- The original overlap homotopy to an arbitrary fixed height of the crossing band. -/
def overlapSlide (h : Height) : C(I × crossingOverlap,crossingOverlap) where
  toFun q := ⟨shiftPoint q.2 (interpolateHeight q h),shiftPoint_mem q.2 (interpolateHeight q h)⟩
  continuous_toFun := by
    have hx : Continuous (fun x : crossingOverlap ↦ x.val.val.2) :=
      continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have ht : Continuous (fun q : I × crossingOverlap ↦ q.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hh : Continuous (fun q : I × crossingOverlap ↦ (interpolateHeight q h).val) :=
      ((continuous_const.sub ht).mul (hx.comp continuous_snd)).add (ht.mul continuous_const)
    have hg : Continuous (fun q : I × crossingOverlap ↦ interpolateHeight q h) :=
      hh.subtype_mk (fun q ↦ (interpolateHeight q h).property)
    have hz := continuous_shiftHorizontal.comp (continuous_snd.prodMk hg)
    exact ((hz.prodMk hh).subtype_mk _).subtype_mk _

@[simp]
theorem overlapSlide_zero (h : Height) (x : crossingOverlap) : overlapSlide h (0,x) = x := by
  have he : interpolateHeight (0,x) h = overlapHeight x := by
    apply Subtype.ext
    change (1-0) * (overlapHeight x).val + 0 * h.val = _
    ring
  apply Subtype.ext
  apply Subtype.ext
  change (shiftHorizontal x (interpolateHeight (0,x) h),(interpolateHeight (0,x) h).val) = x.val.val
  rw [he,shiftHorizontal_initial]
  rfl

private theorem interpolateHeight_one (x : crossingOverlap) (h : Height) :
    interpolateHeight (1,x) h = h := by
  apply Subtype.ext
  change (1-1) * (overlapHeight x).val + 1 * h.val = h.val
  ring

theorem overlapSlide_one (h : Height) (x : crossingOverlap) :
    (overlapSlide h (1,x)).val.val = (shiftHorizontal x h,h.val) := by
  change (shiftHorizontal x (interpolateHeight (1,x) h),(interpolateHeight (1,x) h).val) = _
  rw [interpolateHeight_one]

/-- Points never change side of the original crossing circle during the slide. -/
theorem overlapSlide_inside_iff (h : Height) (t : I) (x : crossingOverlap) :
    ‖(overlapSlide h (t,x)).val.val.1 + 1‖ < 1 ↔ ‖x.val.val.1 + 1‖ < 1 := by
  let f : I → ℝ := fun s ↦ ‖(overlapSlide h (s,x)).val.val.1 + 1‖
  have hf : Continuous f :=
    ((continuous_fst.comp (continuous_subtypeVal.comp
      (continuous_subtypeVal.comp ((overlapSlide h).continuous.comp
        (continuous_id.prodMk continuous_const))))).add continuous_const).norm
  have hzero : f 0 = ‖x.val.val.1 + 1‖ := by dsimp [f]; rw [overlapSlide_zero]
  have hne (s : I) : f s ≠ 1 := (overlapSlide h (s,x)).property.2
  have hline := intermediate_value_univ (0 : I) t hf
  have hline' := intermediate_value_univ t (0 : I) hf
  rw [← hzero]
  change f t < 1 ↔ f 0 < 1
  constructor
  · intro ht
    by_contra! h0
    obtain ⟨s,hs⟩ := hline' ⟨ht.le,h0⟩
    exact hne s hs
  · intro h0
    by_contra! ht
    obtain ⟨s,hs⟩ := hline ⟨h0.le,ht⟩
    exact hne s hs

private theorem overlap_to_side (b : Bool) : crossingOverlap ⊆ coverSide b := by
  intro x hx
  cases b <;> exact Or.inr hx

/-- Inclusion of the overlap as a subspace of the selected original crossing region. -/
def overlapIntoSide (b : Bool) : C(crossingOverlap,coverSide b) :=
  ContinuousMap.inclusion (overlap_to_side b)

/-- A point of the overlap carried to the exact cutoff in the selected original half. -/
def cutoffOverlap (b : Bool) : C(crossingOverlap,heightHalf b) where
  toFun x := ⟨(overlapSlide (cutoffHeight b) (1,x)).val,by
    change cutoff ≤ directed b ((overlapSlide (cutoffHeight b) (1,x)).val.val.2)
    rw [overlapSlide_one]
    cases b <;> simp [cutoffHeight,directed]⟩
  continuous_toFun := (continuous_subtypeVal.comp ((overlapSlide (cutoffHeight b)).continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

/-- The actual overlap inclusion factors through the exact cutoff up to this explicit homotopy. -/
def overlapCutoffHomotopy (b : Bool) : (overlapIntoSide b).Homotopy
    ((heightHalfEquiv b).toFun.comp (cutoffOverlap b)) where
  toContinuousMap := (overlapIntoSide b).comp (overlapSlide (cutoffHeight b))
  map_zero_left x := by simp
  map_one_left _ := rfl

/-- The cutoff image has the exact coordinate given by horizontal transport in the band. -/
theorem cutoffOverlap_coordinates (b : Bool) (x : crossingOverlap) :
    (cutoffOverlap b x).val.val =
      ((bandStraighten.symm (cutoffHeight b,(bandStraighten
        (overlapHeight x,x.val.val.1)).2)).2,(cutoffHeight b).val) :=
  overlapSlide_one (cutoffHeight b) x

/-- The path traced by an arbitrary original overlap marking under the cutoff slide. -/
def cutoffMarkTrace (b : Bool) (x : crossingOverlap) :
    Path (overlapIntoSide b x) ((heightHalfEquiv b).toFun (cutoffOverlap b x)) :=
  (overlapCutoffHomotopy b).evalAt x

/-- The native overlap group map is the cutoff-slice map after change of basepoint
along the actual mark trace. -/
theorem overlapIntoSide_pi1 (b : Bool) (x : crossingOverlap)
    (g : FundamentalGroup crossingOverlap x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutoffMarkTrace b x)
      (FundamentalGroup.map (overlapIntoSide b) x g) =
      FundamentalGroup.map ((heightHalfEquiv b).toFun.comp (cutoffOverlap b)) x g :=
  (overlapCutoffHomotopy b).fundamentalGroupMulEquivOfPath_evalAt_map x g

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
