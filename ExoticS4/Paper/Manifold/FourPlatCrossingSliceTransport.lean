import ExoticS4.Paper.Manifold.FourPlatCrossingSliceLabels
import ExoticS4.Paper.Manifold.FourPlatCrossingCutoffInclusions

/-!
# Exact transport of a native crossing-band slice into the cutoff model

The pointwise angular untwisting is a homeomorphism of each native
punctured slice. It fixes the four punctures in the ambient plane.
Under the existing height-half homeomorphism, the native inclusion
is this angular homeomorphism followed by the straight round inclusion.
-/

open TauCeti Set Topology Complex

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem continuous_turn_complex : Continuous (fun t : ℝ ↦ (turn t : ℂ)) := by
  simp only [turn,Circle.coe_exp]
  fun_prop

private theorem sliceTurnParam_mul_circle (h : ℝ) (w : ℂ) (v : Circle) :
    sliceTurnParam h (w * (v : ℂ)) = sliceTurnParam h w := by simp [sliceTurnParam]

/-- Ambient angular untwisting at a fixed physical height. -/
def slicePlanarHomeo (h : ℝ) : ℂ ≃ₜ ℂ where
  toFun w := w * ((turn (sliceTurnParam h w))⁻¹ : Circle)
  invFun w := w * (turn (sliceTurnParam h w) : ℂ)
  left_inv w := by
    let u := turn (sliceTurnParam h w)
    change w * (↑(u⁻¹) : ℂ) * (turn (sliceTurnParam h (w * (↑(u⁻¹) : ℂ))) : ℂ) = w
    rw [sliceTurnParam_mul_circle h w u⁻¹]
    change w * (↑(u⁻¹) : ℂ) * (u : ℂ) = w
    simp
  right_inv w := by simp [sliceTurnParam_mul_circle]
  continuous_toFun := by
    have hc : Continuous (sliceTurnParam h) := by unfold sliceTurnParam; fun_prop
    simp only [Circle.coe_inv_eq_conj]
    exact continuous_id.mul (Complex.continuous_conj.comp (continuous_turn_complex.comp hc))
  continuous_invFun := by
    have hc : Continuous (sliceTurnParam h) := by unfold sliceTurnParam; fun_prop
    exact continuous_id.mul (continuous_turn_complex.comp hc)

theorem slicePlanarHomeo_apply (h : ℝ) (w : ℂ) :
    slicePlanarHomeo h w = (planarize (w,h)).1 :=
  (congrArg Prod.fst (planarize_slice w h)).symm

/-- On the physical band the untwisting fixes every plotted puncture. -/
theorem slicePlanarHomeo_fixes_strand (h : Height) (w : ℂ) (hw : w ∈ strandSlice h.val) :
    slicePlanarHomeo h.val w = w := by
  rw [slicePlanarHomeo_apply]
  have hinner := inner_sq_lt_fixedDisk h
  have houter := fixedAnnulus_lt_outer_sq h
  have hn : normSq w ≤ h.val/2+3/8 ∨ h.val/2+7/16 ≤ normSq w := by
    rw [strandSlice_eq h] at hw
    rcases hw with he | he | he | he
    · right
      rw [he]
      simpa [Complex.normSq_ofReal,sq] using houter.le
    · left
      rw [he]
      simpa [Complex.normSq_ofReal,sq] using hinner.le
    · left
      rw [he]
      simpa [Complex.normSq_ofReal,sq] using hinner.le
    · right
      rw [he]
      simpa [Complex.normSq_ofReal,sq] using houter.le
  exact congrArg Prod.fst (planarize_slice_fixed w h.val hn)

private theorem slicePlanarHomeo_mem (h : Height) (w : ℂ) :
    slicePlanarHomeo h.val w ∈ (strandSlice h.val)ᶜ ↔ w ∈ (strandSlice h.val)ᶜ := by
  constructor
  · intro hn hw
    exact hn ((slicePlanarHomeo_fixes_strand h w hw).symm ▸ hw)
  · intro hn hw
    have he := slicePlanarHomeo_fixes_strand h (slicePlanarHomeo h.val w) hw
    have hw' : w = slicePlanarHomeo h.val w := (slicePlanarHomeo h.val).injective he.symm
    exact hn (hw'.symm ▸ hw)

/-- The angular untwisting preserves the full actual punctured horizontal slice. -/
def slicePlanarAuto (h : Height) : Slice h ≃ₜ Slice h :=
  (slicePlanarHomeo h.val).subtype fun w ↦ (slicePlanarHomeo_mem h w).symm

/-- Put the untouched horizontal slice into its original strict height half. -/
def nativeSliceInclusion (b : Bool) (h : Height) (hh : cutoff ≤ directed b h.val) :
    C(Slice h,heightHalf b) where
  toFun w := ⟨⟨(w.val,h.val),by
    rintro (⟨z,hz⟩ | ⟨z,hz⟩)
    · exact w.property ⟨z,hz⟩
    · have he : h.val = 0 := (congrArg Prod.snd hz).symm
      rw [he] at hh
      cases b <;> norm_num [directed,cutoff] at hh⟩,hh⟩
  continuous_toFun := ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _).subtype_mk _

/-- The diagram for the two actual coordinates commutes pointwise on the full horizontal slice. -/
theorem heightHalfRound_nativeSliceInclusion (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) (w : Slice h) :
    heightHalfRound b (nativeSliceInclusion b h hh w) =
      roundSliceLevel b h hh (slicePlanarAuto h w) := by
  apply Subtype.ext
  have he : planarize (w.val,h.val) = ((slicePlanarAuto h w).val,h.val) := by
    refine Prod.ext ?_ (planarize_height _)
    exact (slicePlanarHomeo_apply h.val w.val).symm
  change ((planarize (w.val,h.val)).1.im,((planarize (w.val,h.val)).1.re,
      2*((planarize (w.val,h.val)).2-2*(planarize (w.val,h.val)).1.re^2+1))) =
    ((slicePlanarAuto h w).val.im,realRoundPoint h (slicePlanarAuto h w).val.re)
  rw [he]
  simp [realRoundPoint,sliceTurnParam,Complex.normSq_ofReal,sq]

/-- Equality of the actual slice inclusion and its round-coordinate factorization as maps. -/
theorem nativeSliceInclusion_round (b : Bool) (h : Height)
    (hh : cutoff ≤ directed b h.val) :
    ((heightHalfRound b).toContinuousMap).comp (nativeSliceInclusion b h hh) =
      (roundSliceLevel b h hh).comp (slicePlanarAuto h).toContinuousMap :=
  ContinuousMap.ext fun w ↦ heightHalfRound_nativeSliceInclusion b h hh w

/-- The actual plane with its four zero-level strand points deleted. -/
abbrev ZeroSlice := ↥(strandSlice (0 : ℝ))ᶜ

private def bandSliceHomeo (h : Height) : ℂ ≃ₜ ℂ where
  toFun w := (bandStraighten (h,w)).2
  invFun w := (bandStraighten.symm (h,w)).2
  left_inv w := by
    have he := congrArg Prod.snd (bandStraighten.symm_apply_apply (h,w))
    exact he
  right_inv w := by
    have he := congrArg Prod.snd (bandStraighten.apply_symm_apply (h,w))
    exact he
  continuous_toFun := continuous_snd.comp (bandStraighten.continuous.comp
    (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp (bandStraighten.symm.continuous.comp
    (continuous_const.prodMk continuous_id))

/-- The height-preserving band chart identifies any punctured slice with the zero slice. -/
def bandSliceToZero (h : Height) : Slice h ≃ₜ ZeroSlice :=
  (bandSliceHomeo h).subtype fun w ↦ not_congr (bandStraighten_strandSlice h w).symm

/-- Both cutoff inclusions use these same original zero-slice coordinates. -/
def overlapProjectionZero : C(crossingOverlap,ZeroSlice) where
  toFun x := ⟨(bandStraighten (overlapHeight x,x.val.val.1)).2,by
    intro he
    have h := (bandStraighten_strandSlice (overlapHeight x) x.val.val.1).1 he
    obtain ⟨z,hz⟩ := h
    exact x.val.property (Or.inl ⟨z,hz⟩)⟩
  continuous_toFun := by
    have hx : Continuous (fun x : crossingOverlap ↦ x.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hh : Continuous overlapHeight := (continuous_snd.comp hx).subtype_mk _
    exact (continuous_snd.comp (bandStraighten.continuous.comp
      (hh.prodMk (continuous_fst.comp hx)))).subtype_mk _

private theorem cutoffHeight_property (b : Bool) : cutoff ≤ directed b (cutoffHeight b).val := by
  cases b <;> norm_num [cutoffHeight,directed]

/-- From the common zero plane, move to the actual cutoff and undo the turn at that height. -/
def zeroToRoundHalf (b : Bool) : C(ZeroSlice,roundHalf b) :=
  ((roundSliceLevel b (cutoffHeight b) (cutoffHeight_property b)).comp
    (slicePlanarAuto (cutoffHeight b)).toContinuousMap).comp
      (bandSliceToZero (cutoffHeight b)).symm.toContinuousMap

private theorem cutoffOverlap_eq (b : Bool) (x : crossingOverlap) :
    cutoffOverlap b x = nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_property b)
      ((bandSliceToZero (cutoffHeight b)).symm (overlapProjectionZero x)) := by
  exact Subtype.ext (Subtype.ext (cutoffOverlap_coordinates b x))

/-- The original overlap in the round half factors through the shared zero slice. -/
theorem cutoffOverlap_eq_zero (b : Bool) :
    (heightHalfRound b).toContinuousMap.comp (cutoffOverlap b) =
      (zeroToRoundHalf b).comp overlapProjectionZero := by
  apply ContinuousMap.ext
  intro x
  change heightHalfRound b (cutoffOverlap b x) =
    roundSliceLevel b (cutoffHeight b) (cutoffHeight_property b)
      (slicePlanarAuto (cutoffHeight b)
        ((bandSliceToZero (cutoffHeight b)).symm (overlapProjectionZero x)))
  rw [cutoffOverlap_eq,heightHalfRound_nativeSliceInclusion]

/-- The factorization into the actual crossing region through the common plane. -/
def zeroOverlapIntoSide (b : Bool) : C(crossingOverlap,coverSide b) :=
  (heightHalfEquiv b).toFun.comp ((heightHalfRound b).symm.toContinuousMap.comp
    ((zeroToRoundHalf b).comp overlapProjectionZero))

theorem zeroOverlapIntoSide_eq (b : Bool) :
    zeroOverlapIntoSide b = (heightHalfEquiv b).toFun.comp (cutoffOverlap b) := by
  apply ContinuousMap.ext
  intro x
  have he := ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) x
  have h : cutoffOverlap b x = (heightHalfRound b).symm
      (((zeroToRoundHalf b).comp overlapProjectionZero) x) :=
    ((heightHalfRound b).symm_apply_apply (cutoffOverlap b x)).symm.trans
      (congrArg (heightHalfRound b).symm he)
  exact congrArg (heightHalfEquiv b).toFun h.symm

private theorem map_eq_mapOfEq {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A,B)} (h : f = g) (x : A) (z : FundamentalGroup A x) :
    FundamentalGroup.map g x z =
      FundamentalGroup.mapOfEq f (ContinuousMap.congr_fun h x) z := by
  subst g
  rw [FundamentalGroup.mapOfEq_rfl]

/-- The actual marking trace followed by the common-plane factorization on fundamental groups. -/
theorem overlapIntoSide_pi1_zero (b : Bool) (x : crossingOverlap)
    (g : FundamentalGroup crossingOverlap x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutoffMarkTrace b x)
      (FundamentalGroup.map (overlapIntoSide b) x g) =
      FundamentalGroup.mapOfEq (zeroOverlapIntoSide b)
        (ContinuousMap.congr_fun (zeroOverlapIntoSide_eq b) x) g :=
  (overlapIntoSide_pi1 b x g).trans (map_eq_mapOfEq (zeroOverlapIntoSide_eq b) x g)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
