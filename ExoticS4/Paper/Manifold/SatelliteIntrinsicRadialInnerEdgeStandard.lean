import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialReparametrization
import ExoticS4.Paper.Manifold.SatelliteSmoothRadialInnerEdge

/-!
# Signed inner-edge coordinates of the radial standard comparison

The opened square uses equal parameter speeds on its two edges at an inner
corner. The radial reparametrization has physical speed one eighth on the
end pants, and the original physical height has speed one on the puncture
wall. Given a marked boundary homeomorphism satisfying the radial comparison
formula on each pair of pants, the local comparison identifies the signed
intrinsic depth at the inner edge (Paper X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking
open AnnulusEndpoint BarAtlas SmoothRadialModel

/-- The signed intrinsic depth in the unmodified standard square coordinate
near an inner edge. Positive square coordinate enters the end pants
(Paper X, lines 652–656 and 864–883). -/
def radialStandardInnerDepth (x : ℝ) : ℝ := if 0 ≤ x then -x / 8 else -x

/-- The sector of the opened square containing the inner edge at the chosen end
(Paper X, lines 652–656 and 864–883). -/
def radialStandardInnerLevel (u : Bool) (x : innerEdgeDepths) : Height :=
  ⟨if u then 3 / 2 - x.val else x.val - 3 / 2, by
    cases u <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith [x.property.1, x.property.2]⟩

/-- The meridian and the signed opened-square coordinate on the chosen strip
of the cut pair of pants (Paper X, lines 864–883). -/
private def innerStripParam (b u : Bool) (w : Circle) (x : innerEdgeDepths) : stripSide b :=
  ⟨(w, radialStandardInnerLevel u x), by
    rintro ⟨_, h⟩
    have hh := abs_le.mp h
    cases u <;> simp [radialStandardInnerLevel] at hh <;>
      linarith [x.property.1, x.property.2, hh.1, hh.2]⟩

private def squareRadius (x : innerEdgeDepths) : I :=
  ⟨max x.val 0, le_max_right _ _, max_le (by linarith [x.property.2]) zero_le_one⟩

private def squareHeight (u : Bool) (x : innerEdgeDepths) : I :=
  ⟨if u then 1 - max (-x.val) 0 else max (-x.val) 0, by
    have hm : 0 ≤ max (-x.val) 0 := le_max_right _ _
    have hl : max (-x.val) 0 ≤ 1 := max_le (by linarith [x.property.1]) zero_le_one
    cases u
    · exact ⟨hm, hl⟩
    · change 0 ≤ 1 - max (-x.val) 0 ∧ 1 - max (-x.val) 0 ≤ 1
      constructor <;> linarith⟩

open private trace trace_on_end from ExoticS4.Paper.Manifold.SatelliteCutPantsStrips

private theorem rim_innerLevel (u : Bool) (x : innerEdgeDepths) :
    (openRimParam (radialStandardInnerLevel u x)).val = (squareRadius x, squareHeight u x) := by
  by_cases hx : 0 ≤ x.val
  · have hh := trace_on_end u x.val ⟨hx, by linarith [x.property.2]⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (trace (radialStandardInnerLevel u x).val).1 = max x.val 0
      rw [max_eq_left hx]
      exact congrArg Prod.fst hh
    · change (trace (radialStandardInnerLevel u x).val).2 =
        if u then 1 - max (-x.val) 0 else max (-x.val) 0
      rw [max_eq_right (neg_nonpos.mpr hx)]
      cases u <;> simpa [radialStandardInnerLevel] using congrArg Prod.snd hh
  · have hw (u : Bool) : squareRadius x = 0 := Subtype.ext (max_eq_right (le_of_not_ge hx))
    cases u
    · have h := openRimParam_lower (radialStandardInnerLevel false x) (by
        change x.val - 3 / 2 ≤ -(3 / 2)
        linarith [le_of_not_ge hx])
      refine Prod.ext (h.1.trans (hw false).symm) (Subtype.ext (h.2.trans ?_))
      change -3 / 2 - (x.val - 3 / 2) = max (-x.val) 0
      rw [max_eq_left (by linarith [le_of_not_ge hx])]
      ring
    · have h := openRimParam_upper (radialStandardInnerLevel true x) (by
        change 3 / 2 ≤ 3 / 2 - x.val
        linarith [le_of_not_ge hx])
      refine Prod.ext (h.1.trans (hw true).symm) (Subtype.ext (h.2.trans ?_))
      change 5 / 2 - (3 / 2 - x.val) = 1 - max (-x.val) 0
      rw [max_eq_left (by linarith [le_of_not_ge hx])]
      ring

private theorem squareRadius_small (x : innerEdgeDepths) : (squareRadius x : ℝ) ≤ 1 / 3 :=
  max_le (by linarith [x.property.2]) (by norm_num)

/-- The intrinsic strip parameter corresponding to the signed square coordinate
(Paper X, lines 652–656 and 864–883). -/
def radialStandardInnerDepthParam (x : innerEdgeDepths) : innerEdgeDepths :=
  ⟨radialStandardInnerDepth x.val, by
    unfold radialStandardInnerDepth
    split <;> constructor <;> linarith [x.property.1, x.property.2]⟩

private def roundedInnerEdgePoint (p : ℕ) (hp : Odd p) (n : ℤ)
    (s : I) (b u : Bool) (w : Circle) (x : innerEdgeDepths) : boundaryFaces p hp :=
  physicalAmbient p hp n s (stripHomeomorph p hp n b (innerStripParam b u w x)).val

private theorem roundedInnerEdgePoint_mem (p : ℕ) (hp : Odd p) (n : ℤ)
    (s : I) (b u : Bool) (e : ℂ ≃ₘ[ℝ] ℂ) (w : Circle) (x : innerEdgeDepths) :
    roundedInnerEdgePoint p hp n s b u w x ∈ (normalizedChart p hp n s b e).source := by
  rw [normalizedChart_source]
  exact (roundCutSide p hp n s b (stripHomeomorph p hp n b (innerStripParam b u w x))).property

/-- Given a planar diffeomorphism fixing zero and one, the normalized pants
point for the opened-square coordinate near the inner edge
(Paper X, lines 652–656 and 864–883). -/
def radialStandardInnerPantsPoint (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (b u : Bool) (e : ℂ ≃ₘ[ℝ] ℂ) (e₀ : e 0 = 0) (e₁ : e 1 = 1)
    (w : Circle) (x : innerEdgeDepths) : planarPants :=
  ⟨normalizedChart p hp n s b e (roundedInnerEdgePoint p hp n s b u w x), by
    change _ ∈ PantsShear.pants
    rw [← normalizedChart_target p hp n s b e e₀ e₁]
    exact (normalizedChart p hp n s b e).map_source
      (roundedInnerEdgePoint_mem p hp n s b u e w x)⟩

set_option maxRecDepth 4096 in
/-- Given a planar diffeomorphism fixing zero and one, the normalized pants
point near the inner edge is its image of the opened square's Möbius
coordinate (Paper X, lines 652–656 and 864–883). -/
theorem radialStandardInnerPantsPoint_coe (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (b u : Bool) (e : ℂ ≃ₘ[ℝ] ℂ) (e₀ : e 0 = 0) (e₁ : e 1 = 1)
    (w : Circle) (x : innerEdgeDepths) :
    (radialStandardInnerPantsPoint p hp n s b u e e₀ e₁ w x).val =
      e ((1 - (endRadius (radialStandardInnerLevel u x) : ℂ) * (markedAngle b w : ℂ))⁻¹) := by
  let v := innerStripParam b u w x
  let y := stripHomeomorph p hp n b v
  change e (planarChart p hp n b
      ((physicalAmbient p hp n s).symm (physicalAmbient p hp n s y.val))) = _
  rw [Homeomorph.symm_apply_apply, planarChart_apply p hp n b y]
  apply congrArg e
  have hr : 0 < endRadius (radialStandardInnerLevel u x) := by
    exact div_pos (by linarith [(radialStandardInnerLevel u x).property.1])
      (by linarith [(radialStandardInnerLevel u x).property.2])
  have hn : ‖(endRadius (radialStandardInnerLevel u x) : ℂ) * (markedAngle b w : ℂ)‖ =
      endRadius (radialStandardInnerLevel u x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  let c : ℂ := (endRadius (radialStandardInnerLevel u x) : ℂ) * (markedAngle b w : ℂ)
  have hf : sectorCollapse c = c := by
    apply sectorCollapse_fixed_ends
    change ‖(endRadius (radialStandardInnerLevel u x) : ℂ) * (markedAngle b w : ℂ)‖ ≤ 1 / 2 ∨
      2 ≤ ‖(endRadius (radialStandardInnerLevel u x) : ℂ) * (markedAngle b w : ℂ)‖
    rw [hn]
    cases u
    · left
      change (2 + (x.val - 3 / 2)) / (2 - (x.val - 3 / 2)) ≤ 1 / 2
      rw [div_le_iff₀ (by linarith [x.property.2])]
      linarith [x.property.2]
    · right
      change 2 ≤ (2 + (3 / 2 - x.val)) / (2 - (3 / 2 - x.val))
      rw [le_div_iff₀ (by linarith [x.property.1])]
      linarith [x.property.2]
  have h := (inv_inv (planarEquiv p hp n b y).val).symm.trans
    (congrArg (·⁻¹) (planarEquiv_reciprocal p hp n b v))
  exact h.trans (congrArg (fun z : ℂ ↦ (1 - z)⁻¹) hf)

set_option maxRecDepth 4096 in
private theorem strip_rounded_physical (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (b u : Bool) (w : Circle) (x : innerEdgeDepths) :
    (radialPhysicalBoundary p hp n s (roundedInnerEdgePoint p hp n s b u w x)).val =
      physicalBar p hp (innerEdgeStrip p hp b u (w, radialStandardInnerDepthParam x)).val := by
  let P := placementHomeomorph p hp n
  let y := stripHomeomorph p hp n b (innerStripParam b u w x)
  let a := P.symm y.val
  let a' := radialProductBoundary a
  have ha : a.val = ((halfAnnulus b (w, squareRadius x)).val, squareHeight u x) := by
    have h := strip_coordinates p hp n b (innerStripParam b u w x)
    change a.val =
      ((halfAnnulus b (w, (openRimParam (radialStandardInnerLevel u x)).val.1)).val,
        (openRimParam (radialStandardInnerLevel u x)).val.2) at h
    rwa [rim_innerLevel] at h
  have ha' : a'.val = ((smoothHalfAnnulus b (w, squareRadius x)).val, squareHeight u x) := by
    change (radialPants a.val.1, a.val.2) = _
    rw [ha, radialPants_half]
  have hsmall : ‖a'.val.1.val‖ ≤ 15 / 8 := by
    rw [ha', smoothHalfAnnulus_apply_coe, show
      RadialCollar.profile cutoff b w (squareRadius x : ℝ) = 1 / 4 + (squareRadius x : ℝ) / 8
      from RadialCollar.profile_eqOn_of_chi_zero (S := Iic (1 / 3 : ℝ))
        (fun _ hs ↦ cutoff_eq_zero hs) b w (squareRadius_small x)]
    unfold ray
    apply (norm_add_le _ _).trans
    have hn : 0 ≤ 1 / 4 + (squareRadius x : ℝ) / 8 := by linarith [(squareRadius x).property.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn, Circle.norm_coe, mul_one]
    cases b <;> norm_num [EndPantsAnnuli.center] <;> linarith [squareRadius_small x]
  have hkeep : a'.val ∈ retainedFaces := by
    rw [ha']
    by_cases hx : 0 ≤ x.val
    · have ht : squareHeight u x = endpointHeight u := by
        apply Subtype.ext
        cases u <;> simp [squareHeight, endpointHeight, max_eq_right (neg_nonpos.mpr hx)]
      rw [ht]
      cases u
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hz : squareRadius x = 0 := Subtype.ext (max_eq_right (le_of_not_ge hx))
      rw [hz, smoothHalfAnnulus_inner]
      have h := (halfAnnulus_on_inner b w 0).mpr rfl
      refine Or.inr (Or.inr ?_)
      cases b
      · exact Or.inl (by simpa [EndPantsAnnuli.center] using h)
      · exact Or.inr (by simpa [EndPantsAnnuli.center] using h)
  have hplaced : (P a').val = physicalBar p hp (fromPants p hp a'.val) := by
    let r : retainedFaces := ⟨a'.val, hkeep⟩
    change physicalBar p hp (boundarySurface p hp (boundaryTwist n a')) = _
    rw [show a' = ⟨r.val, Or.inl r.property⟩ from rfl, boundaryTwist_retained,
      boundarySurface_retained]
  have hpants : fromPants p hp a'.val =
      (innerEdgeStrip p hp b u (w, radialStandardInnerDepthParam x)).val := by
    rw [ha']
    by_cases hx : 0 ≤ x.val
    · have ht : squareHeight u x = endpointHeight u := by
        apply Subtype.ext
        cases u <;> simp [squareHeight, endpointHeight, max_eq_right (neg_nonpos.mpr hx)]
      rw [ht]
      have h := congrArg Subtype.val
        (smoothEndAnnulus_eq_innerEdgeStrip p hp b u w (squareRadius x) (squareRadius_small x))
      rw [smoothEndAnnulus_apply_coe] at h
      rw [h]
      apply congrArg (fun q ↦ (innerEdgeStrip p hp b u q).val)
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change -max x.val 0 / 8 = radialStandardInnerDepth x.val
      rw [max_eq_left hx, radialStandardInnerDepth, ite_eq_left hx]
    · have hx' : x.val ≤ 0 := le_of_not_ge hx
      have hr : squareRadius x = 0 := Subtype.ext (max_eq_right hx')
      have hd : (radialStandardInnerDepthParam x : ℝ) = -x.val := ite_eq_right hx
      rw [hr, smoothHalfAnnulus_inner, innerEdgeStrip_wall p hp b u _
        (show 0 ≤ (radialStandardInnerDepthParam x : ℝ) by rw [hd]; linarith [le_of_not_ge hx])]
      apply congrArg (fromPants p hp)
      apply Prod.ext
      · apply Subtype.ext
        rw [halfAnnulus_inner, InnerCorner.cuff_coe]
        cases b <;> simp [EndPantsAnnuli.center, InnerCorner.holeCenter] <;> ring
      · apply Subtype.ext
        have hx'' : 0 ≤ -x.val := neg_nonneg.mpr hx'
        cases u <;> simp only [squareHeight, Subtype.coe_mk, Bool.false_eq_true, ite_false,
          ite_true, max_eq_left hx'', hd]
  have h := radialPhysicalBoundary_placed p hp n s a
  have hy : P a = y.val := P.apply_symm_apply _
  rw [hy, physicalAmbient_fixed_inner p hp n s a' hsmall] at h
  exact (congrArg Subtype.val h).trans (hplaced.trans (congrArg (physicalBar p hp) hpants))

/-- Given planar diffeomorphisms fixing zero and one and a marked boundary
homeomorphism satisfying the radial comparison formula on each pair of pants,
the homeomorphism preserves the meridian and gives signed intrinsic depth
`-x / 8` on the end pants and `-x` on the puncture wall near the inner edge
(Paper X, lines 652–656 and 864–883). -/
theorem intrinsicRadialStandardBoundary_innerEdge (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
      (radialPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (b u : Bool) (w : Circle) (x : innerEdgeDepths) :
    H (pantsInclusion (if b then 1 else 0)
      (radialStandardInnerPantsPoint p hp n s b u (E b) (hE b).1 (hE b).2 w x)) =
        innerEdgeStrip p hp b u (w, radialStandardInnerDepthParam x) := by
  let i : Fin 2 := if b then 1 else 0
  have hi : decide (i = 1) = b := by cases b <;> rfl
  let z := radialStandardInnerPantsPoint p hp n s b u (E b) (hE b).1 (hE b).2 w x
  apply Subtype.ext
  apply (physicalBar p hp).injective
  rw [hH i z, hi]
  have hz : (normalizedChart p hp n s b (E b)).symm z.val =
      roundedInnerEdgePoint p hp n s b u w x :=
    (normalizedChart p hp n s b (E b)).left_inv
      (roundedInnerEdgePoint_mem p hp n s b u (E b) w x)
  rw [hz]
  exact strip_rounded_physical p hp n s b u w x

/-- The two sides of the opened square give different derivatives of physical
signed depth at the inner edge (Paper X, lines 652–656 and 864–883). -/
theorem radialStandardInnerDepth_not_differentiable :
    ¬ DifferentiableAt ℝ radialStandardInnerDepth 0 := by
  have hl : HasDerivWithinAt radialStandardInnerDepth (-1) (Iic 0) 0 := by
    apply ((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt).congr_of_mem
    · intro x hx
      rcases lt_or_eq_of_le (show x ≤ (0 : ℝ) from hx) with hx | rfl
      · exact ite_eq_right hx.not_ge
      · norm_num [radialStandardInnerDepth]
    · norm_num [radialStandardInnerDepth]
  have hr : HasDerivWithinAt radialStandardInnerDepth (-1 / 8) (Ici 0) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).neg.div_const 8
    apply h.hasDerivWithinAt.congr_of_mem
    · intro x hx
      exact ite_eq_left hx
    · norm_num [radialStandardInnerDepth]
  intro hd
  have h₀ := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hl
  have h₁ := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt hr
  linarith

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
