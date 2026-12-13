import ExoticS4.Paper.Manifold.SatelliteInnerEdgeStrips
import ExoticS4.Paper.Manifold.SatelliteSmoothHalfAnnulus

/-!
# The smoothed half-annulus at the inner satellite edges

Near a puncture, the smoothed radial coordinate is exactly one eighth of the
distance in the interval parameter. This identifies the new end-pants
parametrization with the intrinsic smooth strip through that inner circle and
across to the puncture wall (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

open AnnulusEndpoint EndPantsAnnuli SmoothRadialModel

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance smoothRadialInnerEdgeBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

/-- Smoothness for the compact bar atlas (X, lines 861–867). -/
local instance smoothRadialInnerEdgeBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

/-- The induced intrinsic boundary manifold (X, lines 861–867). -/
local instance smoothRadialInnerEdgeBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev StripModel := (𝓡 1).prod 𝓘(ℝ)

/-- The smoothed half annulus on the actual intrinsic end face, including its
two boundary circles (X, lines 652–656 and 864–883). -/
def smoothEndAnnulus (p : ℕ) (hp : Odd p) (b u : Bool) :
    C(Circle × I, ↥((𝓡∂ 3).boundary (Bar p hp))) :=
  ⟨fun q ↦ ⟨fromPants p hp ((smoothHalfAnnulus b q).val, endpointHeight u),
      (fromPants_boundary_iff p hp _).mpr (by
        cases u
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))⟩,
    ((fromPants p hp).hom.continuous.comp
      ((continuous_subtypeVal.comp (smoothHalfAnnulus b).continuous).prodMk
        continuous_const)).subtype_mk _⟩

/-- The placed half annulus has its original pants coordinate and selected
endpoint height (X, lines 652–656 and 864–883). -/
theorem smoothEndAnnulus_apply_coe (p : ℕ) (hp : Odd p) (b u : Bool) (q : Circle × I) :
    (smoothEndAnnulus p hp b u q).val =
      fromPants p hp ((smoothHalfAnnulus b q).val, endpointHeight u) := rfl

/-- In the inner third of the new half annulus, the actual intrinsic strip
coordinates retain the angle and give signed depth `-t/8`
(X, lines 652–656 and 864–883). -/
theorem smoothEndAnnulus_eq_innerEdgeStrip (p : ℕ) (hp : Odd p) (b u : Bool)
    (w : Circle) (t : I) (ht : (t : ℝ) ≤ 1 / 3) :
    smoothEndAnnulus p hp b u (w, t) =
      innerEdgeStrip p hp b u
        (w, ⟨-(t : ℝ) / 8, by constructor <;> linarith [t.property.1]⟩) := by
  let d : innerEdgeDepths := ⟨-(t : ℝ) / 8, by constructor <;> linarith [t.property.1]⟩
  obtain ⟨a, ha, hr, hh⟩ := innerEdgeStrip_native p hp b u (w, d)
  have hc : center b = InnerCorner.holeCenter b := by cases b <;> rfl
  have he : RadialCollar.profile cutoff b w t.val = 1 / 4 + t.val / 8 :=
    RadialCollar.profile_eqOn_of_chi_zero (S := Iic (1 / 3 : ℝ))
      (fun _ hs ↦ cutoff_eq_zero hs) b w ht
  have hd : (d : ℝ) ≤ 0 := by
    change -(t : ℝ) / 8 ≤ 0
    linarith [t.property.1]
  apply Subtype.ext
  change fromPants p hp ((smoothHalfAnnulus b (w, t)).val, endpointHeight u) =
    (innerEdgeStrip p hp b u (w, d)).val
  rw [ha]
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (smoothHalfAnnulus b (w, t)).val.val = (a.1 : ℂ)
    rw [smoothHalfAnnulus_apply_coe, he, hr, max_eq_left (neg_nonneg.mpr hd)]
    simp [ray, hc, d]
    ring
  · change (endpointHeight u : ℝ) = (a.2 : ℝ)
    rw [hh, max_eq_right hd]
    cases u <;> simp [endpointHeight]

/-- In the open part of the linear inner band, the same point belongs to the
native end face with the original planar value (X, lines 652–656 and 864–883). -/
theorem smoothEndAnnulus_endFace (p : ℕ) (hp : Odd p) (b u : Bool)
    (w : Circle) (t : I) (ht₀ : 0 < (t : ℝ)) (ht : (t : ℝ) ≤ 1 / 3) :
    ∃ z : endFace, smoothEndAnnulus p hp b u (w, t) = endFaceMap p hp u z ∧
      z.val = (smoothHalfAnnulus b (w, t)).val.val := by
  let d : innerEdgeDepths := ⟨-(t : ℝ) / 8, by constructor <;> linarith⟩
  have hd : (d : ℝ) < 0 := by change -(t : ℝ) / 8 < 0; linarith
  obtain ⟨z, hz, _⟩ := innerEdgeStrip_endFace p hp b u (w, d) hd
  have hm := (smoothEndAnnulus_eq_innerEdgeStrip p hp b u w t ht).trans hz
  refine ⟨z, hm, ?_⟩
  have h := (fromPants_closed p hp).injective (congrArg Subtype.val hm)
  exact congrArg (fun q : Pants × I ↦ (q.1 : ℂ)) h.symm

/-- At parameter zero the smoothed parametrization gives the native inner
circle with its original meridian angle (X, lines 652–656 and 864–883). -/
theorem smoothEndAnnulus_innerCuff (p : ℕ) (hp : Odd p) (b u : Bool) (w : Circle) :
    (smoothEndAnnulus p hp b u (w, 0)).val =
      fromPants p hp (InnerCorner.cuff b w, endpointHeight u) := by
  rw [smoothEndAnnulus_eq_innerEdgeStrip p hp b u w 0 (by norm_num)]
  let d : innerEdgeDepths := ⟨0, by constructor <;> norm_num⟩
  have hd : (⟨-((0 : I) : ℝ) / 8, by constructor <;> norm_num⟩ : innerEdgeDepths) = d :=
    Subtype.ext (by change -(0 : ℝ) / 8 = 0; simp)
  rw [hd]
  exact innerEdgeStrip_zero p hp b u w

/-- Open interval of a signed annulus parameter through the inner circle.
Positive parameter leads into the end pants, and negative parameter leads
onto the puncture wall (X, lines 652–656 and 864–883). -/
def innerAnnulusParameters : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

private def innerAnnulusDepth :
    innerAnnulusParameters ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ innerEdgeDepths where
  toFun t := ⟨-t.val / 8, by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun d := ⟨-8 * d.val, by constructor <;> linarith [d.property.1, d.property.2]⟩
  left_inv t := Subtype.ext (by change -8 * (-t.val / 8) = t.val; ring)
  right_inv d := Subtype.ext (by change -(-8 * d.val) / 8 = d.val; ring)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff innerEdgeDepths _).mp
    (contMDiff_subtypeVal.neg.div_const _)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff innerAnnulusParameters _).mp
    (contMDiff_const.mul contMDiff_subtypeVal)

/-- The signed annulus parameter and original meridian angle give smooth
coordinates across the entire intrinsic inner-edge strip
(X, lines 652–656 and 864–883). -/
def smoothInnerAnnulusDiffeomorph (p : ℕ) (hp : Odd p) (b u : Bool) :
    (Circle × innerAnnulusParameters) ≃ₘ⟮StripModel, 𝓡 2⟯ innerEdgeRegion p hp b u :=
  ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr innerAnnulusDepth).trans
    (innerEdgeDiffeomorph p hp b u)

/-- In the end-pants band this smooth chart is exactly the parametrization by
the new half annulus (X, lines 652–656 and 864–883). -/
theorem smoothInnerAnnulusDiffeomorph_endFace (p : ℕ) (hp : Odd p) (b u : Bool)
    (w : Circle) (t : I) (ht : (t : ℝ) ≤ 1 / 3) :
    (smoothInnerAnnulusDiffeomorph p hp b u
      (w, ⟨t.val, by constructor <;> linarith [t.property.1]⟩)).val =
        smoothEndAnnulus p hp b u (w, t) :=
  (smoothEndAnnulus_eq_innerEdgeStrip p hp b u w t ht).symm

/-- In the wall half this same smooth chart keeps the original angle and moves
inward by the physical depth `-s/8` from the chosen end
(X, lines 652–656 and 864–883). -/
theorem smoothInnerAnnulusDiffeomorph_wall (p : ℕ) (hp : Odd p) (b u : Bool)
    (w : Circle) (s : innerAnnulusParameters) (hs : s.val ≤ 0) :
    (smoothInnerAnnulusDiffeomorph p hp b u (w, s)).val.val =
      fromPants p hp (InnerCorner.cuff b w,
        ⟨if u then 1 - (-s.val / 8) else -s.val / 8,
          by split <;> constructor <;> linarith [s.property.1]⟩) :=
  innerEdgeStrip_wall p hp b u (w, innerAnnulusDepth s) (by
    change 0 ≤ -s.val / 8
    linarith)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
