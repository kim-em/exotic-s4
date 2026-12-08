import ExoticS4.Paper.Manifold.SatelliteInnerTransition

/-!
# Smooth annulus charts on the native satellite pants bank

The two endpoint charts and the open signed annulus chart read the same physical
normal and longitude. On the regular native pants bank these coordinates are the
outer radial coordinate and the original interval height.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint

/-- All three annulus charts use the genuine one-dimensional half-space. The
interior strip takes values in its open positive part. -/
private def positiveChart : OpenPartialHomeomorph (Circle × ℝ × ℝ) CornerSpace where
  toFun x := ((x.1,x.2.1),EuclideanHalfSpace.normalRay x.2.2)
  invFun y := (y.1.1,y.1.2,y.2.val 0)
  source := {x | 0 < x.2.2}
  target := {y | 0 < y.2.val 0}
  map_source' x hx := by change 0 < (EuclideanHalfSpace.normalRay x.2.2).val 0; rwa [EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (le_of_lt hx)]
  map_target' _ h := h
  left_inv' x hx := Prod.ext rfl (Prod.ext rfl (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (le_of_lt hx)))
  right_inv' y _ := Prod.ext rfl (EuclideanHalfSpace.normalRay_normalCoord y.2)
  open_source := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  open_target := isOpen_lt continuous_const (EuclideanHalfSpace.contMDiff_val_zero (k := ∞) |>.continuous.comp continuous_snd)
  continuousOn_toFun := ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (EuclideanHalfSpace.continuous_normalRay.comp (continuous_snd.comp continuous_snd))).continuousOn
  continuousOn_invFun := ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk
    (EuclideanHalfSpace.contMDiff_val_zero (k := ∞) |>.continuous.comp continuous_snd))).continuousOn

/-- The middle chart (`none`) or either endpoint chart, with the original cuff
angle, in a common smooth half-space product. -/
def typedChart (p : ℕ) (hp : Odd p) : Option Bool → OpenPartialHomeomorph (Bar p hp) CornerSpace
  | none => (interiorChart p hp).trans positiveChart
  | some u => (chart p hp u).trans smoothCornerCoordinates.toOpenPartialHomeomorph

theorem typedChart_middle_source (p : ℕ) (hp : Odd p) :
    (typedChart p hp none).source = (interiorChart p hp).source := by
  ext x
  refine ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_⟩⟩
  have ht := (interiorChart p hp).map_source h
  rw [interiorChart_target] at ht
  exact ht.2.1

theorem typedChart_endpoint_source (p : ℕ) (hp : Odd p) (u : Bool) :
    (typedChart p hp (some u)).source = (chart p hp u).source := by
  ext x
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,mem_univ _⟩⟩

/-- The transverse-plane homeomorphism associated to the chosen annulus chart. -/
def rounding : Option Bool → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  | none => Homeomorph.refl _
  | some u => plane u

/-- Tangential and nonnegative normal coordinates of a corner, read in the ambient plane. -/
def planePosition (y : CornerSpace) : ℝ × ℝ := (y.1.2,y.2.val 0)

theorem planePosition_smooth : ContMDiff CornerModel 𝓘(ℝ,ℝ × ℝ) ∞ planePosition :=
  (contMDiff_snd.comp contMDiff_fst).prodMk_space (EuclideanHalfSpace.contMDiff_val_zero.comp contMDiff_snd)

/-- A point in any of the three named chart sources is represented in the physical
closed annulus block with the given meridian, signed normal and longitude height. -/
theorem typedChart_representation (p : ℕ) (hp : Odd p) (i : Option Bool) (y : Bar p hp)
    (hy : y ∈ (typedChart p hp i).source) : ∃ b : Block, toBar p hp b = y ∧
      (typedChart p hp i y).1.1 = angle b ∧
      planePosition (typedChart p hp i y) = rounding i (normal b,height b) := by
  cases i with
  | none =>
    have h := (interiorChart p hp).map_source hy.1
    rw [interiorChart_target] at h
    obtain ⟨b,hb⟩ := interiorRegion_subset_range h
    have hread := interiorChart_toBar p hp b (hb.symm ▸ h)
    refine ⟨b,(interiorChart p hp).injOn hread.1 hy.1 (hread.2.trans hb),?_,?_⟩
    · exact congrArg Prod.fst hb.symm
    · refine Prod.ext ?_ ?_
      · exact congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.1) hb.symm
      exact (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg h.2.1.le).trans (congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.2) hb.symm)
  | some u =>
    obtain ⟨b,rfl⟩ := patch_subset_range p hp (show y ∈ patch p hp from hy.1.1)
    have h := chart_coordinates p hp u b hy.1
    refine ⟨b,rfl,congrArg Prod.fst h,?_⟩
    apply Prod.ext
    · exact congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.1) h
    · exact (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg ((chart p hp u (toBar p hp b)).2.2.property)).trans (congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.2) h)

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.diagonal
  ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.reflect
  ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.plane_nonneg
  from ExoticS4.Paper.Manifold.SatelliteAnnulusEndpoint

/-- The transverse location of an outer cuff corner. -/
def cornerPoint (u : Bool) : ℝ × ℝ := (0,endpointHeight u)

/-- Smoothness of either endpoint rounding off its own physical corner. -/
theorem plane_smooth_away (u : Bool) : ContDiffOn ℝ ∞ (plane u) ({cornerPoint u} : Set (ℝ × ℝ))ᶜ := by
  have hd : ContDiff ℝ ∞ (ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.diagonal u) := by
    cases u <;> change ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (_, _)) <;>
      simp only [ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.reflect,
        Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  refine AnnulusCorner.chart_smooth_off_corner.1.comp hd.contDiffOn fun z hz he ↦ ?_
  apply hz
  have h₁ := congrArg Prod.fst (show ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.diagonal u z = (0,0) from he)
  have h₂ := congrArg Prod.snd (show ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.diagonal u z = (0,0) from he)
  change z.1 - ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.reflect u z.2 = 0 at h₁
  change z.1 + ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.reflect u z.2 = 0 at h₂
  apply Prod.ext
  · change z.1 = 0
    linarith
  · cases u <;> simp [ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.reflect] at h₁ h₂ <;>
      norm_num [cornerPoint,endpointHeight] <;> linarith

theorem plane_cornerPoint (u : Bool) : plane u (cornerPoint u) = (0,0) := by
  cases u <;> apply Prod.ext <;>
    norm_num [plane,cornerPoint,endpointHeight,AnnulusCorner.chart,AnnulusCorner.flat,
      ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.diagonal,
      ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.reflect]

/-- The nonzero-plane test for the inverse of an endpoint rounding. -/
theorem inverse_smooth (i : Option Bool) :
    ContDiffOn ℝ ∞ (rounding i).symm ({(0,0)} : Set (ℝ × ℝ))ᶜ := by
  cases i with
  | none => exact contDiff_id.contDiffOn
  | some u => exact (plane_smooth_on_open_strip u).2

end ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularPants

open AnnulusEndpoint

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.plane_nonneg
  from ExoticS4.Paper.Manifold.SatelliteAnnulusEndpoint

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.bank_nonempty
  ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.theta
  ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.theta_smooth
  ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.theta_coe
  ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.offset
  from ExoticS4.Paper.Manifold.SatelliteInnerTransition

/-- The actual overlap of the regular pants bank with any of the three outer annulus charts. -/
def outerChange (p : ℕ) (hp : Odd p) (i : Option Bool) : OpenPartialHomeomorph Bank CornerSpace :=
  have : Nonempty Bank := ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.bank_nonempty
  ((toBar_isOpenEmbedding p hp).toOpenPartialHomeomorph _).trans (typedChart p hp i)

private def outerAngle (x : Bank) : Circle := ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.theta false x

private theorem outerAngle_smooth : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ outerAngle :=
  ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.theta_smooth false

private theorem outerAngle_coe (x : Bank) : (outerAngle x : ℂ) = ‖(position x).1‖⁻¹ • (position x).1 := by
  simpa only [outerAngle,ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.offset,InnerCorner.holeCenter,
    Bool.false_eq_true,ite_false,sub_zero] using ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner.theta_coe false x

private def signedPosition (x : Bank) : ℝ × ℝ := (‖(position x).1‖ - 2,(position x).2)

private theorem norm_pos (x : Bank) : 0 < ‖(position x).1‖ := by
  have h : 1/4 ≤ ‖(position x).1‖ := (nativeHomeomorph x).val.1.property.1
  linarith

private theorem signed_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ × ℝ) ∞ signedPosition := by
  have h : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ (fun x : Bank ↦ ‖(position x).1‖) := fun x ↦
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (norm_pos x).ne')).contMDiffAt.comp x ((contMDiff_fst.comp position_smooth) x)
  exact (h.sub contMDiff_const).prodMk_space (contMDiff_snd.comp position_smooth)

private theorem signed_neg (x : Bank) : (signedPosition x).1 < 0 :=
  sub_neg.mpr ((mem_nativeOpen_iff _).mp (nativeHomeomorph x).property).1

private def outside (i : Option Bool) (x : Bank) : CornerSpace :=
  let v := rounding i (signedPosition x)
  ((outerAngle x,v.1),EuclideanHalfSpace.normalRay v.2)

private theorem rounding_bank_nonneg (i : Option Bool) (x : Bank) : 0 ≤ (rounding i (signedPosition x)).2 := by
  let t := (nativeHomeomorph x).val.2
  cases i with
  | none => exact t.property.1
  | some u =>
    apply (ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint.plane_nonneg u _).mpr
    right
    cases u
    · exact t.property.1
    · exact sub_nonneg.mpr t.property.2

private theorem outside_smooth (i : Option Bool) : ContMDiff (𝓡∂ 3) CornerModel ∞ (outside i) := by
  have hr : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ × ℝ) ∞ ((rounding i) ∘ signedPosition) := by
    cases i with
    | none => exact signed_smooth
    | some u =>
      apply (plane_smooth_away u).contMDiffOn.comp_contMDiff signed_smooth
      exact fun x he ↦ (signed_neg x).ne (congrArg Prod.fst he)
  exact (outerAngle_smooth.prodMk (contDiff_fst.contMDiff.comp hr)).prodMk
    ((contDiff_snd.contMDiff.comp hr).normalRay (rounding_bank_nonneg i))

private theorem outerChange_apply (p : ℕ) (hp : Odd p) (i : Option Bool) (x : Bank)
    (hx : x ∈ (outerChange p hp i).source) : outerChange p hp i x = outside i x := by
  obtain ⟨b,hb,hθ,hz⟩ := typedChart_representation p hp i _ hx.2
  have h := (toBar_mem_pants_iff p hp b).mp (hb.symm ▸ mem_range_self ((nativeHomeomorph x).val))
  have hP := (fromPants_closed p hp).injective ((toBar_pants p hp b h.1 h.2).symm.trans hb)
  have he : (position x).1 = (2+normal b) • (angle b : ℂ) := by
    rw [Complex.real_smul,← pantsPoint_eq_of_nonpos b h.1]
    exact (congrArg (fun q : Pants × I ↦ (q.1:ℂ)) hP).symm
  have hr : 0 < 2+normal b := by
    have hh := b.val.2.1.property.1
    change -(1/4) ≤ normal b at hh
    linarith
  have hn : ‖(position x).1‖ = 2+normal b := by
    rw [he,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  have hang : outerAngle x = angle b := Subtype.ext (by
    rw [outerAngle_coe,hn,he,smul_smul,inv_mul_cancel₀ hr.ne',one_smul])
  have hs : signedPosition x = (normal b,height b) := by
    refine Prod.ext ?_ ?_
    · change ‖(position x).1‖-2 = _
      rw [hn]; ring
    · exact (congrArg (fun q : Pants × I ↦ (q.2:ℝ)) hP).symm
  rw [← hs] at hz
  refine Prod.ext (Prod.ext (hθ.trans hang.symm) (congrArg Prod.fst hz)) ?_
  rw [← EuclideanHalfSpace.normalRay_normalCoord ((outerChange p hp i x).2)]
  exact congrArg EuclideanHalfSpace.normalRay (congrArg Prod.snd hz)

theorem outerChange_smooth (p : ℕ) (hp : Odd p) (i : Option Bool) :
    ContMDiffOn (𝓡∂ 3) CornerModel ∞ (outerChange p hp i) (outerChange p hp i).source :=
  (outside_smooth i).contMDiffOn.congr fun x hx ↦ outerChange_apply p hp i x hx

private theorem planePosition_outside (i : Option Bool) (x : Bank) :
    planePosition (outside i x) = rounding i (signedPosition x) :=
  Prod.ext rfl (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (rounding_bank_nonneg i x))

private def restore (i : Option Bool) (y : CornerSpace) : ℂ × ℝ :=
  let v := (rounding i).symm (planePosition y)
  ((2+v.1) • (y.1.1 : ℂ),v.2)

private theorem restore_outside (i : Option Bool) (x : Bank) : restore i (outside i x) = position x := by
  simp only [restore,planePosition_outside,Homeomorph.symm_apply_apply]
  refine Prod.ext ?_ rfl
  change (2+(‖(position x).1‖-2)) • (outerAngle x : ℂ) = _
  rw [add_sub_cancel,outerAngle_coe,smul_smul,mul_inv_cancel₀ (norm_pos x).ne',one_smul]

private theorem outside_symm_eq (p : ℕ) (hp : Odd p) (i : Option Bool) (y : CornerSpace)
    (hy : y ∈ (outerChange p hp i).target) : outside i ((outerChange p hp i).symm y) = y :=
  (outerChange_apply p hp i _ ((outerChange p hp i).map_target hy)).symm.trans ((outerChange p hp i).right_inv hy)

/-- On the reverse chart overlap, polar radius is two plus the signed normal,
and the longitude height is the original interval coordinate. -/
theorem outerChange_symm_position (p : ℕ) (hp : Odd p) (i : Option Bool) (y : CornerSpace)
    (hy : y ∈ (outerChange p hp i).target) : position ((outerChange p hp i).symm y) =
      let v := (rounding i).symm (planePosition y)
      ((2+v.1) • (y.1.1 : ℂ),v.2) := by
  exact (restore_outside i _).symm.trans (congrArg (restore i) (outside_symm_eq p hp i y hy))

private theorem target_avoids (p : ℕ) (hp : Odd p) (i : Option Bool) :
    MapsTo planePosition (outerChange p hp i).target ({(0,0)} : Set (ℝ × ℝ))ᶜ := by
  intro y hy
  rw [← outside_symm_eq p hp i y hy,planePosition_outside]
  cases i with
  | none => exact fun h ↦ (signed_neg _).ne (congrArg Prod.fst h)
  | some u =>
    exact fun h ↦ (signed_neg _).ne (congrArg Prod.fst ((plane u).injective (h.trans (plane_cornerPoint u).symm)))

theorem outerChange_symm_smooth (p : ℕ) (hp : Odd p) (i : Option Bool) :
    ContMDiffOn CornerModel (𝓡∂ 3) ∞ (outerChange p hp i).symm (outerChange p hp i).target := by
  let S := (outerChange p hp i).target
  let v := (rounding i).symm ∘ planePosition
  have hv : ContMDiffOn CornerModel 𝓘(ℝ,ℝ × ℝ) ∞ v S :=
    (inverse_smooth i).contMDiffOn.comp planePosition_smooth.contMDiffOn (target_avoids p hp i)
  have h₁ := contDiff_fst.contMDiff.comp_contMDiffOn hv
  have h₂ := contDiff_snd.contMDiff.comp_contMDiffOn hv
  have hang : ContMDiff CornerModel 𝓘(ℝ,ℂ) ∞ (fun w : CornerSpace ↦ (w.1.1 : ℂ)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have hs : ContMDiffOn CornerModel RegularPants.ambientModel ∞ (restore i) S :=
    ((contMDiffOn_const.add h₁).smul hang.contMDiffOn).prodMk h₂
  have he : ContMDiffOn CornerModel RegularPants.ambientModel ∞ (position ∘ (outerChange p hp i).symm) S :=
    hs.congr fun y hy ↦ outerChange_symm_position p hp i y hy
  exact fun y hy ↦ contMDiffWithinAt_position_comp_iff.mp (he y hy)

/-- The three actual smooth chart comparisons with the regular native pants bank,
including the portions of the end faces beside the contact annulus. -/
def outerPartialDiffeomorph (p : ℕ) (hp : Odd p) (i : Option Bool) :
    PartialDiffeomorph (𝓡∂ 3) CornerModel Bank CornerSpace ∞ where
  toPartialEquiv := (outerChange p hp i).toPartialEquiv
  open_source := (outerChange p hp i).open_source
  open_target := (outerChange p hp i).open_target
  contMDiffOn_toFun := outerChange_smooth p hp i
  contMDiffOn_invFun := outerChange_symm_smooth p hp i

end ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularPants
