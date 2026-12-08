import ExoticS4.Paper.Manifold.SatelliteIntrinsicBoundary
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import Mathlib.Geometry.Manifold.ImmersionDiff

/-!
# Native face charts on the smooth boundary of the satellite bar

Each open end pants retains its original complex coordinate. On the
complementary open annulus the original knot torus coordinates give a smooth
chart, using the zero section of the physical one-sided tube.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open AnnulusEndpoint

/-- The compact bar atlas in the successor dimension of the induced boundary. -/
local instance (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  barChartedSpace p hp

local instance (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Interior of the original closed planar pants. -/
def endFace : Opens ℂ :=
  ⟨{z | 1/4 < ‖z‖ ∧ 1/4 < ‖z-1‖ ∧ ‖z‖ < 2},by
    change IsOpen ({z : ℂ | 1/4 < ‖z‖} ∩ ({z : ℂ | 1/4 < ‖z-1‖} ∩ {z : ℂ | ‖z‖ < 2}))
    exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_const (show Continuous (fun z : ℂ ↦ ‖z-1‖) by fun_prop)).inter
        (isOpen_lt continuous_norm continuous_const))⟩

private def pantsPoint (q : endFace) : Pants :=
  ⟨q.val,q.property.1.le,q.property.2.1.le,q.property.2.2.le⟩

private def endBank (u : Bool) (q : endFace) : RegularPants.Bank :=
  RegularPants.nativeHomeomorph.symm ⟨(pantsPoint q,endpointHeight u),
    (RegularPants.mem_nativeOpen_iff _).mpr ⟨q.property.2.2,Or.inl ⟨q.property.1,q.property.2.1⟩⟩⟩

private theorem endBank_smooth (u : Bool) : ContMDiff 𝓘(ℝ,ℂ) (𝓡∂ 3) ∞ (endBank u) := by
  intro q
  rw [←contMDiffWithinAt_univ,← RegularPants.contMDiffWithinAt_position_comp_iff]
  have hs : ContMDiff 𝓘(ℝ,ℂ) RegularPants.ambientModel ∞ (fun w : endFace ↦ (w.val,(endpointHeight u : ℝ))) :=
    contMDiff_subtypeVal.prodMk contMDiff_const
  exact (hs q).contMDiffWithinAt

/-- Inclusion of either native end pants in the intrinsic boundary. -/
def endFaceMap (p : ℕ) (hp : Odd p) (u : Bool) (q : endFace) : (𝓡∂ 3).boundary (Bar p hp) :=
  ⟨fromPants p hp (pantsPoint q,endpointHeight u),(fromPants_boundary_iff p hp _).mpr (by
    cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))⟩

/-- Projection on the original complex coordinate is a smooth left inverse on each end face. -/
theorem endFaceMap_local (p : ℕ) (hp : Odd p) (u : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ,ℂ) (𝓡 2) ∞ (endFaceMap p hp u) := by
  have hs : ContMDiff 𝓘(ℝ,ℂ) (𝓡 2) ∞ (endFaceMap p hp u) :=
    contMDiff_iff_comp_subtypeVal_boundary.mpr ((pants_local p hp).contMDiff.comp (endBank_smooth u))
  intro q
  have he : IsDiffImmersionAt 𝓘(ℝ,ℂ) (𝓡∂ 3) (endBank u) q := by
    apply IsDiffImmersionAt.of_comp (g := Prod.fst ∘ RegularPants.position)
      ((endBank_smooth u q).mdifferentiableAt (by simp))
      ((contMDiff_fst.comp RegularPants.position_smooth).mdifferentiableAt (by simp))
    exact (isLocalDiffeomorph_subtype_val (n := ∞) q).isDiffImmersionAt (by simp)
  have ha := ((pants_local p hp (endBank u q)).isDiffImmersionAt (by simp)).comp he
  apply isLocalDiffeomorphAt_of_injective_mfderiv hs.contMDiffOn isOpen_univ
    (mem_univ q) BoundarylessManifold.isInteriorPoint (by simp) _ (by simp)
  apply IsDiffImmersionAt.mfderiv_injective
  exact IsDiffImmersionAt.of_comp (g := Subtype.val) ((hs q).mdifferentiableAt (by simp))
    ((isImmersion_subtypeVal_boundary (n := 2) (k := ∞) (Bar p hp)).contMDiff.mdifferentiableAt (by simp)) ha

/-- Open part of the physical knot torus left over after attaching the full closed longitude window. -/
def torusFace : Opens (Circle × Circle) :=
  ⟨Prod.snd ⁻¹' (range longitudeArc)ᶜ, (isCompact_range longitudeArc.continuous).isClosed.isOpen_compl.preimage continuous_snd⟩

private abbrev TorusModel := (𝓡 1).prod (𝓡 1)

private def torusBank (p : ℕ) (hp : Odd p) (q : torusFace) : ExteriorBank.away p hp :=
  ⟨knotBoundary p hp q.val,by
    rintro ⟨a,ha⟩
    exact q.property ⟨a.2,congrArg Prod.snd ((knotBoundary_closed p hp).injective ha)⟩⟩

private theorem torusBank_smooth (p : ℕ) (hp : Odd p) :
    ContMDiff TorusModel (𝓡∂ 3) ∞ (torusBank p hp) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (ExteriorBank.away p hp) _).mp
    ((knotBoundary_smooth p hp).comp contMDiff_subtypeVal)

private theorem torusBank_immersion (p : ℕ) (hp : Odd p) (q : torusFace) :
    IsDiffImmersionAt TorusModel (𝓡∂ 3) (torusBank p hp) q := by
  let entry (v : torusFace) : (Circle × Circle) × EuclideanHalfSpace 1 := (v.val,0)
  have hs : ContMDiff TorusModel (TorusModel.prod (𝓡∂ 1)) ∞ entry := contMDiff_subtypeVal.prodMk contMDiff_const
  have hi : IsDiffImmersionAt TorusModel (TorusModel.prod (𝓡∂ 1)) entry q := by
    apply IsDiffImmersionAt.of_comp (g := Prod.fst) ((hs q).mdifferentiableAt (by simp))
      ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp))
    exact (isLocalDiffeomorph_subtype_val (n := ∞) q).isDiffImmersionAt (by simp)
  have hh := ((knotBoundaryCollar_local p hp (entry q)).isDiffImmersionAt (by simp)).comp hi
  have he : (fun v : (Circle × Circle) × EuclideanHalfSpace 1 ↦
      knotBoundaryCollar p hp (v.1,⟨v.2.val 0,v.2.property⟩)) ∘ entry =
      (Subtype.val : ExteriorBank.away p hp → Exterior p hp) ∘ torusBank p hp :=
    funext fun v ↦ knotBoundaryCollar_zero p hp v.val
  rw [he] at hh
  exact IsDiffImmersionAt.of_comp ((torusBank_smooth p hp q).mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)) hh

/-- The original angular map on the complementary annulus, valued in the intrinsic boundary. -/
def torusFaceMap (p : ℕ) (hp : Odd p) (q : torusFace) : (𝓡∂ 3).boundary (Bar p hp) :=
  ⟨ExteriorBank.includeBank p hp (torusBank p hp q),by
    change (𝓡∂ 3).IsBoundaryPoint (ExteriorBank.includeBank p hp (torusBank p hp q))
    rw [← (exterior_local p hp (torusBank p hp q)).isBoundaryPoint_iff (by simp),
      ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
    change knotBoundary p hp q.val ∈ (𝓡∂ 3).boundary (Exterior p hp)
    rw [ExteriorAtlas.boundary_eq_knotBoundary]
    exact mem_range_self _⟩

/-- The angular coordinates on the complementary annulus are local diffeomorphism coordinates
of the smooth boundary of the glued compact bar. -/
theorem torusFaceMap_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph TorusModel (𝓡 2) ∞ (torusFaceMap p hp) := by
  have hs : ContMDiff TorusModel (𝓡 2) ∞ (torusFaceMap p hp) :=
    contMDiff_iff_comp_subtypeVal_boundary.mpr ((exterior_local p hp).contMDiff.comp (torusBank_smooth p hp))
  intro q
  have ha := ((exterior_local p hp (torusBank p hp q)).isDiffImmersionAt (by simp)).comp (torusBank_immersion p hp q)
  apply isLocalDiffeomorphAt_of_injective_mfderiv hs.contMDiffOn isOpen_univ
    (mem_univ q) BoundarylessManifold.isInteriorPoint (by simp) _ (by simp)
  apply IsDiffImmersionAt.mfderiv_injective
  exact IsDiffImmersionAt.of_comp (g := Subtype.val) ((hs q).mdifferentiableAt (by simp))
    ((isImmersion_subtypeVal_boundary (n := 2) (k := ∞) (Bar p hp)).contMDiff.mdifferentiableAt (by simp)) ha

/-- The open end pants, with their original complex coordinate, on the intrinsic boundary. -/
def endFaceDiffeomorph (p : ℕ) (hp : Odd p) (u : Bool) :
    endFace ≃ₘ⟮𝓘(ℝ,ℂ),𝓡 2⟯ (endFaceMap_local p hp u).image :=
  (endFaceMap_local p hp u).diffeomorphOfInjective fun _ _ h ↦
    Subtype.ext (congrArg (fun w : Pants × I ↦ (w.1 : ℂ))
      ((fromPants_closed p hp).injective (congrArg Subtype.val h)))

/-- The torus coordinates parametrize exactly the open image of the complementary annulus. -/
def torusFaceDiffeomorph (p : ℕ) (hp : Odd p) :
    torusFace ≃ₘ⟮(𝓡 1).prod (𝓡 1),𝓡 2⟯ (torusFaceMap_local p hp).image :=
  (torusFaceMap_local p hp).diffeomorphOfInjective fun _ _ h ↦
    Subtype.ext ((knotBoundary_closed p hp).injective
      ((fromExterior_closed p hp).injective (congrArg Subtype.val h)))

@[simp] theorem endFaceDiffeomorph_apply_coe (p : ℕ) (hp : Odd p) (u : Bool) (q : endFace) :
    (endFaceDiffeomorph p hp u q).val.val =
      fromPants p hp (⟨q.val,q.property.1.le,q.property.2.1.le,q.property.2.2.le⟩,endpointHeight u) := rfl

@[simp] theorem torusFaceDiffeomorph_apply_coe (p : ℕ) (hp : Odd p) (q : torusFace) :
    (torusFaceDiffeomorph p hp q).val.val = fromExterior p hp (knotBoundary p hp q.val) := rfl

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.outsideAngle
  ExoticS4.KnotBar.Satellite.MarkedSatellite.outside_meets_longitude
  ExoticS4.KnotBar.Satellite.MarkedSatellite.outsideLongitude_range
  ExoticS4.KnotBar.Satellite.MarkedSatellite.outside_end
  ExoticS4.KnotBar.Satellite.MarkedSatellite.outside_injective
  from ExoticS4.Paper.Manifold.SatelliteBoundarySurface

/-- Open interval in the original complementary-annulus parametrization. -/
def outsideHeights : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩

private def outsideHeight (t : outsideHeights) : I := ⟨t.val,t.property.1.le,t.property.2.le⟩

private def outsideTorus (q : Circle × outsideHeights) : torusFace :=
  ⟨(q.1,Circle.exp (ExoticS4.KnotBar.Satellite.MarkedSatellite.outsideAngle (outsideHeight q.2))),by
    rintro ⟨s,hs⟩
    rcases ExoticS4.KnotBar.Satellite.MarkedSatellite.outside_meets_longitude hs with h | h
    · exact q.2.property.1.ne (congrArg Subtype.val h).symm
    · exact q.2.property.2.ne (congrArg Subtype.val h)⟩

private theorem outsideTorus_bijective : Bijective outsideTorus := by
  constructor
  · intro x y he
    apply Prod.ext (show x.1 = y.1 from congrArg (fun v : torusFace ↦ v.val.1) he)
    exact Subtype.ext (congrArg (fun t : I ↦ (t : ℝ)) (ExoticS4.KnotBar.Satellite.MarkedSatellite.outside_injective (congrArg (fun v : torusFace ↦ v.val.2) he)))
  · intro q
    have hh : q.val.2 ∈ range (fun t ↦ Circle.exp (ExoticS4.KnotBar.Satellite.MarkedSatellite.outsideAngle t)) := by
      rw [ExoticS4.KnotBar.Satellite.MarkedSatellite.outsideLongitude_range]
      rintro ⟨r,hr,he⟩
      let t : I := ⟨r+1/2,by constructor <;> linarith [hr.1,hr.2]⟩
      exact q.property ⟨t,by simpa [longitudeArc,t] using he⟩
    obtain ⟨t,ht⟩ := hh
    have hn (h : t = 0 ∨ t = 1) := q.property ⟨t,(ExoticS4.KnotBar.Satellite.MarkedSatellite.outside_end h).symm.trans ht⟩
    refine ⟨(q.val.1,⟨(t:ℝ),lt_of_le_of_ne t.property.1 (fun h ↦ hn (Or.inl (Subtype.ext h.symm))),
      lt_of_le_of_ne t.property.2 (fun h ↦ hn (Or.inr (Subtype.ext h)))⟩),Subtype.ext (Prod.ext rfl ht)⟩

/-- The original longitude and interval parametrization of the complementary annulus gives
smooth product coordinates on its full interior. -/
def outsideFaceDiffeomorph (p : ℕ) (hp : Odd p) :
    (Circle × outsideHeights) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ (torusFaceMap_local p hp).image := by
  let c := 2 * Real.pi - 1
  have hc : c ≠ 0 := by dsimp [c]; linarith [Real.pi_gt_three]
  let d : ℝ ≃ₘ[ℝ] ℝ := {
    toFun := fun t ↦ -(1/2) - c*t
    invFun := fun r ↦ (-(1/2)-r)/c
    left_inv := fun t ↦ by field_simp; ring
    right_inv := fun r ↦ by field_simp; ring
    contMDiff_toFun := (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff
    contMDiff_invFun := ((contDiff_const.sub contDiff_id).div_const _).contMDiff }
  let f (t : outsideHeights) := Circle.exp (d t.val)
  have h : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ f := fun t ↦
    ((isLocalDiffeomorph_subtype_val t).comp (hg := d.isLocalDiffeomorph _)).comp
      (hg := TauCeti.isLocalDiffeomorphAt_circleExp _)
  have ha := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap h
  have hloc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) TorusModel ∞ outsideTorus := fun q ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : torusFace → Circle × Circle))
      (ha q) (isLocalDiffeomorph_subtype_val _) (ha.contMDiff.continuous.subtype_mk _).continuousAt
  exact (hloc.diffeomorphOfBijective outsideTorus_bijective).trans (torusFaceDiffeomorph p hp)

@[simp] theorem outsideFaceDiffeomorph_apply_coe (p : ℕ) (hp : Odd p) (q : Circle × outsideHeights) :
    (outsideFaceDiffeomorph p hp q).val.val =
      outsideAnnulus p hp (q.1,⟨q.2.val,q.2.property.1.le,q.2.property.2.le⟩) := rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
