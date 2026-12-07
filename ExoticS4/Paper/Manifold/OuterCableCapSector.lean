import ExoticS4.Paper.Manifold.CablePolygonPassages
import ExoticS4.Paper.Manifold.CableBoundaryCollars
import ExoticS4.Paper.Manifold.CableCNodeMark
import ExoticS4.Paper.Manifold.PolygonCap
import TauCeti.Analysis.Complex.UnitDisc.Cylinder
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# An open cap sector on the outer cable cuff

The first ordinary cable match runs from seam 6 to the outer cuff on seam 7
in polygon 0. Keep the two marked torus parameters fixed and use height as
the positive disk angle. Heights −1 and 1 bound a quarter turn in this
choice of sector (X l.597–605, 619–623, 658–669, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval Real

namespace ExoticS4.KnotBar
namespace CableBar

/-- The outer orbit cuff of the cable section at all cylinder heights. -/
abbrev OuterSectorDomain := cuffRegion fixedCuffBase × Height
private abbrev OuterRadius := Ioo (5 / 4 : ℝ) (3 / 2)
private abbrev DiskRadius := Ioo (0 : ℝ) 1
private abbrev AnnularRadius := Ioo (1 / 2 : ℝ) 1

private instance : Nonempty OuterSectorDomain :=
  ⟨fixedCuffTorus.symm ((1, ⟨11 / 8, by constructor <;> norm_num⟩), 1),
    ⟨0, by constructor <;> norm_num⟩⟩

private def outerCoordinates : OuterSectorDomain ≃ₜ PolygonCap.Torus × (Height × OuterRadius) where
  toFun p := let q := fixedCuffTorus p.1; ((q.2, q.1.1), (p.2, q.1.2))
  invFun q := (fixedCuffTorus.symm ((q.1.2, q.2.2), q.1.1), q.2.1)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def radiusChange : OuterRadius ≃ₜ AnnularRadius where
  toFun r := ⟨7 / 2 - 2 * r.val, by constructor <;> linarith [r.property.1, r.property.2]⟩
  invFun s := ⟨7 / 4 - s.val / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩
  left_inv _ := Subtype.ext (by dsimp; ring)
  right_inv _ := Subtype.ext (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def diskRadius (r : OuterRadius) : DiskRadius :=
  ⟨radiusChange r, lt_trans (by norm_num) (radiusChange r).property.1, (radiusChange r).property.2⟩

private theorem diskRadius_open : IsOpenEmbedding diskRadius := by
  let inc : AnnularRadius → DiskRadius := fun s ↦ ⟨s.val, lt_trans (by norm_num) s.property.1, s.property.2⟩
  have hi : IsOpenEmbedding inc :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal (s := Ioo (0 : ℝ) 1)).of_comp inc isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact hi.comp radiusChange.isOpenEmbedding

private def sectorDirection (h : Height) : Circle := Circle.exp (π / 4 * (h : ℝ))

private theorem angle_bounds (h : Height) :
    -(π / 2) < π / 4 * (h : ℝ) ∧ π / 4 * (h : ℝ) < π / 2 := by
  constructor <;> nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h.property.1),
    mul_pos Real.pi_pos (sub_pos.mpr h.property.2)]

private theorem direction_arg (h : Height) : Complex.arg (sectorDirection h : ℂ) = π / 4 * (h : ℝ) :=
  Circle.arg_exp (by linarith [(angle_bounds h).1, Real.pi_pos]) (by linarith [(angle_bounds h).2, Real.pi_pos])

private theorem sectorDirection_open : IsOpenEmbedding sectorDirection := by
  let e := Homeomorph.mulLeft₀ (π / 4 : ℝ) (by positivity)
  have he : IsLocalHomeomorph sectorDirection :=
    isLocalHomeomorph_circleExp.comp (e.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  apply he.isOpenEmbedding_of_injective
  intro x y heq
  have heq' := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) heq
  rw [direction_arg, direction_arg] at heq'
  exact Subtype.ext (mul_left_cancel₀ (by positivity : (π / 4 : ℝ) ≠ 0) heq')

private theorem mem_range_sectorDirection (u : Circle) : u ∈ range sectorDirection ↔ 0 < (u : ℂ).re := by
  constructor
  · rintro ⟨h, rfl⟩
    have ha : |Complex.arg (sectorDirection h : ℂ)| < π / 2 := by
      rw [direction_arg, abs_lt]
      exact angle_bounds h
    exact (Complex.abs_arg_lt_pi_div_two_iff.mp ha).resolve_right (sectorDirection h).coe_ne_zero
  · intro hu
    have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
    let h : Height := ⟨Complex.arg (u : ℂ) / (π / 4),
      (lt_div_iff₀ (by positivity)).mpr (by linarith [ha.1]),
      (div_lt_iff₀ (by positivity)).mpr (by linarith [ha.2])⟩
    refine ⟨h, ?_⟩
    change Circle.exp (π / 4 * (Complex.arg (u : ℂ) / (π / 4))) = u
    rw [mul_div_cancel₀ _ (by positivity : π / 4 ≠ 0), Circle.exp_arg]

private def diskPolar (p : Circle × DiskRadius) : PolygonCap.disk :=
  let z := TauCeti.Complex.UnitDisc.puncturedPolar.symm p
  ⟨z, z.property.1⟩

private theorem diskPolar_open : IsOpenEmbedding diskPolar := by
  let inc : ↥(Metric.ball (0 : ℂ) 1 \ {0}) → PolygonCap.disk := fun z ↦ ⟨z, z.property.1⟩
  have hi : IsOpenEmbedding inc := PolygonCap.disk.isOpen.isOpenEmbedding_subtypeVal.of_comp inc
    (Metric.isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal
  exact hi.comp TauCeti.Complex.UnitDisc.puncturedPolar.symm.isOpenEmbedding

/-- Raw cap coordinates on the outer cuff times the full cylinder height.
The torus coordinates list the regular fiber first and the orbit angle second. -/
def outerSectorCapParam (p : OuterSectorDomain) : PolygonCap.Cap :=
  let q := outerCoordinates p
  (q.1, diskPolar (sectorDirection q.2.1, diskRadius q.2.2))

theorem outerSectorCapParam_open : IsOpenEmbedding outerSectorCapParam :=
  (IsOpenEmbedding.id.prodMap (diskPolar_open.comp (sectorDirection_open.prodMap diskRadius_open))).comp
    outerCoordinates.isOpenEmbedding

/-- The C-node marking of the first ordinary cable match lies in this
particular outer cuff, at orbit radius `11/8`. -/
theorem cNodeOrbitLoop_mem_fixedCuff (t : I) : (cNodeOrbitLoop t : ℂ) ∈ fixedCuffBase := by
  let z : ℂ := (11 / 8 : ℂ) * ((Circle.expLoop t)⁻¹ : Circle)
  have he : (cNodeOrbitLoop t : ℂ) - 1 = z := by
    change 2 + z - 1 - 1 = z
    ring
  have hn : ‖z‖ = 11 / 8 := by
    rw [show z = (11 / 8 : ℂ) * ((Circle.expLoop t)⁻¹ : Circle) by rfl, norm_mul, Circle.norm_coe, mul_one]
    norm_num [norm_div, Complex.norm_ofNat]
  change 5 / 4 < ‖(cNodeOrbitLoop t : ℂ) - 1‖ ∧ ‖(cNodeOrbitLoop t : ℂ) - 1‖ < 3 / 2
  rw [he, hn]
  norm_num

private theorem diskPolar_coe (q : Circle × DiskRadius) :
    (diskPolar q : ℂ) = (q.2.val : ℂ) * (q.1 : ℂ) := by
  change (TauCeti.Complex.UnitDisc.puncturedPolar.symm q : ℂ) = _
  rw [TauCeti.Complex.UnitDisc.puncturedPolar_symm_apply, Complex.real_smul]

/-- Every point of the sector lands in the attaching annulus of the cap. -/
theorem outerSectorCapParam_mem_annulus (q : OuterSectorDomain) :
    outerSectorCapParam q ∈ PolygonCap.annulus := by
  change (1 / 2 : ℝ) < ‖(diskPolar _ : ℂ)‖
  rw [diskPolar_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (diskRadius _).property.1.le]
  exact (radiusChange _).property.1

/-- The cap parametrization covers both torus factors and precisely the
right half of the punctured attaching annulus in the disk factor. -/
theorem outerSectorCapParam_range :
    range outerSectorCapParam = {q | q ∈ PolygonCap.annulus ∧ 0 < (q.2 : ℂ).re} := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨outerSectorCapParam_mem_annulus a, ?_⟩
    change 0 < (diskPolar (sectorDirection (outerCoordinates a).2.1, diskRadius (outerCoordinates a).2.2) : ℂ).re
    rw [diskPolar_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (diskRadius _).property.1 ((mem_range_sectorDirection _).mp (mem_range_self _))
  · rintro ⟨hr, hre⟩
    obtain ⟨v, z⟩ := q
    change 1 / 2 < ‖(z : ℂ)‖ at hr
    change 0 < (z : ℂ).re at hre
    let raw : ↥(Metric.ball (0 : ℂ) 1 \ {0}) := ⟨z.val, z.property, fun h ↦ by
      change z.val = 0 at h
      rw [h, norm_zero] at hr
      linarith⟩
    let q := TauCeti.Complex.UnitDisc.puncturedPolar raw
    have hz : diskPolar q = z := Subtype.ext (congrArg (fun x : ↥(Metric.ball (0 : ℂ) 1 \ {0}) ↦ x.val)
      (TauCeti.Complex.UnitDisc.puncturedPolar.symm_apply_apply raw))
    have hrq : 1 / 2 < (q.2 : ℝ) := by
      simpa only [q, TauCeti.Complex.UnitDisc.puncturedPolar_apply_snd] using hr
    have hc : 0 < (q.1 : ℂ).re := by
      rw [← hz, diskPolar_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      exact (mul_pos_iff_of_pos_left q.2.property.1).mp hre
    obtain ⟨h, hh⟩ := (mem_range_sectorDirection _).mpr hc
    let R : AnnularRadius := ⟨q.2, hrq, q.2.property.2⟩
    have hR : diskRadius (radiusChange.symm R) = q.2 :=
      Subtype.ext (congrArg (fun x : AnnularRadius ↦ x.val) (radiusChange.apply_symm_apply R))
    refine ⟨outerCoordinates.symm (v, h, radiusChange.symm R), ?_⟩
    simp only [outerSectorCapParam, Homeomorph.apply_symm_apply, hh, hR]
    exact Prod.ext rfl hz

/-- Unit collar height is the native marked level used for this quarter turn. -/
def unitSectorBand : Band := ⟨1, by constructor <;> norm_num⟩

/-- The point of the cap sector at the initial negative collar level. -/
def outerSectorStart (s : cuffRegion fixedCuffBase) : PolygonCap.Cap :=
  outerSectorCapParam (s, (leftEnd (s.val, unitSectorBand)).2)

/-- The quarter-turn time on the positive normal circle. -/
def quarterTime (t : I) : I := ⟨t.val / 4, by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- The positive normal quarter-circle has exactly the cap coordinates of the
fixed-section linear traversal from height −1 to height 1. -/
theorem outerSectorCapParam_quarter (s : cuffRegion fixedCuffBase) (t : I) :
    outerSectorCapParam (s, (straightAcross (s.val, unitSectorBand) t).2) =
      PolygonCap.meridian (outerSectorStart s) (quarterTime t) := by
  let h := (straightAcross (s.val, unitSectorBand) t).2
  let h₀ := (leftEnd (s.val, unitSectorBand)).2
  have hang : sectorDirection h = Circle.expLoop (quarterTime t) * sectorDirection h₀ := by
    simp only [sectorDirection, Circle.expLoop_apply, ← Circle.exp_add]
    congr 1
    change π / 4 * ((2 * (t : ℝ) - 1) * 1) = _ + π / 4 * (-1)
    dsimp [quarterTime]
    ring
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  let r := diskRadius (fixedCuffTorus s).1.2
  change (diskPolar (sectorDirection h, r) : ℂ) =
    (Circle.expLoop (quarterTime t) : ℂ) * (diskPolar (sectorDirection h₀, r) : ℂ)
  rw [diskPolar_coe, diskPolar_coe]
  simp only [hang, Circle.coe_mul]
  ring

/-- Time halfway around the full meridian of polygon 0. -/
def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Move the basepoint back by one quarter-turn from the start of strip 9.
The first passage of polygon 0 precedes the cable passage. -/
def outerPolygonZeroStart (s : cuffRegion fixedCuffBase) : PolygonCap.Cap :=
  PolygonCap.meridian (outerSectorStart s) ⟨3 / 4, by constructor <;> norm_num⟩

theorem outerPolygonZeroStart_mem_annulus (s : cuffRegion fixedCuffBase) :
    outerPolygonZeroStart s ∈ PolygonCap.annulus :=
  PolygonCap.meridian_annulus (outerSectorCapParam_mem_annulus (s, (leftEnd (s.val, unitSectorBand)).2)) _

/-- With the basepoint for the ordered list, strip 9 is the second quarter. -/
theorem outerPolygonZeroStart_second_quarter (s : cuffRegion fixedCuffBase) (t : I) :
    PolygonCap.meridian (outerPolygonZeroStart s) (Set.Icc.convexComb (quarterTime 1) halfTime t) =
      PolygonCap.meridian (outerSectorStart s) (quarterTime t) := by
  let shift : I := ⟨3 / 4, by constructor <;> norm_num⟩
  let u := Set.Icc.convexComb (quarterTime 1) halfTime t
  have he : Circle.expLoop u * Circle.expLoop shift = Circle.expLoop (quarterTime t) := by
    simp only [Circle.expLoop_apply, ← Circle.exp_add]
    have h : (2 * π * (u : ℝ) + 2 * π * (shift : ℝ)) = 2 * π * ((quarterTime t : I) : ℝ) + 2 * π := by
      change 2 * π * ((1 - (t : ℝ)) * (1 / 4) + (t : ℝ) * (1 / 2)) + 2 * π * (3 / 4) =
        2 * π * ((t : ℝ) / 4) + 2 * π
      ring
    rw [h, Circle.exp_add, Circle.exp_two_pi, mul_one]
  refine Prod.ext rfl (Subtype.ext ?_)
  change (Circle.expLoop u : ℂ) * ((Circle.expLoop shift : ℂ) * _) = (Circle.expLoop (quarterTime t) : ℂ) * _
  rw [← mul_assoc, ← Circle.coe_mul, he]

end CableBar

namespace FourBarAttachment

open CableBar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "cyl" => cylinderMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The exterior sector is the actual outer cable cuff at all cylinder heights. -/
def outerCableExteriorParam (q : OuterSectorDomain) : Y := cyl (q.1.val, q.2)

local notation "extParam" => outerCableExteriorParam H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

theorem outerCableExteriorParam_open : IsOpenEmbedding extParam := by
  have hc : IsOpenEmbedding cyl := OpenGlue.isOpenEmbedding_inl.comp OpenGlue.isOpenEmbedding_inr
  exact hc.comp ((cuffRegion fixedCuffBase).isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)

/-- An open sector of the cap placed on the outer cylindrical cuff in the
actual four-bar space. Its disk angle increases from seam 6 to seam 7. -/
def outerCableSectorChart : OpenPartialHomeomorph Y PolygonCap.Cap :=
  ((outerCableExteriorParam_open H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).toOpenPartialHomeomorph extParam).symm.trans
    (outerSectorCapParam_open.toOpenPartialHomeomorph outerSectorCapParam)

local notation "chart" => outerCableSectorChart H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- The sector source is exactly the image of the specified open cable cuff. -/
theorem outerCableSectorChart_source : (chart).source = range extParam := by
  simp [outerCableSectorChart,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- In cylindrical coordinates the source is the cuff with orbit radius
strictly between 5/4 and 3/2 about 1, at every cable height. -/
theorem outerCableSectorChart_source_eq_cuff :
    (chart).source = cyl '' {q : Cylinder | (5 / 4 : ℝ) < ‖sectionOrbit q.1.val - 1‖ ∧
      ‖sectionOrbit q.1.val - 1‖ < 3 / 2} := by
  rw [outerCableSectorChart_source]
  ext x
  constructor
  · rintro ⟨⟨s, h⟩, rfl⟩
    exact ⟨(s.val, h), s.property, rfl⟩
  · rintro ⟨⟨s, h⟩, hs, rfl⟩
    exact ⟨(⟨s, hs⟩, h), rfl⟩

/-- The sector target consists exactly of the parametrized cap points. -/
theorem outerCableSectorChart_target : (chart).target = range outerSectorCapParam := by
  simp [outerCableSectorChart,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- In intrinsic cap coordinates the local chart has the right half-annulus as
its disk sector and the entire torus as its tangential factor. -/
theorem outerCableSectorChart_target_eq_halfAnnulus :
    (chart).target = {q | q ∈ PolygonCap.annulus ∧ 0 < (q.2 : ℂ).re} :=
  (outerCableSectorChart_target _ _ _ _ _ _ _ _).trans outerSectorCapParam_range

/-- On the two chart domains the parametrizations agree exactly. -/
theorem outerCableSectorChart_symm_param (q : OuterSectorDomain) :
    (chart).symm (outerSectorCapParam q) = extParam q := by
  change extParam ((outerSectorCapParam_open.toOpenPartialHomeomorph _).symm (outerSectorCapParam q)) = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- The positive quarter of the actual cap meridian stays in the chart target
and lifts to the straight path on the outer cable cuff with no homotopy. -/
theorem outerCableSectorChart_positive_quarter (s : cuffRegion fixedCuffBase) (t : I) :
    let z := PolygonCap.meridian (outerSectorStart s) (quarterTime t)
    z ∈ (chart).target ∧ (chart).symm z = cyl (straightAcross (s.val, unitSectorBand) t) := by
  dsimp only
  rw [← outerSectorCapParam_quarter, outerCableSectorChart_target]
  exact ⟨mem_range_self _, outerCableSectorChart_symm_param _ _ _ _ _ _ _ _ _⟩

/-- If a marked cap collar extends the outer cable sector, the second
quarter of its positive exterior meridian satisfies the geometric placement of strip 9
in polygon 0. No ambient-path or fundamental-group comparison is assumed. -/
theorem exteriorMeridian_outerCable_passage (D : PolygonCap.Collar Y)
    (hag : ∀ z ∈ (chart).target, D.chart.symm z = (chart).symm z) (s : cuffRegion fixedCuffBase) :
    let l := PolygonCap.exteriorMeridian D (outerPolygonZeroStart s) (outerPolygonZeroStart_mem_annulus s)
    PassagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, unitSectorBand)
      (l.subpath (quarterTime 1) halfTime) (.strip 9 true) := by
  let l := PolygonCap.exteriorMeridian D (outerPolygonZeroStart s) (outerPolygonZeroStart_mem_annulus s)
  let g := straightCablePassage H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, unitSectorBand)
  have he (t : I) : l.subpath (quarterTime 1) halfTime t = g t := by
    change D.chart.symm (PolygonCap.meridian (outerPolygonZeroStart s)
      (Set.Icc.convexComb (quarterTime 1) halfTime t)) = g t
    rw [outerPolygonZeroStart_second_quarter]
    obtain ⟨hm, hz⟩ := outerCableSectorChart_positive_quarter H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s t
    exact (hag _ hm).trans hz
  have hstart : l (quarterTime 1) = g 0 := (l.subpath (quarterTime 1) halfTime).source.symm.trans (he 0)
  have hend : l halfTime = g 1 := (l.subpath (quarterTime 1) halfTime).target.symm.trans (he 1)
  have hp := (straightAcross_passagePlacement H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ (s.val, unitSectorBand)).1
  exact ⟨(hstart.trans g.source) ▸ hp.1, (hend.trans g.target) ▸ hp.2.1, fun t ↦ he t ▸ hp.2.2 t⟩

end FourBarAttachment
end ExoticS4.KnotBar
