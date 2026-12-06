/-
Smooth planar coordinates on a twice-punctured cylinder.
-/
import ExoticS4.Paper.Manifold.GenusTwoPantsEnds

import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Planar coordinates on a slit torus with a puncture

Cutting along one coordinate circle gives a cylinder. Exponential polar
coordinates send its two ends to zero and infinity. The remaining puncture
maps to one. A fractional linear map then labels the two cylinder ends by
the finite punctures of the planar pants (X l.624–632 and l.652–656).
-/

open Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

set_option autoImplicit false

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

attribute [local instance] finrank_real_complex_fact'

/-- The circle slit at the positive real point. -/
def slitCircle : Opens Circle := ⟨{(1 : Circle)}ᶜ, isOpen_compl_singleton⟩

private def slitAxis : slitCircle ≃ₘ⟮𝓡 1, 𝓘(ℝ)⟯ ℝ :=
  (TauCeti.stereographicDiffeomorph (1 : Circle)).trans
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toDiffeomorph

/-- The point opposite the cut, on the slit circle. -/
def slitCenter : slitCircle :=
  ⟨-1, fun h ↦ by
    have he := congrArg (fun u : Circle ↦ (u : ℂ).re) h
    norm_num at he⟩

@[simp] theorem slitCenter_val : slitCenter.val = (-1 : Circle) := by rfl

set_option backward.isDefEq.respectTransparency false in
private theorem slitAxis_center : slitAxis slitCenter = 0 := by
  let v : Metric.sphere (0 : ℂ) 1 := (1 : Circle)
  change (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)) (stereographic' 1 v (-v)) = 0
  rw [TauCeti.stereographic'_apply_neg, map_zero]

private def negateCircle : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun u := (-1 : Circle) * u
  invFun u := (-1 : Circle) * u
  left_inv u := by simp
  right_inv u := by simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

private def circlePolar :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ :=
  TauCeti.sphereProdRealDiffeomorph (V := ℂ) (n := 1)

private def cylinderPlane :
    (Circle × slitCircle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯ puncturedSpace ℂ :=
  let axis : (Circle × slitCircle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod 𝓘(ℝ)⟯
      (Circle × ℝ) :=
    { toEquiv := negateCircle.toEquiv.prodCongr slitAxis.toEquiv
      contMDiff_toFun := (negateCircle.contMDiff.comp contMDiff_fst).prodMk
        (slitAxis.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := (negateCircle.symm.contMDiff.comp contMDiff_fst).prodMk
        (slitAxis.symm.contMDiff.comp contMDiff_snd) }
  axis.trans circlePolar

/-- The punctured cylinder obtained after slitting the torus. -/
def puncturedCylinder : Opens (Circle × slitCircle) :=
  ⟨{((-1 : Circle), slitCenter)}ᶜ, isOpen_compl_singleton⟩

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderPlane_center : (cylinderPlane (-1, slitCenter)).val = 1 := by
  change Real.exp (slitAxis slitCenter) • (negateCircle (-1) : ℂ) = 1
  rw [slitAxis_center, Real.exp_zero, one_smul]
  change ((-1 : Circle) * -1 : Circle).val = 1
  simp

private theorem mem_cylinderPlane_iff (q : Circle × slitCircle) :
    q ∈ puncturedCylinder ↔ (cylinderPlane q).val ≠ 1 := by
  change q ≠ (-1, slitCenter) ↔ _
  rw [← cylinderPlane_center]
  exact not_congr ⟨congrArg (fun x ↦ (cylinderPlane x).val),
    fun h ↦ cylinderPlane.injective (Subtype.ext h)⟩

private theorem planeInterior_le : StandardMarking.planarPants ≤ puncturedSpace ℂ :=
  fun _ hz ↦ mem_puncturedSpace.mpr hz.1

private instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _ h := (contDiffAt_inv ℝ h).contMDiffAt

/-- The parameter change (z \mapsto 1/(1-z)) sends the two self ends to the
two finite punctures and the central puncture to the end at infinity. -/
def pantsMobius : StandardMarking.planarPants ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
    StandardMarking.planarPants where
  toFun z := ⟨(1 - z.val)⁻¹, inv_ne_zero (sub_ne_zero.mpr z.property.2.symm), fun h ↦
    z.property.1 (by simpa using sub_eq_self.mp (inv_eq_one.mp h))⟩
  invFun z := ⟨1 - z.val⁻¹, fun h ↦ z.property.2 (inv_eq_one.mp (sub_eq_zero.mp h).symm),
    fun h ↦ (inv_ne_zero z.property.1) (by simpa using sub_eq_self.mp h)⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff StandardMarking.planarPants _).1
    ((contMDiff_const.sub contMDiff_subtypeVal).inv₀ fun z ↦ sub_ne_zero.mpr z.property.2.symm)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff StandardMarking.planarPants _).1
    (contMDiff_const.sub (contMDiff_subtypeVal.inv₀ fun z ↦ z.property.1))

/-- The slit cylinder minus its center has smooth planar pants coordinates
(X l.624–632, l.652–656). -/
def puncturedCylinderDiffeomorph : puncturedCylinder ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓘(ℝ, ℂ)⟯
    StandardMarking.planarPants :=
  (cylinderPlane.subtype (V := StandardMarking.planarPants.comap
    ⟨Subtype.val, continuous_subtypeVal⟩) (fun q ↦
      (mem_cylinderPlane_iff q).trans (and_iff_right (mem_puncturedSpace.mp
        (cylinderPlane q).property)).symm)).trans
    ((Diffeomorph.nestedOpen planeInterior_le).trans pantsMobius)

end

end ExoticS4.KnotBar.ProductBar
