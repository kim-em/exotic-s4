module

public import ExoticS4.Lib.Movie.LinkCircles
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
public import Mathlib.Analysis.Convex.Contractible

/-!
# The components of a radial Lee filling

The exterior of a round input ball is a product of the actual boundary link
with a ray. Each of its sheets has the homotopy type of a circle. This computes
the Euler factor in the radial unit of Ren–Willis Proposition 2.8(5),
equations (11) and (12), and F l.199–210.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeRadial

open Metric Set
open scoped Topology

variable (L : FramedLink) (r : ℝ) (hr : 0 < r)

/-- Punctured cone outside the actual input sphere of radius `r` (F l.199–209). -/
abbrev Exterior := ↥(L.cone ∩ {y | r ≤ ‖y‖})

/-- Radial coordinates retain the actual point on the spherical link and its
distance from the origin. -/
def polar (hr : 0 < r) : Exterior L r ≃ₜ linkSupport L × Ici r where
  toFun x :=
    have h := hr.trans_le x.property.2
    (⟨‖x.val‖⁻¹ • x.val, (L.smul_mem_cone _ (inv_pos.mpr h) _).mpr x.property.1,
      mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, h.ne'])⟩, ⟨‖x.val‖, x.property.2⟩)
  invFun p :=
    have h := hr.trans_le p.2.property
    ⟨p.2.val • p.1.val, (L.smul_mem_cone _ h _).mpr p.1.property.1, by
      change r ≤ ‖p.2.val • p.1.val‖
      rw [norm_smul, Real.norm_of_nonneg h.le, mem_sphere_zero_iff_norm.mp p.1.property.2,
        mul_one]
      exact p.2.property⟩
  left_inv x := Subtype.ext (by
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    simp [smul_smul, (hr.trans_le x.property.2).ne'])
  right_inv p := by
    have hp := hr.trans_le p.2.property
    have hn : ‖p.2.val • p.1.val‖ = p.2.val := by
      simp [norm_smul, Real.norm_of_nonneg hp.le, mem_sphere_zero_iff_norm.mp p.1.property.2]
    apply Prod.ext
    · apply Subtype.ext
      change ‖p.2.val • p.1.val‖⁻¹ • (p.2.val • p.1.val) = p.1.val
      rw [hn, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    · exact Subtype.ext hn
  continuous_toFun := by
    have hn : Continuous (fun x : Exterior L r => ‖x.val‖⁻¹) :=
      continuous_subtypeVal.norm.inv₀ fun x => (hr.trans_le x.property.2).ne'
    exact ((hn.smul continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_subtypeVal.norm.subtype_mk _)
  continuous_invFun := (continuous_snd.subtypeVal.smul continuous_fst.subtypeVal).subtype_mk _

include hr in
/-- A radial fibre has just one component along each spherical-link
component, at every pair of radii. -/
theorem same_component (x y : Exterior L r) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ConnectedComponents.mk ((polar L r hr x).1) =
        ConnectedComponents.mk ((polar L r hr y).1) := by
  let e := polar L r hr
  have h : ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ConnectedComponents.mk (e x) = ConnectedComponents.mk (e y) :=
    ⟨fun h => congrArg e.continuous.connectedComponentsMap h, fun h => by
      simpa only [Continuous.connectedComponentsMap_mk, e.symm_apply_apply] using
        congrArg e.symm.continuous.connectedComponentsMap h⟩
  rw [h, ConnectedComponents.coe_eq_coe', ConnectedComponents.coe_eq_coe']
  let : PreconnectedSpace (Ici r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  change e x ∈ connectedComponent ((e y).1, (e y).2) ↔ _
  rw [connectedComponent_prod, PreconnectedSpace.connectedComponent_eq_univ (e y).2]
  exact and_iff_left (mem_univ _)

/-- Each actual sheet is the product of its original link component with a
ray. This includes its boundary circle at the input ball. -/
def sheetProduct (x : Exterior L r) :
    {y : Exterior L r // ConnectedComponents.mk y = ConnectedComponents.mk x} ≃ₜ
      linkComponent L ((polar L r hr x).1) × Ici r := by
  let e := polar L r hr
  let h := e.subtype (p := fun y => ConnectedComponents.mk y = ConnectedComponents.mk x)
    (q := fun p => p.1 ∈ connectedComponent (e x).1)
    (fun y => (same_component L r hr y x).trans ConnectedComponents.coe_eq_coe')
  refine h.trans
    { toFun := fun p => (⟨p.val.1, p.property⟩, p.val.2)
      invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.fst.subtype_mk _).prodMk continuous_subtypeVal.snd
      continuous_invFun := (continuous_fst.subtypeVal.prodMk continuous_snd).subtype_mk _ }

include hr in
/-- The rational Betti numbers of every sheet of a radial filling are
`1,1,0,…`, computed using the original link's oriented circle parametrization.
Thus equation (12) has zero Euler contribution on every such sheet. -/
theorem sheet_betti (c : ConnectedComponents (Exterior L r)) (j : ℕ) :
    TauCeti.bettiNumber ℚ {y : Exterior L r // ConnectedComponents.mk y = c} j =
      (if j = 1 then 1 else 0) + if j = 0 then 1 else 0 := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let z := (polar L r hr x).1
  let := linkComponentChartedSpace L z
  obtain ⟨circle, _, _⟩ := exists_circleParametrization L z
  let := (convex_Ici r).contractibleSpace (nonempty_Ici (a := r))
  let e := (sheetProduct L r hr x).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.prodContractible (linkComponent L z) (Ici r)).trans
      (circle.toHomeomorph.symm.trans Circle.homeomorphSphere).toHomotopyEquiv)
  exact (e.bettiNumber_eq ℚ j).trans (TauCeti.bettiNumber_sphere ℚ (E := ℂ) (by simp) j)

end ExoticS4.Movie.LeeRadial
