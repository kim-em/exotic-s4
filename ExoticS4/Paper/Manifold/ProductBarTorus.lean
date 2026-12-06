/-
The once-punctured torus in the interior of the product handle bar.
-/
module

public import ExoticS4.Paper.Manifold.PathGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Topology.Circle.Degree

import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# The punctured torus of the product handle bar

X l.624–632 and l.720–721 use two transverse cutting circles in a once-punctured torus.
In the model `(Circle × Circle) ∖ {(-1, -1)}`, they are the coordinate circles through
`(1, 1)`. The two cylinder charts retain these particular loops, so the van Kampen
calculation specifies the basis geometrically.
-/

public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff Monoid.Coprod unitInterval

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

/-- The once-punctured torus, modeled by removing one point from the smooth torus
(X l.624–632). -/
@[expose] def puncturedTorus : Opens (Circle × Circle) :=
  ⟨{(-1, -1)}ᶜ, isOpen_compl_singleton⟩

/-- The interior of the product, with the open interval parametrized by `ℝ`
(X l.624–632). -/
abbrev Interior := puncturedTorus × ℝ

/-- The basepoint at the intersection of the two transverse coordinate circles. -/
@[expose] def torusBase : puncturedTorus :=
  ⟨(1, 1), fun h ↦ by
    have hc := congrArg (fun p : Circle × Circle ↦ (p.1 : ℂ).re) h
    norm_num at hc⟩

private theorem circle_one_ne_neg_one : (1 : Circle) ≠ -1 :=
  fun h ↦ torusBase.property (Prod.ext h h)

private abbrev puncturedCircle := ({(-1 : Circle)}ᶜ : Set Circle)

private abbrev circleBase : puncturedCircle := ⟨1, circle_one_ne_neg_one⟩

private def puncturedCircleHomeomorph := by
  let chart := stereographic (Circle.norm_coe (-1 : Circle))
  exact (Homeomorph.setCongr (stereographic_source (Circle.norm_coe (-1 : Circle))).symm)
    |>.trans chart.toHomeomorphSourceTarget
    |>.trans (Homeomorph.setCongr (stereographic_target (Circle.norm_coe (-1 : Circle))))
    |>.trans (Homeomorph.Set.univ _)

private theorem simplyConnected_puncturedCircle : SimplyConnectedSpace puncturedCircle :=
  puncturedCircleHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

/-- The punctured factor in the two cylinder charts is contractible
(X l.624–632). -/
theorem puncturedCircle_contractible : ContractibleSpace ↥({(-1 : Circle)}ᶜ : Set Circle) :=
  puncturedCircleHomeomorph.contractibleSpace

private def horizontal : Set puncturedTorus := {x | x.val.2 ≠ -1}

private def vertical : Set puncturedTorus := {x | x.val.1 ≠ -1}

private theorem isOpen_horizontal : IsOpen horizontal :=
  isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtypeVal)

private theorem isOpen_vertical : IsOpen vertical :=
  isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtypeVal)

private theorem cover : interior horizontal ∪ interior vertical = univ := by
  rw [isOpen_horizontal.interior_eq, isOpen_vertical.interior_eq, eq_univ_iff_forall]
  intro x
  by_cases hy : x.val.2 = -1
  · exact .inr (fun hx ↦ x.property (Prod.ext hx hy))
  · exact .inl hy

private abbrev horizontalHomeo : horizontal ≃ₜ Circle × puncturedCircle where
  toFun x := (x.val.val.1, ⟨x.val.val.2, x.property⟩)
  invFun p := ⟨⟨(p.1, p.2), fun h ↦ p.2.property (congrArg Prod.snd h)⟩, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private abbrev verticalHomeo : vertical ≃ₜ Circle × puncturedCircle where
  toFun x := (x.val.val.2, ⟨x.val.val.1, x.property⟩)
  invFun p := ⟨⟨(p.2, p.1), fun h ↦ p.2.property (congrArg Prod.fst h)⟩, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def overlapHomeo : ↥(horizontal ∩ vertical) ≃ₜ puncturedCircle × puncturedCircle where
  toFun x := (⟨x.val.val.1, x.property.2⟩, ⟨x.val.val.2, x.property.1⟩)
  invFun p :=
    ⟨⟨(p.1, p.2), fun h ↦ p.1.property (congrArg Prod.fst h)⟩, p.2.property, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The two cylinder charts of the punctured torus and their common chart
(X l.624–632, 720–721). -/
theorem puncturedTorus_cylinderCover :
    ∃ U V : Set puncturedTorus,
      IsOpen U ∧ IsOpen V ∧ interior U ∪ interior V = univ ∧
      Nonempty (U ≃ₜ Circle × ↥({(-1 : Circle)}ᶜ : Set Circle)) ∧
      Nonempty (V ≃ₜ Circle × ↥({(-1 : Circle)}ᶜ : Set Circle)) ∧
      Nonempty (↥(U ∩ V) ≃ₜ ↥({(-1 : Circle)}ᶜ : Set Circle) × ↥({(-1 : Circle)}ᶜ : Set Circle)) :=
  ⟨horizontal, vertical, isOpen_horizontal, isOpen_vertical, cover,
    ⟨horizontalHomeo⟩, ⟨verticalHomeo⟩, ⟨overlapHomeo⟩⟩

private theorem horizontal_pathConnected : IsPathConnected horizontal := by
  let := simplyConnected_puncturedCircle
  exact isPathConnected_iff_pathConnectedSpace.mpr horizontalHomeo.symm.pathConnectedSpace

private theorem vertical_pathConnected : IsPathConnected vertical := by
  let := simplyConnected_puncturedCircle
  exact isPathConnected_iff_pathConnectedSpace.mpr verticalHomeo.symm.pathConnectedSpace

private theorem overlap_simplyConnected : IsSimplyConnected (horizontal ∩ vertical) := by
  let := simplyConnected_puncturedCircle
  exact overlapHomeo.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

private abbrev horizontalBase : horizontal := ⟨torusBase, circle_one_ne_neg_one⟩

private abbrev verticalBase : vertical := ⟨torusBase, circle_one_ne_neg_one⟩

instance : PathConnectedSpace puncturedTorus :=
  pathConnectedSpace_iff_univ.mpr (by
    rw [← cover, isOpen_horizontal.interior_eq, isOpen_vertical.interior_eq]
    exact horizontal_pathConnected.union vertical_pathConnected
      ⟨torusBase, horizontalBase.property, verticalBase.property⟩)

/-- The two-dimensional real chart model of the punctured torus is inherited from the
two circle coordinates. -/
instance : IsManifold ((𝓡 1).prod (𝓡 1)) ∞ puncturedTorus := inferInstance

/-- The product interior is a smooth three-manifold (X l.624–632). -/
instance : IsManifold (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ Interior := inferInstance

private def horizontalCylinderLoop : Path horizontalBase horizontalBase :=
  (Circle.expLoop.prod (Path.refl circleBase)).map horizontalHomeo.symm.continuous

/-- The positive horizontal coordinate loop through the common basepoint (X l.720–721). -/
def horizontalLoop : Path torusBase torusBase :=
  horizontalCylinderLoop.map continuous_subtypeVal

private def verticalCylinderLoop : Path verticalBase verticalBase :=
  (Circle.expLoop.prod (Path.refl circleBase)).map verticalHomeo.symm.continuous

/-- The positive vertical coordinate loop through the common basepoint (X l.720–721). -/
def verticalLoop : Path torusBase torusBase :=
  verticalCylinderLoop.map continuous_subtypeVal

@[simp] theorem horizontalLoop_val (t : unitInterval) :
    (horizontalLoop t).val = (Circle.expLoop t, 1) := by rfl

@[simp] theorem verticalLoop_val (t : unitInterval) :
    (verticalLoop t).val = (1, Circle.expLoop t) := by rfl

private def cylinderGroup :
    FundamentalGroup (Circle × puncturedCircle) (1, circleBase) ≃* Multiplicative ℤ :=
  have := simplyConnected_puncturedCircle
  have : Unique (FundamentalGroup puncturedCircle circleBase) := uniqueOfSubsingleton 1
  (FundamentalGroup.prodMulEquiv 1 circleBase).trans
    (MulEquiv.prodUnique.trans ((Circle.fundamentalGroupMulEquiv 1).trans (MulEquiv.inv _)))

private theorem cylinderGroup_expLoop :
    cylinderGroup (FundamentalGroup.fromPath
      (.mk ((Circle.expLoop.prod (Path.refl circleBase)).symm))) = Multiplicative.ofAdd 1 := by
  simp only [cylinderGroup, MulEquiv.trans_apply, FundamentalGroup.prodMulEquiv_apply]
  change (Circle.fundamentalGroupMulEquiv 1
    (FundamentalGroup.map ContinuousMap.fst (1, circleBase) _))⁻¹ = _
  rw [TauCeti.FundamentalGroup.map_fromPath]
  have h : ((Circle.expLoop.prod (Path.refl circleBase)).symm.map continuous_fst) =
      Circle.expLoop.symm := Path.ext (by rfl)
  exact (congrArg (fun γ : Path (1 : Circle) 1 ↦
    (Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.fromPath (.mk γ)))⁻¹) h).trans
      (by
        change ((Circle.fundamentalGroupMulEquiv 1)
          (FundamentalGroup.fromPath (.mk Circle.expLoop))⁻¹)⁻¹ = _
        rw [map_inv, inv_inv, Circle.fundamentalGroupMulEquiv_expLoop])

private def cylinderHomeoGroup {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ Circle × puncturedCircle) :
    FundamentalGroup X (e.symm (1, circleBase)) ≃* Multiplicative ℤ :=
  (FundamentalGroup.homeomorphMulEquivOfEq e (e.apply_symm_apply (1, circleBase))).trans
    cylinderGroup

private theorem cylinderHomeoGroup_expLoop {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ Circle × puncturedCircle) :
    cylinderHomeoGroup e (FundamentalGroup.fromPath
      (.mk (((Circle.expLoop.prod (Path.refl circleBase)).map e.symm.continuous).symm))) =
      Multiplicative.ofAdd 1 := by
  rw [cylinderHomeoGroup, MulEquiv.trans_apply, FundamentalGroup.homeomorphMulEquivOfEq_apply]
  let γ := (Circle.expLoop.prod (Path.refl circleBase)).symm
  let f := e.symm.toContinuousMap
  have hm : FundamentalGroup.mapOfEq f rfl (FundamentalGroup.fromPath (.mk γ)) =
      FundamentalGroup.fromPath
        (.mk (((Circle.expLoop.prod (Path.refl circleBase)).map e.symm.continuous).symm)) := by
    rw [FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath, Path.map_symm]
    rfl
  have hc := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id e.toContinuousMap f rfl
    (show e.toContinuousMap (f (1, circleBase)) = (1, circleBase) from e.apply_symm_apply _)
    e.toContinuousMap_comp_symm (FundamentalGroup.fromPath (.mk γ))
  exact (congrArg cylinderGroup
    ((congrArg (FundamentalGroup.mapOfEq e.toContinuousMap _) hm.symm).trans hc)).trans
    cylinderGroup_expLoop

private def horizontalGroup :
    FundamentalGroup horizontal horizontalBase ≃* Multiplicative ℤ :=
  cylinderHomeoGroup horizontalHomeo

private def verticalGroup :
    FundamentalGroup vertical verticalBase ≃* Multiplicative ℤ :=
  cylinderHomeoGroup verticalHomeo

private def coverEquiv :
    (FundamentalGroup horizontal horizontalBase ∗ FundamentalGroup vertical verticalBase)
      ≃* FundamentalGroup puncturedTorus torusBase :=
  TauCeti.vanKampenEquiv cover horizontal_pathConnected vertical_pathConnected
    overlap_simplyConnected horizontalBase.property verticalBase.property

private theorem coverEquiv_lift (g :
    FundamentalGroup horizontal horizontalBase ∗ FundamentalGroup vertical verticalBase) :
    coverEquiv g = TauCeti.vanKampenLift horizontal vertical torusBase horizontalBase.property
      verticalBase.property g :=
  DFunLike.congr_fun (TauCeti.vanKampenEquiv_toMonoidHom cover horizontal_pathConnected
    vertical_pathConnected overlap_simplyConnected horizontalBase.property verticalBase.property) g

private def twoCyclicEquiv :
    (Multiplicative ℤ ∗ Multiplicative ℤ) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (zpowersHom _ (FreeGroup.of 0)) (zpowersHom _ (FreeGroup.of 1)))
    (FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then Monoid.Coprod.inl (Multiplicative.ofAdd 1)
      else Monoid.Coprod.inr (Multiplicative.ofAdd 1)))
    (Monoid.Coprod.hom_ext (MonoidHom.ext_mint (by simp)) (MonoidHom.ext_mint (by simp)))
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

/-- The actual path-order group of the punctured torus is free on the two
coordinate loops (X l.720–721). -/
def torusGroupEquiv : PathGroup puncturedTorus torusBase ≃* FreeGroup (Fin 2) :=
  pathGroupEquiv.trans
    (coverEquiv.symm.trans ((horizontalGroup.coprodCongr verticalGroup).trans twoCyclicEquiv))

@[simp] theorem torusGroupEquiv_horizontal :
    torusGroupEquiv (pathClass horizontalLoop) = FreeGroup.of 0 := by
  rw [torusGroupEquiv, MulEquiv.trans_apply, pathGroupEquiv_pathClass]
  let g : FundamentalGroup horizontal horizontalBase := FundamentalGroup.fromPath
    (.mk horizontalCylinderLoop.symm)
  have hg : coverEquiv (Monoid.Coprod.inl g) =
      FundamentalGroup.fromPath (.mk horizontalLoop.symm) := by
    rw [coverEquiv_lift, TauCeti.vanKampenLift_apply_inl]
    dsimp only [g]
    rw [TauCeti.FundamentalGroup.map_fromPath]
    exact congrArg (FundamentalGroup.fromPath ∘ Path.Homotopic.Quotient.mk)
      (Path.map_symm _ _).symm
  rw [← hg, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change twoCyclicEquiv (Monoid.Coprod.inl (horizontalGroup g)) = _
  have hd : horizontalGroup g = Multiplicative.ofAdd 1 := cylinderHomeoGroup_expLoop horizontalHomeo
  rw [hd]
  rfl

@[simp] theorem torusGroupEquiv_vertical :
    torusGroupEquiv (pathClass verticalLoop) = FreeGroup.of 1 := by
  rw [torusGroupEquiv, MulEquiv.trans_apply, pathGroupEquiv_pathClass]
  let g : FundamentalGroup vertical verticalBase := FundamentalGroup.fromPath
    (.mk verticalCylinderLoop.symm)
  have hg : coverEquiv (Monoid.Coprod.inr g) =
      FundamentalGroup.fromPath (.mk verticalLoop.symm) := by
    rw [coverEquiv_lift, TauCeti.vanKampenLift_apply_inr]
    dsimp only [g]
    rw [TauCeti.FundamentalGroup.map_fromPath]
    exact congrArg (FundamentalGroup.fromPath ∘ Path.Homotopic.Quotient.mk)
      (Path.map_symm _ _).symm
  rw [← hg, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change twoCyclicEquiv (Monoid.Coprod.inr (verticalGroup g)) = _
  have hd : verticalGroup g = Multiplicative.ofAdd 1 := cylinderHomeoGroup_expLoop verticalHomeo
  rw [hd]
  rfl

/-- The intersection of the cutting circles, at height zero in the product
(X l.624–632, l.720–721). -/
@[expose] def interiorBase : Interior := (torusBase, 0)

/-- The actual product interior has the same marked free fundamental group as its torus
slice (X l.624–632, l.720–721). -/
def interiorGroupEquiv : PathGroup Interior interiorBase ≃* FreeGroup (Fin 2) :=
  have : Unique (FundamentalGroup ℝ (0 : ℝ)) := uniqueOfSubsingleton 1
  pathGroupEquiv.trans <| (FundamentalGroup.prodMulEquiv torusBase (0 : ℝ)).trans <|
    MulEquiv.prodUnique.trans <| pathGroupEquiv.symm.trans torusGroupEquiv

/-- The comparison reads every loop in the product by projecting it to the torus
(X l.624–632, l.720–721). -/
theorem interiorGroupEquiv_pathClass (p : Path interiorBase interiorBase) :
    interiorGroupEquiv (pathClass p) = torusGroupEquiv (pathClass (p.map continuous_fst)) := by
  let : Unique (FundamentalGroup ℝ (0 : ℝ)) := uniqueOfSubsingleton 1
  let q : Path (torusBase, (0 : ℝ)) (torusBase, 0) := p
  change torusGroupEquiv (pathGroupEquiv.symm
    (MulEquiv.prodUnique (FundamentalGroup.prodMulEquiv torusBase 0
      (pathGroupEquiv (pathClass q))))) = _
  rw [FundamentalGroup.prodMulEquiv_apply, pathGroupEquiv_pathClass]
  change torusGroupEquiv (pathGroupEquiv.symm
    (FundamentalGroup.map ContinuousMap.fst (torusBase, 0) _)) = _
  rw [TauCeti.FundamentalGroup.map_fromPath, ← Path.map_symm]
  exact congrArg torusGroupEquiv (pathGroupEquiv.symm_apply_eq.mpr
    (pathGroupEquiv_pathClass (p.map continuous_fst)).symm)

end

end ExoticS4.KnotBar.ProductBar
