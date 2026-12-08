module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Straightening both normal vectors on a product collar

In a product chart transverse cores are graphs over the radial coordinate.
Precomposition of their angular coordinates and normal matrices straightens
both at once. The graph is embedded and the two columns keep their rank. All
families have the same cutoff and the outer end stays fixed.
-/

@[expose] public noncomputable section

open Set Filter Manifold TauCeti
open scoped ContDiff Manifold Topology Topology.Homotopy TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.NormalFrameCollar

local notation "I₁" => 𝓡∂ 1
local notation "U" => unitInterval
local notation "P" => Fin 2 → ℝ
local notation "V" => Fin 2 → P

/-- The two coordinate axes of the fixed normal chart. -/
def axes : V := fun i => Pi.single i 1

/-- On a neat graph the shell coordinate itself parametrizes the core.
Store its angular displacement and the two transverse representatives. A
vertical vector represents a normal class uniquely since the radial
component of the graph tangent is one. The allowed angular patch S may be
the singleton zero for a fixed core. -/
abbrev GraphFields (S : Set P) := {f : C^∞⟮I₁, U; 𝓘(ℝ, P × V), P × V⟯ //
  f 0 = (0, axes) ∧ ∀ t, (f t).1 ∈ S ∧ LinearIndependent ℝ (f t).2}

variable {S : Set P}

local notation "Fields" => GraphFields S

/-- The core represented in the graph chart. Its radial coordinate is unchanged,
including during the deformation of the angular data. -/
def core (f : Fields) (r : U) : U × P := (r, (f.val r).1)

/-- Translate the angular planes by the graph. This is a diffeomorphism
even at the boundary of the cylinder. -/
def graphTranslation (f : Fields) :
    (U × P) ≃ₘ⟮(I₁).prod 𝓘(ℝ,P), (I₁).prod 𝓘(ℝ,P)⟯ (U × P) where
  toFun p := (p.1, p.2 + (f.val p.1).1)
  invFun p := (p.1, p.2 - (f.val p.1).1)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add
    (((ContinuousLinearMap.fst ℝ P V).contDiff.contMDiff.comp f.val.contMDiff).comp contMDiff_fst))
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub
    (((ContinuousLinearMap.fst ℝ P V).contDiff.contMDiff.comp f.val.contMDiff).comp contMDiff_fst))

theorem embedded_core (f : Fields) :
    IsSmoothEmbedding I₁ ((I₁).prod 𝓘(ℝ,P)) ∞ (core f) := by
  have he := isSmoothEmbedding_diffeomorph_comp
    (isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero (I := I₁) (I' := 𝓘(ℝ,P))
      (M := U) (c := (0 : P)) (by simp)) (graphTranslation f)
  have h : graphTranslation f ∘ (fun r : U => (r, (0 : P))) = core f := by
    funext r
    exact Prod.ext rfl (zero_add _)
  exact h ▸ he

/-- Reduction of a tangent representative by the graph tangent. -/
def angularProjection (f : Fields) (r : U) :
    TangentSpace ((I₁).prod 𝓘(ℝ,P)) (core f r) →ₗ[ℝ] P :=
  LinearMap.snd ℝ _ _ -
    (mfderiv I₁ 𝓘(ℝ,P) (fun t => (f.val t).1) r).toLinearMap.comp (LinearMap.fst ℝ _ _)

theorem tangent_eq_ker (f : Fields) (r : U) :
    (mfderiv I₁ ((I₁).prod 𝓘(ℝ,P)) (core f) r).toLinearMap.range = (angularProjection f r).ker := by
  let D : TangentSpace I₁ r →L[ℝ] P := mfderiv I₁ 𝓘(ℝ,P) (fun t => (f.val t).1) r
  have hg : MDifferentiableAt I₁ 𝓘(ℝ,P) (fun t => (f.val t).1) r :=
    ((ContinuousLinearMap.fst ℝ P V).contDiff.contMDiff.comp f.val.contMDiff
      ).mdifferentiableAt (by simp)
  have hd : mfderiv I₁ ((I₁).prod 𝓘(ℝ,P)) (core f) r =
      (ContinuousLinearMap.id ℝ (TangentSpace I₁ r)).prod D := by
    exact (mfderiv_prodMk (mdifferentiableAt_id (I := I₁)) hg).trans (by rw [mfderiv_id]; rfl)
  ext w
  change (∃ x, mfderiv I₁ ((I₁).prod 𝓘(ℝ,P)) (core f) r x = w) ↔ w.2 - D w.1 = 0
  rw [hd]
  constructor
  · rintro ⟨x,rfl⟩
    exact sub_self _
  · intro h
    exact ⟨w.1, Prod.ext rfl (sub_eq_zero.mp h).symm⟩

/-- The actual normal quotient of the moving graph is its angular plane.
In particular the stored matrix gives vertical representatives in this quotient. -/
def angularNormalEquiv (f : Fields) (r : U) :
    (TangentSpace ((I₁).prod 𝓘(ℝ,P)) (core f r) ⧸
      (mfderiv I₁ ((I₁).prod 𝓘(ℝ,P)) (core f) r).toLinearMap.range) ≃ₗ[ℝ] P := by
  refine (Submodule.quotEquivOfEq _ _ (tangent_eq_ker f r)).trans
    ((angularProjection f r).quotKerEquivOfSurjective ?_)
  intro w
  refine ⟨(0,w), ?_⟩
  let D : TangentSpace I₁ r →L[ℝ] P := mfderiv I₁ 𝓘(ℝ,P) (fun t => (f.val t).1) r
  change w - D 0 = w
  simp

/-- Each stored transverse representative gives its displayed coordinate
vector under the normal-quotient identification. -/
theorem angularNormalEquiv_vertical (f : Fields) (r : U) (w : P) :
    angularNormalEquiv f r (Submodule.Quotient.mk (0,w)) = w := by
  erw [angularNormalEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  let D : TangentSpace I₁ r →L[ℝ] P := mfderiv I₁ 𝓘(ℝ,P) (fun t => (f.val t).1) r
  change w - D 0 = w
  simp

/-- F l.319–324. Both the angular core and the ordered normal frame agree
with the product chart on a germ. -/
def productGerm (f : Fields) : Prop := ∀ᶠ r : U in 𝓝 0, f.val r = (0, axes)

/-- F l.391–393. The cutoff changes only the inner part of the ray. -/
def clock : C^∞⟮(I₁).prod I₁, U × U; I₁, U⟯ where
  val p := Icc.convexComb p.2 (p.2 * collaredSmoothTransitionUnit p.2) p.1
  property := contMDiff_snd.convexComb (contMDiff_snd.mul
    ((contMDiff_collaredSmoothTransitionUnit le_rfl).comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))) contMDiff_fst

theorem clock_zero (s : U) : clock (s,0) = 0 := by
  apply Subtype.ext
  change (Icc.convexComb 0 (0 * collaredSmoothTransitionUnit 0 : U) s : ℝ) = 0
  simp

theorem clock_outer (s r : U) (hr : 3 / 4 ≤ (r : ℝ)) : clock (s,r) = r := by
  change Icc.convexComb r (r * collaredSmoothTransitionUnit r) s = r
  rw [collaredSmoothTransitionUnit_eq_one_of_ge hr, mul_one]
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  ring

theorem clock_inner (r : U) (hr : (r : ℝ) ≤ 1 / 4) : clock (1,r) = 0 := by
  change Icc.convexComb r (r * collaredSmoothTransitionUnit r) 1 = 0
  rw [Icc.convexComb_one, collaredSmoothTransitionUnit_eq_zero_of_le hr, mul_zero]

/-- The smooth reparametrization of the ray at a specified homotopy time. -/
def clockSlice (s : U) : C^∞⟮I₁, U; I₁, U⟯ :=
  ⟨fun r => clock (s,r), clock.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩

theorem continuous_clockSlice : Continuous clockSlice :=
  ContMDiff.continuous_manifoldWeakWhitney clock.contMDiff

/-- A continuous deformation in the weak Whitney topology. -/
def deform : C(U × Fields, Fields) where
  toFun p := ⟨p.2.val.comp (clockSlice p.1),
    (congrArg p.2.val (clock_zero p.1)).trans p.2.property.1, fun _ => p.2.property.2 _⟩
  continuous_toFun := (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_clockSlice.comp continuous_fst))).subtype_mk _

theorem deform_start (f : Fields) : deform (0,f) = f := by
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro r
  exact congrArg f.val (Icc.convexComb_zero _ _)

theorem deform_end (f : Fields) : productGerm (deform (1,f)) := by
  have h : ∀ᶠ r : U in 𝓝 0, (r : ℝ) < 1 / 4 :=
    (continuous_subtypeVal.tendsto (0 : U)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h] with r hr
  exact (congrArg f.val (clock_inner r hr.le)).trans f.property.1

theorem deform_germ (s : U) {f : Fields} (h : productGerm f) : productGerm (deform (s,f)) := by
  have ht := (clockSlice s).contMDiff.continuous.tendsto (0 : U)
  change Tendsto (clockSlice s) (𝓝 0) (𝓝 (clock (s,0))) at ht
  rw [clock_zero] at ht
  exact ht.eventually h

/-- The end of the deformation lies in the product-germ subspace. -/
def straighten : C(Fields, {f : Fields // productGerm f}) :=
  ⟨fun f => ⟨deform (1,f), deform_end f⟩,
    (deform.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- F l.319–324, 391–393. For neat graphs in a prescribed product chart, fixing the
angular and normal germ or fixing just their endpoint gives homotopy equivalent spaces.
This works for compact parameter families without choosing any germ widths. -/
def inclusionEquiv : ContinuousMap.HomotopyEquiv {f : Fields // productGerm f} Fields where
  toFun := ContinuousMap.subtypeVal {f : Fields | productGerm f}
  invFun := straighten
  left_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨deform (p.1,p.2.val), deform_germ p.1 p.2.property⟩
    continuous_toFun := (deform.continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    map_zero_left := fun f => Subtype.ext (deform_start f.val)
    map_one_left := fun _ => rfl }⟩
  right_inv := by
    change ((ContinuousMap.subtypeVal {f : Fields | productGerm f}).comp straighten).Homotopic
      (ContinuousMap.id Fields)
    exact ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := deform
      map_zero_left := deform_start
      map_one_left := fun _ => rfl }⟩

end ExoticS4.Annular.NormalFrameCollar
