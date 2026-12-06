module

public import ExoticS4.Lib.Annular.RadialBoundary
public import ExoticS4.Paper.Handles.CuffAdjointChart
public import ExoticS4.Paper.Handles.ProjectiveCuffDensity

/-!
# Constant cuffs on the radial weight-one coefficient

The radial boundary identification (X 4721–4742) transports the chart
splitting to the entire rotation-weight-one piece of the degree-two cofiber.
Its two endomorphisms are evaluations of the given rational coaction at the
actual constant projective cuffs (X 5620–5644).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Matrix WithConv
open scoped TensorProduct

namespace ExoticS4.Annular.RadialBoundary

open Handles

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one} (B : RadialBoundary D)

/-- The full rotation-weight-one piece of the radial degree-two cofiber. -/
abbrev weightOneCuffStage := D.coordinates.weightOne
  ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj B.Dplus)

local notation "W" => weightOneCuffStage B
local notation "SL" => SpecialLinearGroup (Fin 2) k

/-- The constant cuff endomorphism of the radial weight-one coefficient, in
the adjoint coordinates of the radial boundary. -/
def constantCuffTransport (a : SL) : W →ₗ[k] W :=
  B.adjoint.symm.toLinearMap.comp ((adjointCuffTransport a).comp B.adjoint.toLinearMap)

/-- In the ambient cohomology the endomorphism is the evaluation of the
coaction at the constant arc of the projectivized cuff. -/
theorem constantCuffTransport_coact (a : SL) (x : W) :
    (B.constantCuffTransport a x).val =
      Comodule.coactComponent
        (D.coordinates.constantArcCoordinate (projectiveCuffPoint a)).toLinearMap x.val := by
  obtain ⟨y, hy, hadj⟩ := B.adjoint_equivariant (projectiveCuffPoint a) x
  suffices B.constantCuffTransport a x = y from (congrArg Subtype.val this).trans hy
  apply B.adjoint.injective
  change B.adjoint (B.adjoint.symm _) = _
  rw [B.adjoint.apply_symm_apply]
  apply Subtype.ext
  rw [hadj]
  have conj : ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k k)
      (projectiveCuffPoint a) = GeneralLinearGroup.innerAut (SpecialLinearGroup.toGL a) := by
    simp only [projectiveCuffPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      BialgHom.mapDomain_apply]
    simpa only [MulEquiv.apply_symm_apply] using SpecialLinear.pointsMulEquiv_conjugationMap 2
      (CommAlgCat.of k k) ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm a)
  rw [conj, GeneralLinearGroup.innerAut_apply]
  rfl

/-- On the localized pants chart the two constant holonomies split the radial
weight-one coefficient after every module test. -/
theorem constantCuff_split_tested [Invertible (2 : k)] (a b : SL)
    (h : IsUnit ((Characters.SL2.tr a ^ 2 + Characters.SL2.tr b ^ 2 +
      Characters.SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      Characters.SL2.tr a ^ 2 * Characters.SL2.tr b ^ 2 * Characters.SL2.tr (a * b) ^ 2))
    (T : Type) [AddCommGroup T] [Module k T] :
    ∃ s : (T ⊗[k] W) × (T ⊗[k] W) →ₗ[k] (T ⊗[k] W), ∀ x,
      s ((B.constantCuffTransport a).lTensor T x - x,
        (B.constantCuffTransport b).lTensor T x - x) = x := by
  let r := B.adjoint.symm.toLinearMap.comp ((adjointCuffRetraction a b).comp
    (B.adjoint.toLinearMap.prodMap B.adjoint.toLinearMap))
  apply cuff_split_after_tensor _ _ r
  intro x
  apply B.adjoint.injective
  change B.adjoint (B.adjoint.symm (adjointCuffRetraction a b
    (B.adjoint (B.constantCuffTransport a x - x), B.adjoint (B.constantCuffTransport b x - x)))) = _
  rw [B.adjoint.apply_symm_apply, map_sub, map_sub]
  simp only [constantCuffTransport, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    B.adjoint.apply_symm_apply]
  exact adjointCuffRetraction_leftInverse a b h _

end ExoticS4.Annular.RadialBoundary
