/-
Loop rotation commutes with the conjugation action used in Step A.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.KernelRotation
public import ExoticS4.Lib.ArcGroup.Reduction.CochainPullback

/-!
# Rotation on the fixed kernel complex

The Step A conjugation action commutes with loop rotation, since rescaling
fixes constant arcs. This restricts rotation to the fixed Hochschild complex
in the characteristic-zero proof of X Lemma 7.9 (lines 4898–4909).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv
open scoped PowerSeries TensorProduct

namespace ExoticS4.ArcGroup.Reduction

open SplitInduced

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

local notation "K" => arcKernelHopfAlgebra k H

/-- Restriction of the split-kernel action to constant group points. -/
abbrev arcKernelConstantAct (R : CommAlgCat k)
    (x : WithConv (K →ₐ[k] R)) (g : WithConv (H →ₐ[k] R)) :
    WithConv (K →ₐ[k] R) :=
  SplitKernel.act (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H) R x
    (BialgHom.mapDomain (constantArc k H) g)

/-- The constant action is inverse conjugation of the represented arcs. -/
theorem kernelArc_constantAct (R : CommAlgCat k)
    (x : WithConv (K →ₐ[k] R)) (g : WithConv (H →ₐ[k] R)) :
    kernelArc k H (arcKernelConstantAct k H R x g) =
      (HopfAlgebra.constantPositiveLoop k H R g)⁻¹ * kernelArc k H x *
        HopfAlgebra.constantPositiveLoop k H R g := by
  change HopfAlgebra.positiveLoopPointsMulEquiv k H R
    (SplitKernel.inclusion (arcEvaluationHom k H) R (arcKernelConstantAct k H R x g)) = _
  have h := SplitKernel.act_section (arcEvaluationHom k H) (constantArcHom k H)
    (arcSplitting k H) R x g
  change SplitKernel.inclusion (arcEvaluationHom k H) R (arcKernelConstantAct k H R x g) = _ at h
  rw [h, map_mul, map_mul]
  have hc : HopfAlgebra.positiveLoopPointsMulEquiv k H R
      (BialgHom.mapDomain (constantArcHom k H).hom g) =
        HopfAlgebra.constantPositiveLoop k H R g := by
    change HopfAlgebra.positiveLoopPointsMulEquiv k H R
      (BialgHom.mapDomain (constantArc k H) g) = _
    rw [constantArc_points, MulEquiv.apply_symm_apply]
  have hci := (map_inv (HopfAlgebra.positiveLoopPointsMulEquiv k H R)
    (BialgHom.mapDomain (constantArcHom k H).hom g)).trans (congrArg Inv.inv hc)
  rw [hci, hc]
  rfl

private theorem constantAct_rescale (r : k) (R : CommAlgCat k)
    (x : WithConv (K →ₐ[k] R)) (g : WithConv (H →ₐ[k] R)) :
    arcKernelConstantAct k H R (kernelRescalePoints k H r R x) g =
      kernelRescalePoints k H r R (arcKernelConstantAct k H R x g) := by
  apply kernelArc_injective k H
  rw [kernelArc_constantAct, kernelArc_kernelRescalePoints, kernelArc_kernelRescalePoints,
    kernelArc_constantAct, map_mul, map_mul, map_inv]
  have hg : AlgHom.mapValue (arcRescaleSeries k r R) (HopfAlgebra.constantPositiveLoop k H R g) =
      HopfAlgebra.constantPositiveLoop k H R g := by
    apply ofConv_injective
    refine AlgHom.ext fun h => PowerSeries.ext fun i => ?_
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, arcRescaleSeries_apply,
      HopfAlgebra.ofConv_constantPositiveLoop_apply, PowerSeries.coeff_rescale]
    cases i <;> simp
  rw [hg]

/-- Evaluation of the coordinate coaction recovers the constant point action. -/
theorem comp_constantKernelCoact (R : CommAlgCat k) (ψ : K ⊗[k] H →ₐ[k] R) :
    toConv (ψ.comp (constantKernelCoactAlgHom k H)) =
      arcKernelConstantAct k H R (toConv (ψ.comp Algebra.TensorProduct.includeLeft))
        (toConv (ψ.comp Algebra.TensorProduct.includeRight)) := by
  rw [constantKernelCoactAlgHom, kernelCoaction_coactAlgHom, ← AlgHom.comp_assoc,
    SplitKernel.comp_coactAlgHom]
  simp only [arcKernelConstantAct, AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id,
    BialgHom.mapDomain_apply]

/-- Rotation commutes with the actual conjugation coaction on kernel functions. -/
theorem kernelRescale_comm_constantCoact (r : k) :
    (constantKernelCoactAlgHom k H).comp (kernelRescale k H r).toAlgHom =
      (Algebra.TensorProduct.map (kernelRescale k H r).toAlgHom (AlgHom.id k H)).comp
        (constantKernelCoactAlgHom k H) := by
  let R := CommAlgCat.of k (K ⊗[k] H)
  apply toConv_injective
  let x : WithConv (K →ₐ[k] R) := toConv Algebra.TensorProduct.includeLeft
  let g : WithConv (H →ₐ[k] R) := toConv Algebra.TensorProduct.includeRight
  have hc : toConv (constantKernelCoactAlgHom k H) = arcKernelConstantAct k H R x g := by
    simpa only [AlgHom.id_comp] using comp_constantKernelCoact k H R (AlgHom.id k _)
  have hx : toConv (Algebra.TensorProduct.includeLeft.comp (kernelRescale k H r).toAlgHom) =
      kernelRescalePoints k H r R x := by
    simpa only [BialgHom.mapDomain_apply, x, ofConv_toConv] using
      kernelRescale_points k H r R x
  rw [← BialgHom.mapDomain_apply, kernelRescale_points k H r R, hc,
    comp_constantKernelCoact k H R, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id, hx]
  exact (constantAct_rescale k H r R x g).symm

/-- Rotation as a morphism for the constant-group conjugation coaction. -/
def kernelRescaleComoduleHom (r : k) :
    letI := conjCoaction (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H)
    Comodule.Hom k H K K := by
  letI := conjCoaction (arcEvaluationHom k H) (constantArcHom k H) (arcSplitting k H)
  refine ⟨(kernelRescale k H r).toLinearMap, ?_⟩
  have h := congrArg AlgHom.toLinearMap (kernelRescale_comm_constantCoact k H r)
  simp only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, AlgHom.toLinearMap_id,
    constantKernelCoactAlgHom_toLinearMap] at h
  exact h.symm

attribute [local instance] Comodule.tensor Comodule.trivial

local notation "E" => arcEvaluationHom k H
local notation "S" => constantArcHom k H
local notation "HS" => arcSplitting k H
local notation "kernelTerm" => kernelCochainTerm E S HS

theorem kernelCochainRescale_map_coact (r : k) (n : ℕ) :
    let := kernelCochainCoaction E S HS n
    let f := trivialCochainsMap (kernelRescale k H r) n
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
      Comodule.coact (R := k) (C := H) ∘ₗ f := by
  induction n with
  | zero => exact (Comodule.Hom.id k H k).map_coact
  | succ n ih =>
    let := kernelCochainCoaction E S HS n
    let := conjCoaction E S HS
    let f : Comodule.Hom k H (Comodule.hochschildCochains k K k n)
        (Comodule.hochschildCochains k K k n) :=
      ⟨trivialCochainsMap (kernelRescale k H r) n, ih⟩
    exact (Comodule.Hom.tensorMap f (kernelRescaleComoduleHom k H r)).map_coact

/-- The tensor powers of rotation, as comodule endomorphisms. -/
def kernelCochainRescaleHom (r : k) (n : ℕ) : kernelTerm n ⟶ kernelTerm n :=
  ⟨trivialCochainsMap (kernelRescale k H r) n, kernelCochainRescale_map_coact k H r n⟩

@[simp]
theorem kernelCochainRescaleHom_toLinearMap (r : k) (n : ℕ) :
    (kernelCochainRescaleHom k H r n).toLinearMap =
      trivialCochainsMap (kernelRescale k H r) n := rfl

theorem arcKernelCochainComplex_d (n : ℕ) :
    (arcKernelCochainComplex k H).d n (n + 1) = kernelCochainDiff E S HS n :=
  kernelCochainComplex_d E S HS n

/-- Rotation on the conjugation-equivariant kernel complex of Step A. -/
def arcKernelCochainRescale (r : k) : arcKernelCochainComplex k H ⟶ arcKernelCochainComplex k H :=
  CochainComplex.ofHom (fun n => kernelCochainRescaleHom k H r n) fun n => by
    rw [arcKernelCochainComplex_d]
    apply Comodule.Hom.toLinearMap_injective
    change ((kernelCochainRescaleHom k H r (n + 1)).comp
        (kernelCochainDiff E S HS n)).toLinearMap =
      ((kernelCochainDiff E S HS n).comp (kernelCochainRescaleHom k H r n)).toLinearMap
    rw [Comodule.Hom.comp_toLinearMap, Comodule.Hom.comp_toLinearMap,
      kernelCochainRescaleHom_toLinearMap, kernelCochainRescaleHom_toLinearMap,
      kernelCochainDiff_toLinearMap, d_trivialCochainsMap]

/-- Rotation on the invariant complex of Step A. -/
def fixedArcKernelCochainRescale (r : k) :
    fixedComplex k H (arcKernelCochainComplex k H) ⟶
      fixedComplex k H (arcKernelCochainComplex k H) :=
  ((fixedFunctor k H).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (arcKernelCochainRescale k H r)

local notation "F" => fixedComplex k H (arcKernelCochainComplex k H)

theorem fixedArcKernelRescale_val (r : k) (n : ℕ) (x : (F).X n) :
    ((fixedArcKernelCochainRescale k H r).f n x).val =
      trivialCochainsMap (kernelRescale k H r) n x.val := by
  change ((kernelCochainRescaleHom k H r n).fixedMap x).val = _
  exact (Comodule.Hom.fixedMap_apply (kernelCochainRescaleHom k H r n) x).trans
    (DFunLike.congr_fun (kernelCochainRescaleHom_toLinearMap k H r n) x.val)

theorem fixedArcKernel_d_val (n : ℕ) (x : (F).X n) :
    ((F).d n (n + 1) x).val = Comodule.hochschildDifferential k K k n x.val := by
  change (((fixedFunctor k H).map ((arcKernelCochainComplex k H).d n (n + 1))) x).val = _
  rw [arcKernelCochainComplex_d]
  change ((kernelCochainDiff E S HS n).fixedMap x).val = _
  exact (Comodule.Hom.fixedMap_apply (kernelCochainDiff E S HS n) x).trans
    (DFunLike.congr_fun (kernelCochainDiff_toLinearMap E S HS n) x.val)

theorem fixedArcKernelRotationWeight_coe (n w : ℕ) {x : (F).X n}
    (hx : x ∈ rotationWeight ((fixedArcKernelCochainRescale k H 2).f n).hom w) :
    x.val ∈ rotationWeight (trivialCochainsMap (kernelRescale k H 2) n) w := by
  have h := Module.End.mem_eigenspace_iff.mp hx
  exact (Module.End.mem_eigenspace_iff
    (f := trivialCochainsMap (kernelRescale k H 2) n) (x := x.val)).mpr
      ((fixedArcKernelRescale_val k H 2 n x).symm.trans (congrArg Subtype.val h))

end ExoticS4.ArcGroup.Reduction
