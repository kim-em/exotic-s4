/-
Koszul symmetry of bigraded complexes, used for the cyclic face (F l.205).
-/
module

public import ExoticS4.Lib.Homological.GComplex

/-!
# Koszul symmetry

Signs use homological degrees; quantum degrees are retained and do not enter
signs. The construction works over any commutative ring, including characteristic
two, by decomposing into homogeneous pieces rather than dividing by two.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.GComplex
open TensorProduct DirectSum
variable {k : Type} [CommRing k] (A B : GComplex k)

open Classical in
/-- The signed interchange of two complexes, on their underlying modules. -/
def koszul : A.V ⊗[k] B.V →ₗ[k] B.V ⊗[k] A.V :=
  DirectSum.toModule k ((ℤ × ℤ) × (ℤ × ℤ)) (B.V ⊗[k] A.V)
    (fun p => (((Int.negOnePow (p.1.1 * p.2.1) : ℤ) : k) •
      ((TensorProduct.comm k A.V B.V).toLinearMap ∘ₗ
        TensorProduct.map (A.deg p.1.1 p.1.2).subtype (B.deg p.2.1 p.2.2).subtype))) ∘ₗ
    (TensorProduct.directSum k k (fun p : ℤ × ℤ => A.deg p.1 p.2)
      (fun p : ℤ × ℤ => B.deg p.1 p.2)).toLinearMap ∘ₗ
    TensorProduct.map A.decomp.symm.toLinearMap B.decomp.symm.toLinearMap

/-- The defining Koszul sign on homogeneous actual morphisms. -/
theorem koszul_tmul {h q r s : ℤ} {x : A.V} {y : B.V}
    (hx : x ∈ A.deg h q) (hy : y ∈ B.deg r s) :
    koszul A B (x ⊗ₜ y) = (Int.negOnePow (h * r) : ℤ) • (y ⊗ₜ[k] x) := by
  simp only [koszul, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, decomp_symm_of_mem A (h, q) hx,
    decomp_symm_of_mem B (r, s) hy, TensorProduct.directSum_lof_tmul_lof,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply,
    TensorProduct.comm_tmul, Int.cast_smul_eq_zsmul]

/-- Tensor maps are determined by homogeneous pure tensors. -/
theorem tensor_hom_ext {W : Type} [AddCommGroup W] [Module k W]
    {f g : A.V ⊗[k] B.V →ₗ[k] W}
    (hfg : ∀ h q r s x y, x ∈ A.deg h q → y ∈ B.deg r s →
      f (x ⊗ₜ y) = g (x ⊗ₜ y)) : f = g :=
  (A.tensor B).hom_ext fun h q _ hx =>
    (tensorDeg_le A B (S := LinearMap.eqLocus f g)
      (fun a b x y hx hy => hfg a b (h - a) (q - b) x y hx hy)) hx

/-- Signed interchange preserves both total degrees. -/
theorem koszul_mem {h q : ℤ} {z : A.V ⊗[k] B.V}
    (hz : z ∈ (A.tensor B).deg h q) : koszul A B z ∈ (B.tensor A).deg h q :=
  (tensorDeg_le A B (S := ((B.tensor A).deg h q).comap (koszul A B))
    (fun a b x y hx hy => show koszul A B (x ⊗ₜ y) ∈ (B.tensor A).deg h q from
      (koszul_tmul A B hx hy).symm ▸
      zsmul_mem (tmul_mem_tensorDeg B A hy hx
        (sub_add_cancel h a) (sub_add_cancel q b)) _)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Koszul symmetry is compatible with the tensor differentials. -/
theorem koszul_comm : koszul A B ∘ₗ (A.tensor B).d =
    (B.tensor A).d ∘ₗ koszul A B := by
  refine tensor_hom_ext A B fun h q r s x y hx hy => ?_
  change koszul A B (A.d x ⊗ₜ y + A.sgn x ⊗ₜ B.d y) =
    (TensorProduct.map B.d LinearMap.id + TensorProduct.map B.sgn A.d :
      B.V ⊗[k] A.V →ₗ[k] B.V ⊗[k] A.V) (koszul A B (x ⊗ₜ y))
  rw [map_add, koszul_tmul A B (A.d_deg h q x hx) hy, A.sgn_deg h q x hx,
    ← TensorProduct.smul_tmul', map_zsmul, koszul_tmul A B hx (B.d_deg r s y hy),
    koszul_tmul A B hx hy, map_zsmul, LinearMap.add_apply,
    TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, B.sgn_deg r s y hy]
  simp only [add_mul, mul_add, one_mul, mul_one, Int.negOnePow_add, Units.val_mul,
    mul_smul, smul_add, ← TensorProduct.smul_tmul']
  rw [smul_comm (Int.negOnePow h : ℤ) (Int.negOnePow (h * r) : ℤ),
    negOnePow_smul_smul, add_comm]

/-- Koszul interchange as a degree-preserving chain map. -/
def koszulHom : Hom (A.tensor B) (B.tensor A) where
  f := koszul A B
  comm := koszul_comm A B
  deg_le _ _ _ hz := koszul_mem A B hz

end ExoticS4.GComplex
