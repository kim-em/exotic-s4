module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# A Tor class lost by ordinary coefficient balancing

For the one-object category with Hom algebra `A = k[ε]` and both caps the residue
field, the first three unnormalized ground-bar groups are `k`, `A`, `A ⊗[k] A`.
The two cap faces in length one cancel. In length two the image is the span of
the boundaries of pure words, since pure tensors span. The infinitesimal
coordinate detects the class of `1[ε]1`. Balancing that same word over `A`
annihilates it before passing to homology (F 3014–3017).
-/

@[expose] public section

namespace ExoticS4.GroundBarBalancing

open TensorProduct
open scoped DualNumber

variable {k : Type*} [Field k]

/-- The augmentation of the dual numbers on each residue cap. -/
abbrev residue : DualNumber k →ₗ[k] k :=
  (TrivSqZeroExt.fstHom k k k).toLinearMap

set_option maxSynthPendingDepth 6 in
/-- Alternating sum of the two residue actions and middle multiplication on
length-two ground-field words (F 3014–3019). -/
noncomputable def groundD₂ :
    DualNumber k ⊗[k] DualNumber k →ₗ[k] DualNumber k :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map residue LinearMap.id -
    LinearMap.mul' k _ +
    (TensorProduct.rid k _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id residue

private theorem groundD₂_tmul (a b : DualNumber k) :
    groundD₂ (a ⊗ₜ[k] b) = a.fst • b - a * b + b.fst • a := by
  simp [groundD₂, residue]

private theorem snd_comp_groundD₂ :
    TrivSqZeroExt.sndHom k k ∘ₗ groundD₂ = 0 := by
  apply TensorProduct.ext'
  simp [groundD₂_tmul, mul_comm]

/-- The first ground-field differential vanishes for the two residue caps.
Its degree-one homology is therefore the cokernel of `groundD₂` (F 3014–3017). -/
theorem groundD₁_eq_zero :
    (residue - residue : DualNumber k →ₗ[k] k) = 0 := sub_self _

/-- The cycle `1[ε]1` gives a nonzero degree-one class (F 3014–3017). -/
theorem ground_eps_ne_zero :
    (LinearMap.range (groundD₂ (k := k))).mkQ ε ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  simpa [LinearMap.comp_apply, hx] using LinearMap.congr_fun (snd_comp_groundD₂ (k := k)) x

/-- In the raw coefficient bar the levels identify with the residue field.
The quotient on `1[a]1` is the residue of `a`, and on `1[a|b]1` it is the
product of the residues. The coefficient differential from length two is the
identity, so this is the comparison's chain map square (F 3014–3017). -/
theorem residue_comp_groundD₂ :
    residue ∘ₗ groundD₂ (k := k) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map residue residue := by
  apply TensorProduct.ext'
  simp [groundD₂_tmul, residue, mul_comm]

section Coefficients

local instance : Algebra (DualNumber k) k := TrivSqZeroExt.algebraBase k k

/-- The same pure word after the canonical quotient to ordinary coefficient
tensors. Moving the middle scalar onto a residue cap kills it (F 3014–3017). -/
theorem balanced_eps_eq_zero :
    (1 : k) ⊗ₜ[DualNumber k] ((ε : DualNumber k) ⊗ₜ[DualNumber k] (1 : k)) = 0 := by
  have h : (ε : DualNumber k) ⊗ₜ[DualNumber k] (1 : k) = 0 := by
    apply (TensorProduct.lid (DualNumber k) k).injective
    rw [TensorProduct.lid_tmul, map_zero]
    exact zero_mul (1 : k)
  rw [h, TensorProduct.tmul_zero]

end Coefficients

end ExoticS4.GroundBarBalancing
