import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The Künneth formula in the lowest degree

For linear maps `f : V₁ → W₁` and `g : V₂ → W₂` over a field, the common kernel of `f ⊗ 1` and
`1 ⊗ g` on `V₁ ⊗ V₂` is `ker f ⊗ ker g`.

This is the form of the Künneth formula needed to identify `H⁰_δ` of a tensor product of
complexes with chains in `δ ≥ 0` (their lowest cohomology is the kernel of the differential on
`δ = 0`), as in "Recovery of the annular Homs", paper X, lines 4115-4127, where the cut complex
restricted to track-respecting matchings is compared with the tensor product of the annular Hom
complexes.  It is a first step only: the comparison itself is the Eilenberg-Zilber theorem for
normalized bars, which is not formalized here.
-/

namespace ExoticS4.PlanarHom

open TensorProduct

variable {k : Type*} [Field k] {V₁ W₁ V₂ W₂ : Type*} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₁] [Module k W₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₂] [Module k W₂]

/-- **Künneth in the lowest degree**: `ker (f ⊗ 1) ∩ ker (1 ⊗ g) = ker f ⊗ ker g`. -/
theorem ker_rTensor_inf_ker_lTensor (f : V₁ →ₗ[k] W₁) (g : V₂ →ₗ[k] W₂) :
    LinearMap.ker (f.rTensor V₂) ⊓ LinearMap.ker (g.lTensor V₁) =
      LinearMap.range (TensorProduct.map (LinearMap.ker f).subtype (LinearMap.ker g).subtype) := by
  have ex1 : Function.Exact ((LinearMap.ker f).subtype.rTensor V₂) (f.rTensor V₂) :=
    Module.Flat.rTensor_exact V₂ (LinearMap.exact_subtype_ker_map f)
  have ex2 : Function.Exact ((LinearMap.ker g).subtype.lTensor (LinearMap.ker f))
      (g.lTensor (LinearMap.ker f)) :=
    Module.Flat.lTensor_exact _ (LinearMap.exact_subtype_ker_map g)
  have inj : Function.Injective ((LinearMap.ker f).subtype.rTensor W₂) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  apply le_antisymm
  · rintro x ⟨hx1, hx2⟩
    obtain ⟨y, rfl⟩ := (ex1 x).1 (LinearMap.mem_ker.1 hx1)
    have hy : g.lTensor (LinearMap.ker f) y = 0 := by
      apply inj
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor]
      exact LinearMap.mem_ker.1 hx2
    obtain ⟨z, rfl⟩ := (ex2 y).1 hy
    refine ⟨z, ?_⟩
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  · rintro _ ⟨z, rfl⟩
    constructor
    · refine LinearMap.mem_ker.2 ?_
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
      have : f ∘ₗ (LinearMap.ker f).subtype = 0 := LinearMap.comp_ker_subtype f
      rw [this, TensorProduct.map_zero_left, LinearMap.zero_apply]
    · refine LinearMap.mem_ker.2 ?_
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
      have : g ∘ₗ (LinearMap.ker g).subtype = 0 := LinearMap.comp_ker_subtype g
      rw [this, TensorProduct.map_zero_right, LinearMap.zero_apply]

end ExoticS4.PlanarHom
