/-
Ported from the OpenAI mathematics library (https://github.com/openai/math),
file `lean/OAI/AlgebraicTopology/NestedSubspaces.lean`,
which is released under the Apache 2.0 license.
Changes: imports renamed; proofs adapted from Lean v4.34.1 to this repository's toolchain.
-/
module

public import ExoticS4.Lib.HomotopySphere.VanKampen.SubspacePaths
public import ExoticS4.Lib.HomotopySphere.VanKampen.UniversalProperty

-- This file is ported machine-written code; the Mathlib style linters are not enforced on it.
set_option linter.mathlibStandardSet false
set_option linter.style.longLine false

namespace OAI

@[expose] public section

/-!
# Nested subspaces
-/
namespace AlgebraicTopology
open VanKampen
open scoped VanKampen unitInterval Function
open Set

noncomputable section

/-- The subset of `t` whose underlying points belong to `s`. -/
abbrev subtypePreimage {X : Type*} (s t : Set X) : Set t := (Subtype.val : t → X) ⁻¹' s
def nestedSubtypeHomeomorph {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t) :
    subtypePreimage s t ≃ₜ s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end
end AlgebraicTopology

end

end OAI
