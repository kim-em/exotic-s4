/-
The Lie algebra statement behind X Lemma 7.9: `H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`.
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Algebra.Lie.Cohomology.Relative.Basic

/-!
# Relative cohomology of the polynomial current algebra of `𝔰𝔩₂`

This file states the Lie algebra input of the algebraic route to X Lemma 7.9 (paper X, lines
4830-4832) described in `ExoticS4/Lib/ArcGroup/STATUS.md`:

  `Hⁿ(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0` for `n > 0`, in characteristic zero,

the relative Chevalley-Eilenberg cohomology (`TauCeti.LieModule.Cohomology.relativeCohomology`)
of the polynomial current algebra `𝔰𝔩₂[u] = k[u] ⊗ 𝔰𝔩₂` relative to the constant currents, with
trivial coefficients. The relative cochains are `Hom_{𝔰𝔩₂}(⋀ⁿ(u 𝔰𝔩₂[u]), k)`.

The statement `RelativeCurrentCohomologyVanishes k` is a `Prop`-valued definition; it is proved
for fields of characteristic zero as `relativeCurrentCohomologyVanishes` in
`ExoticS4/Lib/ArcGroup/RelativeVanishing.lean`. The proof is a contracting homotopy in each
loop-rotation weight `w > 0`: with `∂` the Koszul boundary of `u⁻¹ 𝔰𝔩₂[u⁻¹]` transported by the
residue pairing with the trace form,

  `d ∂ + ∂ d = 2 w - ½ Ω`

on the weight `w` part of `⋀(u 𝔰𝔩₂[u])^*`, where `Ω = e f + f e + ½ h²` is the Casimir operator of
the constant `𝔰𝔩₂`. On `𝔰𝔩₂`-invariants `Ω = 0`, so `∂ / (2 w)` contracts the weight `w` part of
the relative complex. This is the affine case of Kostant's Laplacian formula (Garland-Lepowsky,
Invent. Math. 34 (1976)); the identity was checked by exact computation for `w ≤ 5`
(`ExoticS4/Lib/ArcGroup/laplacian_check.py`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup

variable (k : Type) [Field k]

/-- The polynomial current algebra `𝔰𝔩₂[u] = k[u] ⊗ 𝔰𝔩₂`, a Lie algebra over `k`. -/
abbrev PolyCurrents : Type := Polynomial k ⊗[k] LieAlgebra.SpecialLinear.sl (Fin 2) k

/-- The constant currents `1 ⊗ 𝔰𝔩₂ ⊆ 𝔰𝔩₂[u]`. -/
def constCurrents : LieSubalgebra k (PolyCurrents k) where
  __ := LinearMap.range
    (TensorProduct.mk k (Polynomial k) (LieAlgebra.SpecialLinear.sl (Fin 2) k) 1)
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆, by simp [LieAlgebra.ExtendScalars.bracket_tmul]⟩

/-- **`H^{>0}(𝔰𝔩₂[u], 𝔰𝔩₂; k) = 0`**: the relative Lie algebra cohomology of the polynomial
current algebra of `𝔰𝔩₂` relative to the constant currents, with trivial coefficients, vanishes
in positive degrees. Proved in characteristic zero as `relativeCurrentCohomologyVanishes`. -/
def RelativeCurrentCohomologyVanishes : Prop :=
  ∀ n : ℕ, CategoryTheory.Limits.IsZero
    (relativeCohomology k (TrivialLieModule k (PolyCurrents k) k) (constCurrents k) (n + 1))

end ExoticS4.ArcGroup
