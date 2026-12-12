/-
Finite-dimensional `sl₂`-representation cohomology and splitting quartet over any field of
characteristic zero: Casimir Fitting splitting, Whitehead's first and second lemmas, Weyl's
complete reducibility theorem, Cartier–Levi splitting for abelian extensions, and first-jet
representation rigidity.
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Whitehead's Lemmas, Weyl's Complete Reducibility, and Levi Splitting for `sl₂`

Pure-Mathlib algebraic library supporting Paper X §8.3 and §8.6: the complete finite-dimensional
`sl₂`-cohomology and splitting quartet over any `[Field K] [CharZero K]` (without assuming
algebraic closure).

## Main contents

1. **`Sl2 K`, `Sl2Module K V`, `Sl2Hom`, `Sl2Submodule`, and bridge to `sl (Fin 2) K`**:
   * Standard `sl₂` basis `(sl2E, sl2F, sl2H)` in `Sl2 K := LieAlgebra.SpecialLinear.sl (Fin 2) K`,
     with `IsSl2Triple` witness and coordinate decomposition.
   * `Sl2Module K V` (triple `E, F, H : Module.End K V` satisfying `[H, E] = 2E`, `[H, F] = -2F`,
     `[E, F] = H`), canonical equivalence `Sl2Module.equivLieHom` with Lie algebra representations
     `Sl2 K →ₗ⁅K⁆ Module.End K V`, plus trivial, adjoint, internal Hom, submodule, and quotient
     constructions.
2. **Doubled Casimir operator and Fitting splitting (`casimirOp`, `casimirFittingSplit`)**:
   * `casimirOp = 2 • (E * F) + 2 • (F * E) + H * H`, commuting with `E, F, H` and natural under
     `Sl2Hom`.
   * Elementary char-0 proof (no algebraic closure needed) that `E` and `F` are nilpotent on any
     finite-dimensional `Sl2Module`, and that nilpotence of `casimirOp` forces the module to be
     trivial (`casimir_nilpotent_implies_trivial`).
   * `casimirFittingSplit`: for any finite-dimensional `Sl2Module K V`, `V` decomposes as the
     direct sum of `Sl2Submodule`s `M.invariants ⊕ M.casimirRange`, with `ker casimirOp =
     invariants` and `casimirOp` bijective on `M.casimirRange`.
3. **Whitehead's First Lemma (`whitehead_first_lemma`)**:
   * 1-cocycles `Z1`, 1-coboundaries `B1`, first cohomology `H1`, the 1-cocycle Casimir coboundary
     identity (`casimir_cocycle1_identity`), and `Subsingleton (H1 M)` for every finite-dimensional
     `Sl2Module K V` over `[Field K] [CharZero K]`.
4. **Weyl's Complete Reducibility Theorem (`weyl_complete_reducibility`, `shortExact_splits`)**:
   * Every `Sl2Submodule` of a finite-dimensional `Sl2Module` admits an `sl₂`-equivariant
     retraction and complementary `Sl2Submodule`.
   * Every short exact sequence of finite-dimensional `Sl2Module`s splits `sl₂`-equivariantly.
5. **Whitehead's Second Lemma (`whitehead_second_lemma`)**:
   * Alternating 2-cochains `Sl2TwoCochain`, 2-cocycles `Z2`, 2-coboundaries `B2`, second
     cohomology `H2`, the 2-cocycle Casimir coboundary identity (`casimir_cocycle2_identity`),
     and `Subsingleton (H2 M)` for every finite-dimensional `Sl2Module K V`.
6. **Cartier–Levi Splitting & Malcev–Harish-Chandra Uniqueness
   (`levi_splitting_abelian_extension`, `levi_section_unique_up_to_exp_ad`)**:
   * Any Lie algebra extension `0 → A → g → sl₂ → 0` with finite-dimensional abelian kernel `A`
     admits a Lie algebra section `s : Sl2 K →ₗ⁅K⁆ g`.
   * Any two Lie algebra sections are conjugate by the automorphism `expAd π b : y ↦ y + ⁅b, y⁆`
     for some `b ∈ A`.
7. **First-Jet Representation Rigidity (`firstJet_section_conjugate_to_const`)**:
   * Any first-order dual-numbers deformation `ρ_ε(x) = ρ₀(x) + ε δ(x)` of a finite-dimensional
     `sl₂`-representation `ρ₀` is conjugate by `1 + ε A` (`A ∈ End K V`) to the constant
     representation `ρ₀`.
-/

@[expose] public noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ExoticS4.Sl2WhiteheadLevi

/-! ### Section 1: The matrix Lie algebra `sl₂(K)` and standard basis -/

/-- The special linear Lie algebra `sl₂(K)` of traceless `2 × 2` matrices over `K`. -/
abbrev Sl2 (K : Type*) [CommRing K] := LieAlgebra.SpecialLinear.sl (Fin 2) K

section Sl2Basis

variable {K : Type*} [CommRing K]

/-- The upper-triangular generator `E = !![0, 1; 0, 0]` of `sl₂(K)`. -/
def sl2E : Sl2 K :=
  ⟨!![0, 1; 0, 0], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_two])⟩

/-- The lower-triangular generator `F = !![0, 0; 1, 0]` of `sl₂(K)`. -/
def sl2F : Sl2 K :=
  ⟨!![0, 0; 1, 0], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_two])⟩

/-- The Cartan generator `H = !![1, 0; 0, -1]` of `sl₂(K)`. -/
def sl2H : Sl2 K :=
  ⟨!![1, 0; 0, -1], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_two])⟩

@[simp]
lemma sl2E_val : (sl2E (K := K)).val = !![0, 1; 0, 0] := rfl

@[simp]
lemma sl2F_val : (sl2F (K := K)).val = !![0, 0; 1, 0] := rfl

@[simp]
lemma sl2H_val : (sl2H (K := K)).val = !![1, 0; 0, -1] := rfl

lemma sl2_bracket_H_E : ⁅(sl2H (K := K)), (sl2E (K := K))⁆ = (2 : K) • (sl2E (K := K)) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_smul]

lemma sl2_bracket_H_F : ⁅(sl2H (K := K)), (sl2F (K := K))⁆ = -((2 : K) • (sl2F (K := K))) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_smul, sub_eq_add_neg]

lemma sl2_bracket_E_F : ⁅(sl2E (K := K)), (sl2F (K := K))⁆ = (sl2H (K := K)) := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma sl2_bracket_E_H : ⁅(sl2E (K := K)), (sl2H (K := K))⁆ = -((2 : K) • (sl2E (K := K))) := by
  rw [← lie_skew, sl2_bracket_H_E]

lemma sl2_bracket_F_H : ⁅(sl2F (K := K)), (sl2H (K := K))⁆ = (2 : K) • (sl2F (K := K)) := by
  rw [← lie_skew, sl2_bracket_H_F, neg_neg]

lemma sl2_bracket_F_E : ⁅(sl2F (K := K)), (sl2E (K := K))⁆ = -(sl2H (K := K)) := by
  rw [← lie_skew, sl2_bracket_E_F]

/-- `(sl2H, sl2E, sl2F)` is an `IsSl2Triple` in `Sl2 K` whenever `K` is nontrivial. -/
lemma isSl2Triple_sl2 [Nontrivial K] : IsSl2Triple (sl2H (K := K)) sl2E sl2F where
  h_ne_zero := by
    intro h
    have h00 := congr_arg (fun x : Sl2 K => x.val 0 0) h
    simp at h00
  lie_e_f := sl2_bracket_E_F
  lie_h_e_nsmul := by rw [sl2_bracket_H_E, two_smul, two_smul]
  lie_h_f_nsmul := by rw [sl2_bracket_H_F, two_smul, two_smul]

/-- Coordinate decomposition of any element of `sl₂(K)` in the `(E, F, H)` basis. -/
lemma sl2_decomp (x : Sl2 K) :
    x = (x.val 0 1) • sl2E + (x.val 1 0) • sl2F + (x.val 0 0) • sl2H := by
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.mp x.property
  have h11 : x.val 1 1 = -(x.val 0 0) := eq_neg_of_add_eq_zero_right htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

/-- Coordinate extraction linear functional for the `E`-component on `sl₂(K)`. -/
def sl2CoordE : Sl2 K →ₗ[K] K where
  toFun x := x.val 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate extraction linear functional for the `F`-component on `sl₂(K)`. -/
def sl2CoordF : Sl2 K →ₗ[K] K where
  toFun x := x.val 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate extraction linear functional for the `H`-component on `sl₂(K)`. -/
def sl2CoordH : Sl2 K →ₗ[K] K where
  toFun x := x.val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Construct a `K`-linear map out of `sl₂(K)` by specifying its values on `(sl2E, sl2F, sl2H)`. -/
def sl2LinearMap {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) : Sl2 K →ₗ[K] V :=
  sl2CoordE.smulRight vE + sl2CoordF.smulRight vF + sl2CoordH.smulRight vH

@[simp]
lemma sl2LinearMap_apply {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) (x : Sl2 K) :
    sl2LinearMap vE vF vH x = (x.val 0 1) • vE + (x.val 1 0) • vF + (x.val 0 0) • vH := rfl

lemma sl2LinearMap_E {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) :
    sl2LinearMap vE vF vH (sl2E (K := K)) = vE := by simp

lemma sl2LinearMap_F {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) :
    sl2LinearMap vE vF vH (sl2F (K := K)) = vF := by simp

lemma sl2LinearMap_H {V : Type*} [AddCommGroup V] [Module K V] (vE vF vH : V) :
    sl2LinearMap vE vF vH (sl2H (K := K)) = vH := by simp

/-- Two `K`-linear maps out of `sl₂(K)` are equal iff they agree on `sl2E`, `sl2F`, `sl2H`. -/
lemma sl2LinearMap_ext {V : Type*} [AddCommGroup V] [Module K V] {f g : Sl2 K →ₗ[K] V}
    (hE : f sl2E = g sl2E) (hF : f sl2F = g sl2F) (hH : f sl2H = g sl2H) : f = g := by
  ext x
  rw [sl2_decomp x]
  simp [map_add, map_smul, hE, hF, hH]

end Sl2Basis

/-! ### Section 2: `Sl2Module`, `Sl2Hom`, `Sl2Submodule`, and bridge to `sl (Fin 2) K` -/

/-- A representation of `sl₂(K)` on a `K`-module `V`, given by three endomorphisms `E, F, H`
satisfying `[H, E] = 2E`, `[H, F] = -2F`, and `[E, F] = H`. -/
structure Sl2Module (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Raising operator `E`. -/
  E : Module.End K V
  /-- Lowering operator `F`. -/
  F : Module.End K V
  /-- Cartan operator `H`. -/
  H : Module.End K V
  /-- Commutation relation `H * E - E * H = 2 • E`. -/
  comm_H_E : H * E - E * H = (2 : K) • E
  /-- Commutation relation `H * F - F * H = -(2 • F)`. -/
  comm_H_F : H * F - F * H = -((2 : K) • F)
  /-- Commutation relation `E * F - F * E = H`. -/
  comm_E_F : E * F - F * E = H

namespace Sl2Module

section Basic

variable {K V W U : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

@[ext]
lemma ext {M₁ M₂ : Sl2Module K V} (hE : M₁.E = M₂.E) (hF : M₁.F = M₂.F) (hH : M₁.H = M₂.H) :
    M₁ = M₂ := by
  cases M₁; cases M₂; simp only [mk.injEq]; exact ⟨hE, hF, hH⟩

lemma HE_eq (M : Sl2Module K V) : M.H * M.E = M.E * M.H + (2 : K) • M.E := by
  have := M.comm_H_E
  exact eq_add_of_sub_eq' this

lemma HF_eq (M : Sl2Module K V) : M.H * M.F = M.F * M.H - (2 : K) • M.F := by
  have := M.comm_H_F
  rw [sub_eq_iff_eq_add] at this
  rw [this, sub_eq_add_neg, add_comm]

lemma EF_eq (M : Sl2Module K V) : M.E * M.F = M.F * M.E + M.H :=
  eq_add_of_sub_eq' M.comm_E_F

lemma FE_eq (M : Sl2Module K V) : M.F * M.E = M.E * M.F - M.H := by
  rw [M.EF_eq, add_sub_cancel_right]

lemma HE_apply (M : Sl2Module K V) (v : V) :
    M.H (M.E v) = M.E (M.H v) + (2 : K) • M.E v := by
  have h := congr_arg (fun f : Module.End K V => f v) M.HE_eq
  simpa [mul_apply_eq_comp] using h

lemma EH_apply (M : Sl2Module K V) (v : V) :
    M.E (M.H v) = M.H (M.E v) - (2 : K) • M.E v := by
  rw [M.HE_apply, add_sub_cancel_right]

lemma HF_apply (M : Sl2Module K V) (v : V) :
    M.H (M.F v) = M.F (M.H v) - (2 : K) • M.F v := by
  have h := congr_arg (fun f : Module.End K V => f v) M.HF_eq
  simpa [mul_apply_eq_comp] using h

lemma FH_apply (M : Sl2Module K V) (v : V) :
    M.F (M.H v) = M.H (M.F v) + (2 : K) • M.F v := by
  rw [M.HF_apply, sub_add_cancel]

lemma EF_apply (M : Sl2Module K V) (v : V) :
    M.E (M.F v) = M.F (M.E v) + M.H v := by
  have h := congr_arg (fun f : Module.End K V => f v) M.EF_eq
  simpa [mul_apply_eq_comp] using h

lemma FE_apply (M : Sl2Module K V) (v : V) :
    M.F (M.E v) = M.E (M.F v) - M.H v := by
  rw [M.EF_apply, add_sub_cancel_right]

/-- The Cartan-involution twin `Sl2Module` obtained by swapping `E ↔ F` and `H ↦ -H`. -/
def symm (M : Sl2Module K V) : Sl2Module K V where
  E := M.F
  F := M.E
  H := -M.H
  comm_H_E := by
    have h := M.comm_H_F
    calc (-M.H) * M.F - M.F * (-M.H) = -(M.H * M.F - M.F * M.H) := by
          simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
      _ = (2 : K) • M.F := by rw [h, neg_neg]
  comm_H_F := by
    have h := M.comm_H_E
    calc (-M.H) * M.E - M.E * (-M.H) = -(M.H * M.E - M.E * M.H) := by
          simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
      _ = -((2 : K) • M.E) := by rw [h]
  comm_E_F := by
    calc M.F * M.E - M.E * M.F = -(M.E * M.F - M.F * M.E) := by abel
      _ = -M.H := by rw [M.comm_E_F]

/-- The `K`-linear action map `Sl2 K →ₗ[K] Module.End K V` attached to an `Sl2Module K V`. -/
def act (M : Sl2Module K V) : Sl2 K →ₗ[K] Module.End K V :=
  sl2LinearMap M.E M.F M.H

@[simp] lemma act_E (M : Sl2Module K V) : M.act sl2E = M.E := by simp [act]
@[simp] lemma act_F (M : Sl2Module K V) : M.act sl2F = M.F := by simp [act]
@[simp] lemma act_H (M : Sl2Module K V) : M.act sl2H = M.H := by simp [act]

lemma act_lie (M : Sl2Module K V) (x y : Sl2 K) :
    M.act ⁅x, y⁆ = M.act x * M.act y - M.act y * M.act x := by
  have hEF : M.act ⁅(sl2E (K := K)), sl2F⁆ = M.E * M.F - M.F * M.E := by
    rw [sl2_bracket_E_F, act_H, M.comm_E_F]
  have hFE : M.act ⁅(sl2F (K := K)), sl2E⁆ = M.F * M.E - M.E * M.F := by
    rw [sl2_bracket_F_E, map_neg, act_H, ← M.comm_E_F]; abel
  have hHE : M.act ⁅(sl2H (K := K)), sl2E⁆ = M.H * M.E - M.E * M.H := by
    rw [sl2_bracket_H_E, map_smul, act_E, M.comm_H_E]
  have hEH : M.act ⁅(sl2E (K := K)), sl2H⁆ = M.E * M.H - M.H * M.E := by
    rw [sl2_bracket_E_H, map_neg, map_smul, act_E, ← M.comm_H_E]; abel
  have hHF : M.act ⁅(sl2H (K := K)), sl2F⁆ = M.H * M.F - M.F * M.H := by
    rw [sl2_bracket_H_F, map_neg, map_smul, act_F, M.comm_H_F]
  have hFH : M.act ⁅(sl2F (K := K)), sl2H⁆ = M.F * M.H - M.H * M.F := by
    rw [sl2_bracket_F_H, map_smul, act_F]
    have := M.comm_H_F
    calc (2 : K) • M.F = -(M.H * M.F - M.F * M.H) := by rw [this, neg_neg]
      _ = M.F * M.H - M.H * M.F := by abel
  rw [sl2_decomp x, sl2_decomp y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, lie_self, map_zero,
    act_E, act_F, act_H, hEF, hFE, hHE, hEH, hHF, hFH, smul_zero, smul_sub, smul_add,
    smul_smul]
  have hmul : ∀ a b : K, a * b = b * a := mul_comm
  simp only [hmul (x.val 0 1) (y.val 1 0), hmul (x.val 0 1) (y.val 0 0),
    hmul (x.val 1 0) (y.val 0 0), hmul (x.val 0 1) (y.val 0 1),
    hmul (x.val 1 0) (y.val 1 0), hmul (x.val 0 0) (y.val 0 0),
    hmul (x.val 1 0) (y.val 0 1), hmul (x.val 0 0) (y.val 0 1),
    hmul (x.val 0 0) (y.val 1 0)]
  abel

/-- The Lie algebra representation `Sl2 K →ₗ⁅K⁆ Module.End K V` attached to an `Sl2Module K V`. -/
def toLieHom (M : Sl2Module K V) : Sl2 K →ₗ⁅K⁆ Module.End K V where
  toLinearMap := M.act
  map_lie' {x y} := M.act_lie x y

@[simp]
lemma toLieHom_apply (M : Sl2Module K V) (x : Sl2 K) : M.toLieHom x = M.act x := rfl

/-- Construct an `Sl2Module K V` from any Lie algebra representation
`ρ : Sl2 K →ₗ⁅K⁆ Module.End K V`. -/
def ofLieHom (ρ : Sl2 K →ₗ⁅K⁆ Module.End K V) : Sl2Module K V where
  E := ρ sl2E
  F := ρ sl2F
  H := ρ sl2H
  comm_H_E := by
    have h := ρ.map_lie sl2H sl2E
    rw [sl2_bracket_H_E, map_smul] at h
    exact h.symm
  comm_H_F := by
    have h := ρ.map_lie sl2H sl2F
    rw [sl2_bracket_H_F, map_neg, map_smul] at h
    exact h.symm
  comm_E_F := by
    have h := ρ.map_lie sl2E sl2F
    rw [sl2_bracket_E_F] at h
    exact h.symm

/-- Construct an `Sl2Module K V` from any Mathlib `LieModule K (Sl2 K) V`. -/
def ofLieModule [LieRingModule (Sl2 K) V] [LieModule K (Sl2 K) V] : Sl2Module K V :=
  ofLieHom (LieModule.toEnd K (Sl2 K) V)

/-- Canonical bijection between `Sl2Module K V` structures and Lie algebra representations
`Sl2 K →ₗ⁅K⁆ Module.End K V`. -/
def equivLieHom : Sl2Module K V ≃ (Sl2 K →ₗ⁅K⁆ Module.End K V) where
  toFun := toLieHom
  invFun := ofLieHom
  left_inv M := Sl2Module.ext (by simp [ofLieHom]) (by simp [ofLieHom]) (by simp [ofLieHom])
  right_inv ρ := by
    apply LieHom.ext
    intro x
    change (ofLieHom ρ).act x = ρ x
    rw [sl2_decomp x]
    simp [map_add, map_smul, ofLieHom]

lemma act_lie_apply (M : Sl2Module K V) (x y : Sl2 K) (v : V) :
    M.act ⁅x, y⁆ v = M.act x (M.act y v) - M.act y (M.act x v) := by
  have h := congr_arg (fun f : Module.End K V => f v) (M.act_lie x y)
  simpa [mul_apply_eq_comp] using h

/-- The trivial `Sl2Module K V` where `E = F = H = 0`. -/
def trivial (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] : Sl2Module K V where
  E := 0
  F := 0
  H := 0
  comm_H_E := by simp
  comm_H_F := by simp
  comm_E_F := by simp

@[simp]
lemma trivial_act (x : Sl2 K) : (trivial K V).act x = 0 := by
  rw [sl2_decomp x]; simp [trivial]

/-- The 3-dimensional adjoint `Sl2Module K (Sl2 K)` via `LieAlgebra.ad`. -/
def adjoint (K : Type*) [CommRing K] : Sl2Module K (Sl2 K) :=
  ofLieHom (LieAlgebra.ad K (Sl2 K))

/-- Internal Hom `Sl2Module` on `V →ₗ[K] W`: `(X · f)(v) = N.X (f v) - f (M.X v)`. -/
def hom (M : Sl2Module K V) (N : Sl2Module K W) : Sl2Module K (V →ₗ[K] W) where
  E :=
    { toFun := fun f => N.E.comp f - f.comp M.E
      map_add' := fun f g => by ext v; simp [sub_eq_add_neg]; abel
      map_smul' := fun c f => by ext v; simp [smul_sub] }
  F :=
    { toFun := fun f => N.F.comp f - f.comp M.F
      map_add' := fun f g => by ext v; simp [sub_eq_add_neg]; abel
      map_smul' := fun c f => by ext v; simp [smul_sub] }
  H :=
    { toFun := fun f => N.H.comp f - f.comp M.H
      map_add' := fun f g => by ext v; simp [sub_eq_add_neg]; abel
      map_smul' := fun c f => by ext v; simp [smul_sub] }
  comm_H_E := by
    ext f v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sub]
    rw [N.HE_apply, M.HE_apply, map_add, map_smul]
    simp only [smul_sub]
    abel
  comm_H_F := by
    ext f v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sub]
    rw [N.HF_apply, M.HF_apply, map_sub, map_smul]
    simp only [smul_sub]
    abel
  comm_E_F := by
    ext f v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, map_sub]
    rw [N.EF_apply, M.EF_apply, map_add]
    abel

lemma hom_act_apply (M : Sl2Module K V) (N : Sl2Module K W) (x : Sl2 K) (f : V →ₗ[K] W) (v : V) :
    (M.hom N).act x f v = N.act x (f v) - f (M.act x v) := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, act_E, act_F, act_H, LinearMap.add_apply, LinearMap.smul_apply]
  change (x.val 0 1) • (N.E (f v) - f (M.E v)) + (x.val 1 0) • (N.F (f v) - f (M.F v)) +
    (x.val 0 0) • (N.H (f v) - f (M.H v)) = _
  simp only [smul_sub]
  abel

end Basic

end Sl2Module

/-! ### Morphisms (`Sl2Hom`) and Submodules (`Sl2Submodule`) -/

/-- A morphism of `sl₂`-modules: a `K`-linear map intertwining `E`, `F`, and `H`. -/
structure Sl2Hom {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (M : Sl2Module K V) (N : Sl2Module K W) where
  /-- Underlying `K`-linear map. -/
  toLinearMap : V →ₗ[K] W
  /-- Intertwining with `E`. -/
  map_E : ∀ v, toLinearMap (M.E v) = N.E (toLinearMap v)
  /-- Intertwining with `F`. -/
  map_F : ∀ v, toLinearMap (M.F v) = N.F (toLinearMap v)
  /-- Intertwining with `H`. -/
  map_H : ∀ v, toLinearMap (M.H v) = N.H (toLinearMap v)

namespace Sl2Hom

variable {K V W U : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

instance {M : Sl2Module K V} {N : Sl2Module K W} : CoeFun (Sl2Hom M N) (fun _ => V → W) :=
  ⟨fun f => f.toLinearMap⟩

@[ext]
lemma ext {M : Sl2Module K V} {N : Sl2Module K W} {f g : Sl2Hom M N}
    (h : ∀ v, f v = g v) : f = g := by
  cases f; cases g; simp only [mk.injEq]; ext v; exact h v

lemma map_act {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) (x : Sl2 K) (v : V) :
    f (M.act x v) = N.act x (f v) := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
    LinearMap.add_apply, LinearMap.smul_apply]
  change (x.val 0 1) • f (M.E v) + (x.val 1 0) • f (M.F v) + (x.val 0 0) • f (M.H v) =
    (x.val 0 1) • N.E (f v) + (x.val 1 0) • N.F (f v) + (x.val 0 0) • N.H (f v)
  rw [f.map_E, f.map_F, f.map_H]

/-- Identity `Sl2Hom`. -/
def id (M : Sl2Module K V) : Sl2Hom M M where
  toLinearMap := LinearMap.id
  map_E _ := rfl
  map_F _ := rfl
  map_H _ := rfl

/-- Composition of `Sl2Hom`s. -/
def comp {M : Sl2Module K V} {N : Sl2Module K W} {P : Sl2Module K U}
    (g : Sl2Hom N P) (f : Sl2Hom M N) : Sl2Hom M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_E v := by simp [f.map_E, g.map_E]
  map_F v := by simp [f.map_F, g.map_F]
  map_H v := by simp [f.map_H, g.map_H]

end Sl2Hom

/-- An `sl₂`-submodule: a `K`-submodule preserved by `E`, `F`, and `H`. -/
structure Sl2Submodule {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (M : Sl2Module K V) where
  /-- Underlying `K`-submodule. -/
  toSubmodule : Submodule K V
  /-- Closure under `E`. -/
  map_E_mem : ∀ ⦃v⦄, v ∈ toSubmodule → M.E v ∈ toSubmodule
  /-- Closure under `F`. -/
  map_F_mem : ∀ ⦃v⦄, v ∈ toSubmodule → M.F v ∈ toSubmodule
  /-- Closure under `H`. -/
  map_H_mem : ∀ ⦃v⦄, v ∈ toSubmodule → M.H v ∈ toSubmodule

namespace Sl2Submodule

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

instance {M : Sl2Module K V} : SetLike (Sl2Submodule M) V where
  coe S := S.toSubmodule
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂; congr; exact SetLike.coe_injective h

@[ext]
lemma ext {M : Sl2Module K V} {S₁ S₂ : Sl2Submodule M} (h : S₁.toSubmodule = S₂.toSubmodule) :
    S₁ = S₂ := by
  cases S₁; cases S₂; congr

lemma mem_iff {M : Sl2Module K V} {S : Sl2Submodule M} {v : V} :
    v ∈ S ↔ v ∈ S.toSubmodule := Iff.rfl

lemma map_act_mem {M : Sl2Module K V} (S : Sl2Submodule M) (x : Sl2 K) {v : V} (hv : v ∈ S) :
    M.act x v ∈ S := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
    LinearMap.add_apply, LinearMap.smul_apply]
  exact S.toSubmodule.add_mem
    (S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ (S.map_E_mem hv))
      (S.toSubmodule.smul_mem _ (S.map_F_mem hv)))
    (S.toSubmodule.smul_mem _ (S.map_H_mem hv))

/-- Induced `Sl2Module` structure on an `Sl2Submodule`. -/
def toSl2Module {M : Sl2Module K V} (S : Sl2Submodule M) : Sl2Module K S.toSubmodule where
  E := M.E.restrict S.map_E_mem
  F := M.F.restrict S.map_F_mem
  H := M.H.restrict S.map_H_mem
  comm_H_E := by
    ext ⟨v, hv⟩
    simpa [mul_apply_eq_comp] using congr_arg (fun f : Module.End K V => f v) M.comm_H_E
  comm_H_F := by
    ext ⟨v, hv⟩
    simpa [mul_apply_eq_comp] using congr_arg (fun f : Module.End K V => f v) M.comm_H_F
  comm_E_F := by
    ext ⟨v, hv⟩
    simpa [mul_apply_eq_comp] using congr_arg (fun f : Module.End K V => f v) M.comm_E_F

/-- Canonical `Sl2Hom` inclusion of an `Sl2Submodule` into the ambient module. -/
def subtype {M : Sl2Module K V} (S : Sl2Submodule M) : Sl2Hom S.toSl2Module M where
  toLinearMap := S.toSubmodule.subtype
  map_E _ := rfl
  map_F _ := rfl
  map_H _ := rfl

lemma toSl2Module_act_coe {M : Sl2Module K V} (S : Sl2Submodule M) (x : Sl2 K)
    (v : S.toSubmodule) : ((S.toSl2Module.act x v) : V) = M.act x v.val := by
  exact S.subtype.map_act x v

/-- Induced `Sl2Module` structure on the quotient `V ⧸ S.toSubmodule`. -/
def quotientModule {M : Sl2Module K V} (S : Sl2Submodule M) :
    Sl2Module K (V ⧸ S.toSubmodule) where
  E := Submodule.mapQ S.toSubmodule S.toSubmodule M.E (fun _ hv => S.map_E_mem hv)
  F := Submodule.mapQ S.toSubmodule S.toSubmodule M.F (fun _ hv => S.map_F_mem hv)
  H := Submodule.mapQ S.toSubmodule S.toSubmodule M.H (fun _ hv => S.map_H_mem hv)
  comm_H_E := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on S.toSubmodule q fun v => ?_
    have h := congr_arg (fun f : Module.End K V => S.toSubmodule.mkQ (f v)) M.comm_H_E
    simpa [mul_apply_eq_comp] using h
  comm_H_F := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on S.toSubmodule q fun v => ?_
    have h := congr_arg (fun f : Module.End K V => S.toSubmodule.mkQ (f v)) M.comm_H_F
    simpa [mul_apply_eq_comp] using h
  comm_E_F := by
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on S.toSubmodule q fun v => ?_
    have h := congr_arg (fun f : Module.End K V => S.toSubmodule.mkQ (f v)) M.comm_E_F
    simpa [mul_apply_eq_comp] using h

/-- Canonical quotient projection `Sl2Hom M S.quotientModule`. -/
def mkQ {M : Sl2Module K V} (S : Sl2Submodule M) : Sl2Hom M S.quotientModule where
  toLinearMap := S.toSubmodule.mkQ
  map_E _ := rfl
  map_F _ := rfl
  map_H _ := rfl

/-- Zero `Sl2Submodule`. -/
def bot (M : Sl2Module K V) : Sl2Submodule M where
  toSubmodule := ⊥
  map_E_mem := by rintro v rfl; simp
  map_F_mem := by rintro v rfl; simp
  map_H_mem := by rintro v rfl; simp

/-- Top `Sl2Submodule`. -/
def top (M : Sl2Module K V) : Sl2Submodule M where
  toSubmodule := ⊤
  map_E_mem _ _ := trivial
  map_F_mem _ _ := trivial
  map_H_mem _ _ := trivial

/-- Intersection of two `Sl2Submodule`s. -/
def inf {M : Sl2Module K V} (S₁ S₂ : Sl2Submodule M) : Sl2Submodule M where
  toSubmodule := S₁.toSubmodule ⊓ S₂.toSubmodule
  map_E_mem _ h := ⟨S₁.map_E_mem h.1, S₂.map_E_mem h.2⟩
  map_F_mem _ h := ⟨S₁.map_F_mem h.1, S₂.map_F_mem h.2⟩
  map_H_mem _ h := ⟨S₁.map_H_mem h.1, S₂.map_H_mem h.2⟩

/-- Sum (supremum) of two `Sl2Submodule`s. -/
def sup {M : Sl2Module K V} (S₁ S₂ : Sl2Submodule M) : Sl2Submodule M where
  toSubmodule := S₁.toSubmodule ⊔ S₂.toSubmodule
  map_E_mem := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S₁.map_E_mem hv₁) (S₂.map_E_mem hv₂)
  map_F_mem := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S₁.map_F_mem hv₁) (S₂.map_F_mem hv₂)
  map_H_mem := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (S₁.map_H_mem hv₁) (S₂.map_H_mem hv₂)

/-- Kernel of an `Sl2Hom` as an `Sl2Submodule`. -/
def ker {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) : Sl2Submodule M where
  toSubmodule := LinearMap.ker f.toLinearMap
  map_E_mem v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change f (M.E v) = 0
    rw [f.map_E, hv, map_zero]
  map_F_mem v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change f (M.F v) = 0
    rw [f.map_F, hv, map_zero]
  map_H_mem v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change f (M.H v) = 0
    rw [f.map_H, hv, map_zero]

/-- Range of an `Sl2Hom` as an `Sl2Submodule`. -/
def range {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) : Sl2Submodule N where
  toSubmodule := LinearMap.range f.toLinearMap
  map_E_mem := by rintro _ ⟨v, rfl⟩; exact ⟨M.E v, f.map_E v⟩
  map_F_mem := by rintro _ ⟨v, rfl⟩; exact ⟨M.F v, f.map_F v⟩
  map_H_mem := by rintro _ ⟨v, rfl⟩; exact ⟨M.H v, f.map_H v⟩

end Sl2Submodule

namespace Sl2Module

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- The `sl₂`-invariant subspace `ker E ⊓ ker F ⊓ ker H`. -/
def invariants (M : Sl2Module K V) : Sl2Submodule M where
  toSubmodule := LinearMap.ker M.E ⊓ LinearMap.ker M.F ⊓ LinearMap.ker M.H
  map_E_mem v hv := by
    have hE : M.E v = 0 := hv.1.1
    rw [hE]
    exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩
  map_F_mem v hv := by
    have hF : M.F v = 0 := hv.1.2
    rw [hF]
    exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩
  map_H_mem v hv := by
    have hH : M.H v = 0 := hv.2
    rw [hH]
    exact ⟨⟨map_zero _, map_zero _⟩, map_zero _⟩

lemma mem_invariants_iff (M : Sl2Module K V) {v : V} :
    v ∈ M.invariants ↔ M.E v = 0 ∧ M.F v = 0 ∧ M.H v = 0 := by
  change (v ∈ LinearMap.ker M.E ∧ v ∈ LinearMap.ker M.F) ∧ v ∈ LinearMap.ker M.H ↔ _
  simp [and_assoc]

lemma mem_invariants_iff_forall_act (M : Sl2Module K V) {v : V} :
    v ∈ M.invariants ↔ ∀ x : Sl2 K, M.act x v = 0 := by
  rw [mem_invariants_iff]
  constructor
  · rintro ⟨hE, hF, hH⟩ x
    rw [sl2_decomp x]
    simp [map_add, map_smul, hE, hF, hH]
  · intro h
    exact ⟨by simpa using h sl2E, by simpa using h sl2F, by simpa using h sl2H⟩

lemma invariants_toSl2Module_act (M : Sl2Module K V) (x : Sl2 K) (v : M.invariants.toSubmodule) :
    M.invariants.toSl2Module.act x v = 0 := by
  apply Subtype.ext
  rw [Sl2Submodule.toSl2Module_act_coe]
  exact (M.mem_invariants_iff_forall_act.mp v.property) x

/-! ### Section 3: Doubled Casimir operator, nilpotence, and Fitting splitting -/

/-- The doubled Casimir endomorphism `C = 2 EF + 2 FE + H²`. -/
def casimirOp (M : Sl2Module K V) : Module.End K V :=
  (2 : K) • (M.E * M.F) + (2 : K) • (M.F * M.E) + M.H * M.H

lemma casimirOp_eq_FE (M : Sl2Module K V) :
    M.casimirOp = (4 : K) • (M.F * M.E) + M.H * M.H + (2 : K) • M.H := by
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [casimirOp, M.EF_eq, smul_add, h4, add_smul]
  abel

lemma casimirOp_eq_EF (M : Sl2Module K V) :
    M.casimirOp = (4 : K) • (M.E * M.F) + M.H * M.H - (2 : K) • M.H := by
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [casimirOp, M.FE_eq, smul_sub, h4, add_smul]
  abel

lemma casimirOp_apply (M : Sl2Module K V) (v : V) :
    M.casimirOp v = (2 : K) • M.E (M.F v) + (2 : K) • M.F (M.E v) + M.H (M.H v) := by
  simp [casimirOp, mul_apply_eq_comp]

lemma casimirOp_apply_FE (M : Sl2Module K V) (v : V) :
    M.casimirOp v = (4 : K) • M.F (M.E v) + M.H (M.H v) + (2 : K) • M.H v := by
  rw [M.casimirOp_eq_FE]
  simp [mul_apply_eq_comp]

lemma casimirOp_apply_EF (M : Sl2Module K V) (v : V) :
    M.casimirOp v = (4 : K) • M.E (M.F v) + M.H (M.H v) - (2 : K) • M.H v := by
  rw [M.casimirOp_eq_EF]
  simp [mul_apply_eq_comp]

/-- `casimirOp` commutes with `H`. -/
lemma casimirOp_comm_H (M : Sl2Module K V) : M.casimirOp * M.H = M.H * M.casimirOp := by
  ext v
  simp only [mul_apply_eq_comp, casimirOp_apply, map_add, map_smul]
  rw [M.HE_apply, M.HF_apply, M.HF_apply, M.HE_apply]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
  abel

/-- `casimirOp` commutes with `E`. -/
lemma casimirOp_comm_E (M : Sl2Module K V) : M.casimirOp * M.E = M.E * M.casimirOp := by
  ext v
  simp only [mul_apply_eq_comp, casimirOp_apply_FE, map_add, map_smul]
  rw [M.FE_apply (M.E v), M.HE_apply v, map_add, map_smul, M.HE_apply (M.H v), M.HE_apply v]
  simp only [smul_add, smul_sub, smul_smul]
  have h42 : (4 : K) * 2 = 2 * 2 + 2 * 2 := by norm_num
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [h42, h4]
  simp only [add_smul]
  abel

/-- `casimirOp` commutes with `F`. -/
lemma casimirOp_comm_F (M : Sl2Module K V) : M.casimirOp * M.F = M.F * M.casimirOp := by
  ext v
  simp only [mul_apply_eq_comp, casimirOp_apply_EF, map_add, map_sub, map_smul]
  rw [M.EF_apply (M.F v), M.HF_apply v, map_sub, map_smul, M.HF_apply (M.H v), M.HF_apply v]
  simp only [smul_add, smul_sub, smul_smul]
  have h42 : (4 : K) * 2 = 2 * 2 + 2 * 2 := by norm_num
  have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
  rw [h42, h4]
  simp only [add_smul]
  abel

/-- `casimirOp` commutes with `M.act x` for every `x : Sl2 K`. -/
lemma casimirOp_comm_act (M : Sl2Module K V) (x : Sl2 K) :
    M.casimirOp * M.act x = M.act x * M.casimirOp := by
  rw [sl2_decomp x]
  simp only [map_add, map_smul, act_E, act_F, act_H, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc]
  rw [M.casimirOp_comm_E, M.casimirOp_comm_F, M.casimirOp_comm_H]

/-- `casimirOp` as an `Sl2Hom M M`. -/
def casimirHom (M : Sl2Module K V) : Sl2Hom M M where
  toLinearMap := M.casimirOp
  map_E v := by
    have h := congr_arg (fun f : Module.End K V => f v) M.casimirOp_comm_E
    simpa [mul_apply_eq_comp] using h
  map_F v := by
    have h := congr_arg (fun f : Module.End K V => f v) M.casimirOp_comm_F
    simpa [mul_apply_eq_comp] using h
  map_H v := by
    have h := congr_arg (fun f : Module.End K V => f v) M.casimirOp_comm_H
    simpa [mul_apply_eq_comp] using h

/-- Naturality of `casimirOp` under `Sl2Hom`. -/
lemma casimirOp_natural {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N) (v : V) :
    f (M.casimirOp v) = N.casimirOp (f v) := by
  rw [M.casimirOp_apply, N.casimirOp_apply]
  rw [f.toLinearMap.map_add, f.toLinearMap.map_add,
    f.toLinearMap.map_smul, f.toLinearMap.map_smul]
  rw [f.map_E, f.map_F, f.map_F, f.map_E, f.map_H, f.map_H]

/-- Powers of `casimirOp` commute with `M.E`, `M.F`, `M.H`. -/
lemma casimirOp_pow_comm_E (M : Sl2Module K V) (n : ℕ) :
    M.casimirOp ^ n * M.E = M.E * M.casimirOp ^ n :=
  Commute.pow_left M.casimirOp_comm_E n

lemma casimirOp_pow_comm_F (M : Sl2Module K V) (n : ℕ) :
    M.casimirOp ^ n * M.F = M.F * M.casimirOp ^ n :=
  Commute.pow_left M.casimirOp_comm_F n

lemma casimirOp_pow_comm_H (M : Sl2Module K V) (n : ℕ) :
    M.casimirOp ^ n * M.H = M.H * M.casimirOp ^ n :=
  Commute.pow_left M.casimirOp_comm_H n

/-- `M.casimirOp ^ n` as an `Sl2Hom M M`. -/
def casimirPowHom (M : Sl2Module K V) (n : ℕ) : Sl2Hom M M where
  toLinearMap := M.casimirOp ^ n
  map_E v := by
    have h := congr_arg (fun f : Module.End K V => f v) (M.casimirOp_pow_comm_E n)
    simpa [mul_apply_eq_comp] using h
  map_F v := by
    have h := congr_arg (fun f : Module.End K V => f v) (M.casimirOp_pow_comm_F n)
    simpa [mul_apply_eq_comp] using h
  map_H v := by
    have h := congr_arg (fun f : Module.End K V => f v) (M.casimirOp_pow_comm_H n)
    simpa [mul_apply_eq_comp] using h

/-- The image of `casimirOp` as an `Sl2Submodule`. -/
def casimirRange (M : Sl2Module K V) : Sl2Submodule M :=
  Sl2Submodule.range M.casimirHom

/-- Commutation relation `H * E^n - E^n * H = (2n) • E^n`. -/
lemma comm_H_E_pow (M : Sl2Module K V) :
    ∀ n : ℕ, M.H * M.E ^ n - M.E ^ n * M.H = ((2 * n : ℕ) : K) • M.E ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := M.comm_H_E_pow n
    have hstep : M.H * M.E ^ (n + 1) - M.E ^ (n + 1) * M.H =
        (M.H * M.E ^ n - M.E ^ n * M.H) * M.E + M.E ^ n * (M.H * M.E - M.E * M.H) := by
      rw [pow_succ]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hstep, ih, M.comm_H_E, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- Commutation relation `H * F^n - F^n * H = -(2n) • F^n`. -/
lemma comm_H_F_pow (M : Sl2Module K V) (n : ℕ) :
    M.H * M.F ^ n - M.F ^ n * M.H = -(((2 * n : ℕ) : K) • M.F ^ n) := by
  have h := M.symm.comm_H_E_pow n
  change (-M.H) * M.F ^ n - M.F ^ n * (-M.H) = ((2 * n : ℕ) : K) • M.F ^ n at h
  have h' : -(M.H * M.F ^ n - M.F ^ n * M.H) = ((2 * n : ℕ) : K) • M.F ^ n := by
    convert h using 1
    simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
  exact neg_eq_iff_eq_neg.mp h'

/-- Fundamental lowering commutation identity:
`E * F^(n+1) - F^(n+1) * E = (n + 1) • (F^n * (H - n • 1))`. -/
lemma comm_E_F_pow_succ (M : Sl2Module K V) :
    ∀ n : ℕ, M.E * M.F ^ (n + 1) - M.F ^ (n + 1) * M.E =
      ((n + 1 : ℕ) : K) • (M.F ^ n * (M.H - (n : K) • 1))
  | 0 => by simp [M.comm_E_F]
  | n + 1 => by
    have ih := M.comm_E_F_pow_succ n
    have hstep : M.E * M.F ^ (n + 2) - M.F ^ (n + 2) * M.E =
        (M.E * M.F ^ (n + 1) - M.F ^ (n + 1) * M.E) * M.F +
          M.F ^ (n + 1) * (M.E * M.F - M.F * M.E) := by
      rw [pow_succ M.F (n + 1)]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hstep, ih, M.comm_E_F]
    have hHF : (M.H - (n : K) • 1) * M.F = M.F * (M.H - ((n + 2 : ℕ) : K) • 1) := by
      rw [sub_mul, M.HF_eq, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      rw [sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [smul_mul_assoc, mul_assoc, hHF, ← mul_assoc, ← pow_succ]
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul]
    have hc1 : ((n + 1 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) + (M.F ^ (n + 1)) (M.H v) =
        ((n + 2 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) := by
      have h : ((n + 2 : ℕ) : K) = ((n + 1 : ℕ) : K) + 1 := by push_cast; ring
      rw [h, add_smul, one_smul]
    have hc2 : ((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K) =
        ((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K) := mul_comm _ _
    rw [hc2]
    calc
      ((n + 1 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) -
          (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) • (M.F ^ (n + 1)) v +
          (M.F ^ (n + 1)) (M.H v)
        = (((n + 1 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) + (M.F ^ (n + 1)) (M.H v)) -
          (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) • (M.F ^ (n + 1)) v := by abel
      _ = ((n + 2 : ℕ) : K) • (M.F ^ (n + 1)) (M.H v) -
          (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) • (M.F ^ (n + 1)) v := by rw [hc1]

/-- Consequence of `comm_E_F_pow_succ` on vectors in `ker E`. -/
lemma E_F_pow_succ_apply_of_kerE (M : Sl2Module K V) {v : V} (hv : M.E v = 0) (n : ℕ) :
    M.E ((M.F ^ (n + 1)) v) = ((n + 1 : ℕ) : K) • (M.F ^ n) (M.H v - (n : K) • v) := by
  have h := congr_arg (fun f : Module.End K V => f v) (M.comm_E_F_pow_succ n)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, hv, map_zero, sub_zero] at h
  exact h

end Sl2Module

/-! ### Finite-dimensional char-0 structure theory (`casimirFittingSplit`) -/

namespace Sl2Module

section CharZeroFinDim

variable {K V : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]

/-- On any finite-dimensional `Sl2Module` over a characteristic-zero field, `M.E` is nilpotent. -/
lemma isNilpotent_E [FiniteDimensional K V] (M : Sl2Module K V) : IsNilpotent M.E := by
  by_contra hnot
  have hne : ∀ n : ℕ, M.E ^ n ≠ 0 := fun n hn => hnot ⟨n, hn⟩
  let adH : Module.End K (Module.End K V) :=
    { toFun := fun X => M.H * X - X * M.H
      map_add' := fun X Y => by simp [mul_add, add_mul]; abel
      map_smul' := fun c X => by simp [smul_sub] }
  let d := Module.finrank K (Module.End K V)
  let μ : Fin (d + 1) → K := fun n => ((2 * (n : ℕ) : ℕ) : K)
  have hμ : Function.Injective μ := by
    intro i j hij
    have hnat : 2 * (i : ℕ) = 2 * (j : ℕ) := Nat.cast_injective hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by norm_num) hnat)
  let v : Fin (d + 1) → Module.End K V := fun n => M.E ^ (n : ℕ)
  have heig : ∀ i : Fin (d + 1), adH.HasEigenvector (μ i) (v i) := by
    intro i
    refine ⟨?_, hne i⟩
    rw [Module.End.mem_eigenspace_iff]
    exact M.comm_H_E_pow i
  have hli : LinearIndependent K v := adH.eigenvectors_linearIndependent' μ hμ v heig
  have hle : Fintype.card (Fin (d + 1)) ≤ d := hli.fintype_card_le_finrank
  simp at hle

/-- On any finite-dimensional `Sl2Module` over a characteristic-zero field, `M.F` is nilpotent. -/
lemma isNilpotent_F [FiniteDimensional K V] (M : Sl2Module K V) : IsNilpotent M.F :=
  M.symm.isNilpotent_E

/-- A nonzero vector in `ker E` cannot be an `H`-eigenvector with eigenvalue `-2`. -/
lemma eq_zero_of_kerE_of_H_eq_neg_two [FiniteDimensional K V] (M : Sl2Module K V)
    {v : V} (hE : M.E v = 0) (hH : M.H v = -((2 : K) • v)) : v = 0 := by
  by_contra hv
  obtain ⟨N, hN⟩ := M.isNilpotent_F
  have hex : ∃ k : ℕ, (M.F ^ k) v = 0 := ⟨N, by rw [hN]; rfl⟩
  classical
  let k := Nat.find hex
  have hk : (M.F ^ k) v = 0 := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero] at hk
    exact hv hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  have hFm_ne : (M.F ^ m) v ≠ 0 := Nat.find_min hex (by omega)
  have hFm1 : (M.F ^ (m + 1)) v = 0 := by rwa [← Nat.succ_eq_add_one, ← hm]
  have hcalc := M.E_F_pow_succ_apply_of_kerE hE m
  rw [hFm1, map_zero, hH] at hcalc
  have hsub : -((2 : K) • v) - (m : K) • v = (-((m + 2 : ℕ) : K)) • v := by
    rw [sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring
  rw [hsub, map_smul, smul_smul] at hcalc
  have hcoeff : ((m + 1 : ℕ) : K) * -((m + 2 : ℕ) : K) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  exact hFm_ne ((smul_eq_zero.mp hcalc.symm).resolve_left hcoeff)

/-- A vector in `ker E ∩ ker H` is automatically killed by `F`, hence is `sl₂`-invariant. -/
lemma F_eq_zero_of_kerE_kerH [FiniteDimensional K V] (M : Sl2Module K V)
    {v : V} (hE : M.E v = 0) (hH : M.H v = 0) : M.F v = 0 := by
  by_contra hFv
  obtain ⟨N, hN⟩ := M.isNilpotent_F
  have hex : ∃ k : ℕ, (M.F ^ k) v = 0 := ⟨N, by rw [hN]; rfl⟩
  classical
  let k := Nat.find hex
  have hk : (M.F ^ k) v = 0 := Nat.find_spec hex
  have hkge2 : 2 ≤ k := by
    by_contra hlt
    interval_cases k
    · simp only [pow_zero, one_apply_eq_self] at hk
      rw [hk, map_zero] at hFv; exact hFv rfl
    · simp only [pow_one] at hk
      exact hFv hk
  let m := k - 1
  have hm_pos : 0 < m := by omega
  have hm_succ : m + 1 = k := by omega
  have hFm_ne : (M.F ^ m) v ≠ 0 := Nat.find_min hex (by omega)
  have hFm1 : (M.F ^ (m + 1)) v = 0 := by rwa [hm_succ]
  have hcalc := M.E_F_pow_succ_apply_of_kerE hE m
  rw [hFm1, map_zero, hH, zero_sub, ← neg_smul, map_smul, smul_smul] at hcalc
  have hcoeff : ((m + 1 : ℕ) : K) * -(m : K) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
  exact hFm_ne ((smul_eq_zero.mp hcalc.symm).resolve_left hcoeff)

omit [CharZero K] in
/-- Any nilpotent endomorphism on a nontrivial module has a nonzero kernel element. -/
private lemma exists_ne_zero_map_eq_zero_of_isNilpotent {E : Type*} [AddCommGroup E] [Module K E]
    (f : Module.End K E) (hf : IsNilpotent f) {x : E} (hx : x ≠ 0) :
    ∃ y : E, y ≠ 0 ∧ f y = 0 := by
  obtain ⟨N, hN⟩ := hf
  have hex : ∃ k : ℕ, (f ^ k) x = 0 := ⟨N, by rw [hN]; rfl⟩
  classical
  let k := Nat.find hex
  have hk : (f ^ k) x = 0 := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero] at hk
    exact hx hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  refine ⟨(f ^ m) x, Nat.find_min hex (by omega), ?_⟩
  have : (f ^ (m + 1)) x = 0 := by rwa [← Nat.succ_eq_add_one, ← hm]
  rwa [pow_succ', mul_apply_eq_comp] at this

/-- If `casimirOp` is nilpotent on a finite-dimensional nontrivial `Sl2Module`, then
`M.invariants` is nontrivial. -/
lemma exists_ne_zero_invariants_of_casimir_nilpotent [FiniteDimensional K V] (M : Sl2Module K V)
    (hC : IsNilpotent M.casimirOp) (hne : ∃ v : V, v ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ v ∈ M.invariants := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨w, hw_ne, hw_E⟩ := exists_ne_zero_map_eq_zero_of_isNilpotent M.E M.isNilpotent_E hv₀
  have hH_kerE : ∀ x ∈ LinearMap.ker M.E, M.H x ∈ LinearMap.ker M.E := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [M.EH_apply, hx, map_zero, smul_zero, sub_zero]
  let hRes : Module.End K (LinearMap.ker M.E) := M.H.restrict hH_kerE
  let hShift : Module.End K (LinearMap.ker M.E) := hRes + (2 : K) • (1 : Module.End K _)
  have hC_on_kerE : ∀ (n : ℕ) (x : LinearMap.ker M.E),
      (((hRes * hShift) ^ n) x : V) = (M.casimirOp ^ n) x.val := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp]
      have h1 : (((hRes * hShift) ^ n) x : V) = (M.casimirOp ^ n) x.val := ih x
      have hxE : M.E (((hRes * hShift) ^ n) x).val = 0 :=
        (((hRes * hShift) ^ n) x).property
      change M.H (M.H (((hRes * hShift) ^ n) x).val +
        (2 : K) • (((hRes * hShift) ^ n) x).val) = M.casimirOp ((M.casimirOp ^ n) x.val)
      rw [map_add, map_smul, M.casimirOp_apply_FE, ← h1, hxE, map_zero, smul_zero, zero_add]
  obtain ⟨k, hk⟩ := hC
  have hprod_zero : hShift ^ k * hRes ^ k = 0 := by
    have hcomm : Commute hRes hShift := by
      rw [Commute, SemiconjBy]
      dsimp only [hShift]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← Commute.mul_pow hcomm.symm, hcomm.symm.eq]
    ext x
    have h := hC_on_kerE k x
    rw [hk] at h
    simpa using h
  have hinj : Function.Injective hShift := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply Subtype.ext
    have hHx : M.H x.val = -((2 : K) • x.val) := by
      have := congr_arg Subtype.val hx
      exact eq_neg_of_add_eq_zero_left this
    exact M.eq_zero_of_kerE_of_H_eq_neg_two x.property hHx
  have hRes_nilp : IsNilpotent hRes := by
    have hinjPow : ∀ m : ℕ, Function.Injective (hShift ^ m) := by
      intro m
      induction m with
      | zero => exact Function.injective_id
      | succ m ihm =>
        rw [pow_succ']
        exact hinj.comp ihm
    refine ⟨k, ?_⟩
    ext x
    have h0 : (hShift ^ k) ((hRes ^ k) x) = 0 := by
      have := congr_arg (fun f : Module.End K (LinearMap.ker M.E) => f x) hprod_zero
      simpa [mul_apply_eq_comp] using this
    have hx0 : (hRes ^ k) x = 0 := hinjPow k (by simpa using h0)
    exact congr_arg Subtype.val hx0
  have hw_sub_ne : (⟨w, hw_E⟩ : LinearMap.ker M.E) ≠ 0 := by
    intro h; exact hw_ne (congr_arg Subtype.val h)
  obtain ⟨u, hu_ne, hu_H⟩ := exists_ne_zero_map_eq_zero_of_isNilpotent hRes hRes_nilp hw_sub_ne
  have hu_val_ne : u.val ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hu_E : M.E u.val = 0 := u.property
  have hu_H' : M.H u.val = 0 := congr_arg Subtype.val hu_H
  have hu_F : M.F u.val = 0 := M.F_eq_zero_of_kerE_kerH hu_E hu_H'
  exact ⟨u.val, hu_val_ne, M.mem_invariants_iff.mpr ⟨hu_E, hu_F, hu_H'⟩⟩

/-- **Nilpotent Casimir forces trivial action**: if `M.casimirOp` is nilpotent on a
finite-dimensional `Sl2Module K V` over `[Field K] [CharZero K]`, then `M.E = 0`, `M.F = 0`,
and `M.H = 0`. -/
theorem casimir_nilpotent_implies_trivial [FiniteDimensional K V] (M : Sl2Module K V)
    (hC : IsNilpotent M.casimirOp) : M.E = 0 ∧ M.F = 0 ∧ M.H = 0 := by
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (N : Sl2Module K W), Module.finrank K W ≤ n → IsNilpotent N.casimirOp →
      N.E = 0 ∧ N.F = 0 ∧ N.H = 0 from
    h (Module.finrank K V) V M le_rfl hC
  intro n
  induction n with
  | zero =>
    intro W _ _ _ N hdim _
    have : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hdim)
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro W _ _ _ N hdim hCN
    by_cases htriv : ∀ w : W, w = 0
    · have : Subsingleton W := subsingleton_of_forall_eq 0 htriv
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · push Not at htriv
      obtain ⟨v₀, hv₀_ne, hv₀_inv⟩ := N.exists_ne_zero_invariants_of_casimir_nilpotent hCN htriv
      let Q := N.invariants.quotientModule
      have hpos : 0 < Module.finrank K N.invariants.toSubmodule := by
        rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨v₀, hv₀_inv⟩, 0, fun h => hv₀_ne (congr_arg Subtype.val h)⟩⟩
      have hdimQ : Module.finrank K (W ⧸ N.invariants.toSubmodule) ≤ n := by
        have hadd := Submodule.finrank_quotient_add_finrank N.invariants.toSubmodule
        omega
      have hCQ : IsNilpotent Q.casimirOp := by
        obtain ⟨k, hk⟩ := hCN
        refine ⟨k, ?_⟩
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on N.invariants.toSubmodule q fun w => ?_
        have hnat : ∀ m : ℕ,
            N.invariants.mkQ ((N.casimirOp ^ m) w) = (Q.casimirOp ^ m) (N.invariants.mkQ w) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
              N.casimirOp_natural N.invariants.mkQ, ihm]
        have h := hnat k
        rw [hk] at h
        simpa [Sl2Submodule.mkQ] using h.symm
      obtain ⟨hQE, hQF, hQH⟩ := ih (W ⧸ N.invariants.toSubmodule) Q hdimQ hCQ
      have hE_inv : ∀ w : W, N.E w ∈ N.invariants := by
        intro w
        have hq : N.invariants.toSubmodule.mkQ (N.E w) = 0 := by
          have h1 : Q.E (N.invariants.toSubmodule.mkQ w) = 0 := by rw [hQE]; rfl
          exact h1
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hF_inv : ∀ w : W, N.F w ∈ N.invariants := by
        intro w
        have hq : N.invariants.toSubmodule.mkQ (N.F w) = 0 := by
          have h1 : Q.F (N.invariants.toSubmodule.mkQ w) = 0 := by rw [hQF]; rfl
          exact h1
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hH_zero : N.H = 0 := by
        ext w
        have hEF : N.E (N.F w) = 0 := (N.mem_invariants_iff.mp (hF_inv w)).1
        have hFE : N.F (N.E w) = 0 := (N.mem_invariants_iff.mp (hE_inv w)).2.1
        have h := congr_arg (fun f : Module.End K W => f w) N.comm_E_F
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, hEF, hFE, sub_self] at h
        exact h.symm
      have hE_zero : N.E = 0 := by
        ext w
        have h := congr_arg (fun f : Module.End K W => f w) N.comm_H_E
        rw [hH_zero] at h
        simp only [zero_mul, mul_zero, sub_self, LinearMap.zero_apply, LinearMap.smul_apply] at h
        exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
      have hF_zero : N.F = 0 := by
        ext w
        have h := congr_arg (fun f : Module.End K W => f w) N.comm_H_F
        rw [hH_zero] at h
        simp only [zero_mul, mul_zero, sub_self, LinearMap.zero_apply, LinearMap.neg_apply,
          LinearMap.smul_apply] at h
        have h2 : (2 : K) • N.F w = 0 := neg_eq_zero.mp h.symm
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      exact ⟨hE_zero, hF_zero, hH_zero⟩

/-- On any finite-dimensional `Sl2Module` over `[Field K] [CharZero K]`, `ker (casimirOp ^ n) =
invariants` for every `n ≥ 1`. -/
lemma ker_casimirOp_pow_eq_invariants [FiniteDimensional K V] (M : Sl2Module K V)
    {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.ker (M.casimirOp ^ n) = M.invariants.toSubmodule := by
  let W₀ : Sl2Submodule M := Sl2Submodule.ker (M.casimirPowHom n)
  have hC_nilp : IsNilpotent W₀.toSl2Module.casimirOp := by
    refine ⟨n, ?_⟩
    ext ⟨v, hv⟩
    have hpow : ∀ m : ℕ, ((W₀.toSl2Module.casimirOp ^ m) ⟨v, hv⟩ : V) = (M.casimirOp ^ m) v := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        have := W₀.toSl2Module.casimirOp_natural W₀.subtype ((W₀.toSl2Module.casimirOp ^ m) ⟨v, hv⟩)
        simpa [Sl2Submodule.subtype, ihm] using this
    rw [hpow n]
    exact hv
  obtain ⟨hE, hF, hH⟩ := casimir_nilpotent_implies_trivial W₀.toSl2Module hC_nilp
  apply le_antisymm
  · intro v hv
    rw [← Sl2Submodule.mem_iff, M.mem_invariants_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact congr_arg Subtype.val (congr_arg (fun f : Module.End K W₀.toSubmodule => f ⟨v, hv⟩) hE)
    · exact congr_arg Subtype.val (congr_arg (fun f : Module.End K W₀.toSubmodule => f ⟨v, hv⟩) hF)
    · exact congr_arg Subtype.val (congr_arg (fun f : Module.End K W₀.toSubmodule => f ⟨v, hv⟩) hH)
  · intro v hv
    rw [LinearMap.mem_ker]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_one, mul_apply_eq_comp]
    obtain ⟨hEv, hFv, hHv⟩ := M.mem_invariants_iff.mp hv
    have hCv : M.casimirOp v = 0 := by simp [M.casimirOp_apply, hEv, hFv, hHv]
    rw [hCv, map_zero]

/-- `ker M.casimirOp = M.invariants`. -/
theorem casimir_ker_eq_invariants [FiniteDimensional K V] (M : Sl2Module K V) :
    LinearMap.ker M.casimirOp = M.invariants.toSubmodule := by
  simpa using M.ker_casimirOp_pow_eq_invariants (n := 1) le_rfl

/-- **Casimir Fitting Splitting**: on any finite-dimensional `Sl2Module K V` over
`[Field K] [CharZero K]`, `M.invariants` and `M.casimirRange` are complementary submodules. -/
theorem casimirFittingSplit [FiniteDimensional K V] (M : Sl2Module K V) :
    IsCompl M.invariants.toSubmodule M.casimirRange.toSubmodule := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp M.casimirOp.eventually_isCompl_ker_pow_range_pow
  let k := max N 1
  have hk_ge : N ≤ k := le_max_left N 1
  have hk_pos : 1 ≤ k := le_max_right N 1
  have hcomp : IsCompl (LinearMap.ker (M.casimirOp ^ k)) (LinearMap.range (M.casimirOp ^ k)) :=
    hN k hk_ge
  have hker : LinearMap.ker (M.casimirOp ^ k) = M.invariants.toSubmodule :=
    M.ker_casimirOp_pow_eq_invariants hk_pos
  have hrange : LinearMap.range (M.casimirOp ^ k) = M.casimirRange.toSubmodule := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk_pos
      rw [hm, pow_succ', mul_apply_eq_comp]
      exact ⟨(M.casimirOp ^ m) v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have htop : v ∈ LinearMap.ker (M.casimirOp ^ k) ⊔ LinearMap.range (M.casimirOp ^ k) := by
        rw [hcomp.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨v₀, hv₀, v₁, ⟨w, rfl⟩, rfl⟩
      rw [hker] at hv₀
      obtain ⟨hE, hF, hH⟩ := M.mem_invariants_iff.mp hv₀
      have hCv₀ : M.casimirOp v₀ = 0 := by simp [M.casimirOp_apply, hE, hF, hH]
      change M.casimirOp (v₀ + (M.casimirOp ^ k) w) ∈ LinearMap.range (M.casimirOp ^ k)
      rw [map_add, hCv₀, zero_add]
      refine ⟨M.casimirOp w, ?_⟩
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  rwa [hker, hrange] at hcomp

/-- `casimirOp` restricts to a bijection on `M.casimirRange`. -/
theorem casimirOp_bijective_on_casimirRange [FiniteDimensional K V] (M : Sl2Module K V) :
    Function.Bijective M.casimirRange.toSl2Module.casimirOp := by
  have hinj : Function.Injective M.casimirRange.toSl2Module.casimirOp := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨v, hv⟩ hzero
    apply Subtype.ext
    have hCv : M.casimirOp v = 0 := by
      have hnat := M.casimirRange.toSl2Module.casimirOp_natural M.casimirRange.subtype ⟨v, hv⟩
      rw [LinearMap.mem_ker] at hzero
      rw [hzero, map_zero] at hnat
      exact hnat.symm
    have hv_inv : v ∈ M.invariants.toSubmodule := by
      rw [← M.casimir_ker_eq_invariants]
      exact hCv
    have hv_bot : v ∈ M.invariants.toSubmodule ⊓ M.casimirRange.toSubmodule := ⟨hv_inv, hv⟩
    rw [M.casimirFittingSplit.inf_eq_bot] at hv_bot
    exact hv_bot
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [CharZero K] in
/-- Complementary projections onto `p` and `q` sum to the identity. -/
private lemma projectionOnto_add_symm {p q : Submodule K V} (h : IsCompl p q) (v : V) :
    (p.projectionOnto q h v).val + (q.projectionOnto p h.symm v).val = v := by
  have htop : v ∈ p ⊔ q := by rw [h.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, map_add,
    Submodule.projectionOnto_apply_of_mem_left h ha,
    Submodule.projectionOnto_apply_of_mem_right h hb,
    Submodule.projectionOnto_apply_of_mem_right h.symm ha,
    Submodule.projectionOnto_apply_of_mem_left h.symm hb]
  simp

/-- The `sl₂`-equivariant projection onto `M.invariants` along `M.casimirRange`. -/
def projInvariants [FiniteDimensional K V] (M : Sl2Module K V) :
    Sl2Hom M M.invariants.toSl2Module where
  toLinearMap := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule
    M.casimirFittingSplit
  map_E v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hEv : M.E v = (M.invariants.toSl2Module.E (p v)).val +
        (M.casimirRange.toSl2Module.E (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : p (M.invariants.toSl2Module.E (p v)).val = M.invariants.toSl2Module.E (p v) :=
      Submodule.projectionOnto_apply_left hcomp (M.invariants.toSl2Module.E (p v))
    have hright : p (M.casimirRange.toSl2Module.E (q v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp
        (M.casimirRange.toSl2Module.E (q v)).property
    change p (M.E v) = M.invariants.toSl2Module.E (p v)
    rw [hEv, map_add, hleft, hright, add_zero]
  map_F v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hFv : M.F v = (M.invariants.toSl2Module.F (p v)).val +
        (M.casimirRange.toSl2Module.F (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : p (M.invariants.toSl2Module.F (p v)).val = M.invariants.toSl2Module.F (p v) :=
      Submodule.projectionOnto_apply_left hcomp (M.invariants.toSl2Module.F (p v))
    have hright : p (M.casimirRange.toSl2Module.F (q v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp
        (M.casimirRange.toSl2Module.F (q v)).property
    change p (M.F v) = M.invariants.toSl2Module.F (p v)
    rw [hFv, map_add, hleft, hright, add_zero]
  map_H v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hHv : M.H v = (M.invariants.toSl2Module.H (p v)).val +
        (M.casimirRange.toSl2Module.H (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : p (M.invariants.toSl2Module.H (p v)).val = M.invariants.toSl2Module.H (p v) :=
      Submodule.projectionOnto_apply_left hcomp (M.invariants.toSl2Module.H (p v))
    have hright : p (M.casimirRange.toSl2Module.H (q v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp
        (M.casimirRange.toSl2Module.H (q v)).property
    change p (M.H v) = M.invariants.toSl2Module.H (p v)
    rw [hHv, map_add, hleft, hright, add_zero]

/-- The `sl₂`-equivariant projection onto `M.casimirRange` along `M.invariants`. -/
def projCasimirRange [FiniteDimensional K V] (M : Sl2Module K V) :
    Sl2Hom M M.casimirRange.toSl2Module where
  toLinearMap := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule
    M.casimirFittingSplit.symm
  map_E v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hEv : M.E v = (M.invariants.toSl2Module.E (p v)).val +
        (M.casimirRange.toSl2Module.E (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : q (M.invariants.toSl2Module.E (p v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp.symm
        (M.invariants.toSl2Module.E (p v)).property
    have hright : q (M.casimirRange.toSl2Module.E (q v)).val = M.casimirRange.toSl2Module.E (q v) :=
      Submodule.projectionOnto_apply_left hcomp.symm (M.casimirRange.toSl2Module.E (q v))
    change q (M.E v) = M.casimirRange.toSl2Module.E (q v)
    rw [hEv, map_add, hleft, hright, zero_add]
  map_F v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hFv : M.F v = (M.invariants.toSl2Module.F (p v)).val +
        (M.casimirRange.toSl2Module.F (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : q (M.invariants.toSl2Module.F (p v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp.symm
        (M.invariants.toSl2Module.F (p v)).property
    have hright : q (M.casimirRange.toSl2Module.F (q v)).val = M.casimirRange.toSl2Module.F (q v) :=
      Submodule.projectionOnto_apply_left hcomp.symm (M.casimirRange.toSl2Module.F (q v))
    change q (M.F v) = M.casimirRange.toSl2Module.F (q v)
    rw [hFv, map_add, hleft, hright, zero_add]
  map_H v := by
    have hcomp := M.casimirFittingSplit
    let p := M.invariants.toSubmodule.projectionOnto M.casimirRange.toSubmodule hcomp
    let q := M.casimirRange.toSubmodule.projectionOnto M.invariants.toSubmodule hcomp.symm
    have hv : v = (p v).val + (q v).val := (projectionOnto_add_symm hcomp v).symm
    have hHv : M.H v = (M.invariants.toSl2Module.H (p v)).val +
        (M.casimirRange.toSl2Module.H (q v)).val := by
      conv_lhs => rw [hv]
      rw [map_add]; rfl
    have hleft : q (M.invariants.toSl2Module.H (p v)).val = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcomp.symm
        (M.invariants.toSl2Module.H (p v)).property
    have hright : q (M.casimirRange.toSl2Module.H (q v)).val = M.casimirRange.toSl2Module.H (q v) :=
      Submodule.projectionOnto_apply_left hcomp.symm (M.casimirRange.toSl2Module.H (q v))
    change q (M.H v) = M.casimirRange.toSl2Module.H (q v)
    rw [hHv, map_add, hleft, hright, zero_add]

lemma projInvariants_add_projCasimirRange [FiniteDimensional K V] (M : Sl2Module K V) (v : V) :
    (M.projInvariants v).val + (M.projCasimirRange v).val = v :=
  projectionOnto_add_symm M.casimirFittingSplit v

/-- The inverse of `casimirOp` on `M.casimirRange` as an `Sl2Hom`. -/
def casimirRangeInv [FiniteDimensional K V] (M : Sl2Module K V) :
    Sl2Hom M.casimirRange.toSl2Module M.casimirRange.toSl2Module :=
  let e := LinearEquiv.ofBijective M.casimirRange.toSl2Module.casimirOp
    M.casimirOp_bijective_on_casimirRange
  { toLinearMap := e.symm.toLinearMap
    map_E := fun v => by
      apply e.injective
      change M.casimirRange.toSl2Module.casimirOp (e.symm (M.casimirRange.toSl2Module.E v)) =
        M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.E (e.symm v))
      have hcomm := M.casimirRange.toSl2Module.casimirHom.map_E (e.symm v)
      change M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.E (e.symm v)) =
        M.casimirRange.toSl2Module.E (M.casimirRange.toSl2Module.casimirOp (e.symm v)) at hcomm
      rw [hcomm]
      exact (e.apply_symm_apply _).trans (congr_arg _ (e.apply_symm_apply v).symm)
    map_F := fun v => by
      apply e.injective
      change M.casimirRange.toSl2Module.casimirOp (e.symm (M.casimirRange.toSl2Module.F v)) =
        M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.F (e.symm v))
      have hcomm := M.casimirRange.toSl2Module.casimirHom.map_F (e.symm v)
      change M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.F (e.symm v)) =
        M.casimirRange.toSl2Module.F (M.casimirRange.toSl2Module.casimirOp (e.symm v)) at hcomm
      rw [hcomm]
      exact (e.apply_symm_apply _).trans (congr_arg _ (e.apply_symm_apply v).symm)
    map_H := fun v => by
      apply e.injective
      change M.casimirRange.toSl2Module.casimirOp (e.symm (M.casimirRange.toSl2Module.H v)) =
        M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.H (e.symm v))
      have hcomm := M.casimirRange.toSl2Module.casimirHom.map_H (e.symm v)
      change M.casimirRange.toSl2Module.casimirOp (M.casimirRange.toSl2Module.H (e.symm v)) =
        M.casimirRange.toSl2Module.H (M.casimirRange.toSl2Module.casimirOp (e.symm v)) at hcomm
      rw [hcomm]
      exact (e.apply_symm_apply _).trans (congr_arg _ (e.apply_symm_apply v).symm) }

lemma casimirRangeInv_casimirOp [FiniteDimensional K V] (M : Sl2Module K V)
    (v : M.casimirRange.toSubmodule) :
    M.casimirRangeInv (M.casimirRange.toSl2Module.casimirOp v) = v := by
  let e := LinearEquiv.ofBijective M.casimirRange.toSl2Module.casimirOp
    M.casimirOp_bijective_on_casimirRange
  exact e.symm_apply_apply v

end CharZeroFinDim

end Sl2Module

/-! ### Section 4: Whitehead's First Lemma (`H¹(sl₂, V) = 0`) -/

section WhiteheadFirst

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Predicate for a 1-cocycle `d : Sl2 K →ₗ[K] V` with respect to `M : Sl2Module K V`. -/
def IsOneCocycle (M : Sl2Module K V) (d : Sl2 K →ₗ[K] V) : Prop :=
  ∀ x y : Sl2 K, d ⁅x, y⁆ = M.act x (d y) - M.act y (d x)

/-- The `K`-submodule of 1-cocycles `Z¹(sl₂, M)`. -/
def Z1 (M : Sl2Module K V) : Submodule K (Sl2 K →ₗ[K] V) where
  carrier := {d | IsOneCocycle M d}
  add_mem' := by
    intro d₁ d₂ h₁ h₂ x y
    simp only [LinearMap.add_apply, map_add, h₁ x y, h₂ x y]
    abel
  zero_mem' := by intro x y; simp
  smul_mem' := by
    intro c d h x y
    simp only [LinearMap.smul_apply, map_smul, h x y, smul_sub]

/-- The 0-coboundary differential `d⁰ : V →ₗ[K] (Sl2 K →ₗ[K] V)`. -/
def d0 (M : Sl2Module K V) : V →ₗ[K] (Sl2 K →ₗ[K] V) where
  toFun v :=
    { toFun := fun x => M.act x v
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul] }
  map_add' v w := by ext x; simp
  map_smul' c v := by ext x; simp

@[simp]
lemma d0_apply (M : Sl2Module K V) (v : V) (x : Sl2 K) : d0 M v x = M.act x v := rfl

/-- The `K`-submodule of 1-coboundaries `B¹(sl₂, M)`. -/
def B1 (M : Sl2Module K V) : Submodule K (Sl2 K →ₗ[K] V) :=
  LinearMap.range (d0 M)

lemma B1_le_Z1 (M : Sl2Module K V) : B1 M ≤ Z1 M := by
  rintro _ ⟨v, rfl⟩ x y
  exact M.act_lie_apply x y v

/-- The first Lie algebra cohomology `H¹(sl₂, M) := Z¹(sl₂, M) ⧸ B¹(sl₂, M)`. -/
abbrev H1 (M : Sl2Module K V) :=
  Z1 M ⧸ (B1 M).comap (Z1 M).subtype

/-- **1-cocycle Casimir coboundary identity**: for any 1-cocycle `d ∈ Z1 M`,
`M.casimirOp (d x) = M.act x (2 • E (d F) + 2 • F (d E) + H (d H))`. -/
theorem casimir_cocycle1_identity (M : Sl2Module K V) {d : Sl2 K →ₗ[K] V} (hd : d ∈ Z1 M)
    (x : Sl2 K) :
    M.casimirOp (d x) =
      M.act x ((2 : K) • M.E (d sl2F) + (2 : K) • M.F (d sl2E) + M.H (d sl2H)) := by
  set w := (2 : K) • M.E (d sl2F) + (2 : K) • M.F (d sl2E) + M.H (d sl2H)
  have hHE_d : M.E (d sl2H) = M.H (d sl2E) - (2 : K) • d sl2E := by
    have h := hd sl2H sl2E
    rw [sl2_bracket_H_E, map_smul, M.act_H, M.act_E] at h
    calc M.E (d sl2H) = M.H (d sl2E) - (M.H (d sl2E) - M.E (d sl2H)) := by abel
      _ = M.H (d sl2E) - (2 : K) • d sl2E := by rw [← h]
  have hHF_d : M.F (d sl2H) = M.H (d sl2F) + (2 : K) • d sl2F := by
    have h := hd sl2H sl2F
    rw [sl2_bracket_H_F, map_neg, map_smul, M.act_H, M.act_F] at h
    have h' : M.H (d sl2F) - M.F (d sl2H) = -((2 : K) • d sl2F) := h.symm
    calc M.F (d sl2H) = M.H (d sl2F) - (M.H (d sl2F) - M.F (d sl2H)) := by abel
      _ = M.H (d sl2F) + (2 : K) • d sl2F := by rw [h', sub_neg_eq_add]
  have hEF_d : d sl2H = M.E (d sl2F) - M.F (d sl2E) := by
    have h := hd sl2E sl2F
    rwa [sl2_bracket_E_F, M.act_E, M.act_F] at h
  have h_H : M.casimirOp (d sl2H) = M.H w := by
    rw [M.casimirOp_apply]
    simp only [w, map_add, map_smul]
    rw [M.HE_apply (d sl2F), M.HF_apply (d sl2E)]
    have h1 : M.H (d sl2F) = M.F (d sl2H) - (2 : K) • d sl2F := by rw [hHF_d]; abel
    have h2 : M.H (d sl2E) = M.E (d sl2H) + (2 : K) • d sl2E := by rw [hHE_d]; abel
    rw [h1, h2]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    abel
  have h_E : M.casimirOp (d sl2E) = M.E w := by
    rw [M.casimirOp_apply_EF]
    simp only [w, map_add, map_smul]
    have hEF' : M.E (d sl2F) = d sl2H + M.F (d sl2E) := by rw [hEF_d]; abel
    rw [hEF', map_add, M.EH_apply (d sl2H), hHE_d]
    simp only [map_sub, map_smul, smul_add, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel
  have h_F : M.casimirOp (d sl2F) = M.F w := by
    rw [M.casimirOp_apply_FE]
    simp only [w, map_add, map_smul]
    have hFE' : M.F (d sl2E) = M.E (d sl2F) - d sl2H := by rw [hEF_d]; abel
    rw [hFE', map_sub, M.FH_apply (d sl2H), hHF_d]
    simp only [map_add, map_smul, smul_add, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel
  rw [sl2_decomp x]
  simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
    LinearMap.add_apply, LinearMap.smul_apply, h_E, h_F, h_H]

/-- Pushforward of a 1-cocycle along an `Sl2Hom`. -/
lemma isOneCocycle_comp {W : Type*} [AddCommGroup W] [Module K W]
    {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N)
    {d : Sl2 K →ₗ[K] V} (hd : d ∈ Z1 M) :
    f.toLinearMap.comp d ∈ Z1 N := by
  intro x y
  simp only [LinearMap.comp_apply, hd x y, map_sub]
  rw [f.map_act, f.map_act]

end WhiteheadFirst

section WhiteheadFirstField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Every 1-cocycle into a finite-dimensional `Sl2Module` over `[Field K] [CharZero K]` is a
1-coboundary. -/
theorem exists_coboundary_of_isOneCocycle [FiniteDimensional K V] (M : Sl2Module K V)
    {d : Sl2 K →ₗ[K] V} (hd : d ∈ Z1 M) :
    ∃ v : V, ∀ x : Sl2 K, d x = M.act x v := by
  let d₀ := M.projInvariants.toLinearMap.comp d
  let d₁ := M.projCasimirRange.toLinearMap.comp d
  have hd₀ : d₀ ∈ Z1 M.invariants.toSl2Module := isOneCocycle_comp M.projInvariants hd
  have hd₁ : d₁ ∈ Z1 M.casimirRange.toSl2Module := isOneCocycle_comp M.projCasimirRange hd
  have hd₀_zero : d₀ = 0 := by
    have hbr : ∀ x y : Sl2 K, d₀ ⁅x, y⁆ = 0 := by
      intro x y
      rw [hd₀ x y, M.invariants_toSl2Module_act, M.invariants_toSl2Module_act, sub_self]
    apply sl2LinearMap_ext
    · have h := hbr sl2H sl2E
      rw [sl2_bracket_H_E, map_smul] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    · have h := hbr sl2H sl2F
      rw [sl2_bracket_H_F, map_neg, map_smul, neg_eq_zero] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    · have h := hbr sl2E sl2F
      rwa [sl2_bracket_E_F] at h
  let w₁ : M.casimirRange.toSubmodule :=
    (2 : K) • M.casimirRange.toSl2Module.E (d₁ sl2F) +
    (2 : K) • M.casimirRange.toSl2Module.F (d₁ sl2E) +
    M.casimirRange.toSl2Module.H (d₁ sl2H)
  let v₁ : M.casimirRange.toSubmodule := M.casimirRangeInv w₁
  refine ⟨v₁.val, fun x => ?_⟩
  have hsplit := M.projInvariants_add_projCasimirRange (d x)
  have h0 : (M.projInvariants (d x)).val = 0 := by
    have : d₀ x = 0 := by rw [hd₀_zero]; rfl
    exact congr_arg Subtype.val this
  rw [h0, zero_add] at hsplit
  have hC := casimir_cocycle1_identity M.casimirRange.toSl2Module hd₁ x
  have hd₁_eq : d₁ x = M.casimirRange.toSl2Module.act x v₁ := by
    calc d₁ x = M.casimirRangeInv (M.casimirRange.toSl2Module.casimirOp (d₁ x)) :=
          (M.casimirRangeInv_casimirOp (d₁ x)).symm
      _ = M.casimirRangeInv (M.casimirRange.toSl2Module.act x w₁) := by rw [hC]
      _ = M.casimirRange.toSl2Module.act x v₁ := M.casimirRangeInv.map_act x w₁
  rw [← hsplit]
  change (d₁ x).val = M.act x v₁.val
  rw [hd₁_eq, Sl2Submodule.toSl2Module_act_coe]

/-- **Whitehead's First Lemma**: `H¹(sl₂, M) = 0` for every finite-dimensional `Sl2Module K V`
over a field `K` of characteristic zero. -/
theorem whitehead_first_lemma [FiniteDimensional K V] (M : Sl2Module K V) :
    Subsingleton (H1 M) := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  rw [eq_top_iff]
  rintro ⟨d, hd⟩ _
  rw [Submodule.mem_comap]
  obtain ⟨v, hv⟩ := exists_coboundary_of_isOneCocycle M hd
  exact ⟨v, LinearMap.ext fun x => (hv x).symm⟩

end WhiteheadFirstField

/-! ### Section 5: Weyl's Complete Reducibility Theorem & Short Exact Sequence Splitting -/

section WeylCompleteReducibility

variable {K V W U : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U]

/-- **Weyl's Complete Reducibility Theorem (retraction form)**: every `Sl2Submodule` of a
finite-dimensional `Sl2Module` over `[Field K] [CharZero K]` admits an `sl₂`-equivariant
retraction. -/
theorem exists_sl2_retraction [FiniteDimensional K V] (M : Sl2Module K V) (S : Sl2Submodule M) :
    ∃ r : Sl2Hom M S.toSl2Module, ∀ v : S.toSubmodule, r v.val = v := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S.toSubmodule
  let r₀ : V →ₗ[K] S.toSubmodule := S.toSubmodule.projectionOnto T hT
  have hr₀_id : ∀ v : S.toSubmodule, r₀ v.val = v := Submodule.projectionOnto_apply_left hT
  let Hmod := M.hom S.toSl2Module
  let Asub : Sl2Submodule Hmod :=
    { toSubmodule :=
        { carrier := {f : V →ₗ[K] S.toSubmodule | ∀ v : S.toSubmodule, f v.val = 0}
          add_mem' := fun hf hg v => by simp [hf v, hg v]
          zero_mem' := fun v => rfl
          smul_mem' := fun c f hf v => by simp [hf v] }
      map_E_mem := fun f hf v => by
        change S.toSl2Module.E (f v.val) - f (M.E v.val) = 0
        have hEv : M.E v.val = (S.toSl2Module.E v).val := rfl
        rw [hf v, map_zero, hEv, hf (S.toSl2Module.E v), sub_self]
      map_F_mem := fun f hf v => by
        change S.toSl2Module.F (f v.val) - f (M.F v.val) = 0
        have hFv : M.F v.val = (S.toSl2Module.F v).val := rfl
        rw [hf v, map_zero, hFv, hf (S.toSl2Module.F v), sub_self]
      map_H_mem := fun f hf v => by
        change S.toSl2Module.H (f v.val) - f (M.H v.val) = 0
        have hHv : M.H v.val = (S.toSl2Module.H v).val := rfl
        rw [hf v, map_zero, hHv, hf (S.toSl2Module.H v), sub_self] }
  have hd_mem : ∀ x : Sl2 K, Hmod.act x r₀ ∈ Asub.toSubmodule := by
    intro x v
    rw [Sl2Module.hom_act_apply]
    have hact : M.act x v.val = (S.toSl2Module.act x v).val := (S.toSl2Module_act_coe x v).symm
    rw [hr₀_id v, hact, hr₀_id (S.toSl2Module.act x v), sub_self]
  let d : Sl2 K →ₗ[K] Asub.toSubmodule :=
    { toFun := fun x => ⟨Hmod.act x r₀, hd_mem x⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add])
      map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
  have hd : d ∈ Z1 Asub.toSl2Module := by
    intro x y
    apply Subtype.ext
    rw [Submodule.coe_sub, Sl2Submodule.toSl2Module_act_coe, Sl2Submodule.toSl2Module_act_coe]
    exact Hmod.act_lie_apply x y r₀
  obtain ⟨⟨g, hg⟩, hdg⟩ := exists_coboundary_of_isOneCocycle Asub.toSl2Module hd
  let rLin : V →ₗ[K] S.toSubmodule := r₀ - g
  have hr_comm : ∀ x : Sl2 K, Hmod.act x rLin = 0 := by
    intro x
    rw [map_sub]
    have h := congr_arg Subtype.val (hdg x)
    rw [Sl2Submodule.toSl2Module_act_coe] at h
    exact sub_eq_zero.mpr h
  refine ⟨⟨rLin, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    have h := congr_arg (fun f : V →ₗ[K] S.toSubmodule => f v) (hr_comm sl2E)
    rw [Sl2Module.hom_act_apply, Sl2Module.act_E, Sl2Module.act_E, LinearMap.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  · intro v
    have h := congr_arg (fun f : V →ₗ[K] S.toSubmodule => f v) (hr_comm sl2F)
    rw [Sl2Module.hom_act_apply, Sl2Module.act_F, Sl2Module.act_F, LinearMap.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  · intro v
    have h := congr_arg (fun f : V →ₗ[K] S.toSubmodule => f v) (hr_comm sl2H)
    rw [Sl2Module.hom_act_apply, Sl2Module.act_H, Sl2Module.act_H, LinearMap.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  · intro v
    change r₀ v.val - g v.val = v
    rw [hr₀_id v, hg v, sub_zero]

/-- **Weyl's Complete Reducibility Theorem**: every `Sl2Submodule` `S` of a finite-dimensional
`Sl2Module` over `[Field K] [CharZero K]` admits a complementary `Sl2Submodule` `S'` with
`S ⊓ S' = ⊥` and `S ⊔ S' = ⊤`. -/
theorem weyl_complete_reducibility [FiniteDimensional K V] (M : Sl2Module K V)
    (S : Sl2Submodule M) :
    ∃ S' : Sl2Submodule M,
      S.inf S' = Sl2Submodule.bot M ∧ S.sup S' = Sl2Submodule.top M := by
  obtain ⟨r, hr⟩ := exists_sl2_retraction M S
  refine ⟨Sl2Submodule.ker r, ?_, ?_⟩
  · apply Sl2Submodule.ext
    change S.toSubmodule ⊓ LinearMap.ker r.toLinearMap = ⊥
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvS, hvKer⟩
    have hvKer' : r v = 0 := hvKer
    have hrv : r v = ⟨v, hvS⟩ := hr ⟨v, hvS⟩
    have : (⟨v, hvS⟩ : S.toSubmodule) = 0 := hrv.symm.trans hvKer'
    exact congr_arg Subtype.val this
  · apply Sl2Submodule.ext
    change S.toSubmodule ⊔ LinearMap.ker r.toLinearMap = ⊤
    rw [eq_top_iff]
    intro v _
    have hsub : v - (r v).val ∈ LinearMap.ker r.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      change r v - r (r v).val = 0
      rw [hr (r v), sub_self]
    have hdecomp : (r v).val + (v - (r v).val) = v := add_sub_cancel _ _
    rw [← hdecomp]
    exact Submodule.add_mem_sup (r v).property hsub

/-- **Splitting of short exact sequences**: every short exact sequence `0 → U → V → W → 0` of
finite-dimensional `Sl2Module`s over `[Field K] [CharZero K]` admits both an `sl₂`-equivariant
retraction `r : V → U` (`r ∘ i = id`) and an `sl₂`-equivariant section `s : W → V`
(`p ∘ s = id`). -/
theorem shortExact_splits [FiniteDimensional K V]
    {MU : Sl2Module K U} {MV : Sl2Module K V} {MW : Sl2Module K W}
    (i : Sl2Hom MU MV) (p : Sl2Hom MV MW)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.ker p.toLinearMap = LinearMap.range i.toLinearMap) :
    (∃ r : Sl2Hom MV MU, r.comp i = Sl2Hom.id MU) ∧
    (∃ s : Sl2Hom MW MV, p.comp s = Sl2Hom.id MW) := by
  let S : Sl2Submodule MV := Sl2Submodule.range i
  obtain ⟨rS, hrS⟩ := exists_sl2_retraction MV S
  let iEquiv : U ≃ₗ[K] S.toSubmodule := LinearEquiv.ofInjective i.toLinearMap hi
  have hiEquiv_symm_E : ∀ s : S.toSubmodule,
      iEquiv.symm (S.toSl2Module.E s) = MU.E (iEquiv.symm s) := by
    intro s
    apply hi
    have h1 : i (iEquiv.symm (S.toSl2Module.E s)) = (S.toSl2Module.E s).val :=
      congr_arg Subtype.val (iEquiv.apply_symm_apply (S.toSl2Module.E s))
    have h2 : i (iEquiv.symm s) = s.val := congr_arg Subtype.val (iEquiv.apply_symm_apply s)
    rw [h1, i.map_E, h2]; rfl
  have hiEquiv_symm_F : ∀ s : S.toSubmodule,
      iEquiv.symm (S.toSl2Module.F s) = MU.F (iEquiv.symm s) := by
    intro s
    apply hi
    have h1 : i (iEquiv.symm (S.toSl2Module.F s)) = (S.toSl2Module.F s).val :=
      congr_arg Subtype.val (iEquiv.apply_symm_apply (S.toSl2Module.F s))
    have h2 : i (iEquiv.symm s) = s.val := congr_arg Subtype.val (iEquiv.apply_symm_apply s)
    rw [h1, i.map_F, h2]; rfl
  have hiEquiv_symm_H : ∀ s : S.toSubmodule,
      iEquiv.symm (S.toSl2Module.H s) = MU.H (iEquiv.symm s) := by
    intro s
    apply hi
    have h1 : i (iEquiv.symm (S.toSl2Module.H s)) = (S.toSl2Module.H s).val :=
      congr_arg Subtype.val (iEquiv.apply_symm_apply (S.toSl2Module.H s))
    have h2 : i (iEquiv.symm s) = s.val := congr_arg Subtype.val (iEquiv.apply_symm_apply s)
    rw [h1, i.map_H, h2]; rfl
  let r : Sl2Hom MV MU :=
    { toLinearMap := iEquiv.symm.toLinearMap.comp rS.toLinearMap
      map_E := fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change iEquiv.symm (rS (MV.E v)) = MU.E (iEquiv.symm (rS v))
        rw [rS.map_E, hiEquiv_symm_E]
      map_F := fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change iEquiv.symm (rS (MV.F v)) = MU.F (iEquiv.symm (rS v))
        rw [rS.map_F, hiEquiv_symm_F]
      map_H := fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change iEquiv.symm (rS (MV.H v)) = MU.H (iEquiv.symm (rS v))
        rw [rS.map_H, hiEquiv_symm_H] }
  have hr_comp : r.comp i = Sl2Hom.id MU := by
    ext u
    change iEquiv.symm (rS (i u)) = u
    have hiu : rS (i u) = iEquiv u := hrS (iEquiv u)
    rw [hiu, iEquiv.symm_apply_apply]
  let S' : Sl2Submodule MV := Sl2Submodule.ker rS
  let pRes : Sl2Hom S'.toSl2Module MW := p.comp S'.subtype
  have hpRes_bij : Function.Bijective pRes.toLinearMap := by
    constructor
    · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      apply Subtype.ext
      have hker : v₁ - v₂ ∈ LinearMap.ker p.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr heq
      rw [hexact] at hker
      have hr_sub : rS (v₁ - v₂) = 0 := by
        have h1 : rS.toLinearMap v₁ = 0 := hv₁
        have h2 : rS.toLinearMap v₂ = 0 := hv₂
        change rS.toLinearMap (v₁ - v₂) = 0
        rw [map_sub, h1, h2, sub_self]
      have hrv : rS (v₁ - v₂) = ⟨v₁ - v₂, hker⟩ := hrS ⟨v₁ - v₂, hker⟩
      have h0 : v₁ - v₂ = 0 := congr_arg Subtype.val (hrv.symm.trans hr_sub)
      exact sub_eq_zero.mp h0
    · intro w
      obtain ⟨v, rfl⟩ := hp w
      have hv_mem : v - (rS v).val ∈ S'.toSubmodule := by
        change rS.toLinearMap (v - (rS v).val) = 0
        rw [map_sub]
        change rS v - rS (rS v).val = 0
        rw [hrS (rS v), sub_self]
      refine ⟨⟨v - (rS v).val, hv_mem⟩, ?_⟩
      change p (v - (rS v).val) = p v
      have hp0 : p (rS v).val = 0 := by
        have hmem : (rS v).val ∈ LinearMap.ker p.toLinearMap := by
          rw [hexact]; exact (rS v).property
        exact hmem
      rw [p.toLinearMap.map_sub, hp0, sub_zero]
  let pEquiv : S'.toSubmodule ≃ₗ[K] W := LinearEquiv.ofBijective pRes.toLinearMap hpRes_bij
  let s : Sl2Hom MW MV :=
    { toLinearMap := S'.toSubmodule.subtype.comp pEquiv.symm.toLinearMap
      map_E := fun w => by
        have h1 : pEquiv.symm (MW.E w) = S'.toSl2Module.E (pEquiv.symm w) := by
          apply pEquiv.injective
          change pRes (pEquiv.symm (MW.E w)) = pRes (S'.toSl2Module.E (pEquiv.symm w))
          rw [pRes.map_E]
          exact (pEquiv.apply_symm_apply _).trans (congr_arg _ (pEquiv.apply_symm_apply w).symm)
        exact congr_arg Subtype.val h1
      map_F := fun w => by
        have h1 : pEquiv.symm (MW.F w) = S'.toSl2Module.F (pEquiv.symm w) := by
          apply pEquiv.injective
          change pRes (pEquiv.symm (MW.F w)) = pRes (S'.toSl2Module.F (pEquiv.symm w))
          rw [pRes.map_F]
          exact (pEquiv.apply_symm_apply _).trans (congr_arg _ (pEquiv.apply_symm_apply w).symm)
        exact congr_arg Subtype.val h1
      map_H := fun w => by
        have h1 : pEquiv.symm (MW.H w) = S'.toSl2Module.H (pEquiv.symm w) := by
          apply pEquiv.injective
          change pRes (pEquiv.symm (MW.H w)) = pRes (S'.toSl2Module.H (pEquiv.symm w))
          rw [pRes.map_H]
          exact (pEquiv.apply_symm_apply _).trans (congr_arg _ (pEquiv.apply_symm_apply w).symm)
        exact congr_arg Subtype.val h1 }
  have hp_comp : p.comp s = Sl2Hom.id MW := by
    ext w
    exact pEquiv.apply_symm_apply w
  exact ⟨⟨r, hr_comp⟩, ⟨s, hp_comp⟩⟩

end WeylCompleteReducibility

/-! ### Section 6: Whitehead's Second Lemma (`H²(sl₂, V) = 0`) -/

/-- Alternating `K`-bilinear 2-cochain on `sl₂(K)` with values in `V`. -/
structure Sl2TwoCochain (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Underlying `K`-bilinear map `Sl2 K →ₗ[K] Sl2 K →ₗ[K] V`. -/
  toBilin : Sl2 K →ₗ[K] Sl2 K →ₗ[K] V
  /-- Alternating condition `ω x x = 0`. -/
  alt : ∀ x : Sl2 K, toBilin x x = 0

namespace Sl2TwoCochain

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

instance : CoeFun (Sl2TwoCochain K V) (fun _ => Sl2 K → Sl2 K → V) :=
  ⟨fun ω x y => ω.toBilin x y⟩

@[ext]
lemma ext {ω₁ ω₂ : Sl2TwoCochain K V} (h : ∀ x y, ω₁ x y = ω₂ x y) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr; ext x y; exact h x y

@[simp]
lemma self_apply (ω : Sl2TwoCochain K V) (x : Sl2 K) : ω x x = 0 := ω.alt x

lemma skew (ω : Sl2TwoCochain K V) (x y : Sl2 K) : ω y x = -(ω x y) := by
  have h := ω.alt (x + y)
  simp only [map_add, LinearMap.add_apply, ω.alt x, ω.alt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

instance : AddCommGroup (Sl2TwoCochain K V) where
  add ω₁ ω₂ := ⟨ω₁.toBilin + ω₂.toBilin, fun x => by simp [ω₁.alt, ω₂.alt]⟩
  zero := ⟨0, fun _ => rfl⟩
  neg ω := ⟨-ω.toBilin, fun x => by simp [ω.alt]⟩
  sub ω₁ ω₂ := ⟨ω₁.toBilin - ω₂.toBilin, fun x => by simp [ω₁.alt, ω₂.alt]⟩
  nsmul n ω := ⟨n • ω.toBilin, fun x => by simp [ω.alt]⟩
  zsmul n ω := ⟨n • ω.toBilin, fun x => by simp [ω.alt]⟩
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  nsmul_zero _ := ext fun _ _ => zero_nsmul _
  nsmul_succ _ _ := ext fun _ _ => succ_nsmul _ _
  zsmul_zero' _ := ext fun _ _ => zero_zsmul _
  zsmul_succ' n ω := ext fun x y => by
    change ((n + 1 : ℕ) : ℤ) • ω x y = (n : ℤ) • ω x y + ω x y
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n ω := ext fun x y => by
    change Int.negSucc n • ω x y = -(((n + 1 : ℕ) : ℤ) • ω x y)
    rw [negSucc_zsmul, natCast_zsmul]
  sub_eq_add_neg _ _ := ext fun _ _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _

instance : Module K (Sl2TwoCochain K V) where
  smul c ω := ⟨c • ω.toBilin, fun x => by simp [ω.alt]⟩
  one_smul _ := ext fun _ _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ _ => mul_smul _ _ _
  smul_zero _ := ext fun _ _ => smul_zero _
  smul_add _ _ _ := ext fun _ _ => smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ => add_smul _ _ _
  zero_smul ω := ext fun x y => zero_smul K (ω x y)

@[simp] lemma zero_apply (x y : Sl2 K) : (0 : Sl2TwoCochain K V) x y = 0 := rfl
@[simp] lemma add_apply (ω₁ ω₂ : Sl2TwoCochain K V) (x y : Sl2 K) :
    (ω₁ + ω₂) x y = ω₁ x y + ω₂ x y := rfl
@[simp] lemma smul_apply (c : K) (ω : Sl2TwoCochain K V) (x y : Sl2 K) :
    (c • ω) x y = c • ω x y := rfl

/-- Two alternating 2-cochains on `sl₂(K)` are equal iff they agree on `(E, F)`, `(H, E)`,
and `(H, F)`. -/
lemma ext_basis {ω₁ ω₂ : Sl2TwoCochain K V}
    (hEF : ω₁ sl2E sl2F = ω₂ sl2E sl2F)
    (hHE : ω₁ sl2H sl2E = ω₂ sl2H sl2E)
    (hHF : ω₁ sl2H sl2F = ω₂ sl2H sl2F) : ω₁ = ω₂ := by
  have hFE : ω₁ sl2F sl2E = ω₂ sl2F sl2E := by rw [ω₁.skew, ω₂.skew, hEF]
  have hEH : ω₁ sl2E sl2H = ω₂ sl2E sl2H := by rw [ω₁.skew, ω₂.skew, hHE]
  have hFH : ω₁ sl2F sl2H = ω₂ sl2F sl2H := by rw [ω₁.skew, ω₂.skew, hHF]
  ext x y
  rw [sl2_decomp x, sl2_decomp y]
  change ω₁.toBilin _ _ = ω₂.toBilin _ _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [ω₁.alt, ω₂.alt, hEF, hFE, hHE, hEH, hHF, hFH]

/-- Post-composition of a 2-cochain by a `K`-linear map. -/
def map (f : V →ₗ[K] W) (ω : Sl2TwoCochain K V) : Sl2TwoCochain K W where
  toBilin :=
    { toFun := fun x => f.comp (ω.toBilin x)
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }
  alt x := by simp [ω.alt]

@[simp]
lemma map_apply (f : V →ₗ[K] W) (ω : Sl2TwoCochain K V) (x y : Sl2 K) :
    ω.map f x y = f (ω x y) := rfl

end Sl2TwoCochain

section WhiteheadSecond

variable {K V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- Predicate for a Chevalley–Eilenberg 2-cocycle `ω : Sl2TwoCochain K V`. -/
def IsTwoCocycle (M : Sl2Module K V) (ω : Sl2TwoCochain K V) : Prop :=
  ∀ x y z : Sl2 K,
    M.act x (ω y z) + M.act y (ω z x) + M.act z (ω x y) -
      ω ⁅x, y⁆ z - ω ⁅y, z⁆ x - ω ⁅z, x⁆ y = 0

/-- The `K`-submodule of 2-cocycles `Z²(sl₂, M)`. -/
def Z2 (M : Sl2Module K V) : Submodule K (Sl2TwoCochain K V) where
  carrier := {ω | IsTwoCocycle M ω}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ x y z
    simp only [Sl2TwoCochain.add_apply, map_add]
    have := congr_arg₂ (· + ·) (h₁ x y z) (h₂ x y z)
    rw [add_zero] at this
    rw [← this]; abel
  zero_mem' := by intro x y z; simp
  smul_mem' := by
    intro c ω h x y z
    simp only [Sl2TwoCochain.smul_apply, map_smul]
    have := congr_arg (c • ·) (h x y z)
    simp only [smul_zero, smul_sub, smul_add] at this
    exact this

/-- The Chevalley–Eilenberg 1-coboundary differential
`d¹ : (Sl2 K →ₗ[K] V) →ₗ[K] Sl2TwoCochain K V`. -/
def d1 (M : Sl2Module K V) : (Sl2 K →ₗ[K] V) →ₗ[K] Sl2TwoCochain K V where
  toFun f :=
    { toBilin :=
        { toFun := fun x =>
            { toFun := fun y => M.act x (f y) - M.act y (f x) - f ⁅x, y⁆
              map_add' := fun y₁ y₂ => by simp [map_add, lie_add]; abel
              map_smul' := fun c y => by simp [map_smul, lie_smul, smul_sub] }
          map_add' := fun x₁ x₂ => by ext y; simp [map_add, add_lie]; abel
          map_smul' := fun c x => by ext y; simp [map_smul, smul_lie, smul_sub] }
      alt := fun x => by simp }
  map_add' f g := by
    ext x y
    change M.act x (f y + g y) - M.act y (f x + g x) - (f ⁅x, y⁆ + g ⁅x, y⁆) =
      (M.act x (f y) - M.act y (f x) - f ⁅x, y⁆) + (M.act x (g y) - M.act y (g x) - g ⁅x, y⁆)
    simp only [map_add]
    abel
  map_smul' c f := by
    ext x y
    change M.act x (c • f y) - M.act y (c • f x) - c • f ⁅x, y⁆ =
      c • (M.act x (f y) - M.act y (f x) - f ⁅x, y⁆)
    simp only [map_smul, smul_sub]

@[simp]
lemma d1_apply (M : Sl2Module K V) (f : Sl2 K →ₗ[K] V) (x y : Sl2 K) :
    d1 M f x y = M.act x (f y) - M.act y (f x) - f ⁅x, y⁆ := rfl

/-- The `K`-submodule of 2-coboundaries `B²(sl₂, M)`. -/
def B2 (M : Sl2Module K V) : Submodule K (Sl2TwoCochain K V) :=
  LinearMap.range (d1 M)

lemma B2_le_Z2 (M : Sl2Module K V) : B2 M ≤ Z2 M := by
  rintro _ ⟨f, rfl⟩ x y z
  simp only [d1_apply, map_sub]
  have hxy := M.act_lie_apply x y (f z)
  have hyz := M.act_lie_apply y z (f x)
  have hzx := M.act_lie_apply z x (f y)
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    have h1 := lie_jacobi x y z
    rw [← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← lie_skew ⁅x, y⁆ z]
    have h2 : -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) = 0 := by rw [h1, neg_zero]
    convert h2 using 1
    abel
  have hfjac : f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← map_add, ← map_add, hjac, map_zero]
  rw [hxy, hyz, hzx]
  calc
    M.act x (M.act y (f z)) - M.act x (M.act z (f y)) - M.act x (f ⁅y, z⁆) +
      (M.act y (M.act z (f x)) - M.act y (M.act x (f z)) - M.act y (f ⁅z, x⁆)) +
      (M.act z (M.act x (f y)) - M.act z (M.act y (f x)) - M.act z (f ⁅x, y⁆)) -
      (M.act x (M.act y (f z)) - M.act y (M.act x (f z)) - M.act z (f ⁅x, y⁆) - f ⁅⁅x, y⁆, z⁆) -
      (M.act y (M.act z (f x)) - M.act z (M.act y (f x)) - M.act x (f ⁅y, z⁆) - f ⁅⁅y, z⁆, x⁆) -
      (M.act z (M.act x (f y)) - M.act x (M.act z (f y)) - M.act y (f ⁅z, x⁆) - f ⁅⁅z, x⁆, y⁆)
      = f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ := by abel
    _ = 0 := hfjac

/-- The second Lie algebra cohomology `H²(sl₂, M) := Z²(sl₂, M) ⧸ B²(sl₂, M)`. -/
abbrev H2 (M : Sl2Module K V) :=
  Z2 M ⧸ (B2 M).comap (Z2 M).subtype

/-- Pushforward of a 2-cocycle along an `Sl2Hom`. -/
lemma isTwoCocycle_map {M : Sl2Module K V} {N : Sl2Module K W} (f : Sl2Hom M N)
    {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    ω.map f.toLinearMap ∈ Z2 N := by
  intro x y z
  simp only [Sl2TwoCochain.map_apply]
  rw [← f.map_act, ← f.map_act, ← f.map_act]
  have h := congr_arg f.toLinearMap (hω x y z)
  simp only [map_sub, map_add, map_zero] at h
  exact h

/-- Specialization of the 2-cocycle condition at `(E, F, H)` for `sl₂`:
`H · ω(E, F) = E · ω(H, F) - F · ω(H, E)`. -/
lemma twoCocycle_EFH (M : Sl2Module K V) {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    M.H (ω sl2E sl2F) = M.E (ω sl2H sl2F) - M.F (ω sl2H sl2E) := by
  have h := hω sl2E sl2F sl2H
  rw [M.act_E, M.act_F, M.act_H, sl2_bracket_E_F, sl2_bracket_F_H, sl2_bracket_H_E] at h
  have h1 : ω sl2H sl2H = 0 := ω.alt sl2H
  have h2 : ω ((2 : K) • sl2F) sl2E = -((2 : K) • ω sl2E sl2F) := by
    change ω.toBilin ((2 : K) • sl2F) sl2E = _
    rw [map_smul, LinearMap.smul_apply]
    change (2 : K) • ω sl2F sl2E = _
    rw [ω.skew, smul_neg]
  have h3 : ω ((2 : K) • sl2E) sl2F = (2 : K) • ω sl2E sl2F := by
    change ω.toBilin ((2 : K) • sl2E) sl2F = _
    rw [map_smul, LinearMap.smul_apply]
  have h4 : ω sl2F sl2H = -(ω sl2H sl2F) := ω.skew sl2H sl2F
  rw [h1, h2, h3, h4, map_neg] at h
  have h5 : -(M.E (ω sl2H sl2F)) + M.F (ω sl2H sl2E) + M.H (ω sl2E sl2F) = 0 := by
    convert h using 1; abel
  calc M.H (ω sl2E sl2F)
      = (-(M.E (ω sl2H sl2F)) + M.F (ω sl2H sl2E) + M.H (ω sl2E sl2F)) +
          (M.E (ω sl2H sl2F) - M.F (ω sl2H sl2E)) := by abel
    _ = M.E (ω sl2H sl2F) - M.F (ω sl2H sl2E) := by rw [h5, zero_add]

/-- The Casimir contraction 1-cochain `β(x) = 2 • E(ω F x) + 2 • F(ω E x) + H(ω H x)`. -/
def casimirContract (M : Sl2Module K V) (ω : Sl2TwoCochain K V) : Sl2 K →ₗ[K] V :=
  (2 : K) • M.E.comp (ω.toBilin sl2F) +
  (2 : K) • M.F.comp (ω.toBilin sl2E) +
  M.H.comp (ω.toBilin sl2H)

lemma casimirContract_apply (M : Sl2Module K V) (ω : Sl2TwoCochain K V) (x : Sl2 K) :
    casimirContract M ω x =
      (2 : K) • M.E (ω sl2F x) + (2 : K) • M.F (ω sl2E x) + M.H (ω sl2H x) := rfl

/-- **2-cocycle Casimir coboundary identity**: for any 2-cocycle `ω ∈ Z2 M`,
`ω.map M.casimirOp = d1 M (casimirContract M ω)`. -/
theorem casimir_cocycle2_identity (M : Sl2Module K V) {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    ω.map M.casimirOp = d1 M (casimirContract M ω) := by
  have hEFH := twoCocycle_EFH M hω
  have hβE : casimirContract M ω sl2E = -((2 : K) • M.E (ω sl2E sl2F)) + M.H (ω sl2H sl2E) := by
    rw [casimirContract_apply, ω.self_apply sl2E, map_zero, smul_zero, add_zero, ω.skew sl2E sl2F,
      map_neg, smul_neg]
  have hβF : casimirContract M ω sl2F = (2 : K) • M.F (ω sl2E sl2F) + M.H (ω sl2H sl2F) := by
    rw [casimirContract_apply, ω.self_apply sl2F, map_zero, smul_zero, zero_add]
  have hβH : casimirContract M ω sl2H =
      -((2 : K) • M.E (ω sl2H sl2F)) - (2 : K) • M.F (ω sl2H sl2E) := by
    rw [casimirContract_apply, ω.self_apply sl2H, map_zero, add_zero, ω.skew sl2H sl2F,
      ω.skew sl2H sl2E, map_neg, map_neg, smul_neg, smul_neg, sub_eq_add_neg]
  apply Sl2TwoCochain.ext_basis
  · simp only [Sl2TwoCochain.map_apply, d1_apply, M.act_E, M.act_F, sl2_bracket_E_F]
    rw [M.casimirOp_apply, hβF, hβE, hβH]
    simp only [map_add, map_neg, map_smul]
    rw [M.EH_apply (ω sl2H sl2F), M.FH_apply (ω sl2H sl2E), hEFH, map_sub]
    abel
  · simp only [Sl2TwoCochain.map_apply, d1_apply, M.act_H, M.act_E, sl2_bracket_H_E, map_smul]
    rw [M.casimirOp_apply_EF, hβE, hβH]
    simp only [map_add, map_sub, map_neg, map_smul, smul_add, smul_neg]
    rw [M.HE_apply (ω sl2E sl2F), hEFH]
    simp only [map_sub, smul_add, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel
  · simp only [Sl2TwoCochain.map_apply, d1_apply, M.act_H, M.act_F, sl2_bracket_H_F,
      map_neg, map_smul]
    rw [M.casimirOp_apply_FE, hβF, hβH]
    simp only [map_add, map_sub, map_neg, map_smul, smul_add]
    rw [M.HF_apply (ω sl2E sl2F), hEFH]
    simp only [map_sub, smul_sub]
    have h4 : (4 : K) = (2 : K) + (2 : K) := by norm_num
    rw [h4, add_smul]
    abel

end WhiteheadSecond

section WhiteheadSecondField

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Every alternating 2-cochain into an `sl₂`-module with trivial action is a 2-coboundary. -/
lemma exists_coboundary_of_trivial_twoCochain (M : Sl2Module K V)
    (htriv : ∀ x : Sl2 K, M.act x = 0) (ω : Sl2TwoCochain K V) :
    ∃ f : Sl2 K →ₗ[K] V, d1 M f = ω := by
  let f : Sl2 K →ₗ[K] V :=
    sl2LinearMap (-(2 : K)⁻¹ • ω sl2H sl2E) ((2 : K)⁻¹ • ω sl2H sl2F) (-(ω sl2E sl2F))
  refine ⟨f, ?_⟩
  apply Sl2TwoCochain.ext_basis
  · simp only [d1_apply, htriv, LinearMap.zero_apply, sub_zero, zero_sub, sl2_bracket_E_F]
    simp [f]
  · simp only [d1_apply, htriv, LinearMap.zero_apply, sub_zero, zero_sub, sl2_bracket_H_E,
      map_smul]
    simp only [f, sl2LinearMap_E, neg_smul, smul_neg, neg_neg, smul_smul]
    rw [mul_inv_cancel₀ two_ne_zero, one_smul]
  · simp only [d1_apply, htriv, LinearMap.zero_apply, sub_zero, zero_sub, sl2_bracket_H_F,
      map_neg, map_smul]
    simp only [f, sl2LinearMap_F, neg_neg, smul_smul]
    rw [mul_inv_cancel₀ two_ne_zero, one_smul]

/-- Every 2-cocycle into a finite-dimensional `Sl2Module` over `[Field K] [CharZero K]` is a
2-coboundary. -/
theorem exists_coboundary_of_isTwoCocycle [FiniteDimensional K V] (M : Sl2Module K V)
    {ω : Sl2TwoCochain K V} (hω : ω ∈ Z2 M) :
    ∃ f : Sl2 K →ₗ[K] V, d1 M f = ω := by
  let ω₀ := ω.map M.projInvariants.toLinearMap
  let ω₁ := ω.map M.projCasimirRange.toLinearMap
  have hω₁ : ω₁ ∈ Z2 M.casimirRange.toSl2Module := isTwoCocycle_map M.projCasimirRange hω
  have htriv₀ : ∀ x : Sl2 K, M.invariants.toSl2Module.act x = 0 := by
    intro x
    apply LinearMap.ext
    intro v
    exact M.invariants_toSl2Module_act x v
  obtain ⟨f₀, hf₀⟩ := exists_coboundary_of_trivial_twoCochain M.invariants.toSl2Module htriv₀ ω₀
  let f₁ : Sl2 K →ₗ[K] M.casimirRange.toSubmodule :=
    M.casimirRangeInv.toLinearMap.comp (casimirContract M.casimirRange.toSl2Module ω₁)
  have hf₁ : d1 M.casimirRange.toSl2Module f₁ = ω₁ := by
    have hC := casimir_cocycle2_identity M.casimirRange.toSl2Module hω₁
    apply Sl2TwoCochain.ext
    intro x y
    have hxy := congr_arg (fun c : Sl2TwoCochain K M.casimirRange.toSubmodule =>
      M.casimirRangeInv (c x y)) hC
    simp only [Sl2TwoCochain.map_apply, d1_apply] at hxy
    rw [M.casimirRangeInv_casimirOp] at hxy
    change M.casimirRange.toSl2Module.act x (f₁ y) - M.casimirRange.toSl2Module.act y (f₁ x) -
      f₁ ⁅x, y⁆ = ω₁.toBilin x y
    rw [hxy, M.casimirRangeInv.toLinearMap.map_sub, M.casimirRangeInv.toLinearMap.map_sub,
      M.casimirRangeInv.map_act, M.casimirRangeInv.map_act]
    rfl
  let f : Sl2 K →ₗ[K] V :=
    M.invariants.subtype.toLinearMap.comp f₀ + M.casimirRange.subtype.toLinearMap.comp f₁
  refine ⟨f, ?_⟩
  ext x y
  have h0 : (d1 M.invariants.toSl2Module f₀ x y).val = (M.projInvariants (ω x y)).val :=
    congr_arg Subtype.val (congr_arg (fun c : Sl2TwoCochain K M.invariants.toSubmodule =>
      c x y) hf₀)
  have h1 : (d1 M.casimirRange.toSl2Module f₁ x y).val = (M.projCasimirRange (ω x y)).val :=
    congr_arg Subtype.val (congr_arg (fun c : Sl2TwoCochain K M.casimirRange.toSubmodule =>
      c x y) hf₁)
  have hsplit := M.projInvariants_add_projCasimirRange (ω x y)
  change d1 M f x y = ω x y
  rw [d1_apply, ← hsplit, ← h0, ← h1]
  simp only [d1_apply, f, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Sl2Submodule.subtype, Submodule.coe_subtype, Submodule.coe_sub,
    Sl2Submodule.toSl2Module_act_coe]
  abel

/-- **Whitehead's Second Lemma**: `H²(sl₂, M) = 0` for every finite-dimensional `Sl2Module K V`
over a field `K` of characteristic zero. -/
theorem whitehead_second_lemma [FiniteDimensional K V] (M : Sl2Module K V) :
    Subsingleton (H2 M) := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  rw [eq_top_iff]
  rintro ⟨ω, hω⟩ _
  rw [Submodule.mem_comap]
  exact exists_coboundary_of_isTwoCocycle M hω

end WhiteheadSecondField

/-! ### Section 7: Cartier–Levi Splitting & Malcev–Harish-Chandra Uniqueness -/

section ExpAd

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

/-- For an abelian ideal `ker π` of `g`, `exp(ad_b) : y ↦ y + ⁅b, y⁆` is a Lie algebra
automorphism of `g`. -/
def expAd (π : g →ₗ⁅K⁆ Sl2 K) (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    (b : π.ker) : g ≃ₗ⁅K⁆ g where
  toFun y := y + ⁅b.val, y⁆
  map_add' y₁ y₂ := by rw [lie_add]; abel
  map_smul' c y := by simp [lie_smul]
  map_lie' {y₁ y₂} := by
    have hmem : ∀ z : g, ⁅b.val, z⁆ ∈ π.ker := fun z => by
      rw [← lie_skew]
      exact π.ker.neg_mem (π.ker.lie_mem b.property)
    have h12 : ⁅⁅b.val, y₁⁆, ⁅b.val, y₂⁆⁆ = 0 := hAb _ (hmem y₁) _ (hmem y₂)
    rw [add_lie, lie_add, lie_add, h12, add_zero, leibniz_lie]
    abel
  invFun y := y + ⁅-b.val, y⁆
  left_inv y := by
    dsimp only
    have h1 : ⁅b.val, y⁆ ∈ π.ker := by
      rw [← lie_skew]
      exact π.ker.neg_mem (π.ker.lie_mem b.property)
    have h2 : ⁅b.val, ⁅b.val, y⁆⁆ = 0 := hAb _ b.property _ h1
    rw [neg_lie, lie_add, h2, add_zero, add_neg_cancel_right]
  right_inv y := by
    dsimp only
    have h1 : ⁅b.val, y⁆ ∈ π.ker := by
      rw [← lie_skew]
      exact π.ker.neg_mem (π.ker.lie_mem b.property)
    have h2 : ⁅b.val, ⁅b.val, y⁆⁆ = 0 := hAb _ b.property _ h1
    rw [neg_lie, lie_add, lie_neg, h2, neg_zero, add_zero, neg_add_cancel_right]

@[simp]
lemma expAd_apply (π : g →ₗ⁅K⁆ Sl2 K) (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    (b : π.ker) (y : g) : expAd π hAb b y = y + ⁅b.val, y⁆ := rfl

lemma map_expAd (π : g →ₗ⁅K⁆ Sl2 K) (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    (b : π.ker) (y : g) : π (expAd π hAb b y) = π y := by
  have hb : π b.val = 0 := b.property
  simp [expAd_apply, map_add, hb]

end ExpAd

section LeviSplitting

variable {K g : Type*} [Field K] [CharZero K]
variable [LieRing g] [LieAlgebra K g]

/-- **Cartier–Levi Splitting for abelian extensions of `sl₂`**: any surjective Lie algebra
homomorphism `π : g →ₗ⁅K⁆ Sl2 K` with finite-dimensional abelian kernel admits a Lie algebra
section `s : Sl2 K →ₗ⁅K⁆ g` (`π ∘ s = id`). -/
theorem levi_splitting_abelian_extension
    (π : g →ₗ⁅K⁆ Sl2 K) (hsurj : Function.Surjective π)
    (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    [FiniteDimensional K π.ker] :
    ∃ s : Sl2 K →ₗ⁅K⁆ g, ∀ x : Sl2 K, π (s x) = x := by
  obtain ⟨e₀, he₀⟩ := hsurj sl2E
  obtain ⟨f₀, hf₀⟩ := hsurj sl2F
  obtain ⟨h₀, hh₀⟩ := hsurj sl2H
  let s₀ : Sl2 K →ₗ[K] g := sl2LinearMap e₀ f₀ h₀
  have hs₀_sec : ∀ x : Sl2 K, π (s₀ x) = x := by
    intro x
    rw [sl2_decomp x]
    simp only [s₀, map_add, map_smul, sl2LinearMap_E, sl2LinearMap_F, sl2LinearMap_H,
      he₀, hf₀, hh₀]
  have hcurv_mem : ∀ x y : Sl2 K, ⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆ ∈ π.ker := by
    intro x y
    change π (⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆) = 0
    rw [map_sub, LieHom.map_lie, hs₀_sec, hs₀_sec, hs₀_sec, sub_self]
  let adOp (z : g) : Module.End K π.ker :=
    { toFun := fun a => ⟨⁅z, a.val⁆, π.ker.lie_mem a.property⟩
      map_add' := fun a b => Subtype.ext (lie_add z a.val b.val)
      map_smul' := fun c a => Subtype.ext (lie_smul c z a.val) }
  have had_comm : ∀ x y : Sl2 K, adOp (s₀ x) * adOp (s₀ y) - adOp (s₀ y) * adOp (s₀ x) =
      adOp (s₀ ⁅x, y⁆) := by
    intro x y
    ext a
    change ⁅s₀ x, ⁅s₀ y, a.val⁆⁆ - ⁅s₀ y, ⁅s₀ x, a.val⁆⁆ = ⁅s₀ ⁅x, y⁆, a.val⁆
    rw [← lie_lie (s₀ x) (s₀ y) a.val]
    have hdiff : ⁅⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆, a.val⁆ = 0 := hAb _ (hcurv_mem x y) _ a.property
    rw [sub_lie] at hdiff
    exact sub_eq_zero.mp hdiff
  let Amod : Sl2Module K π.ker :=
    { E := adOp e₀
      F := adOp f₀
      H := adOp h₀
      comm_H_E := by
        have h := had_comm sl2H sl2E
        rw [sl2_bracket_H_E, map_smul] at h
        ext a
        simpa [s₀, adOp, smul_lie] using congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_H_F := by
        have h := had_comm sl2H sl2F
        rw [sl2_bracket_H_F, map_neg, map_smul] at h
        ext a
        simpa [s₀, adOp, neg_lie, smul_lie] using
          congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_E_F := by
        have h := had_comm sl2E sl2F
        rw [sl2_bracket_E_F] at h
        simpa [s₀, adOp] using h }
  have hAmod_act : ∀ (x : Sl2 K) (a : π.ker), (Amod.act x a).val = ⁅s₀ x, a.val⁆ := by
    intro x a
    rw [sl2_decomp x]
    simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
      LinearMap.add_apply, LinearMap.smul_apply, s₀, sl2LinearMap_E, sl2LinearMap_F,
      sl2LinearMap_H, add_lie, smul_lie]
    rfl
  let ω : Sl2TwoCochain K π.ker :=
    { toBilin :=
        { toFun := fun x =>
            { toFun := fun y => ⟨⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆, hcurv_mem x y⟩
              map_add' := fun y₁ y₂ => Subtype.ext (by simp [lie_add, map_add]; abel)
              map_smul' := fun c y => Subtype.ext (by simp [lie_smul, map_smul, smul_sub]) }
          map_add' := fun x₁ x₂ => by ext y; simp [add_lie, map_add]; abel
          map_smul' := fun c x => by ext y; simp [smul_lie, map_smul, smul_sub] }
      alt := fun x => Subtype.ext (by simp) }
  have hω : ω ∈ Z2 Amod := by
    intro x y z
    apply Subtype.ext
    simp only [LieSubmodule.coe_add, LieSubmodule.coe_sub, ZeroMemClass.coe_zero, hAmod_act]
    change ⁅s₀ x, ⁅s₀ y, s₀ z⁆ - s₀ ⁅y, z⁆⁆ + ⁅s₀ y, ⁅s₀ z, s₀ x⁆ - s₀ ⁅z, x⁆⁆ +
      ⁅s₀ z, ⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆⁆ -
      (⁅s₀ ⁅x, y⁆, s₀ z⁆ - s₀ ⁅⁅x, y⁆, z⁆) -
      (⁅s₀ ⁅y, z⁆, s₀ x⁆ - s₀ ⁅⁅y, z⁆, x⁆) -
      (⁅s₀ ⁅z, x⁆, s₀ y⁆ - s₀ ⁅⁅z, x⁆, y⁆) = 0
    simp only [lie_sub]
    rw [← lie_skew (s₀ ⁅x, y⁆) (s₀ z), ← lie_skew (s₀ ⁅y, z⁆) (s₀ x),
      ← lie_skew (s₀ ⁅z, x⁆) (s₀ y)]
    have hjac_g : ⁅s₀ x, ⁅s₀ y, s₀ z⁆⁆ + ⁅s₀ y, ⁅s₀ z, s₀ x⁆⁆ + ⁅s₀ z, ⁅s₀ x, s₀ y⁆⁆ = 0 :=
      lie_jacobi (s₀ x) (s₀ y) (s₀ z)
    have hjac_sl : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h := lie_jacobi x y z
      rw [← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← lie_skew ⁅x, y⁆ z]
      have h2 : -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) = 0 := by rw [h, neg_zero]
      convert h2 using 1; abel
    have hs0_jac : s₀ ⁅⁅x, y⁆, z⁆ + s₀ ⁅⁅y, z⁆, x⁆ + s₀ ⁅⁅z, x⁆, y⁆ = 0 := by
      rw [← map_add, ← map_add, hjac_sl, map_zero]
    calc
      ⁅s₀ x, ⁅s₀ y, s₀ z⁆⁆ - ⁅s₀ x, s₀ ⁅y, z⁆⁆ +
        (⁅s₀ y, ⁅s₀ z, s₀ x⁆⁆ - ⁅s₀ y, s₀ ⁅z, x⁆⁆) +
        (⁅s₀ z, ⁅s₀ x, s₀ y⁆⁆ - ⁅s₀ z, s₀ ⁅x, y⁆⁆) -
        (-(⁅s₀ z, s₀ ⁅x, y⁆⁆) - s₀ ⁅⁅x, y⁆, z⁆) -
        (-(⁅s₀ x, s₀ ⁅y, z⁆⁆) - s₀ ⁅⁅y, z⁆, x⁆) -
        (-(⁅s₀ y, s₀ ⁅z, x⁆⁆) - s₀ ⁅⁅z, x⁆, y⁆)
        = (⁅s₀ x, ⁅s₀ y, s₀ z⁆⁆ + ⁅s₀ y, ⁅s₀ z, s₀ x⁆⁆ + ⁅s₀ z, ⁅s₀ x, s₀ y⁆⁆) +
          (s₀ ⁅⁅x, y⁆, z⁆ + s₀ ⁅⁅y, z⁆, x⁆ + s₀ ⁅⁅z, x⁆, y⁆) := by abel
      _ = 0 := by rw [hjac_g, hs0_jac, add_zero]
  obtain ⟨f, hf⟩ := exists_coboundary_of_isTwoCocycle Amod hω
  let sLin : Sl2 K →ₗ[K] g := s₀ - π.ker.toSubmodule.subtype.comp f
  refine ⟨⟨sLin, fun {x y} => ?_⟩, fun x => ?_⟩
  · have hxy := congr_arg Subtype.val (congr_arg (fun c : Sl2TwoCochain K π.ker => c x y) hf)
    simp only [d1_apply, LieSubmodule.coe_sub, hAmod_act] at hxy
    change ⁅s₀ x, (f y).val⁆ - ⁅s₀ y, (f x).val⁆ - (f ⁅x, y⁆).val = ⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆ at hxy
    change s₀ ⁅x, y⁆ - (f ⁅x, y⁆).val = ⁅s₀ x - (f x).val, s₀ y - (f y).val⁆
    rw [sub_lie, lie_sub, lie_sub, hAb _ (f x).property _ (f y).property, sub_zero,
      ← lie_skew (f x).val (s₀ y)]
    calc s₀ ⁅x, y⁆ - (f ⁅x, y⁆).val
        = ⁅s₀ x, s₀ y⁆ - ⁅s₀ x, (f y).val⁆ - -(⁅s₀ y, (f x).val⁆) +
            ((⁅s₀ x, (f y).val⁆ - ⁅s₀ y, (f x).val⁆ - (f ⁅x, y⁆).val) -
              (⁅s₀ x, s₀ y⁆ - s₀ ⁅x, y⁆)) := by abel
      _ = ⁅s₀ x, s₀ y⁆ - ⁅s₀ x, (f y).val⁆ - -(⁅s₀ y, (f x).val⁆) := by rw [hxy, sub_self, add_zero]
  · change π (s₀ x - (f x).val) = x
    have hf0 : π (f x).val = 0 := (f x).property
    rw [map_sub, hs₀_sec, hf0, sub_zero]

/-- **Malcev–Harish-Chandra Uniqueness for abelian extensions of `sl₂`**: any two Lie algebra
sections `s₁, s₂ : Sl2 K →ₗ⁅K⁆ g` of `π : g →ₗ⁅K⁆ Sl2 K` are conjugate by `expAd π hAb b`
for some `b ∈ π.ker`. -/
theorem levi_section_unique_up_to_exp_ad
    (π : g →ₗ⁅K⁆ Sl2 K)
    (hAb : ∀ a ∈ π.ker, ∀ b ∈ π.ker, ⁅a, b⁆ = 0)
    [FiniteDimensional K π.ker]
    (s₁ s₂ : Sl2 K →ₗ⁅K⁆ g)
    (hs₁ : ∀ x, π (s₁ x) = x) (hs₂ : ∀ x, π (s₂ x) = x) :
    ∃ b : π.ker, ∀ x : Sl2 K, expAd π hAb b (s₁ x) = s₂ x := by
  let adOp (z : g) : Module.End K π.ker :=
    { toFun := fun a => ⟨⁅z, a.val⁆, π.ker.lie_mem a.property⟩
      map_add' := fun a b => Subtype.ext (lie_add z a.val b.val)
      map_smul' := fun c a => Subtype.ext (lie_smul c z a.val) }
  have had_comm : ∀ x y : Sl2 K, adOp (s₁ x) * adOp (s₁ y) - adOp (s₁ y) * adOp (s₁ x) =
      adOp (s₁ ⁅x, y⁆) := by
    intro x y
    ext a
    change ⁅s₁ x, ⁅s₁ y, a.val⁆⁆ - ⁅s₁ y, ⁅s₁ x, a.val⁆⁆ = ⁅s₁ ⁅x, y⁆, a.val⁆
    rw [LieHom.map_lie, ← lie_lie (s₁ x) (s₁ y) a.val]
  let Amod : Sl2Module K π.ker :=
    { E := adOp (s₁ sl2E)
      F := adOp (s₁ sl2F)
      H := adOp (s₁ sl2H)
      comm_H_E := by
        have h := had_comm sl2H sl2E
        rw [sl2_bracket_H_E, map_smul] at h
        ext a
        simpa [adOp, smul_lie] using congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_H_F := by
        have h := had_comm sl2H sl2F
        rw [sl2_bracket_H_F, map_neg, map_smul] at h
        ext a
        simpa [adOp, neg_lie, smul_lie] using
          congr_arg (fun T : Module.End K π.ker => (T a).val) h
      comm_E_F := by
        have h := had_comm sl2E sl2F
        rw [sl2_bracket_E_F] at h
        simpa [adOp] using h }
  have hAmod_act : ∀ (x : Sl2 K) (a : π.ker), (Amod.act x a).val = ⁅s₁ x, a.val⁆ := by
    intro x a
    rw [sl2_decomp x]
    simp only [map_add, map_smul, Sl2Module.act_E, Sl2Module.act_F, Sl2Module.act_H,
      LinearMap.add_apply, LinearMap.smul_apply, add_lie, smul_lie]
    rfl
  have hdiff_mem : ∀ x : Sl2 K, s₂ x - s₁ x ∈ π.ker := by
    intro x
    change π (s₂ x - s₁ x) = 0
    rw [map_sub, hs₁, hs₂, sub_self]
  let d : Sl2 K →ₗ[K] π.ker :=
    { toFun := fun x => ⟨s₂ x - s₁ x, hdiff_mem x⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c x => Subtype.ext (by simp [map_smul, smul_sub]) }
  have hd : d ∈ Z1 Amod := by
    intro x y
    apply Subtype.ext
    simp only [LieSubmodule.coe_sub, hAmod_act]
    change s₂ ⁅x, y⁆ - s₁ ⁅x, y⁆ = ⁅s₁ x, s₂ y - s₁ y⁆ - ⁅s₁ y, s₂ x - s₁ x⁆
    rw [LieHom.map_lie, LieHom.map_lie]
    have h0 : ⁅s₂ x - s₁ x, s₂ y - s₁ y⁆ = 0 := hAb _ (hdiff_mem x) _ (hdiff_mem y)
    have hs2 : s₂ x = s₁ x + (s₂ x - s₁ x) := (add_sub_cancel _ _).symm
    have hs2y : s₂ y = s₁ y + (s₂ y - s₁ y) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hs2, hs2y]
    rw [add_lie, lie_add, lie_add, h0, add_zero, ← lie_skew (s₁ y) (s₂ x - s₁ x)]
    abel
  obtain ⟨a, ha⟩ := exists_coboundary_of_isOneCocycle Amod hd
  refine ⟨-a, fun x => ?_⟩
  have hx := congr_arg Subtype.val (ha x)
  rw [hAmod_act] at hx
  change s₂ x - s₁ x = ⁅s₁ x, a.val⁆ at hx
  rw [expAd_apply, LieSubmodule.coe_neg, neg_lie, ← lie_skew a.val (s₁ x), neg_neg, ← hx]
  abel

end LeviSplitting

/-! ### Section 8: First-Jet Representation Rigidity (Paper X §8.3 / §8.6) -/

/-- First-order dual-numbers endomorphism ring `End(V)[ε]/(ε²)`, represented as pairs `(a, b)`
with multiplication `(a, b) * (c, d) = (a * c, a * d + b * c)`. -/
@[ext]
structure DualEnd (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Constant (order-0) endomorphism. -/
  fst : Module.End K V
  /-- Infinitesimal (order-1, `ε`-coefficient) endomorphism. -/
  snd : Module.End K V

namespace DualEnd

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Multiplication in `End(V)[ε]/(ε²)`: `(a + ε b)(c + ε d) = a c + ε (a d + b c)`. -/
def mul (x y : DualEnd K V) : DualEnd K V :=
  ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩

/-- The dual-numbers unit `1 + ε A`. -/
def oneAddEps (A : Module.End K V) : DualEnd K V := ⟨1, A⟩

/-- The inverse unit `1 - ε A` of `1 + ε A`. -/
def oneSubEps (A : Module.End K V) : DualEnd K V := ⟨1, -A⟩

lemma mul_oneAddEps_oneSubEps (A : Module.End K V) :
    mul (oneAddEps A) (oneSubEps A) = ⟨1, 0⟩ := by
  ext <;> simp [mul, oneAddEps, oneSubEps]

lemma mul_oneSubEps_oneAddEps (A : Module.End K V) :
    mul (oneSubEps A) (oneAddEps A) = ⟨1, 0⟩ := by
  ext <;> simp [mul, oneAddEps, oneSubEps]

lemma conj_const (A B : Module.End K V) :
    mul (mul (oneAddEps A) ⟨B, 0⟩) (oneSubEps A) = ⟨B, A * B - B * A⟩ := by
  ext <;> simp [mul, oneAddEps, oneSubEps, sub_eq_add_neg, add_comm]

end DualEnd

section FirstJetRigidity

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **First-Jet Representation Rigidity (Paper X §8.3 / §8.6)**: any first-order dual-numbers
deformation `ρ_ε(x) = ρ₀(x) + ε δ(x)` of a finite-dimensional `sl₂`-representation `ρ₀` over
`[Field K] [CharZero K]` is conjugate by `1 + ε A` (`A ∈ End K V`) to the constant
representation `ρ₀`. -/
theorem firstJet_section_conjugate_to_const [FiniteDimensional K V]
    (ρ₀ : Sl2 K →ₗ⁅K⁆ Module.End K V)
    (δ : Sl2 K →ₗ[K] Module.End K V)
    (hdef : ∀ x y : Sl2 K,
      δ ⁅x, y⁆ = (ρ₀ x * δ y - δ y * ρ₀ x) + (δ x * ρ₀ y - ρ₀ y * δ x)) :
    ∃ A : Module.End K V,
      (∀ x : Sl2 K, δ x = A * ρ₀ x - ρ₀ x * A) ∧
      (∀ x : Sl2 K,
        DualEnd.mul (DualEnd.mul (DualEnd.oneAddEps A) ⟨ρ₀ x, 0⟩) (DualEnd.oneSubEps A) =
          ⟨ρ₀ x, δ x⟩) := by
  let M := Sl2Module.ofLieHom ρ₀
  let EndM := M.hom M
  have hM_act : ∀ x : Sl2 K, M.act x = ρ₀ x := by
    intro x
    exact congr_arg (fun f : Sl2 K →ₗ⁅K⁆ Module.End K V => f x)
      (Sl2Module.equivLieHom.right_inv ρ₀)
  have hEndM_act : ∀ (x : Sl2 K) (T : Module.End K V), EndM.act x T = ρ₀ x * T - T * ρ₀ x := by
    intro x T
    ext v
    rw [Sl2Module.hom_act_apply, hM_act]
    rfl
  have hδ : δ ∈ Z1 EndM := by
    intro x y
    rw [hdef x y, hEndM_act, hEndM_act]
    abel
  obtain ⟨B, hB⟩ := exists_coboundary_of_isOneCocycle EndM hδ
  refine ⟨-B, fun x => ?_, fun x => ?_⟩
  · have hx := hB x
    rw [hEndM_act] at hx
    rw [hx]
    simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]
  · rw [DualEnd.conj_const]
    ext
    · rfl
    · have hx := hB x
      rw [hEndM_act] at hx
      rw [hx]
      simp [neg_mul, mul_neg, sub_eq_add_neg, add_comm]

end FirstJetRigidity

end ExoticS4.Sl2WhiteheadLevi
