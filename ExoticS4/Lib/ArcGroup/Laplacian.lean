/-
Commutation relations between the codifferential, Lie derivatives and interior products.
-/
module

public import ExoticS4.Lib.ArcGroup.Codifferential
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# The codifferential and Lie derivatives

Let `L` be a Lie algebra with a linear map `δ : L → L ⊗ L`, and `∂ = codiff δ` the induced
codifferential on alternating forms on `L` (`ExoticS4.Lib.ArcGroup.Codifferential`). This file
proves the commutation relations used in the proof of the Laplacian identity
`d ∂ + ∂ d = 2 E - ½ Ω` for `𝔰𝔩₂[u]` (step C of `ExoticS4/Lib/ArcGroup/STATUS.md`).

## Main results

* `lie_contract₂`: `L_x ι_t = ι_t L_x + ι_{x · t}` for `t : L ⊗ L`.
* `cocycleDefect δ x`: the map `y ↦ x · δ y - δ ⁅x, y⁆`, which vanishes for all `x` exactly when
  `δ` is a `1`-cocycle.
* `lie_codiff`: `L_x ∂ - ∂ L_x` is the codifferential of `cocycleDefect δ x`.
-/

@[expose] public section

open AlternatingMap TauCeti.LieModule.Cohomology
open scoped TensorProduct

namespace ExoticS4.ArcGroup

variable {R L N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

omit [LieRingModule L N] [LieModule R L N] in
/-- Interior products are additive in the form. -/
theorem curryLeft_sub {n : ℕ} (ω η : L [⋀^Fin (n + 1)]→ₗ[R] N) :
    (ω - η).curryLeft = ω.curryLeft - η.curryLeft := by
  ext x v
  simp

/-- `L_x ι_t ω = ι_t L_x ω + ι_{x · t} ω`. -/
theorem lie_contract₂ {n : ℕ} (x : L) (t : L ⊗[R] L) (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) :
    ⁅x, contract₂ t ω⁆ = contract₂ t ⁅x, ω⁆ + contract₂ ⁅x, t⁆ ω := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 := curryLeft_lie x ω a
    have h2 := curryLeft_lie x (ω.curryLeft a) b
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply]
    simp only [contract₂_tmul]
    rw [h1]
    ext w
    have h3 := congr($h2 w)
    simp only [sub_apply, add_apply, curryLeft_apply_apply] at h3 ⊢
    rw [h3]
    abel
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, lie_add, ht, ht']; abel

variable (δ : L →ₗ[R] L ⊗[R] L)

/-- The failure of `δ` to be a `1`-cocycle at `x`: `y ↦ x · δ y - δ ⁅x, y⁆`. -/
def cocycleDefect (x : L) : L →ₗ[R] L ⊗[R] L :=
  LieModule.toEnd R L (L ⊗[R] L) x ∘ₗ δ - δ ∘ₗ LieModule.toEnd R L L x

@[simp]
theorem cocycleDefect_apply (x y : L) : cocycleDefect δ x y = ⁅x, δ y⁆ - δ ⁅x, y⁆ := rfl

/-- `L_x ∂ - ∂ L_x` is the codifferential of the cocycle defect of `δ` at `x`. -/
theorem lie_codiff (x : L) :
    ∀ (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[R] N),
      ⁅x, codiff δ n ω⁆ = codiff δ n ⁅x, ω⁆ + codiff (cocycleDefect δ x) n ω := by
  intro n
  induction n with
  | zero => intro ω; simp
  | succ n ih =>
    intro ω
    refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    simp only [curryLeft_lie, curryLeft_codiff_succ, curryLeft_add, LinearMap.add_apply, lie_sub,
      ih, lie_contract₂, cocycleDefect_apply, map_sub, LinearMap.sub_apply]
    abel

/-! ### The Laplacian `d ∂ + ∂ d` -/

/-- The Laplacian `d ∂ + ∂ d` on `n`-forms (`∂ d` on `0`-forms, which vanishes). -/
def laplacian : (n : ℕ) → (L [⋀^Fin n]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N
  | 0 => 0
  | n + 1 => d R L N n ∘ₗ codiff δ n + codiff δ (n + 1) ∘ₗ d R L N (n + 1)

/-- The commutator of the Laplacian with an interior product `ι_x`, on forms of degree at least
two: `codiff (cocycleDefect δ x) + [ι_{δ x}, d]`. -/
def laplacianDefect (x : L) (n : ℕ) :
    (L [⋀^Fin (n + 2)]→ₗ[R] N) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] N :=
  codiff (cocycleDefect δ x) (n + 1) + contract₂ (δ x) ∘ₗ d R L N (n + 2) -
    d R L N n ∘ₗ contract₂ (δ x)

/-- `ι_x Δ η = ι_{δ x} d η` on `1`-forms. -/
theorem curryLeft_laplacian_one (η : L [⋀^Fin 1]→ₗ[R] N) (x : L) :
    (laplacian δ 1 η).curryLeft x = contract₂ (δ x) (d R L N 1 η) := by
  simp [laplacian]

/-- `ι_x Δ ω = Δ ι_x ω + laplacianDefect δ x ω` on forms of degree at least two. -/
theorem curryLeft_laplacian_succ {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) (x : L) :
    (laplacian δ (n + 2) ω).curryLeft x =
      laplacian δ (n + 1) (ω.curryLeft x) + laplacianDefect δ x n ω := by
  simp only [laplacian, laplacianDefect, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, curryLeft_add, curryLeft_d_succ, curryLeft_codiff_succ, lie_codiff,
    map_sub]
  abel

/-- The commutator of `laplacianDefect` with an interior product, in degree two. -/
theorem curryLeft_laplacianDefect_zero (ω : L [⋀^Fin 2]→ₗ[R] N) (x y : L) :
    (laplacianDefect δ x 0 ω).curryLeft y =
      contract₂ (cocycleDefect δ x y - ⁅y, δ x⁆) ω -
        contract₂ (δ x) (d R L N 1 (ω.curryLeft y)) := by
  simp only [laplacianDefect, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    curryLeft_add, curryLeft_sub, curryLeft_d_zero, curryLeft_d_succ, curryLeft_codiff_succ,
    curryLeft_contract₂, lie_contract₂, codiff_zero, map_sub, LinearMap.sub_apply]
  abel

/-- The commutator of `laplacianDefect` with an interior product is a contraction:
`ι_y R_x ω = -R_x ι_y ω + ι_{s} ω` with `s = cocycleDefect δ x y - y · δ x`. -/
theorem curryLeft_laplacianDefect_succ {n : ℕ} (ω : L [⋀^Fin (n + 3)]→ₗ[R] N) (x y : L) :
    (laplacianDefect δ x (n + 1) ω).curryLeft y =
      contract₂ (cocycleDefect δ x y - ⁅y, δ x⁆) ω - laplacianDefect δ x n (ω.curryLeft y) := by
  simp only [laplacianDefect, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    curryLeft_add, curryLeft_sub, curryLeft_d_succ, curryLeft_codiff_succ,
    curryLeft_contract₂, lie_contract₂, map_sub, LinearMap.sub_apply]
  abel

/-- **Reduction of a Laplacian identity to degrees one and two.** Let `C` be a family of
submodules of forms stable under interior products, and `T` a family of operators whose
commutators with interior products are operators `U x` (`hT`), whose commutators are in turn
contractions with tensors `u x y` (`hU`). If `d ∂ + ∂ d = T` on `1`-forms in `C` (`h1`) and the
tensors `cocycleDefect δ x y - y · δ x - u x y` contract to zero against forms in `C` (`h2`), then
`d ∂ + ∂ d = T` on all forms in `C`. -/
theorem laplacian_eq_of
    (C : ∀ n, Submodule R (L [⋀^Fin n]→ₗ[R] N))
    (hC : ∀ n, ∀ ω ∈ C (n + 1), ∀ x, ω.curryLeft x ∈ C n)
    (T : ∀ n, (L [⋀^Fin n]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N)
    (U : L → ∀ n, (L [⋀^Fin (n + 1)]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N)
    (u : L → L → L ⊗[R] L)
    (hT0 : ∀ ω, T 0 ω = 0)
    (hT : ∀ n ω x, (T (n + 1) ω).curryLeft x = T n (ω.curryLeft x) + U x n ω)
    (hU : ∀ n ω x y,
      (U x (n + 1) ω).curryLeft y = contract₂ (u x y) ω - U x n (ω.curryLeft y))
    (h1 : ∀ ω ∈ C 1, laplacian δ 1 ω = T 1 ω)
    (h2 : ∀ n, ∀ ω ∈ C (n + 2), ∀ x y,
      contract₂ (cocycleDefect δ x y - ⁅y, δ x⁆ - u x y) ω = 0) :
    ∀ n, ∀ ω ∈ C n, laplacian δ n ω = T n ω := by
  have h2' : ∀ n, ∀ ω ∈ C (n + 2), ∀ x y,
      contract₂ (cocycleDefect δ x y - ⁅y, δ x⁆) ω = contract₂ (u x y) ω := by
    intro n ω hω x y
    have h := h2 n ω hω x y
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    exact h
  have key : ∀ n x, ∀ ω ∈ C (n + 2), laplacianDefect δ x n ω = U x (n + 1) ω := by
    intro n
    induction n with
    | zero =>
      intro x ω hω
      refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
      have h := congr($(h1 _ (hC 1 ω hω y)).curryLeft x)
      rw [curryLeft_laplacian_one, hT, hT0] at h
      simp only [zero_add] at h
      rw [curryLeft_laplacianDefect_zero, hU, h2' 0 ω hω, h]
    | succ n ih =>
      intro x ω hω
      refine curryLeft_injective (LinearMap.ext fun y ↦ ?_)
      rw [curryLeft_laplacianDefect_succ, hU, h2' (n + 1) ω hω, ih x _ (hC _ ω hω y)]
  intro n
  induction n with
  | zero => intro ω _; rw [hT0]; rfl
  | succ n ih =>
    cases n with
    | zero => exact h1
    | succ m =>
      intro ω hω
      refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
      rw [curryLeft_laplacian_succ, hT, ih _ (hC _ ω hω x), key m x ω hω]

end ExoticS4.ArcGroup
