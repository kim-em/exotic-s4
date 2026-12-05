/-
The codifferential on alternating forms induced by a cobracket.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# The codifferential of a cobracket

Let `L` be a module and `δ : L →ₗ L ⊗ L` a linear map (a "cobracket"). On alternating forms on
`L` it induces an operator `∂ : ⋀ⁿ⁺¹ L^* → ⋀ⁿ L^*` of degree `-1`,

  `(∂ ω)(x₁, …, xₙ) = ∑ₛ (-1)^(s-1) ω(δ(xₛ), x₁, …, x̂ₛ, …, xₙ)`,

where `ω(a ⊗ b, …) = ω(a, b, …)`. When `δ` is dual to a Lie bracket on (a restricted dual of)
`L`, this is the Koszul boundary of that Lie algebra, written on forms.

This is step C of the plan in `ExoticS4/Lib/ArcGroup/STATUS.md` for X Lemma 7.9: for
`L = 𝔰𝔩₂[u]` and the cobracket dual to the bracket of `u⁻¹ 𝔰𝔩₂[u⁻¹]`, the operator `∂` is the
contracting homotopy of the relative Chevalley-Eilenberg complex of `(𝔰𝔩₂[u], 𝔰𝔩₂)`.

As for the Chevalley-Eilenberg differential in Tau Ceti, `∂` is constructed one degree at a time
through its commutation relation with interior products,

  `ι_x ∂ ω = ι_{δ x} ω - ∂ ι_x ω`     (`curryLeft_codiff_succ`),

where `ι_{a ⊗ b} ω = ω(a, b, …)` is `contract₂`.

## Main definitions

* `ExoticS4.ArcGroup.contract₂ t`: contraction of a form with a tensor `t : L ⊗ L`.
* `ExoticS4.ArcGroup.codiff δ n`: the codifferential `⋀ⁿ⁺¹ L^* → ⋀ⁿ L^*`.
-/

@[expose] public section

open Fin AlternatingMap
open scoped TensorProduct

namespace ExoticS4.ArcGroup

variable {R L N : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]

/-- Contraction of an alternating form with a tensor: `contract₂ (a ⊗ b) ω = ω(a, b, …)`. -/
def contract₂ {n : ℕ} :
    L ⊗[R] L →ₗ[R] (L [⋀^Fin (n + 2)]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b => (curryLeftLinearMap (R := R) (M := L) (N := N) (n := n)).flip b ∘ₗ
      (curryLeftLinearMap (R := R) (M := L) (N := N) (n := n + 1)).flip a)
    (fun a a' b => by ext; simp)
    (fun c a b => by ext; simp)
    (fun a b b' => by ext; simp)
    (fun c a b => by ext; simp)

@[simp]
theorem contract₂_tmul {n : ℕ} (a b : L) (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) :
    contract₂ (a ⊗ₜ[R] b) ω = (ω.curryLeft a).curryLeft b := rfl

/-- Contraction with a tensor commutes with interior products. -/
theorem curryLeft_contract₂ {n : ℕ} (t : L ⊗[R] L) (ω : L [⋀^Fin (n + 3)]→ₗ[R] N) (x : L) :
    (contract₂ t ω).curryLeft x = contract₂ t (ω.curryLeft x) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [contract₂_tmul, contract₂_tmul, curryLeft_curryLeft_eq_neg _ b x,
      curryLeft_curryLeft_eq_neg ω a x]
    ext w
    simp
  | add t t' ht ht' => simp [ht, ht']

variable (δ : L →ₗ[R] L ⊗[R] L)

/-- The family `x ↦ ι_{δ x} ω`. -/
def contractFamily {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) : L →ₗ[R] L [⋀^Fin n]→ₗ[R] N :=
  (contract₂ (R := R) (L := L) (N := N) (n := n)).flip ω ∘ₗ δ

@[simp]
theorem contractFamily_apply {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) (x : L) :
    contractFamily δ ω x = contract₂ (δ x) ω := rfl

/-- The codifferential with values in multilinear maps, defined by
`ι_x ∂ ω = ι_{δ x} ω - ∂ ι_x ω` before alternation is known. -/
def codiffAux :
    (n : ℕ) → (L [⋀^Fin (n + 1)]→ₗ[R] N) →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) N
  | 0 => 0
  | n + 1 =>
    { toFun ω := (toMultilinearMapLM ∘ₗ contractFamily δ ω - codiffAux n ∘ₗ ω.curryLeft).uncurryLeft
      map_add' ω ω' := by ext v; simp; abel
      map_smul' c ω := by ext v; simp [smul_sub] }

theorem codiffAux_succ_apply {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) (v : Fin (n + 1) → L) :
    codiffAux δ (n + 1) ω v =
      contract₂ (δ (v 0)) ω (tail v) - codiffAux δ n (ω.curryLeft (v 0)) (tail v) := by
  simp [codiffAux]

/-- The multilinear codifferential vanishes on tuples with two equal entries. -/
theorem codiffAux_map_eq_zero_of_eq :
    ∀ (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[R] N) (v : Fin n → L) (i j : Fin n),
      v i = v j → i ≠ j → codiffAux δ n ω v = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro ω v i j hv hij
    cases n with
    | zero => exact absurd (Fin.ext (by omega)) hij
    | succ m =>
      let D : (L [⋀^Fin (m + 2)]→ₗ[R] N) →ₗ[R] L [⋀^Fin (m + 1)]→ₗ[R] N :=
        { toFun η := ⟨codiffAux δ (m + 1) η, ih η⟩
          map_add' η η' := by ext; simp
          map_smul' c η := by ext; simp }
      let g : L →ₗ[R] L [⋀^Fin (m + 1)]→ₗ[R] N := contractFamily δ ω - D ∘ₗ ω.curryLeft
      have hg : ∀ x, (g x).curryLeft x = 0 := by
        intro x
        ext w
        have hD : D (ω.curryLeft x) (Matrix.vecCons x w) = contract₂ (δ x) (ω.curryLeft x) w := by
          change codiffAux δ (m + 1) _ _ = _
          simp [codiffAux_succ_apply, Fin.tail_def]
        have hC : contract₂ (δ x) ω (Matrix.vecCons x w) = contract₂ (δ x) (ω.curryLeft x) w := by
          rw [← curryLeft_apply_apply, curryLeft_contract₂]
        simp only [g, curryLeft_apply_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          contractFamily_apply, sub_apply, hD, hC, sub_self, zero_apply]
      have h := (uncurryLeft g hg).map_eq_zero_of_eq v hv hij
      rw [uncurryLeft_apply] at h
      rw [codiffAux_succ_apply]
      simpa [g, D] using h

/-- **The codifferential** `∂ : ⋀ⁿ⁺¹ L^* → ⋀ⁿ L^*` of the cobracket `δ`. -/
def codiff (n : ℕ) : (L [⋀^Fin (n + 1)]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N where
  toFun ω := ⟨codiffAux δ n ω, codiffAux_map_eq_zero_of_eq δ n ω⟩
  map_add' ω ω' := by ext; simp
  map_smul' c ω := by ext; simp

/-- The codifferential of a `1`-form vanishes. -/
@[simp]
theorem codiff_zero (ω : L [⋀^Fin 1]→ₗ[R] N) : codiff δ 0 ω = 0 := by
  ext v
  simp [codiff, codiffAux]

/-- `ι_x ∂ ω = ι_{δ x} ω - ∂ ι_x ω`. -/
@[simp]
theorem curryLeft_codiff_succ {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) (x : L) :
    (codiff δ (n + 1) ω).curryLeft x = contract₂ (δ x) ω - codiff δ n (ω.curryLeft x) := by
  ext w
  simp [codiff, codiffAux_succ_apply, Fin.tail_def]

end ExoticS4.ArcGroup
