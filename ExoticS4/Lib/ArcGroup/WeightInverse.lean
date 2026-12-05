/-
Division by the total weight on alternating forms on `𝔰𝔩₂[u]`.
-/
module

public import ExoticS4.Lib.ArcGroup.CobracketCocycle
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars

/-!
# Dividing forms on `𝔰𝔩₂[u]` by the total weight

A mode `z uᵐ` of `L = 𝔰𝔩₂[u]` has weight `m`. For `s : ℕ` and an alternating form `ω` on `L` we
construct the alternating form `weightInv s n ω` whose value on modes is

  `(weightInv s n ω) (z₁ u^{m₁}, …, zₙ u^{mₙ}) = (s + m₁ + ⋯ + mₙ)⁻¹ ω (z₁ u^{m₁}, …, zₙ u^{mₙ})`.

For `s = 0` this inverts the Euler derivation `L_E` on forms vanishing on constant currents
(step 4 of the plan for step C in `ExoticS4/Lib/ArcGroup/STATUS.md`).

The construction: base change `ω` to an alternating form on `k[T] ⊗ L` over `k[T]`
(`baseChangeAlt`), pull back along the scaling map `z uᵐ ↦ Tᵐ ⊗ z uᵐ` (`scaling`), and apply the
functional `Tᵐ ↦ (s + m)⁻¹` (`weightFunctional`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial LieAlgebra.SpecialLinear AlternatingMap TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup

section Generic

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Alternating maps that agree on tuples from a spanning set are equal. -/
theorem alternatingMap_ext_of_span {S : Set M} (hS : Submodule.span R S = ⊤) :
    ∀ {n : ℕ} {f g : M [⋀^Fin n]→ₗ[R] N},
      (∀ v : Fin n → M, (∀ i, v i ∈ S) → f v = g v) → f = g := by
  intro n
  induction n with
  | zero =>
    intro f g h
    ext v
    exact h v fun i ↦ i.elim0
  | succ n ih =>
    intro f g h
    refine curryLeft_injective (LinearMap.ext_on hS fun x hx ↦ ih fun v hv ↦ ?_)
    rw [curryLeft_apply_apply, curryLeft_apply_apply]
    exact h _ (Fin.cases hx hv)

variable (A : Type*) [CommRing A] [Algebra R A]

/-- The base change of an alternating map `ω : Mⁿ → N` to an `A`-alternating map
`(A ⊗ M)ⁿ → A ⊗ N`. -/
def baseChangeAlt {n : ℕ} (ω : M [⋀^Fin n]→ₗ[R] N) : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] A ⊗[R] N :=
  (((exteriorPower.alternatingMapLinearEquiv ω).baseChange A) ∘ₗ
    (exteriorPower.baseChangeEquiv R M A n).symm.toLinearMap).compAlternatingMap
      (exteriorPower.ιMulti A n)

theorem baseChangeAlt_tmul {n : ℕ} (ω : M [⋀^Fin n]→ₗ[R] N) (s : Fin n → A) (m : Fin n → M) :
    baseChangeAlt A ω (fun j ↦ s j ⊗ₜ[R] m j) = (∏ j, s j) ⊗ₜ[R] ω m := by
  simp [baseChangeAlt, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

end Generic

variable (k : Type) [Field k]

local notation "𝔤" => sl (Fin 2) k

/-- The modes `z uᵐ` span `𝔰𝔩₂[u]`. -/
theorem span_modes :
    Submodule.span k (Set.range fun p : ℕ × 𝔤 ↦ (monomial p.1 (1 : k) ⊗ₜ[k] p.2 : PolyCurrents k))
      = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul p z =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [TensorProduct.add_tmul]; exact add_mem hp hq
  | monomial m a =>
    have hma : monomial m a ⊗ₜ[k] z = a • (monomial m (1 : k) ⊗ₜ[k] z : PolyCurrents k) := by
      rw [TensorProduct.smul_tmul', smul_monomial, smul_eq_mul, mul_one]
    rw [hma]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, z), rfl⟩)

variable {k} in
/-- Alternating forms on `𝔰𝔩₂[u]` that agree on modes are equal. -/
theorem ext_modes {N : Type*} [AddCommGroup N] [Module k N] {n : ℕ}
    {f g : PolyCurrents k [⋀^Fin n]→ₗ[k] N}
    (h : ∀ (m : Fin n → ℕ) (z : Fin n → 𝔤),
      f (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) = g (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j)) :
    f = g := by
  refine alternatingMap_ext_of_span (span_modes k) fun v hv ↦ ?_
  choose p hp using hv
  have hv' : v = fun j ↦ monomial (p j).1 (1 : k) ⊗ₜ[k] (p j).2 := funext fun j ↦ (hp j).symm
  rw [hv']
  exact h _ _

/-- The map `uᵐ ↦ Tᵐ ⊗ uᵐ`. -/
def scalingPoly : k[X] →ₗ[k] k[X] ⊗[k] k[X] :=
  (aeval (X ⊗ₜ[k] X : k[X] ⊗[k] k[X])).toLinearMap

theorem scalingPoly_monomial (m : ℕ) :
    scalingPoly k (monomial m 1) = monomial m 1 ⊗ₜ[k] monomial m 1 := by
  rw [scalingPoly, AlgHom.toLinearMap_apply, ← X_pow_eq_monomial, map_pow, aeval_X,
    Algebra.TensorProduct.tmul_pow]

/-- The scaling map `z uᵐ ↦ Tᵐ ⊗ z uᵐ` from `𝔰𝔩₂[u]` to `k[T] ⊗ 𝔰𝔩₂[u]`. -/
def scaling : PolyCurrents k →ₗ[k] k[X] ⊗[k] PolyCurrents k :=
  (TensorProduct.assoc k k[X] k[X] 𝔤).toLinearMap ∘ₗ (scalingPoly k).rTensor 𝔤

theorem scaling_mode (m : ℕ) (z : 𝔤) :
    scaling k (monomial m 1 ⊗ₜ[k] z) = monomial m 1 ⊗ₜ[k] (monomial m 1 ⊗ₜ[k] z) := by
  simp [scaling, scalingPoly_monomial]

/-- The functional `Tᵐ ↦ (s + m)⁻¹` on `k[T]`. -/
def weightCoeff (s : ℕ) : k[X] →ₗ[k] k :=
  Polynomial.lsum fun m ↦ ((s + m : ℕ) : k)⁻¹ • LinearMap.id

theorem weightCoeff_monomial (s m : ℕ) :
    weightCoeff k s (monomial m 1) = ((s + m : ℕ) : k)⁻¹ := by
  simp [weightCoeff, lsum_apply, sum_monomial_index]

/-- The functional `Tᵐ ⊗ c ↦ (s + m)⁻¹ c` on `k[T] ⊗ k`. -/
def weightFunctional (s : ℕ) : k[X] ⊗[k] Coeff k →ₗ[k] Coeff k :=
  TensorProduct.lift ((LinearMap.lsmul k (Coeff k)).comp (weightCoeff k s))

/-- Division of a form by `s` plus the total weight of its arguments. -/
def weightInv (s n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k :=
  ((weightFunctional k s).compAlternatingMap
    ((baseChangeAlt k[X] ω).restrictScalars k)).compLinearMap (scaling k)

theorem weightInv_modes (s n : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) (m : Fin n → ℕ)
    (z : Fin n → 𝔤) :
    weightInv k s n ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) =
      ((s + ∑ j, m j : ℕ) : k)⁻¹ • ω (fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z j) := by
  have hprod : ∏ j, (monomial (m j) (1 : k)) = monomial (∑ j, m j) 1 := by
    simp_rw [← X_pow_eq_monomial, Finset.prod_pow_eq_pow_sum]
  simp only [weightInv, compLinearMap_apply, scaling_mode]
  rw [LinearMap.compAlternatingMap_apply,
    AlternatingMap.coe_restrictScalars, baseChangeAlt_tmul, hprod, weightFunctional,
    TensorProduct.lift.tmul, LinearMap.comp_apply, weightCoeff_monomial, LinearMap.lsmul_apply]

variable {k}

/-- Forms of positive degree whose interior products along modes agree are equal. -/
theorem ext_curryLeft_modes {N : Type*} [AddCommGroup N] [Module k N] {n : ℕ}
    {f g : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] N}
    (h : ∀ (b : ℕ) (z : 𝔤), f.curryLeft (monomial b (1 : k) ⊗ₜ[k] z) =
      g.curryLeft (monomial b (1 : k) ⊗ₜ[k] z)) : f = g := by
  refine curryLeft_injective (LinearMap.ext_on (span_modes k) ?_)
  rintro _ ⟨p, rfl⟩
  exact h _ _

theorem vecCons_modes {n : ℕ} (a : ℕ) (z : 𝔤) (m : Fin n → ℕ) (z' : Fin n → 𝔤) :
    (Matrix.vecCons (monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k)
        fun j ↦ monomial (m j) (1 : k) ⊗ₜ[k] z' j) =
      fun j ↦ monomial ((Fin.cons a m : Fin (n + 1) → ℕ) j) (1 : k) ⊗ₜ[k]
        (Fin.cons z z' : Fin (n + 1) → 𝔤) j := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

variable (k)

@[simp]
theorem weightInv_zero (s n : ℕ) : weightInv k s n 0 = 0 :=
  ext_modes fun m z ↦ by rw [weightInv_modes]; simp

theorem weightInv_sub (s n : ℕ) (ω η : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k) :
    weightInv k s n (ω - η) = weightInv k s n ω - weightInv k s n η :=
  ext_modes fun m z ↦ by
    simp only [sub_apply, weightInv_modes, smul_sub]

/-- Interior products along a mode of weight `a` shift the parameter of `weightInv` by `a`. -/
theorem curryLeft_weightInv (s n a : ℕ) (z : 𝔤)
    (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k) :
    (weightInv k s (n + 1) ω).curryLeft (monomial a (1 : k) ⊗ₜ[k] z) =
      weightInv k (s + a) n (ω.curryLeft (monomial a (1 : k) ⊗ₜ[k] z)) :=
  ext_modes fun m z' ↦ by
    rw [curryLeft_apply_apply, vecCons_modes, weightInv_modes, weightInv_modes,
      curryLeft_apply_apply, vecCons_modes, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]

/-- Lie derivatives along a mode of weight `a` shift the parameter of `weightInv` by `a`. -/
theorem lie_weightInv (a : ℕ) (z : 𝔤) :
    ∀ (n s : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
      ⁅(monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k), weightInv k s n ω⁆ =
        weightInv k (s + a) n ⁅(monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k), ω⁆ := by
  intro n
  induction n with
  | zero => intro s ω; rw [lie_zeroForm, lie_zeroForm, weightInv_zero]
  | succ n ih =>
    intro s ω
    refine ext_curryLeft_modes fun b z' ↦ ?_
    have hbr : ⁅(monomial a (1 : k) ⊗ₜ[k] z : PolyCurrents k), monomial b (1 : k) ⊗ₜ[k] z'⁆ =
        monomial (a + b) (1 : k) ⊗ₜ[k] ⁅z, z'⁆ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, monomial_mul_monomial, mul_one]
    rw [curryLeft_lie, curryLeft_weightInv, ih, hbr, curryLeft_weightInv, curryLeft_weightInv,
      curryLeft_lie, weightInv_sub, hbr, add_right_comm s b a, add_assoc s a b]

/-- `weightInv` commutes with the Chevalley-Eilenberg differential. -/
theorem d_weightInv :
    ∀ (n s : ℕ) (ω : PolyCurrents k [⋀^Fin n]→ₗ[k] Coeff k),
      d k (PolyCurrents k) (Coeff k) n (weightInv k s n ω) =
        weightInv k s (n + 1) (d k (PolyCurrents k) (Coeff k) n ω) := by
  intro n
  induction n with
  | zero =>
    intro s ω
    refine ext_curryLeft_modes fun b z' ↦ ?_
    rw [curryLeft_weightInv, curryLeft_d_zero,
      curryLeft_d_zero, lie_zeroForm, lie_zeroForm, weightInv_zero]
  | succ n ih =>
    intro s ω
    refine ext_curryLeft_modes fun b z' ↦ ?_
    rw [curryLeft_weightInv, curryLeft_d_succ,
      curryLeft_d_succ, lie_weightInv, curryLeft_weightInv, ih,
      weightInv_sub]

/-- **`weightInv 0` inverts the Euler derivation** on forms of positive degree vanishing on
constant currents. -/
theorem euler_weightInv [CharZero k] (n : ℕ) (ω : PolyCurrents k [⋀^Fin (n + 1)]→ₗ[k] Coeff k)
    (hω : ω ∈ vanishOnConst k (n + 1)) :
    (euler k).alternatingDerivation (weightInv k 0 (n + 1) ω) = ω := by
  refine ext_modes fun m z ↦ ?_
  have hE : ∀ i, euler k (monomial (m i) (1 : k) ⊗ₜ[k] z i) =
      (m i : k) • (monomial (m i) (1 : k) ⊗ₜ[k] z i : PolyCurrents k) := fun i ↦ by
    rw [euler, LinearMap.rTensor_tmul, eulerPoly_monomial, TensorProduct.smul_tmul']
  rw [LinearMap.alternatingDerivation_apply]
  simp only [hE, AlternatingMap.map_update_smul, Function.update_eq_self, weightInv_modes]
  rw [← Finset.sum_smul, zero_add, ← Nat.cast_sum]
  by_cases h0 : ∑ j, m j = 0
  · have hm : m 0 = 0 := (Finset.sum_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    rw [vanishOnConst, Submodule.mem_conormalForms] at hω
    have hz : (monomial (m 0) (1 : k) ⊗ₜ[k] z 0 : PolyCurrents k) ∈ constCurrents k :=
      ⟨z 0, by rw [hm, monomial_zero_one]; rfl⟩
    rw [hω _ 0 (by simpa using hz), smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0), one_smul]

end ExoticS4.ArcGroup
