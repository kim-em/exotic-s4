/-
Decomposition of `SL₂(ℤ)`-shear modules into `Std ⊗ Mult` and trivial common fixed spaces of
(squared) slope shears (Paper X, Theorem 8.5(3), l. 5675–5691; blueprint `notes-C-sec8-10.md`
§C.3 and D13; resolves `PI-082` in `blueprint/paper-issues.md`).
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.NoncommRing

/-!
# `SL₂(ℤ)` shear-module decomposition and common fixed spaces

This file formalizes the algebraic core of the `SL₂(ℤ)` shear-module argument in Paper X,
Theorem 8.5(3) (l. 5675–5691; `blueprint/notes-C-sec8-10.md`, §C.3 and D13) and resolves
`PI-082` (`blueprint/paper-issues.md`, regarding squared shears about two independent axes).

Let `R` be a commutative ring with `IsUnit (2 : R)` and `M` an `R`-module equipped with a
`ShearPair R M`: two unipotent endomorphisms `U, V : Module.End R M` satisfying
`(U - 1) ^ 2 = 0`, `(V - 1) ^ 2 = 0`, the braid relation `U * V * U = V * U * V`, and the
Weyl-element relation `(U * V * U) ^ 2 = -1` (so `-I ∈ SL₂(ℤ)` acts by `-1`).

## Main results

* `unipotent_pow_sub_one`, `ker_sq_sub_one_eq_ker_sub_one`: for any endomorphism `T` with
  `(T - 1) ^ 2 = 0`, `T` is invertible with inverse `2 - T`, `T ^ n - 1 = n • (T - 1)` for all
  `n : ℕ`, and when `IsUnit (2 : R)` we have `ker (T ^ 2 - 1) = ker (T - 1)`.
* `braid_nilpotent_identities`: for `U₀ := U - 1` and `V₀ := V - 1`,
  `U₀ * V₀ * U₀ = -U₀`, `V₀ * U₀ * V₀ = -V₀`, and `U₀ * V₀ + V₀ * U₀ = -1`.
* `shearIdempotent_orthog_sum`: `e₁ := -U₀ * V₀` and `e₂ := -V₀ * U₀` are orthogonal
  idempotents summing to `1`, with `range e₁ = ker U₀` and `range e₂ = ker V₀`.
* `stdTensorMultEquiv`: explicit `R`-linear equivalence `M ≃ₗ[R] (Fin 2 → LinearMap.ker S.U₀)`
  intertwining `U` with `!![1, 1; 0, 1]`, `V` with `!![1, 0; -1, 1]`, and the induced
  `SL₂(ℤ)` action `S.sl2Action h2` with the standard action on the `Fin 2` coordinate.
* `fixedSpace_inf_eq_bot_of_isUnit_det` and `fixedSpace_sq_inf_eq_bot_of_isUnit_det`: slope
  shears `T_{p,q}` are unipotent with inverse `2 - T_{p,q}`, and for two slopes
  `(p₁, q₁), (p₂, q₂) : ℤ × ℤ` with `IsUnit ((p₁ * q₂ - q₁ * p₂ : ℤ) : R)`, both the shears
  and their squares have trivial common fixed space:
  `ker (T₁ - 1) ⊓ ker (T₂ - 1) = ⊥` and `ker (T₁ ^ 2 - 1) ⊓ ker (T₂ ^ 2 - 1) = ⊥`.
-/

@[expose] public section

namespace ExoticS4.ShearModule

open Matrix

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ### Section 1: General unipotent shears and powers (resolves PI-082) -/

/-- If `(T - 1) ^ 2 = 0`, then `T * (2 - T) = 1`. -/
theorem unipotent_mul_two_sub {T : Module.End R M} (hT : (T - 1) ^ 2 = 0) :
    T * (2 - T) = 1 := by
  have h0 : T * T - 2 * T + 1 = 0 := by
    have h1 : (T - 1) * (T - 1) = 0 := by rwa [← pow_two]
    calc T * T - 2 * T + 1 = (T - 1) * (T - 1) := by noncomm_ring
      _ = 0 := h1
  calc T * (2 - T) = 1 - (T * T - 2 * T + 1) := by noncomm_ring
    _ = 1 := by rw [h0, sub_zero]

/-- If `(T - 1) ^ 2 = 0`, then `(2 - T) * T = 1`. -/
theorem two_sub_mul_unipotent {T : Module.End R M} (hT : (T - 1) ^ 2 = 0) :
    (2 - T) * T = 1 := by
  have h0 : T * T - 2 * T + 1 = 0 := by
    have h1 : (T - 1) * (T - 1) = 0 := by rwa [← pow_two]
    calc T * T - 2 * T + 1 = (T - 1) * (T - 1) := by noncomm_ring
      _ = 0 := h1
  calc (2 - T) * T = 1 - (T * T - 2 * T + 1) := by noncomm_ring
    _ = 1 := by rw [h0, sub_zero]

/-- Any endomorphism `T` with `(T - 1) ^ 2 = 0` is a unit in `Module.End R M`. -/
theorem unipotent_isUnit {T : Module.End R M} (hT : (T - 1) ^ 2 = 0) : IsUnit T :=
  ⟨⟨T, 2 - T, unipotent_mul_two_sub hT, two_sub_mul_unipotent hT⟩, rfl⟩

/-- The `R`-linear automorphism of `M` induced by a unipotent shear `T` with `(T - 1) ^ 2 = 0`,
having explicit inverse `2 - T`. -/
def unipotentEquiv (T : Module.End R M) (hT : (T - 1) ^ 2 = 0) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap T (2 - T) (unipotent_mul_two_sub hT) (two_sub_mul_unipotent hT)

@[simp]
theorem unipotentEquiv_toLinearMap (T : Module.End R M) (hT : (T - 1) ^ 2 = 0) :
    (unipotentEquiv T hT).toLinearMap = T := rfl

@[simp]
theorem unipotentEquiv_symm_toLinearMap (T : Module.End R M) (hT : (T - 1) ^ 2 = 0) :
    (unipotentEquiv T hT).symm.toLinearMap = 2 - T := rfl

/-- For any unipotent shear `(T - 1) ^ 2 = 0` and any `n : ℕ`, `T ^ n - 1 = n • (T - 1)`. -/
theorem unipotent_pow_sub_one {T : Module.End R M} (hT : (T - 1) ^ 2 = 0) (n : ℕ) :
    T ^ n - 1 = n • (T - 1) := by
  have hsq : (T - 1) * (T - 1) = 0 := by rwa [← pow_two]
  have hpow : ∀ k : ℕ, T ^ k = 1 + k • (T - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hT1 : T = 1 + (T - 1) := by noncomm_ring
      calc T ^ (k + 1) = T ^ k * T := pow_succ T k
        _ = (1 + k • (T - 1)) * (1 + (T - 1)) := by rw [ih, ← hT1]
        _ = 1 + (T - 1) + k • (T - 1) + (k • (T - 1)) * (T - 1) := by noncomm_ring
        _ = 1 + (T - 1) + k • (T - 1) + k • ((T - 1) * (T - 1)) := by rw [smul_mul_assoc]
        _ = 1 + (k + 1) • (T - 1) := by
          rw [hsq, smul_zero, add_zero, succ_nsmul, add_assoc]
          abel
  rw [hpow n, add_sub_cancel_left]

/-- For any unipotent shear `(T - 1) ^ 2 = 0`, `T ^ 2 - 1 = 2 • (T - 1)`. -/
theorem unipotent_sq_sub_one {T : Module.End R M} (hT : (T - 1) ^ 2 = 0) :
    T ^ 2 - 1 = 2 • (T - 1) :=
  unipotent_pow_sub_one hT 2

/-- For a unipotent shear `(T - 1) ^ 2 = 0` and any `n : ℕ` that is a unit in `R`,
`ker (T ^ n - 1) = ker (T - 1)`. -/
theorem ker_pow_sub_one_eq_ker_sub_one {T : Module.End R M} (hT : (T - 1) ^ 2 = 0)
    {n : ℕ} (hn : IsUnit (n : R)) :
    LinearMap.ker (T ^ n - 1) = LinearMap.ker (T - 1) := by
  obtain ⟨u, hu⟩ := hn
  ext x
  simp only [LinearMap.mem_ker, unipotent_pow_sub_one hT n, LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul R n, ← hu]
  constructor
  · intro h
    have h' := congrArg (fun y : M => (u⁻¹ : Rˣ) • y) h
    simpa [Units.smul_def, smul_smul] using h'
  · intro h
    rw [h, smul_zero]

/-- **PI-082 resolution**: for any unipotent shear `(T - 1) ^ 2 = 0` over a commutative ring `R`
with `IsUnit (2 : R)`, squaring the shear does not enlarge its fixed space:
`ker (T ^ 2 - 1) = ker (T - 1)`. -/
theorem ker_sq_sub_one_eq_ker_sub_one {T : Module.End R M} (hT : (T - 1) ^ 2 = 0)
    (h2 : IsUnit (2 : R)) :
    LinearMap.ker (T ^ 2 - 1) = LinearMap.ker (T - 1) :=
  ker_pow_sub_one_eq_ker_sub_one hT (by simpa using h2)

/-! ### Section 2: Shear pairs and braid-nilpotent identities -/

/-- A pair of unipotent shears `U, V` on an `R`-module `M` satisfying the `SL₂(ℤ)` braid
relation `U * V * U = V * U * V` and Weyl-element relation `(U * V * U) ^ 2 = -1`. -/
structure ShearPair (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The upper unipotent shear (standard matrix `!![1, 1; 0, 1]`). -/
  U : Module.End R M
  /-- The lower unipotent shear (standard matrix `!![1, 0; -1, 1]`). -/
  V : Module.End R M
  /-- Unipotence of `U`: `(U - 1) ^ 2 = 0`. -/
  U_sub_one_sq : (U - 1) ^ 2 = 0
  /-- Unipotence of `V`: `(V - 1) ^ 2 = 0`. -/
  V_sub_one_sq : (V - 1) ^ 2 = 0
  /-- Braid relation `U * V * U = V * U * V`. -/
  braid : U * V * U = V * U * V
  /-- `-I` acts by `-1`: `(U * V * U) ^ 2 = -1`. -/
  weyl_sq : (U * V * U) ^ 2 = -1

namespace ShearPair

/-- Construct a `ShearPair` from linear automorphisms `U, V : M ≃ₗ[R] M`. -/
def ofLinearEquiv (U V : M ≃ₗ[R] M)
    (hU : (U.toLinearMap - 1) ^ 2 = 0)
    (hV : (V.toLinearMap - 1) ^ 2 = 0)
    (hbraid : U.toLinearMap * V.toLinearMap * U.toLinearMap =
      V.toLinearMap * U.toLinearMap * V.toLinearMap)
    (hweyl : (U.toLinearMap * V.toLinearMap * U.toLinearMap) ^ 2 = -1) :
    ShearPair R M :=
  ⟨U.toLinearMap, V.toLinearMap, hU, hV, hbraid, hweyl⟩

/-- The nilpotent part `U₀ := U - 1`. -/
def U₀ (S : ShearPair R M) : Module.End R M := S.U - 1

/-- The nilpotent part `V₀ := V - 1`. -/
def V₀ (S : ShearPair R M) : Module.End R M := S.V - 1

/-- The first shear idempotent `e₁ := -U₀ * V₀`. -/
def e₁ (S : ShearPair R M) : Module.End R M := -S.U₀ * S.V₀

/-- The second shear idempotent `e₂ := -V₀ * U₀`. -/
def e₂ (S : ShearPair R M) : Module.End R M := -S.V₀ * S.U₀

/-- The linear automorphism induced by `S.U`. -/
def equivU (S : ShearPair R M) : M ≃ₗ[R] M := unipotentEquiv S.U S.U_sub_one_sq

/-- The linear automorphism induced by `S.V`. -/
def equivV (S : ShearPair R M) : M ≃ₗ[R] M := unipotentEquiv S.V S.V_sub_one_sq

theorem U₀_mul_U₀ (S : ShearPair R M) : S.U₀ * S.U₀ = 0 := by
  rw [← pow_two]; exact S.U_sub_one_sq

theorem V₀_mul_V₀ (S : ShearPair R M) : S.V₀ * S.V₀ = 0 := by
  rw [← pow_two]; exact S.V_sub_one_sq

end ShearPair

private theorem cancel_two_end {f : Module.End R M} (h2 : IsUnit (2 : R)) (h : 2 * f = 0) :
    f = 0 := by
  obtain ⟨u, hu⟩ := h2
  have h' : (u : R) • f = 0 := by
    rw [hu]
    simpa [two_smul, two_mul] using h
  have h'' := congrArg (fun g : Module.End R M => (u⁻¹ : Rˣ) • g) h'
  simpa [Units.smul_def, smul_smul] using h''

/-- **Braid-nilpotent identities**: for a `ShearPair R M` over a commutative ring `R` with
`IsUnit (2 : R)`, the nilpotent parts `U₀ := U - 1` and `V₀ := V - 1` satisfy
`U₀ * V₀ * U₀ = -U₀`, `V₀ * U₀ * V₀ = -V₀`, and `U₀ * V₀ + V₀ * U₀ = -1`. -/
theorem braid_nilpotent_identities (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.U₀ * S.V₀ * S.U₀ = -S.U₀ ∧
      S.V₀ * S.U₀ * S.V₀ = -S.V₀ ∧
      S.U₀ * S.V₀ + S.V₀ * S.U₀ = -1 := by
  set a : Module.End R M := S.U₀
  set b : Module.End R M := S.V₀
  have ha2 : a * a = 0 := S.U₀_mul_U₀
  have hb2 : b * b = 0 := S.V₀_mul_V₀
  have hU : S.U = 1 + a := by dsimp [a, ShearPair.U₀]; noncomm_ring
  have hV : S.V = 1 + b := by dsimp [b, ShearPair.V₀]; noncomm_ring
  have hUVU : S.U * S.V * S.U = 1 + 2 * a + b + a * b + b * a + a * b * a := by
    rw [hU, hV]
    calc (1 + a) * (1 + b) * (1 + a)
        = 1 + 2 * a + b + a * b + b * a + a * b * a + a * a := by noncomm_ring
      _ = 1 + 2 * a + b + a * b + b * a + a * b * a := by rw [ha2, add_zero]
  have hVUV : S.V * S.U * S.V = 1 + a + 2 * b + a * b + b * a + b * a * b := by
    rw [hU, hV]
    calc (1 + b) * (1 + a) * (1 + b)
        = 1 + a + 2 * b + a * b + b * a + b * a * b + b * b := by noncomm_ring
      _ = 1 + a + 2 * b + a * b + b * a + b * a * b := by rw [hb2, add_zero]
  -- From `U * V * U = V * U * V` we obtain `c := a + a * b * a = b + b * a * b`.
  set c : Module.End R M := a + a * b * a
  have hc_eq : c = b + b * a * b := by
    have hdiff : (S.U * S.V * S.U) - (S.V * S.U * S.V) = 0 := sub_eq_zero.mpr S.braid
    rw [hUVU, hVUV] at hdiff
    have hsub : (a + a * b * a) - (b + b * a * b) = 0 := by
      calc (a + a * b * a) - (b + b * a * b)
          = (1 + 2 * a + b + a * b + b * a + a * b * a) -
              (1 + a + 2 * b + a * b + b * a + b * a * b) := by noncomm_ring
        _ = 0 := hdiff
    exact sub_eq_zero.mp hsub
  have hac : a * c = 0 := by
    calc a * c = (a * a) + (a * a) * b * a := by dsimp [c]; noncomm_ring
      _ = 0 := by rw [ha2]; noncomm_ring
  have hca : c * a = 0 := by
    calc c * a = (a * a) + a * b * (a * a) := by dsimp [c]; noncomm_ring
      _ = 0 := by rw [ha2]; noncomm_ring
  have hbc : b * c = 0 := by
    rw [hc_eq]
    calc b * (b + b * a * b) = (b * b) + (b * b) * a * b := by noncomm_ring
      _ = 0 := by rw [hb2]; noncomm_ring
  have hcb : c * b = 0 := by
    rw [hc_eq]
    calc (b + b * a * b) * b = (b * b) + b * a * (b * b) := by noncomm_ring
      _ = 0 := by rw [hb2]; noncomm_ring
  have hcc : c * c = 0 := by
    calc c * c = c * a + (c * a) * b * a := by dsimp [c]; noncomm_ring
      _ = 0 := by rw [hca]; noncomm_ring
  have habab : a * b * a * b = -(a * b) := by
    have h0 : a * b + a * b * a * b = 0 := by
      calc a * b + a * b * a * b = a * (b + b * a * b) := by noncomm_ring
        _ = a * c := by rw [← hc_eq]
        _ = 0 := hac
    exact eq_neg_of_add_eq_zero_right h0
  have hbaba : b * a * b * a = -(b * a) := by
    have h0 : b * a + b * a * b * a = 0 := by
      calc b * a + b * a * b * a = (b + b * a * b) * a := by noncomm_ring
        _ = c * a := by rw [← hc_eq]
        _ = 0 := hca
    exact eq_neg_of_add_eq_zero_right h0
  -- Set `p := 1 + a * b + b * a`; then `p ^ 2 = p`, `p * a = a * p = c`, etc.
  set p : Module.End R M := 1 + a * b + b * a
  have hpp : p * p = p := by
    calc p * p = 1 + 2 * (a * b) + 2 * (b * a) + (a * b * a * b) +
            a * (b * b) * a + b * (a * a) * b + (b * a * b * a) := by
          dsimp [p]; noncomm_ring
      _ = 1 + 2 * (a * b) + 2 * (b * a) + -(a * b) + 0 + 0 + -(b * a) := by
          rw [habab, hbaba, ha2, hb2]; noncomm_ring
      _ = p := by dsimp [p]; noncomm_ring
  have hpa : p * a = c := by
    calc p * a = a + a * b * a + b * (a * a) := by dsimp [p]; noncomm_ring
      _ = c := by rw [ha2]; dsimp [c]; noncomm_ring
  have hap : a * p = c := by
    calc a * p = a + (a * a) * b + a * b * a := by dsimp [p]; noncomm_ring
      _ = c := by rw [ha2]; dsimp [c]; noncomm_ring
  have hpb : p * b = c := by
    rw [hc_eq]
    calc p * b = b + a * (b * b) + b * a * b := by dsimp [p]; noncomm_ring
      _ = b + b * a * b := by rw [hb2]; noncomm_ring
  have hbp : b * p = c := by
    rw [hc_eq]
    calc b * p = b + b * a * b + (b * b) * a := by dsimp [p]; noncomm_ring
      _ = b + b * a * b := by rw [hb2]; noncomm_ring
  have hpc : p * c = c := by
    calc p * c = c + a * (b * c) + b * (a * c) := by dsimp [p]; noncomm_ring
      _ = c := by rw [hbc, hac]; noncomm_ring
  have hcp : c * p = c := by
    calc c * p = c + (c * a) * b + (c * b) * a := by dsimp [p]; noncomm_ring
      _ = c := by rw [hca, hcb]; noncomm_ring
  -- Express `U * V * U = p + a + b + c` and square it.
  have hW : S.U * S.V * S.U = p + a + b + c := by
    rw [hUVU]; dsimp [p, c]; noncomm_ring
  have hWsq : (S.U * S.V * S.U) ^ 2 = 2 * p - 1 + 6 * c := by
    rw [pow_two, hW]
    calc (p + a + b + c) * (p + a + b + c)
        = (p * p + p * a + p * b + p * c) +
          (a * p + a * a + a * b + a * c) +
          (b * p + b * a + b * b + b * c) +
          (c * p + c * a + c * b + c * c) := by noncomm_ring
      _ = (p + c + c + c) + (c + 0 + a * b + 0) +
          (c + b * a + 0 + 0) + (c + 0 + 0 + 0) := by
          rw [hpp, hpa, hpb, hpc, hap, ha2, hac, hbp, hb2, hbc, hcp, hca, hcb, hcc]
      _ = p + (1 + a * b + b * a) - 1 + 6 * c := by noncomm_ring
      _ = 2 * p - 1 + 6 * c := by dsimp [p]; noncomm_ring
  -- Combine with `(U * V * U) ^ 2 = -1` to deduce `2 * p + 6 * c = 0`, hence `c = 0` and `p = 0`.
  have h2p6c : 2 * p + 6 * c = 0 := by
    have h1 : 2 * p - 1 + 6 * c = -1 := hWsq.symm.trans S.weyl_sq
    calc 2 * p + 6 * c = (2 * p - 1 + 6 * c) + 1 := by noncomm_ring
      _ = -1 + 1 := by rw [h1]
      _ = 0 := neg_add_cancel 1
  have hc0 : c = 0 := by
    apply cancel_two_end h2
    calc 2 * c = 2 * (p * a) + 6 * (c * a) := by rw [hpa, hca]; noncomm_ring
      _ = (2 * p + 6 * c) * a := by noncomm_ring
      _ = 0 := by rw [h2p6c, zero_mul]
  have hp0 : p = 0 := by
    apply cancel_two_end h2
    calc 2 * p = 2 * p + 6 * c := by rw [hc0]; noncomm_ring
      _ = 0 := h2p6c
  refine ⟨?_, ?_, ?_⟩
  · exact eq_neg_of_add_eq_zero_right hc0
  · exact eq_neg_of_add_eq_zero_right (hc_eq.symm.trans hc0)
  · have : 1 + (a * b + b * a) = 0 := by simpa [p, add_assoc] using hp0
    exact eq_neg_of_add_eq_zero_right this

/-! ### Section 3: Orthogonal idempotents and kernel/range decomposition -/

/-- The shear idempotents `e₁ := -U₀ * V₀` and `e₂ := -V₀ * U₀` are orthogonal idempotents
summing to `1`, with `range e₁ = ker U₀` and `range e₂ = ker V₀`. -/
theorem shearIdempotent_orthog_sum (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.e₁ * S.e₁ = S.e₁ ∧
      S.e₂ * S.e₂ = S.e₂ ∧
      S.e₁ * S.e₂ = 0 ∧
      S.e₂ * S.e₁ = 0 ∧
      S.e₁ + S.e₂ = 1 ∧
      LinearMap.range S.e₁ = LinearMap.ker S.U₀ ∧
      LinearMap.range S.e₂ = LinearMap.ker S.V₀ := by
  obtain ⟨hUVU, hVUV, hsum⟩ := braid_nilpotent_identities S h2
  have ha2 : S.U₀ * S.U₀ = 0 := S.U₀_mul_U₀
  have hb2 : S.V₀ * S.V₀ = 0 := S.V₀_mul_V₀
  have he11 : S.e₁ * S.e₁ = S.e₁ := by
    dsimp [ShearPair.e₁]
    calc (-S.U₀ * S.V₀) * (-S.U₀ * S.V₀)
        = (S.U₀ * S.V₀ * S.U₀) * S.V₀ := by noncomm_ring
      _ = (-S.U₀) * S.V₀ := by rw [hUVU]
  have he22 : S.e₂ * S.e₂ = S.e₂ := by
    dsimp [ShearPair.e₂]
    calc (-S.V₀ * S.U₀) * (-S.V₀ * S.U₀)
        = (S.V₀ * S.U₀ * S.V₀) * S.U₀ := by noncomm_ring
      _ = (-S.V₀) * S.U₀ := by rw [hVUV]
  have he12 : S.e₁ * S.e₂ = 0 := by
    dsimp [ShearPair.e₁, ShearPair.e₂]
    calc (-S.U₀ * S.V₀) * (-S.V₀ * S.U₀)
        = S.U₀ * (S.V₀ * S.V₀) * S.U₀ := by noncomm_ring
      _ = 0 := by rw [hb2]; noncomm_ring
  have he21 : S.e₂ * S.e₁ = 0 := by
    dsimp [ShearPair.e₁, ShearPair.e₂]
    calc (-S.V₀ * S.U₀) * (-S.U₀ * S.V₀)
        = S.V₀ * (S.U₀ * S.U₀) * S.V₀ := by noncomm_ring
      _ = 0 := by rw [ha2]; noncomm_ring
  have hesum : S.e₁ + S.e₂ = 1 := by
    dsimp [ShearPair.e₁, ShearPair.e₂]
    calc -S.U₀ * S.V₀ + -S.V₀ * S.U₀ = -(S.U₀ * S.V₀ + S.V₀ * S.U₀) := by noncomm_ring
      _ = -(-1) := by rw [hsum]
      _ = 1 := neg_neg 1
  have hr1 : LinearMap.range S.e₁ = LinearMap.ker S.U₀ := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      have h : S.U₀ * S.e₁ = 0 := by
        dsimp [ShearPair.e₁]
        calc S.U₀ * (-S.U₀ * S.V₀) = -(S.U₀ * S.U₀) * S.V₀ := by noncomm_ring
          _ = 0 := by rw [ha2]; noncomm_ring
      exact congrArg (fun f : Module.End R M => f y) h
    · intro hx
      refine ⟨x, ?_⟩
      have h1 : S.e₁ x + S.e₂ x = x := by
        simpa [LinearMap.add_apply] using congrArg (fun f : Module.End R M => f x) hesum
      have h2x : S.e₂ x = 0 := by
        simp [ShearPair.e₂, hx]
      rw [h2x, add_zero] at h1
      exact h1
  have hr2 : LinearMap.range S.e₂ = LinearMap.ker S.V₀ := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      have h : S.V₀ * S.e₂ = 0 := by
        dsimp [ShearPair.e₂]
        calc S.V₀ * (-S.V₀ * S.U₀) = -(S.V₀ * S.V₀) * S.U₀ := by noncomm_ring
          _ = 0 := by rw [hb2]; noncomm_ring
      exact congrArg (fun f : Module.End R M => f y) h
    · intro hx
      refine ⟨x, ?_⟩
      have h1 : S.e₁ x + S.e₂ x = x := by
        simpa [LinearMap.add_apply] using congrArg (fun f : Module.End R M => f x) hesum
      have h1x : S.e₁ x = 0 := by
        simp [ShearPair.e₁, hx]
      rw [h1x, zero_add] at h1
      exact h1
  exact ⟨he11, he22, he12, he21, hesum, hr1, hr2⟩

/-! ### Section 4: `Std ⊗ Mult` equivalence and induced `SL₂(ℤ)` action -/

/-- The standard action of `2 × 2` matrices over `R` on `Fin 2 → N` (`Std ⊗ N`). -/
def stdMatrixAction {N : Type*} [AddCommGroup N] [Module R N] :
    Matrix (Fin 2) (Fin 2) R →ₐ[R] Module.End R (Fin 2 → N) where
  toFun A :=
    { toFun := fun v i => ∑ j : Fin 2, A i j • v j
      map_add' := fun v w => by
        ext i; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext i; simp [smul_comm r] }
  map_one' := by
    apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [Fin.sum_univ_two]
  map_mul' A B := by
    apply LinearMap.ext; intro v; funext i
    fin_cases i <;>
      simp [Fin.sum_univ_two, Matrix.mul_apply, add_smul, smul_add, mul_smul] <;> abel
  map_zero' := by
    apply LinearMap.ext; intro v; funext i; simp
  map_add' A B := by
    apply LinearMap.ext; intro v; funext i; simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    apply LinearMap.ext; intro v; funext i
    fin_cases i <;> simp [Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem stdMatrixAction_apply {N : Type*} [AddCommGroup N] [Module R N]
    (A : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → N) (i : Fin 2) :
    stdMatrixAction A v i = ∑ j : Fin 2, A i j • v j := rfl

namespace ShearPair

private theorem e₁_mul_U₀ (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.e₁ * S.U₀ = S.U₀ := by
  have hUVU := (braid_nilpotent_identities S h2).1
  dsimp [e₁]; calc (-S.U₀ * S.V₀) * S.U₀ = -(S.U₀ * S.V₀ * S.U₀) := by noncomm_ring
    _ = S.U₀ := by rw [hUVU, neg_neg]

private theorem U₀_mul_e₁ (S : ShearPair R M) : S.U₀ * S.e₁ = 0 := by
  dsimp [e₁]; calc S.U₀ * (-S.U₀ * S.V₀) = -(S.U₀ * S.U₀) * S.V₀ := by noncomm_ring
    _ = 0 := by rw [S.U₀_mul_U₀]; noncomm_ring

private theorem e₁_mul_neg_V₀ (S : ShearPair R M) : S.e₁ * (-S.V₀) = 0 := by
  dsimp [e₁]; calc (-S.U₀ * S.V₀) * (-S.V₀) = S.U₀ * (S.V₀ * S.V₀) := by noncomm_ring
    _ = 0 := by rw [S.V₀_mul_V₀]; noncomm_ring

private theorem neg_V₀_mul_e₁ (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (-S.V₀) * S.e₁ = -S.V₀ := by
  have hVUV := (braid_nilpotent_identities S h2).2.1
  dsimp [e₁]; calc (-S.V₀) * (-S.U₀ * S.V₀) = S.V₀ * S.U₀ * S.V₀ := by noncomm_ring
    _ = -S.V₀ := hVUV

private theorem U₀_mul_e₂ (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.U₀ * S.e₂ = S.U₀ := by
  have hUVU := (braid_nilpotent_identities S h2).1
  dsimp [e₂]; calc S.U₀ * (-S.V₀ * S.U₀) = -(S.U₀ * S.V₀ * S.U₀) := by noncomm_ring
    _ = S.U₀ := by rw [hUVU, neg_neg]

private theorem e₂_mul_U₀ (S : ShearPair R M) : S.e₂ * S.U₀ = 0 := by
  dsimp [e₂]; calc (-S.V₀ * S.U₀) * S.U₀ = -S.V₀ * (S.U₀ * S.U₀) := by noncomm_ring
    _ = 0 := by rw [S.U₀_mul_U₀]; noncomm_ring

private theorem neg_V₀_mul_e₂ (S : ShearPair R M) : (-S.V₀) * S.e₂ = 0 := by
  dsimp [e₂]; calc (-S.V₀) * (-S.V₀ * S.U₀) = (S.V₀ * S.V₀) * S.U₀ := by noncomm_ring
    _ = 0 := by rw [S.V₀_mul_V₀]; noncomm_ring

private theorem e₂_mul_neg_V₀ (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.e₂ * (-S.V₀) = -S.V₀ := by
  have hVUV := (braid_nilpotent_identities S h2).2.1
  dsimp [e₂]; calc (-S.V₀ * S.U₀) * (-S.V₀) = S.V₀ * S.U₀ * S.V₀ := by noncomm_ring
    _ = -S.V₀ := hVUV

/-- The `R`-algebra homomorphism `M₂(R) →ₐ[R] Module.End R M` sending the matrix units
`E₁₁, E₁₂, E₂₁, E₂₂` to `e₁, U₀, -V₀, e₂`. -/
def matrixAction (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    Matrix (Fin 2) (Fin 2) R →ₐ[R] Module.End R M where
  toFun A :=
    A 0 0 • S.e₁ + A 0 1 • S.U₀ + A 1 0 • (-S.V₀) + A 1 1 • S.e₂
  map_one' := by
    have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
    simpa using hesum
  map_mul' A B := by
    obtain ⟨he11, he22, he12, he21, _, _, _⟩ := shearIdempotent_orthog_sum S h2
    have hUV : S.U₀ * (-S.V₀) = S.e₁ := by dsimp [e₁]; noncomm_ring
    have hVU : (-S.V₀) * S.U₀ = S.e₂ := rfl
    have hVV : (-S.V₀) * (-S.V₀) = 0 := by
      calc (-S.V₀) * (-S.V₀) = S.V₀ * S.V₀ := by noncomm_ring
        _ = 0 := S.V₀_mul_V₀
    simp only [Matrix.mul_apply, Fin.sum_univ_two, add_smul]
    simp only [add_mul, smul_mul_assoc, mul_add, mul_smul_comm, smul_add, smul_smul,
      he11, he22, he12, he21, S.e₁_mul_U₀ h2, S.U₀_mul_e₁, S.e₁_mul_neg_V₀, S.neg_V₀_mul_e₁ h2,
      S.U₀_mul_e₂ h2, S.e₂_mul_U₀, S.neg_V₀_mul_e₂, S.e₂_mul_neg_V₀ h2, hUV, hVU,
      S.U₀_mul_U₀, hVV, smul_zero, add_zero, zero_add]
    simp only [mul_comm (B _ _)]
    abel
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply, add_smul]; abel
  commutes' r := by
    have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero, ← smul_add, hesum]

theorem matrixAction_stdU (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.matrixAction h2 !![1, 1; 0, 1] = S.U := by
  have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
  change (1 : R) • S.e₁ + (1 : R) • S.U₀ + (0 : R) • (-S.V₀) + (1 : R) • S.e₂ = S.U
  simp only [one_smul, zero_smul, add_zero]
  calc S.e₁ + S.U₀ + S.e₂ = (S.e₁ + S.e₂) + (S.U - 1) := by dsimp [U₀]; abel
    _ = 1 + (S.U - 1) := by rw [hesum]
    _ = S.U := add_sub_cancel 1 S.U

theorem matrixAction_stdV (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    S.matrixAction h2 !![1, 0; -1, 1] = S.V := by
  have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
  change (1 : R) • S.e₁ + (0 : R) • S.U₀ + (-1 : R) • (-S.V₀) + (1 : R) • S.e₂ = S.V
  simp only [one_smul, zero_smul, add_zero, neg_smul, neg_neg]
  calc S.e₁ + S.V₀ + S.e₂ = (S.e₁ + S.e₂) + (S.V - 1) := by dsimp [V₀]; abel
    _ = 1 + (S.V - 1) := by rw [hesum]
    _ = S.V := add_sub_cancel 1 S.V

/-- The induced group action `SL₂(ℤ) →* (M ≃ₗ[R] M)` determined by `S.U` and `S.V`. -/
def sl2Action (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* (M ≃ₗ[R] M) where
  toFun g :=
    LinearEquiv.ofLinearMap
      (S.matrixAction h2 (g.val.map (Int.castRingHom R)))
      (S.matrixAction h2 ((g⁻¹).val.map (Int.castRingHom R)))
      (by
        change S.matrixAction h2 (g.val.map (Int.castRingHom R)) *
            S.matrixAction h2 ((g⁻¹).val.map (Int.castRingHom R)) = 1
        rw [← map_mul, ← Matrix.map_mul]
        have h : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
        rw [h, Matrix.map_one _ (map_zero _) (map_one _), map_one])
      (by
        change S.matrixAction h2 ((g⁻¹).val.map (Int.castRingHom R)) *
            S.matrixAction h2 (g.val.map (Int.castRingHom R)) = 1
        rw [← map_mul, ← Matrix.map_mul]
        have h : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
        rw [h, Matrix.map_one _ (map_zero _) (map_one _), map_one])
  map_one' := by
    apply LinearEquiv.ext; intro m
    change S.matrixAction h2 ((1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom R)) m = m
    rw [Matrix.map_one _ (map_zero _) (map_one _), map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext; intro m
    change S.matrixAction h2 ((g.val * h.val).map (Int.castRingHom R)) m =
      S.matrixAction h2 (g.val.map (Int.castRingHom R))
        (S.matrixAction h2 (h.val.map (Int.castRingHom R)) m)
    rw [Matrix.map_mul, map_mul]
    rfl

@[simp]
theorem sl2Action_apply (S : ShearPair R M) (h2 : IsUnit (2 : R))
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : M) :
    S.sl2Action h2 g m = S.matrixAction h2 (g.val.map (Int.castRingHom R)) m := rfl

end ShearPair

/-- **Explicit `Std ⊗ Mult` decomposition**: for a `ShearPair R M` with `IsUnit (2 : R)`,
`M ≃ₗ[R] (Fin 2 → LinearMap.ker S.U₀)` via `m ↦ ![e₁ m, U₀ m]` and inverse
`f ↦ f 0 - V₀ (f 1)`. -/
def stdTensorMultEquiv (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    M ≃ₗ[R] (Fin 2 → LinearMap.ker S.U₀) where
  toFun m := ![
    ⟨S.e₁ m, by
      rw [← (shearIdempotent_orthog_sum S h2).2.2.2.2.2.1]
      exact ⟨m, rfl⟩⟩,
    ⟨S.U₀ m, by
      rw [LinearMap.mem_ker]
      exact congrArg (fun f : Module.End R M => f m) S.U₀_mul_U₀⟩]
  invFun f := (f 0 : M) - S.V₀ (f 1 : M)
  map_add' m₁ m₂ := by
    ext i
    fin_cases i <;> simp
  map_smul' r m := by
    ext i
    fin_cases i <;> simp
  left_inv m := by
    have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
    have h : S.e₁ m + S.e₂ m = m := by
      simpa [LinearMap.add_apply] using congrArg (fun f : Module.End R M => f m) hesum
    simpa [ShearPair.e₂, mul_apply_eq_comp, sub_eq_add_neg] using h
  right_inv f := by
    have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
    have hb2 : S.V₀ * S.V₀ = 0 := S.V₀_mul_V₀
    have he1_ker : ∀ k : LinearMap.ker S.U₀, S.e₁ (k : M) = k := by
      intro k
      have hk : S.U₀ (k : M) = 0 := k.property
      have h1 : S.e₁ (k : M) + S.e₂ (k : M) = k := by
        simpa [LinearMap.add_apply] using congrArg (fun g : Module.End R M => g k) hesum
      have h2k : S.e₂ (k : M) = 0 := by
        simp [ShearPair.e₂, hk]
      rw [h2k, add_zero] at h1
      exact h1
    ext i
    fin_cases i
    · change S.e₁ ((f 0 : M) - S.V₀ (f 1 : M)) = (f 0 : M)
      have he1V : S.e₁ (S.V₀ (f 1 : M)) = 0 := by
        have h : S.e₁ * S.V₀ = 0 := by
          dsimp [ShearPair.e₁]
          calc (-S.U₀ * S.V₀) * S.V₀ = -S.U₀ * (S.V₀ * S.V₀) := by noncomm_ring
            _ = 0 := by rw [hb2]; noncomm_ring
        exact congrArg (fun g : Module.End R M => g (f 1 : M)) h
      rw [map_sub, he1_ker (f 0), he1V, sub_zero]
    · change S.U₀ ((f 0 : M) - S.V₀ (f 1 : M)) = (f 1 : M)
      rw [map_sub, (f 0).property, zero_sub]
      have hUV : -S.U₀ (S.V₀ (f 1 : M)) = S.e₁ (f 1 : M) := by
        simp [ShearPair.e₁]
      rw [hUV, he1_ker (f 1)]

/-- `stdTensorMultEquiv` intertwines `S.matrixAction h2 A` with `stdMatrixAction A` for every
`2 × 2` matrix `A`. -/
theorem stdTensorMultEquiv_matrixAction (S : ShearPair R M) (h2 : IsUnit (2 : R))
    (A : Matrix (Fin 2) (Fin 2) R) (m : M) :
    stdTensorMultEquiv S h2 (S.matrixAction h2 A m) =
      stdMatrixAction A (stdTensorMultEquiv S h2 m) := by
  obtain ⟨he11, _, he12, _, _, _, _⟩ := shearIdempotent_orthog_sum S h2
  have hUV : S.U₀ * (-S.V₀) = S.e₁ := by dsimp [ShearPair.e₁]; noncomm_ring
  ext i
  fin_cases i
  · change S.e₁ (S.matrixAction h2 A m) =
      ((∑ j : Fin 2, A 0 j • stdTensorMultEquiv S h2 m j : LinearMap.ker S.U₀) : M)
    have hcomp : S.e₁ * S.matrixAction h2 A = A 0 0 • S.e₁ + A 0 1 • S.U₀ := by
      change S.e₁ * (A 0 0 • S.e₁ + A 0 1 • S.U₀ + A 1 0 • (-S.V₀) + A 1 1 • S.e₂) = _
      simp only [mul_add, mul_smul_comm, he11, S.e₁_mul_U₀ h2, S.e₁_mul_neg_V₀, he12,
        smul_zero, add_zero]
    have hm := congrArg (fun f : Module.End R M => f m) hcomp
    simpa [Fin.sum_univ_two, stdTensorMultEquiv] using hm
  · change S.U₀ (S.matrixAction h2 A m) =
      ((∑ j : Fin 2, A 1 j • stdTensorMultEquiv S h2 m j : LinearMap.ker S.U₀) : M)
    have hcomp : S.U₀ * S.matrixAction h2 A = A 1 0 • S.e₁ + A 1 1 • S.U₀ := by
      change S.U₀ * (A 0 0 • S.e₁ + A 0 1 • S.U₀ + A 1 0 • (-S.V₀) + A 1 1 • S.e₂) = _
      simp only [mul_add, mul_smul_comm, S.U₀_mul_e₁, S.U₀_mul_U₀, hUV, S.U₀_mul_e₂ h2,
        smul_zero, zero_add]
    have hm := congrArg (fun f : Module.End R M => f m) hcomp
    simpa [Fin.sum_univ_two, stdTensorMultEquiv] using hm

/-- `stdTensorMultEquiv` intertwines `S.U` with `!![1, 1; 0, 1]`. -/
theorem stdTensorMultEquiv_U (S : ShearPair R M) (h2 : IsUnit (2 : R)) (m : M) :
    stdTensorMultEquiv S h2 (S.U m) =
      stdMatrixAction !![(1 : R), 1; 0, 1] (stdTensorMultEquiv S h2 m) := by
  rw [← S.matrixAction_stdU h2, stdTensorMultEquiv_matrixAction]

/-- `stdTensorMultEquiv` intertwines `S.V` with `!![1, 0; -1, 1]`. -/
theorem stdTensorMultEquiv_V (S : ShearPair R M) (h2 : IsUnit (2 : R)) (m : M) :
    stdTensorMultEquiv S h2 (S.V m) =
      stdMatrixAction !![(1 : R), 0; -1, 1] (stdTensorMultEquiv S h2 m) := by
  rw [← S.matrixAction_stdV h2, stdTensorMultEquiv_matrixAction]

/-- `stdTensorMultEquiv` intertwines the induced `SL₂(ℤ)` action with the standard matrix action
on the `Fin 2` coordinate. -/
theorem stdTensorMultEquiv_sl2Action (S : ShearPair R M) (h2 : IsUnit (2 : R))
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : M) :
    stdTensorMultEquiv S h2 (S.sl2Action h2 g m) =
      stdMatrixAction (g.val.map (Int.castRingHom R)) (stdTensorMultEquiv S h2 m) := by
  rw [ShearPair.sl2Action_apply]
  exact stdTensorMultEquiv_matrixAction S h2 _ m

/-! ### Section 5: Slope shears and trivial common fixed spaces -/

/-- The `SL₂(ℤ)` shear matrix `!![1 + p * q, p ^ 2; -q ^ 2, 1 - p * q]` along slope `(p, q)`. -/
def slopeShearMatrix (p q : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1 + p * q, p ^ 2; -q ^ 2, 1 - p * q], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring⟩

/-- The slope shear `T_{p,q} = 1 + (p*q*e₁₁ + p²*e₁₂ - q²*e₂₁ - p*q*e₂₂)` on `M` associated to
a `ShearPair R M` and slope `(p, q) : ℤ × ℤ`. -/
def ShearPair.slopeShear (S : ShearPair R M) (p q : ℤ) : Module.End R M :=
  1 + (((p * q : ℤ) : R) • S.e₁ + ((p ^ 2 : ℤ) : R) • S.U₀ -
    ((q ^ 2 : ℤ) : R) • (-S.V₀) - ((p * q : ℤ) : R) • S.e₂)

theorem ShearPair.slopeShear_eq_matrixAction (S : ShearPair R M) (h2 : IsUnit (2 : R)) (p q : ℤ) :
    S.slopeShear p q =
      S.matrixAction h2 ((slopeShearMatrix p q).val.map (Int.castRingHom R)) := by
  have hesum := (shearIdempotent_orthog_sum S h2).2.2.2.2.1
  dsimp [ShearPair.slopeShear, ShearPair.matrixAction, slopeShearMatrix]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_pow,
    add_smul, sub_smul, neg_smul, one_smul]
  rw [← hesum]
  abel

theorem ShearPair.slopeShear_eq_sl2Action (S : ShearPair R M) (h2 : IsUnit (2 : R)) (p q : ℤ) :
    S.slopeShear p q = (S.sl2Action h2 (slopeShearMatrix p q)).toLinearMap := by
  ext m
  rw [LinearEquiv.coe_toLinearMap, S.sl2Action_apply, S.slopeShear_eq_matrixAction h2 p q]

theorem ShearPair.slopeShear_one_zero (S : ShearPair R M) :
    S.slopeShear 1 0 = S.U := by
  simp [ShearPair.slopeShear, ShearPair.U₀]

theorem ShearPair.slopeShear_zero_one (S : ShearPair R M) :
    S.slopeShear 0 1 = S.V := by
  simp [ShearPair.slopeShear, ShearPair.V₀]

/-- Every slope shear `T_{p,q}` is unipotent: `(T_{p,q} - 1) ^ 2 = 0`. -/
theorem slopeShear_sub_one_sq (S : ShearPair R M) (h2 : IsUnit (2 : R)) (p q : ℤ) :
    (S.slopeShear p q - 1) ^ 2 = 0 := by
  rw [S.slopeShear_eq_matrixAction h2 p q, ← map_one (S.matrixAction h2), ← map_sub, ← map_pow]
  have hmat : ((slopeShearMatrix p q).val.map (Int.castRingHom R) - 1) ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slopeShearMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hmat, map_zero]

/-- Every slope shear `T_{p,q}` is invertible with explicit inverse `2 - T_{p,q}`. -/
theorem slopeShear_mul_two_sub (S : ShearPair R M) (h2 : IsUnit (2 : R)) (p q : ℤ) :
    S.slopeShear p q * (2 - S.slopeShear p q) = 1 :=
  unipotent_mul_two_sub (slopeShear_sub_one_sq S h2 p q)

/-- Every slope shear `T_{p,q}` has left inverse `2 - T_{p,q}`. -/
theorem two_sub_mul_slopeShear (S : ShearPair R M) (h2 : IsUnit (2 : R)) (p q : ℤ) :
    (2 - S.slopeShear p q) * S.slopeShear p q = 1 :=
  two_sub_mul_unipotent (slopeShear_sub_one_sq S h2 p q)

/-- Every slope shear `T_{p,q}` is a unit in `Module.End R M`. -/
theorem slopeShear_isUnit (S : ShearPair R M) (h2 : IsUnit (2 : R)) (p q : ℤ) :
    IsUnit (S.slopeShear p q) :=
  unipotent_isUnit (slopeShear_sub_one_sq S h2 p q)

private theorem smul_eq_zero_of_isUnit {N : Type*} [AddCommGroup N] [Module R N]
    {d : R} (hd : IsUnit d) {x : N} (hx : d • x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := hd
  have h' := congrArg (fun y : N => (u⁻¹ : Rˣ) • y) hx
  simpa [Units.smul_def, smul_smul] using h'

/-- **Trivial common fixed space of independent slope shears** (Paper X, Theorem 8.5(3)):
if `p₁ * q₂ - q₁ * p₂` is a unit in `R`, then the fixed spaces of `T_{p₁,q₁}` and `T_{p₂,q₂}`
intersect trivially. -/
theorem fixedSpace_inf_eq_bot_of_isUnit_det (S : ShearPair R M) (h2 : IsUnit (2 : R))
    (p₁ q₁ p₂ q₂ : ℤ) (hdet : IsUnit ((p₁ * q₂ - q₁ * p₂ : ℤ) : R)) :
    LinearMap.ker (S.slopeShear p₁ q₁ - 1) ⊓ LinearMap.ker (S.slopeShear p₂ q₂ - 1) = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_bot]
  obtain ⟨hm₁, hm₂⟩ := Submodule.mem_inf.mp hm
  rw [LinearMap.mem_ker] at hm₁ hm₂
  set Φ := stdTensorMultEquiv S h2
  set x : LinearMap.ker S.U₀ := Φ m 0
  set y : LinearMap.ker S.U₀ := Φ m 1
  -- Extract the coordinate equations for `T_{p,q} - 1` under `Φ`.
  have hcoord : ∀ p q : ℤ, (S.slopeShear p q - 1) m = 0 →
      (p : R) • ((q : R) • x + (p : R) • y) = 0 ∧
        (q : R) • ((q : R) • x + (p : R) • y) = 0 := by
    intro p q hker
    have hΦ : Φ ((S.slopeShear p q - 1) m) = 0 := by rw [hker, map_zero]
    change Φ (S.slopeShear p q m - m) = 0 at hΦ
    rw [map_sub, S.slopeShear_eq_matrixAction h2 p q, stdTensorMultEquiv_matrixAction] at hΦ
    have h0 := congrFun hΦ 0
    have h1 := congrFun hΦ 1
    simp only [Pi.sub_apply, Pi.zero_apply, stdMatrixAction_apply, Fin.sum_univ_two,
      slopeShearMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_intCast,
      Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_pow,
      add_smul, sub_smul, neg_smul, one_smul] at h0 h1
    constructor
    · calc (p : R) • ((q : R) • x + (p : R) • y)
          = ((p : R) * (q : R)) • x + ((p : R) ^ 2) • y := by
              rw [smul_add, smul_smul, smul_smul, sq]
        _ = (x + ((p : R) * (q : R)) • x + ((p : R) ^ 2) • y) - x := by abel
        _ = 0 := h0
    · calc (q : R) • ((q : R) • x + (p : R) • y)
          = -(-(((q : R) ^ 2) • x) + (y - ((p : R) * (q : R)) • y) - y) := by
              rw [smul_add, smul_smul, smul_smul, sq, mul_comm (q : R) (p : R)]
              abel
        _ = -0 := by rw [h1]
        _ = 0 := neg_zero
  obtain ⟨hp₁, hq₁⟩ := hcoord p₁ q₁ hm₁
  obtain ⟨hp₂, hq₂⟩ := hcoord p₂ q₂ hm₂
  set d : R := ((p₁ * q₂ - q₁ * p₂ : ℤ) : R)
  have hd_eq : d = (p₁ : R) * (q₂ : R) - (q₁ : R) * (p₂ : R) := by push_cast [d]; ring
  set z₁ : LinearMap.ker S.U₀ := (q₁ : R) • x + (p₁ : R) • y
  set z₂ : LinearMap.ker S.U₀ := (q₂ : R) • x + (p₂ : R) • y
  have hz₁ : z₁ = 0 := by
    apply smul_eq_zero_of_isUnit hdet
    calc d • z₁ = (q₂ : R) • ((p₁ : R) • z₁) - (p₂ : R) • ((q₁ : R) • z₁) := by
          rw [hd_eq, sub_smul, smul_smul, smul_smul, mul_comm (q₂ : R), mul_comm (p₂ : R)]
      _ = 0 := by rw [hp₁, hq₁, smul_zero, smul_zero, sub_self]
  have hz₂ : z₂ = 0 := by
    apply smul_eq_zero_of_isUnit hdet
    calc d • z₂ = (p₁ : R) • ((q₂ : R) • z₂) - (q₁ : R) • ((p₂ : R) • z₂) := by
          rw [hd_eq, sub_smul, smul_smul, smul_smul]
      _ = 0 := by rw [hq₂, hp₂, smul_zero, smul_zero, sub_self]
  have hx : x = 0 := by
    apply smul_eq_zero_of_isUnit hdet
    calc d • x = (p₁ : R) • z₂ - (p₂ : R) • z₁ := by
          dsimp [z₁, z₂]
          rw [hd_eq, sub_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            mul_comm (p₂ : R) (q₁ : R), mul_comm (p₂ : R) (p₁ : R)]
          abel
      _ = 0 := by rw [hz₂, hz₁, smul_zero, smul_zero, sub_self]
  have hy : y = 0 := by
    apply smul_eq_zero_of_isUnit hdet
    calc d • y = (q₂ : R) • z₁ - (q₁ : R) • z₂ := by
          dsimp [z₁, z₂]
          rw [hd_eq, sub_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            mul_comm (q₂ : R) (q₁ : R), mul_comm (q₂ : R) (p₁ : R)]
          abel
      _ = 0 := by rw [hz₁, hz₂, smul_zero, smul_zero, sub_self]
  have hΦ0 : Φ m = 0 := by
    funext i
    fin_cases i
    · exact hx
    · exact hy
  exact Φ.injective (by simpa using hΦ0)

/-- **Squared slope shears have trivial common fixed space** (resolves `PI-082`, Paper X
l. 5689): when `IsUnit (2 : R)` and `IsUnit ((p₁ * q₂ - q₁ * p₂ : ℤ) : R)`,
`ker (T₁ ^ 2 - 1) ⊓ ker (T₂ ^ 2 - 1) = ⊥`. -/
theorem fixedSpace_sq_inf_eq_bot_of_isUnit_det (S : ShearPair R M) (h2 : IsUnit (2 : R))
    (p₁ q₁ p₂ q₂ : ℤ) (hdet : IsUnit ((p₁ * q₂ - q₁ * p₂ : ℤ) : R)) :
    LinearMap.ker (S.slopeShear p₁ q₁ ^ 2 - 1) ⊓
      LinearMap.ker (S.slopeShear p₂ q₂ ^ 2 - 1) = ⊥ := by
  rw [ker_sq_sub_one_eq_ker_sub_one (slopeShear_sub_one_sq S h2 p₁ q₁) h2,
    ker_sq_sub_one_eq_ker_sub_one (slopeShear_sub_one_sq S h2 p₂ q₂) h2]
  exact fixedSpace_inf_eq_bot_of_isUnit_det S h2 p₁ q₁ p₂ q₂ hdet

end ExoticS4.ShearModule
