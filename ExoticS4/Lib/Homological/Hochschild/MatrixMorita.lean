/-
Dennis–Igusa Morita invariance of Hochschild homology for matrix algebras `M_ι(A)`
(Paper X §4, Loday §1.2.4).
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Dennis–Igusa Morita Invariance of Hochschild Homology for Matrix Algebras

This module formalizes the Hochschild chain complex and homology `HH k A n` of an associative
`k`-algebra `A` over a commutative ring `k`, together with:

1. **Hochschild chain complex & homology**:
   - `HochschildChain k A n := PiTensorProduct k (fun _ : Fin (n + 1) => A)`.
   - Face maps `faceMap`, simplicial identities `face_comp_face`, boundary `hochschildBoundary`
     with `hochschildBoundary_comp_hochschildBoundary = 0`, cycles `hochschildCycles`, boundaries
     `hochschildBoundaries`, and homology `HH k A n`.
   - Abstract presimplicial homotopy theorem `presimplicial_homotopy_eq` and homotopy invariance
     of induced maps on `HH`.
   - Functoriality `hochschildMap` / `HHMap` for `AlgHom k A B` (and `NonUnitalAlgHom`),
     degree-0 trace/abelianization identification `HHZeroEquiv : HH k A 0 ≃ₗ[k] A ⧸ commutatorSpan`,
     and central-idempotent product splitting (`HHPiEquiv` and `HHProdEquiv`).
   - Ground-ring computation `hochschildHomologyBaseZero : HH k k 0 ≃ₗ[k] k` and
     `hochschildHomology_base_succ : Subsingleton (HH k k (n + 1))`.

2. **Generalized trace (`cotraceMap`) & corner inclusion (`cornerIncl`)**:
   - `cornerIncl k A i₀ n` and `cotraceMap k A ι n`, both proved chain maps commuting with every
     `faceMap` and `hochschildBoundary`, with strict one-sided inverse `cotrace_comp_cornerIncl`.

3. **Dennis–Igusa chain homotopy (`moritaHomotopy`)**:
   - Explicit homotopy operators `moritaHomotopyTerm k A i₀ n j` satisfying the presimplicial
     homotopy identities, proving `morita_homotopy_identity_zero` and `morita_homotopy_identity`:
     `b ∘ h + h ∘ b = id - cornerIncl ∘ cotraceMap`.

4. **Main Morita invariance theorems & corollaries**:
   - `hochschildHomologyMatrixEquiv : HH k (Matrix ι ι A) n ≃ₗ[k] HH k A n`, together with
     naturality `hochschildHomologyMatrixEquiv_natural` under `AlgHom k A B`.
   - `hochschildHomologyMatrixBaseZero` and `hochschildHomology_matrix_base_succ` for `M_ι(k)`.
   - `hochschildHomologyProdMatrix` and `hochschildHomologyPiMatrix` for finite products of
     matrix algebras.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.MatrixMorita

open scoped BigOperators TensorProduct

/-! ### Helper utilities for `Fin` and `PiTensorProduct` -/

/-- Cyclic successor in `Fin (n + 1)`: sends `r < n` to `r + 1` and `n` to `0`. -/
def cycSucc {n : ℕ} (r : Fin (n + 1)) : Fin (n + 1) :=
  if h : r.val + 1 < n + 1 then ⟨r.val + 1, h⟩ else 0

@[simp]
theorem cycSucc_val_of_lt {n : ℕ} {r : Fin (n + 1)} (hr : r.val < n) :
    (cycSucc r).val = r.val + 1 := by
  simp [cycSucc, hr]

@[simp]
theorem cycSucc_last (n : ℕ) : cycSucc (Fin.last n) = 0 := by
  simp [cycSucc]

/-- Build a `MultilinearMap` landing in `PiTensorProduct k N` whenever updating slot `p`
affects a single target slot `q` linearly. -/
def mkMultilinear {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [d₁ : DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (@Function.update _ _ d₁ m p z) = Function.update (F m) q (L z)) :
    (∀ i, M i) →ₘₗ[k] PiTensorProduct k N where
  toFun m := PiTensorProduct.tprod k (F m)
  map_update_add' := fun {instDec} m p x y => by
    have hupd : ∀ z, @Function.update _ _ instDec m p z = @Function.update _ _ d₁ m p z :=
      fun z => by congr 1; exact Subsingleton.elim _ _
    obtain ⟨q, L, hL⟩ := hlin m p
    rw [hupd (x + y), hupd x, hupd y, hL (x + y), hL x, hL y, map_add,
      (PiTensorProduct.tprod k).map_update_add]
  map_update_smul' := fun {instDec} m p c x => by
    have hupd : ∀ z, @Function.update _ _ instDec m p z = @Function.update _ _ d₁ m p z :=
      fun z => by congr 1; exact Subsingleton.elim _ _
    obtain ⟨q, L, hL⟩ := hlin m p
    rw [hupd (c • x), hupd x, hL (c • x), hL x, map_smul,
      (PiTensorProduct.tprod k).map_update_smul]

@[simp]
theorem mkMultilinear_apply {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (Function.update m p z) = Function.update (F m) q (L z))
    (m : ∀ i, M i) :
    mkMultilinear F hlin m = PiTensorProduct.tprod k (F m) := rfl

/-- Lift a `k`-multilinear map to a `k`-linear map out of `PiTensorProduct k`. -/
def liftMultilinear {k : Type*} [CommRing k] {ι : Type*}
    {M : ι → Type*} {E : Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [AddCommMonoid E] [Module k E]
    (φ : (∀ i, M i) →ₘₗ[k] E) :
    PiTensorProduct k M →ₗ[k] E :=
  PiTensorProduct.lift (S := k) φ

@[simp]
theorem liftMultilinear_tprod {k : Type*} [CommRing k] {ι : Type*}
    {M : ι → Type*} {E : Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [AddCommMonoid E] [Module k E]
    (φ : (∀ i, M i) →ₘₗ[k] E) (v : ∀ i, M i) :
    liftMultilinear φ (PiTensorProduct.tprod k v) = φ v :=
  PiTensorProduct.lift.tprod v

/-- Construct and lift a slot-linear multilinear map to `PiTensorProduct`. -/
def liftMkMultilinear {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (Function.update m p z) = Function.update (F m) q (L z)) :
    PiTensorProduct k M →ₗ[k] PiTensorProduct k N :=
  liftMultilinear (mkMultilinear F hlin)

@[simp]
theorem liftMkMultilinear_tprod {k : Type*} [CommRing k]
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {M : ι₁ → Type*} {N : ι₂ → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommMonoid (N j)] [∀ j, Module k (N j)]
    (F : (∀ i, M i) → (∀ j, N j))
    (hlin : ∀ (m : ∀ i, M i) (p : ι₁), ∃ (q : ι₂) (L : M p →ₗ[k] N q),
      ∀ z, F (Function.update m p z) = Function.update (F m) q (L z))
    (v : ∀ i, M i) :
    liftMkMultilinear F hlin (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (F v) :=
  (liftMultilinear_tprod (mkMultilinear F hlin) v).trans (mkMultilinear_apply F hlin v)

/-! ### Section 1: Hochschild Chain Complex and Homology -/

section Complex

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]

/-- The degree-`n` Hochschild chain module `A^{⊗(n+1)}` over `k`. -/
abbrev HochschildChain (n : ℕ) : Type _ :=
  PiTensorProduct k (fun _ : Fin (n + 1) => A)

/-- Action of the `i`-th Hochschild face map on a pure tuple `v : Fin (n + 2) → A`. -/
def faceFun {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 2) → A) : Fin (n + 1) → A :=
  if hi : i.val < n + 1 then
    fun r =>
      if r.val < i.val then v r.castSucc
      else if r.val = i.val then v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩
      else v r.succ
  else
    fun r =>
      if r.val = 0 then v (Fin.last (n + 1)) * v 0
      else v r.castSucc

theorem faceFun_lt_of_lt {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val < i.val) :
    faceFun A i v r = v r.castSucc := by
  simp [faceFun, hi, hr]

theorem faceFun_lt_of_eq {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val = i.val) :
    faceFun A i v r = v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := by
  simp [faceFun, hi, hr]

theorem faceFun_lt_of_gt {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : i.val < r.val) :
    faceFun A i v r = v r.succ := by
  have h1 : ¬ r.val < i.val := by omega
  have h2 : r.val ≠ i.val := by omega
  simp [faceFun, hi, h1, h2]

theorem faceFun_last_zero {n : ℕ} {i : Fin (n + 2)} (hi : ¬ i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val = 0) :
    faceFun A i v r = v (Fin.last (n + 1)) * v 0 := by
  simp [faceFun, hi, hr]

theorem faceFun_last_pos {n : ℕ} {i : Fin (n + 2)} (hi : ¬ i.val < n + 1)
    (v : Fin (n + 2) → A) {r : Fin (n + 1)} (hr : r.val ≠ 0) :
    faceFun A i v r = v r.castSucc := by
  simp [faceFun, hi, hr]

/-- The `i`-th Hochschild face map as a multilinear map. -/
def faceMapMultilinear {n : ℕ} (i : Fin (n + 2)) :
    (Fin (n + 2) → A) →ₘₗ[k] HochschildChain k A n :=
  mkMultilinear (faceFun A i) fun m p => by
    by_cases hi : i.val < n + 1
    · by_cases h1 : p.val < i.val
      · refine ⟨⟨p.val, by omega⟩, LinearMap.id, fun z => ?_⟩
        funext r
        rcases lt_trichotomy r.val i.val with hri | hri | hri
        · rw [faceFun_lt_of_lt A hi _ hri]
          by_cases hrp : r = ⟨p.val, by omega⟩
          · have hcs : r.castSucc = p := Fin.ext (by
              have := congrArg Fin.val hrp; dsimp at this ⊢; exact this)
            rw [hcs, hrp]; simp
          · have hcs : r.castSucc ≠ p := fun h =>
              hrp (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; exact this))
            simp [hrp, hcs, faceFun_lt_of_lt A hi _ hri]
        · have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hrp,
            faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hp1, Function.update_of_ne hp2]
        · have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hsp : r.succ ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hrp,
            faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hsp]
      · by_cases h2 : p.val = i.val
        · refine ⟨⟨i.val, hi⟩, LinearMap.mulRight k (m ⟨i.val + 1, by omega⟩), fun z => ?_⟩
          funext r
          rcases lt_trichotomy r.val i.val with hri | hri | hri
          · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hcs : r.castSucc ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hrne,
              faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hcs]
          · have hreq : r = ⟨i.val, hi⟩ := Fin.ext hri
            have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) = p := Fin.ext h2.symm
            have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_lt_of_eq A hi _ hri]
            simp [hreq, hp1, hp2]
          · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hsne : r.succ ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hrne,
              faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hsne]
        · by_cases h3 : p.val = i.val + 1
          · refine ⟨⟨i.val, hi⟩, LinearMap.mulLeft k (m ⟨i.val, by omega⟩), fun z => ?_⟩
            funext r
            rcases lt_trichotomy r.val i.val with hri | hri | hri
            · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hcs : r.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hcs]
            · have hreq : r = ⟨i.val, hi⟩ := Fin.ext hri
              have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = p := Fin.ext h3.symm
              rw [faceFun_lt_of_eq A hi _ hri]
              simp [hreq, hp1, hp2]
            · have hrne : r ≠ ⟨i.val, hi⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hsne : r.succ ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_gt A hi _ hri, Function.update_of_ne hsne]
          · refine ⟨⟨p.val - 1, by omega⟩, LinearMap.id, fun z => ?_⟩
            funext r
            rcases lt_trichotomy r.val i.val with hri | hri | hri
            · have hrne : r ≠ ⟨p.val - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hcs : r.castSucc ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_lt A hi _ hri, Function.update_of_ne hcs]
            · have hrne : r ≠ ⟨p.val - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hrne,
                faceFun_lt_of_eq A hi _ hri, Function.update_of_ne hp1, Function.update_of_ne hp2]
            · rw [faceFun_lt_of_gt A hi _ hri]
              by_cases hrp : r = ⟨p.val - 1, by omega⟩
              · have hseq : r.succ = p := Fin.ext (by
                  have := congrArg Fin.val hrp; dsimp at this ⊢; omega)
                rw [hseq, hrp]; simp
              · have hsne : r.succ ≠ p := fun h => hrp (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this ⊢; omega))
                simp [hrp, hsne, faceFun_lt_of_gt A hi _ hri]
    · by_cases h0 : p.val = 0
      · refine ⟨0, LinearMap.mulLeft k (m (Fin.last (n + 1))), fun z => ?_⟩
        funext r
        by_cases hr0 : r.val = 0
        · have hreq : r = 0 := Fin.ext hr0
          have hp0 : (0 : Fin (n + 2)) = p := Fin.ext h0.symm
          have hpl : Fin.last (n + 1) ≠ p := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [faceFun_last_zero A hi _ hr0, hreq, Function.update_self, hp0,
            Function.update_of_ne hpl, Function.update_self]
          rfl
        · have hrne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
          have hcs : r.castSucc ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [faceFun_last_pos A hi _ hr0, Function.update_of_ne hrne,
            faceFun_last_pos A hi _ hr0, Function.update_of_ne hcs]
      · by_cases hl : p.val = n + 1
        · refine ⟨0, LinearMap.mulRight k (m 0), fun z => ?_⟩
          funext r
          by_cases hr0 : r.val = 0
          · have hreq : r = 0 := Fin.ext hr0
            have hp0 : (0 : Fin (n + 2)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hpl : Fin.last (n + 1) = p := Fin.ext (by simp [hl])
            rw [faceFun_last_zero A hi _ hr0, hreq, Function.update_self, hpl,
              Function.update_self, Function.update_of_ne hp0]
            rfl
          · have hrne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
            have hcs : r.castSucc ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [faceFun_last_pos A hi _ hr0, Function.update_of_ne hrne,
              faceFun_last_pos A hi _ hr0, Function.update_of_ne hcs]
        · refine ⟨⟨p.val, by omega⟩, LinearMap.id, fun z => ?_⟩
          funext r
          by_cases hr0 : r.val = 0
          · have hrne : r ≠ ⟨p.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hp0 : (0 : Fin (n + 2)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hpl : Fin.last (n + 1) ≠ p := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [faceFun_last_zero A hi _ hr0, Function.update_of_ne hrne,
              faceFun_last_zero A hi _ hr0, Function.update_of_ne hpl, Function.update_of_ne hp0]
          · rw [faceFun_last_pos A hi _ hr0]
            by_cases hrp : r = ⟨p.val, by omega⟩
            · have hcs : r.castSucc = p := Fin.ext (by
                have := congrArg Fin.val hrp; dsimp at this ⊢; exact this)
              rw [hcs, hrp]; simp
            · have hcs : r.castSucc ≠ p := fun h => hrp (Fin.ext (by
                have := congrArg Fin.val h; dsimp at this ⊢; exact this))
              simp [hrp, hcs, faceFun_last_pos A hi _ hr0]

/-- The `i`-th Hochschild face map `d_i : C_{n+1}(A) →ₗ[k] C_n(A)`. -/
def faceMap {n : ℕ} (i : Fin (n + 2)) :
    HochschildChain k A (n + 1) →ₗ[k] HochschildChain k A n :=
  liftMultilinear (faceMapMultilinear k A i)

@[simp]
theorem faceMap_tprod {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 2) → A) :
    faceMap k A i (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (faceFun A i v) := by
  exact (liftMultilinear_tprod (faceMapMultilinear k A i) v).trans
    (mkMultilinear_apply (faceFun A i) _ v)

/-- Simplicial identity on pure tuples: `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
theorem faceFun_comp {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (v : Fin (n + 3) → A) :
    faceFun A i (faceFun A j v) =
      faceFun A ⟨j.val - 1, by omega⟩ (faceFun A i.castSucc v) := by
  funext r
  by_cases hj : j.val < n + 2
  · have hi : i.val < n + 1 := by omega
    have hi' : i.castSucc.val < n + 2 := by simp only [Fin.val_castSucc]; omega
    have hj' : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val < n + 1 := by dsimp; omega
    rcases lt_trichotomy r.val i.val with hri | hri | hri
    · rw [faceFun_lt_of_lt A hi _ hri,
        faceFun_lt_of_lt A hj _ (by simp only [Fin.val_castSucc]; omega),
        faceFun_lt_of_lt A hj' _ (by dsimp; omega),
        faceFun_lt_of_lt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
    · rw [faceFun_lt_of_eq A hi _ hri, faceFun_lt_of_lt A hj _ (by dsimp; omega)]
      by_cases hji : j.val = i.val + 1
      · rw [faceFun_lt_of_eq A hj _ (by dsimp; omega),
          faceFun_lt_of_eq A hj' _ (by dsimp; omega),
          faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_castSucc]; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega), mul_assoc]
        exact congrArg₂ (· * ·) (congrArg v (Fin.ext rfl))
          (congrArg₂ (· * ·) (congrArg v (Fin.ext (by dsimp; omega)))
            (congrArg v (Fin.ext (by dsimp; omega))))
      · rw [faceFun_lt_of_lt A hj _ (by dsimp; omega),
          faceFun_lt_of_lt A hj' _ (by dsimp; omega),
          faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        congr 1
    · rw [faceFun_lt_of_gt A hi _ hri]
      rcases lt_trichotomy r.val (j.val - 1) with hrj | hrj | hrj
      · rw [faceFun_lt_of_lt A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_lt_of_lt A hj' _ (by dsimp; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        exact congrArg v (Fin.ext (by simp))
      · rw [faceFun_lt_of_eq A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_lt_of_eq A hj' _ (by dsimp; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        congr 1 <;> exact congrArg v (Fin.ext (by simp; omega))
      · rw [faceFun_lt_of_gt A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_lt_of_gt A hj' _ (by dsimp; omega),
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
  · have hj_eq : j.val = n + 2 := by omega
    have hj' : ¬ (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val < n + 1 := by dsimp; omega
    have hi' : i.castSucc.val < n + 2 := by simp only [Fin.val_castSucc]; omega
    by_cases hi : i.val < n + 1
    · rcases lt_trichotomy r.val i.val with hri | hri | hri
      · rw [faceFun_lt_of_lt A hi _ hri]
        by_cases hr0 : r.val = 0
        · have h0lt : (0 : Fin (n + 2)).val < i.castSucc.val := by
            simp only [Fin.val_zero, Fin.val_castSucc]; omega
          rw [faceFun_last_zero A hj _ (by simp only [Fin.val_castSucc]; exact hr0),
            faceFun_last_zero A hj' _ hr0,
            faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
            faceFun_lt_of_lt A hi' _ h0lt]
          exact congrArg₂ (· * ·) (congrArg v (Fin.ext (by simp [Fin.last])))
            (congrArg v (Fin.ext (by simp)))
        · rw [faceFun_last_pos A hj _ (by simp only [Fin.val_castSucc]; exact hr0),
            faceFun_last_pos A hj' _ hr0,
            faceFun_lt_of_lt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
      · rw [faceFun_lt_of_eq A hi _ hri]
        by_cases hr0 : r.val = 0
        · have h0eq : (0 : Fin (n + 2)).val = i.castSucc.val := by
            simp only [Fin.val_zero, Fin.val_castSucc]; omega
          rw [faceFun_last_zero A hj _ (by dsimp; omega),
            faceFun_last_pos A hj _ (by dsimp; omega),
            faceFun_last_zero A hj' _ hr0,
            faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
            faceFun_lt_of_eq A hi' _ h0eq, mul_assoc]
          exact congrArg₂ (· * ·) (congrArg v (Fin.ext (by simp [Fin.last])))
            (congrArg₂ (· * ·)
              (congrArg v (Fin.ext (by simp only [Fin.val_zero, Fin.val_castSucc]; omega)))
              (congrArg v (Fin.ext (by simp only [Fin.val_castSucc]))))
        · rw [faceFun_last_pos A hj _ (by dsimp; omega),
            faceFun_last_pos A hj _ (by dsimp; omega),
            faceFun_last_pos A hj' _ hr0,
            faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_castSucc]; omega)]
          congr 1
      · rw [faceFun_lt_of_gt A hi _ hri]
        have hr0 : r.val ≠ 0 := by omega
        rw [faceFun_last_pos A hj _ (by simp only [Fin.val_succ]; omega),
          faceFun_last_pos A hj' _ hr0,
          faceFun_lt_of_gt A hi' _ (by simp only [Fin.val_castSucc]; omega)]
        exact congrArg v (Fin.ext (by simp))
    · have hi_eq : i.val = n + 1 := by omega
      by_cases hr0 : r.val = 0
      · have h0lt : (0 : Fin (n + 2)).val < i.castSucc.val := by
          simp only [Fin.val_zero, Fin.val_castSucc]; omega
        rw [faceFun_last_zero A hi _ hr0,
          faceFun_last_pos A hj _ (by simp only [Fin.val_last]; omega),
          faceFun_last_zero A hj _ (by simp only [Fin.val_zero]),
          faceFun_last_zero A hj' _ hr0,
          faceFun_lt_of_eq A hi' _ (by simp only [Fin.val_last, Fin.val_castSucc]; omega),
          faceFun_lt_of_lt A hi' _ h0lt, mul_assoc]
        exact congrArg₂ (· * ·)
          (congrArg v (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)))
          (congrArg₂ (· * ·)
            (congrArg v (Fin.ext (by simp only [Fin.val_last, Fin.val_castSucc]; omega)))
            (congrArg v (Fin.ext (by simp))))
      · rw [faceFun_last_pos A hi _ hr0,
          faceFun_last_pos A hj _ (by simp only [Fin.val_castSucc]; exact hr0),
          faceFun_last_pos A hj' _ hr0,
          faceFun_lt_of_lt A hi' _ (by simp only [Fin.val_castSucc]; omega)]

/-- Simplicial identity for Hochschild face maps: `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
theorem face_comp_face {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) :
    (faceMap k A i).comp (faceMap k A j) =
      (faceMap k A ⟨j.val - 1, by omega⟩).comp (faceMap k A i.castSucc) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, faceMap_tprod]
  rw [faceFun_comp A i j hij v]

/-- The Hochschild boundary map `b_n = ∑_{i=0}^{n+1} (-1)^i d_i : C_{n+1}(A) →ₗ[k] C_n(A)`. -/
def hochschildBoundary (n : ℕ) :
    HochschildChain k A (n + 1) →ₗ[k] HochschildChain k A n :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) • faceMap k A i

theorem hochschildBoundary_apply (n : ℕ) (x : HochschildChain k A (n + 1)) :
    hochschildBoundary k A n x = ∑ i : Fin (n + 2), ((-1 : k) ^ i.val) • faceMap k A i x := by
  simp [hochschildBoundary, LinearMap.sum_apply]

/-- The Hochschild boundary squares to zero: `b_n ∘ b_{n+1} = 0`. -/
theorem hochschildBoundary_comp_hochschildBoundary (n : ℕ) :
    (hochschildBoundary k A n).comp (hochschildBoundary k A (n + 1)) = 0 := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hochschildBoundary_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  have hmul : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)),
      ((-1 : k) ^ j.val * (-1 : k) ^ i.val) = ((-1 : k) ^ i.val * (-1 : k) ^ j.val) :=
    fun i j => mul_comm _ _
  simp_rw [hmul]
  let S := (Finset.univ : Finset (Fin (n + 2) × Fin (n + 3)))
  let T : Fin (n + 2) × Fin (n + 3) → HochschildChain k A n :=
    fun p => (((-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val) • faceMap k A p.1 (faceMap k A p.2 x))
  change ∑ p ∈ S, T p = 0
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1.val < p.2.val) T]
  have hbij :
      ∑ p ∈ S.filter (fun p => p.1.val < p.2.val), T p =
      ∑ p ∈ S.filter (fun p => ¬ p.1.val < p.2.val), - T p := by
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val - 1, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩, p.1.castSucc))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Fin.ext_iff, Fin.val_castSucc] at h1 h2
      ext <;> omega
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨q.2.val, by omega⟩, q.1.succ), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
      · ext <;> simp
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hf := LinearMap.congr_fun (face_comp_face k A p.1 p.2 hp) x
      simp only [LinearMap.comp_apply] at hf
      simp only [T, hf, ← neg_smul]
      congr 1
      have hpos : 1 ≤ p.2.val := by omega
      have hpow : (-1 : k) ^ p.2.val = - ((-1 : k) ^ (p.2.val - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
        ring
      rw [hpow]
      simp only [Fin.val_castSucc]
      ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- Degree-`n` Hochschild cycles `Z_n(A)`. -/
def hochschildCycles : (n : ℕ) → Submodule k (HochschildChain k A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (hochschildBoundary k A n)

/-- Degree-`n` Hochschild boundaries `B_n(A)`. -/
def hochschildBoundaries (n : ℕ) : Submodule k (HochschildChain k A n) :=
  LinearMap.range (hochschildBoundary k A n)

/-- Every Hochschild boundary is a Hochschild cycle. -/
theorem hochschildBoundaries_le_cycles (n : ℕ) :
    hochschildBoundaries k A n ≤ hochschildCycles k A n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨x, rfl⟩
    change hochschildBoundary k A m (hochschildBoundary k A (m + 1) x) = 0
    have h := LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary k A m) x
    simpa [LinearMap.comp_apply] using h

/-- Degree-`n` Hochschild homology `HH_n(A) = Z_n(A) ⧸ B_n(A)`. -/
abbrev HH (n : ℕ) : Type _ :=
  (hochschildCycles k A n) ⧸
    (hochschildBoundaries k A n).comap (hochschildCycles k A n).subtype

/-- Homology class of a Hochschild cycle. -/
def HH.mk {n : ℕ} (z : hochschildCycles k A n) : HH k A n :=
  Submodule.Quotient.mk z

theorem HH.mk_eq_mk_iff {n : ℕ} (z₁ z₂ : hochschildCycles k A n) :
    HH.mk k A z₁ = HH.mk k A z₂ ↔
      (z₁ : HochschildChain k A n) - (z₂ : HochschildChain k A n) ∈
        hochschildBoundaries k A n := by
  simp only [HH.mk, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.coe_sub]

theorem HH.mk_eq_zero_iff {n : ℕ} (z : hochschildCycles k A n) :
    HH.mk k A z = 0 ↔ (z : HochschildChain k A n) ∈ hochschildBoundaries k A n := by
  simp only [HH.mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]

theorem HH.mk_eq_of_val_eq {n : ℕ} {z₁ z₂ : hochschildCycles k A n}
    (h : z₁.val = z₂.val) : HH.mk k A z₁ = HH.mk k A z₂ :=
  congrArg (HH.mk k A) (Subtype.ext h)

theorem HH.mk_eq_zero_of_val_eq_zero {n : ℕ} {z : hochschildCycles k A n}
    (h : z.val = 0) : HH.mk k A z = 0 := by
  rw [HH.mk_eq_zero_iff, h]; exact Submodule.zero_mem _

/-! ### Abstract Chain Maps and Presimplicial Homotopies -/

section ChainMaps

variable {k} {A}
variable {B : Type*} [Ring B] [Algebra k B] {C : Type*} [Ring C] [Algebra k C]

/-- A chain map between Hochschild complexes induces a `k`-linear map on `HH`. -/
def inducedHHMap
    (f : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    (n : ℕ) : HH k A n →ₗ[k] HH k B n :=
  Submodule.mapQ
    ((hochschildBoundaries k A n).comap (hochschildCycles k A n).subtype)
    ((hochschildBoundaries k B n).comap (hochschildCycles k B n).subtype)
    ((f n).restrict fun x hx => by
      cases n with
      | zero => trivial
      | succ m =>
        change hochschildBoundary k B m (f (m + 1) x) = 0
        have h := LinearMap.congr_fun (hf m) x
        simp only [LinearMap.comp_apply] at h
        rw [h, show hochschildBoundary k A m x = 0 from hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.restrict_apply]
      change f n x ∈ LinearMap.range (hochschildBoundary k B n)
      refine ⟨f (n + 1) y, ?_⟩
      have h := LinearMap.congr_fun (hf n) y
      simp only [LinearMap.comp_apply] at h
      rw [h, hy]
      rfl)

@[simp]
theorem inducedHHMap_mk
    (f : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    {n : ℕ} (z : hochschildCycles k A n) :
    inducedHHMap f hf n (HH.mk k A z) =
      HH.mk k B ⟨f n z.val, by
        cases n with
        | zero => trivial
        | succ m =>
          change hochschildBoundary k B m (f (m + 1) z.val) = 0
          have h := LinearMap.congr_fun (hf m) z.val
          simp only [LinearMap.comp_apply] at h
          rw [h, show hochschildBoundary k A m z.val = 0 from z.property, map_zero]⟩ := rfl

theorem inducedHHMap_id (n : ℕ) :
    inducedHHMap (fun m => (LinearMap.id : HochschildChain k A m →ₗ[k] _))
      (fun _ => by simp) n = LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

theorem inducedHHMap_comp
    (g : ∀ n, HochschildChain k B n →ₗ[k] HochschildChain k C n)
    (hg : ∀ n, (hochschildBoundary k C n).comp (g (n + 1)) =
      (g n).comp (hochschildBoundary k B n))
    (f : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    (n : ℕ) :
    (inducedHHMap g hg n).comp (inducedHHMap f hf n) =
      inducedHHMap (fun m => (g m).comp (f m))
        (fun m => by rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf,
          ← LinearMap.comp_assoc]) n := by
  ext ⟨x, hx⟩
  rfl

/-- Chain-homotopic chain maps induce the same map on Hochschild homology `HH`. -/
theorem inducedHHMap_eq_of_homotopy
    (f g : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B n)
    (hf : ∀ n, (hochschildBoundary k B n).comp (f (n + 1)) =
      (f n).comp (hochschildBoundary k A n))
    (hg : ∀ n, (hochschildBoundary k B n).comp (g (n + 1)) =
      (g n).comp (hochschildBoundary k A n))
    (H : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k B (n + 1))
    (h0 : (hochschildBoundary k B 0).comp (H 0) = f 0 - g 0)
    (hsucc : ∀ m, (hochschildBoundary k B (m + 1)).comp (H (m + 1)) +
      (H m).comp (hochschildBoundary k A m) = f (m + 1) - g (m + 1))
    (n : ℕ) :
    inducedHHMap f hf n = inducedHHMap g hg n := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change inducedHHMap f hf n (HH.mk k A z) = inducedHHMap g hg n (HH.mk k A z)
  rw [inducedHHMap_mk, inducedHHMap_mk, HH.mk_eq_mk_iff]
  cases n with
  | zero =>
    refine ⟨H 0 z.val, ?_⟩
    have h := LinearMap.congr_fun h0 z.val
    simpa [LinearMap.comp_apply, LinearMap.sub_apply] using h
  | succ m =>
    refine ⟨H (m + 1) z.val, ?_⟩
    have h := LinearMap.congr_fun (hsucc m) z.val
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at h
    have hz : hochschildBoundary k A m z.val = 0 := z.property
    rw [hz, map_zero, add_zero] at h
    exact h

/-- Abstract presimplicial homotopy theorem: if operators `h n j : C_n(A) →ₗ[k] C_{n+1}(A)`
satisfy the presimplicial homotopy identities (H1), (H2), (H3), then the alternating sum
`H n = ∑ j, (-1)^j • h n j` satisfies `b ∘ H + H ∘ b = d_0 ∘ h_0 - d_{n+1} ∘ h_n`. -/
theorem presimplicial_homotopy_eq
    (h : ∀ n, Fin (n + 1) → HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1))
    (h_lt : ∀ (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2)) (_ : i.val < j.val),
      (faceMap k A i).comp (h (m + 1) j) =
        (h m ⟨j.val - 1, by omega⟩).comp (faceMap k A ⟨i.val, by omega⟩))
    (h_gt : ∀ (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2)) (_ : j.val + 1 < i.val),
      (faceMap k A i).comp (h (m + 1) j) =
        (h m ⟨j.val, by omega⟩).comp (faceMap k A ⟨i.val - 1, by omega⟩))
    (h_diag : ∀ (n : ℕ) (j : Fin n),
      (faceMap k A j.castSucc.succ).comp (h n j.castSucc) =
        (faceMap k A j.castSucc.succ).comp (h n j.succ)) :
    let H : ∀ n, HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
      fun n => ∑ j : Fin (n + 1), ((-1 : k) ^ j.val) • h n j
    ((hochschildBoundary k A 0).comp (H 0) =
      (faceMap k A 0).comp (h 0 0) - (faceMap k A 1).comp (h 0 0)) ∧
    (∀ m, (hochschildBoundary k A (m + 1)).comp (H (m + 1)) +
      (H m).comp (hochschildBoundary k A m) =
      (faceMap k A 0).comp (h (m + 1) 0) -
        (faceMap k A (Fin.last (m + 2))).comp (h (m + 1) (Fin.last (m + 1)))) := by
  intro H
  constructor
  · apply LinearMap.ext; intro x
    simp [H, hochschildBoundary_apply, Fin.sum_univ_two, sub_eq_add_neg]
  · intro m
    apply LinearMap.ext; intro x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      hochschildBoundary_apply, H, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 2)))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 2)))),
      ← Finset.sum_product', ← Finset.sum_product',
      Finset.univ_product_univ, Finset.univ_product_univ]
    have hmul1 : ∀ (p : Fin (m + 3) × Fin (m + 2)),
        ((-1 : k) ^ p.2.val * (-1 : k) ^ p.1.val) = ((-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val) :=
      fun p => mul_comm _ _
    have hmul2 : ∀ (q : Fin (m + 1) × Fin (m + 2)),
        ((-1 : k) ^ q.2.val * (-1 : k) ^ q.1.val) = ((-1 : k) ^ q.1.val * (-1 : k) ^ q.2.val) :=
      fun q => mul_comm _ _
    simp_rw [hmul1, hmul2]
    let P := (Finset.univ : Finset (Fin (m + 3) × Fin (m + 2)))
    let Q := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 2)))
    let F : Fin (m + 3) × Fin (m + 2) → HochschildChain k A (m + 1) :=
      fun p => (((-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val) • faceMap k A p.1 (h (m + 1) p.2 x))
    let G : Fin (m + 1) × Fin (m + 2) → HochschildChain k A (m + 1) :=
      fun q => (((-1 : k) ^ q.1.val * (-1 : k) ^ q.2.val) • h m q.1 (faceMap k A q.2 x))
    change (∑ p ∈ P, F p) + (∑ q ∈ Q, G q) = _
    have hP1 := Finset.sum_filter_add_sum_filter_not P (fun p => p.1.val < p.2.val) F
    have hP2 := Finset.sum_filter_add_sum_filter_not
      (P.filter fun p => ¬ p.1.val < p.2.val) (fun p => p.2.val + 1 < p.1.val) F
    have hQ1 := Finset.sum_filter_add_sum_filter_not Q (fun q => q.2.val ≤ q.1.val) G
    rw [← hP1, ← hP2, ← hQ1]
    -- Region A: (i < j) in P cancels (i' ≤ j') in Q
    have hcancelA :
        (∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
        (∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) = 0 := by
      have hbij :
          ∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p =
          ∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), - G q := by
        refine Finset.sum_bij
          (fun p hp =>
            have hlt : p.1.val < p.2.val := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp
            (⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          simp only [Fin.ext_iff] at h1 h2
          ext <;> omega
        · intro q hq
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext <;> simp
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hl := LinearMap.congr_fun (h_lt m p.1 p.2 hp) x
          simp only [LinearMap.comp_apply] at hl
          simp only [F, G, hl, ← neg_smul]
          congr 1
          have hpos : 1 ≤ p.2.val := by omega
          have hpow : (-1 : k) ^ p.2.val = - ((-1 : k) ^ (p.2.val - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring
          rw [hpow]; ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    -- Region D: (j + 1 < i) in P cancels (¬ i' ≤ j') in Q
    have hcancelD :
        (∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
          F p) +
        (∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) = 0 := by
      have hbij :
          ∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
            F p =
          ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), - G q := by
        refine Finset.sum_bij
          (fun p hp =>
            have hgt : p.2.val + 1 < p.1.val := by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2
            (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          simp only [Fin.ext_iff] at h1 h2
          ext <;> omega
        · intro q hq
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext <;> simp
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hg := LinearMap.congr_fun (h_gt m p.1 p.2 hp.2) x
          simp only [LinearMap.comp_apply] at hg
          simp only [F, G, hg, ← neg_smul]
          congr 1
          have hpos : 1 ≤ p.1.val := by omega
          have hpow : (-1 : k) ^ p.1.val = - ((-1 : k) ^ (p.1.val - 1)) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
            ring
          rw [hpow]; ring
      rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
    -- Remaining band: i = j or i = j + 1
    let R := (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => ¬ p.2.val + 1 < p.1.val)
    have hrearr :
        (∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
        ((∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
          F p) + ∑ p ∈ R, F p) +
        ((∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) +
          ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) =
        ∑ p ∈ R, F p := by
      have h1 :
          (∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
          ((∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
            F p) + ∑ p ∈ R, F p) +
          ((∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) +
            ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) =
          ((∑ p ∈ P.filter (fun p => p.1.val < p.2.val), F p) +
            ∑ q ∈ Q.filter (fun q => q.2.val ≤ q.1.val), G q) +
          ((∑ p ∈ (P.filter (fun p => ¬ p.1.val < p.2.val)).filter (fun p => p.2.val + 1 < p.1.val),
            F p) + ∑ q ∈ Q.filter (fun q => ¬ q.2.val ≤ q.1.val), G q) +
          ∑ p ∈ R, F p := by abel
      rw [h1, hcancelA, hcancelD, zero_add, zero_add]
    rw [hrearr]
    rw [← Finset.sum_filter_add_sum_filter_not R (fun p => p.1.val = p.2.val) F]
    have hB : ∑ p ∈ R.filter (fun p => p.1.val = p.2.val), F p =
        ∑ j : Fin (m + 2), faceMap k A j.castSucc (h (m + 1) j x) := by
      refine Finset.sum_nbij' (fun p => p.2) (fun j => (j.castSucc, j)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j _
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp [hp.2]
      · intro _ _; rfl
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [F, hp.2, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul]
        rw [show p.1 = p.2.castSucc from Fin.ext hp.2]
    have hC : ∑ p ∈ R.filter (fun p => ¬ p.1.val = p.2.val), F p =
        - ∑ j : Fin (m + 2), faceMap k A j.succ (h (m + 1) j x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun p => p.2) (fun j => (j.succ, j)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j _
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp; omega
      · intro _ _; rfl
      · intro p hp
        simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpeq : p.1.val = p.2.val + 1 := by omega
        have hsign : (-1 : k) ^ p.1.val * (-1 : k) ^ p.2.val = -1 := by
          rw [hpeq, pow_succ, mul_right_comm, ← mul_pow]; ring
        simp only [F, hsign, neg_one_smul]
        rw [show p.1 = p.2.succ from Fin.ext (by simp [hpeq])]
    rw [hB, hC, ← sub_eq_add_neg]
    rw [Fin.sum_univ_succ (f := fun j : Fin (m + 2) =>
          faceMap k A j.castSucc (h (m + 1) j x)),
        Fin.sum_univ_castSucc (f := fun j : Fin (m + 2) =>
          faceMap k A j.succ (h (m + 1) j x))]
    have hmid :
        ∑ j : Fin (m + 1), faceMap k A j.succ.castSucc (h (m + 1) j.succ x) =
        ∑ j : Fin (m + 1), faceMap k A j.castSucc.succ (h (m + 1) j.castSucc x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd := LinearMap.congr_fun (h_diag (m + 1) j).symm x
      simpa [LinearMap.comp_apply] using hd
    rw [hmid]
    have h0eq : (0 : Fin (m + 2)).castSucc = 0 := rfl
    have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    rw [h0eq, hlast]
    abel

end ChainMaps

/-! ### Functoriality for `NonUnitalAlgHom` and `AlgHom` -/

section Functoriality

variable {k} {A}
variable {B : Type*} [Ring B] [Algebra k B] {C : Type*} [Ring C] [Algebra k C]

/-- Chain map on Hochschild chains induced by a (possibly non-unital) `k`-algebra homomorphism. -/
def hochschildChainMapOfNonUnital (f : A →ₙₐ[k] B) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k B n :=
  liftMkMultilinear (fun v r => f (v r)) fun m p => by
    refine ⟨p, f.toLinearMap, fun z => ?_⟩
    funext r
    by_cases hrp : r = p
    · subst hrp; simp
    · simp [Function.update_of_ne hrp]

@[simp]
theorem hochschildChainMapOfNonUnital_tprod (f : A →ₙₐ[k] B) {n : ℕ} (v : Fin (n + 1) → A) :
    hochschildChainMapOfNonUnital f n (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun r => f (v r)) :=
  liftMkMultilinear_tprod _ _ v

theorem hochschildChainMapOfNonUnital_comp_faceMap (f : A →ₙₐ[k] B) {n : ℕ} (i : Fin (n + 2)) :
    (hochschildChainMapOfNonUnital f n).comp (faceMap k A i) =
      (faceMap k B i).comp (hochschildChainMapOfNonUnital f (n + 1)) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    hochschildChainMapOfNonUnital_tprod, faceMap_tprod]
  congr 1
  funext r
  by_cases hi : i.val < n + 1
  · simp only [faceFun, hi, dite_true]
    split_ifs <;> simp [map_mul]
  · simp only [faceFun, hi, dite_false]
    split_ifs <;> simp [map_mul]

theorem hochschildChainMapOfNonUnital_comp_boundary (f : A →ₙₐ[k] B) (n : ℕ) :
    (hochschildBoundary k B n).comp (hochschildChainMapOfNonUnital f (n + 1)) =
      (hochschildChainMapOfNonUnital f n).comp (hochschildBoundary k A n) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, hochschildBoundary_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := LinearMap.congr_fun (hochschildChainMapOfNonUnital_comp_faceMap f i) x
  simpa [LinearMap.comp_apply] using congrArg (fun t => ((-1 : k) ^ i.val) • t) h.symm

/-- Chain map on Hochschild chains induced by a unital `k`-algebra homomorphism `f : A →ₐ[k] B`. -/
def hochschildMap (f : A →ₐ[k] B) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k B n :=
  hochschildChainMapOfNonUnital f.toNonUnitalAlgHom n

@[simp]
theorem hochschildMap_tprod (f : A →ₐ[k] B) {n : ℕ} (v : Fin (n + 1) → A) :
    hochschildMap f n (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun r => f (v r)) := by
  simp [hochschildMap]

theorem hochschildMap_comp_boundary (f : A →ₐ[k] B) (n : ℕ) :
    (hochschildBoundary k B n).comp (hochschildMap f (n + 1)) =
      (hochschildMap f n).comp (hochschildBoundary k A n) :=
  hochschildChainMapOfNonUnital_comp_boundary f.toNonUnitalAlgHom n

theorem hochschildMap_id (n : ℕ) :
    hochschildMap (AlgHom.id k A) n = LinearMap.id := by
  apply PiTensorProduct.ext; ext v; simp

theorem hochschildMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (n : ℕ) :
    hochschildMap (g.comp f) n = (hochschildMap g n).comp (hochschildMap f n) := by
  apply PiTensorProduct.ext; ext v; simp

/-- Induced `k`-linear map on Hochschild homology `HH k A n →ₗ[k] HH k B n`. -/
def HHMap (f : A →ₐ[k] B) (n : ℕ) : HH k A n →ₗ[k] HH k B n :=
  inducedHHMap (hochschildMap f) (hochschildMap_comp_boundary f) n

theorem HHMap_id (n : ℕ) : HHMap (AlgHom.id k A) n = LinearMap.id := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change inducedHHMap (hochschildMap (AlgHom.id k A)) (hochschildMap_comp_boundary _) n
    (HH.mk k A z) = HH.mk k A z
  rw [inducedHHMap_mk]
  congr 1; ext; simp [hochschildMap_id]

theorem HHMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (n : ℕ) :
    HHMap (g.comp f) n = (HHMap g n).comp (HHMap f n) := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change inducedHHMap (hochschildMap (g.comp f)) (hochschildMap_comp_boundary _) n (HH.mk k A z) =
    inducedHHMap (hochschildMap g) (hochschildMap_comp_boundary _) n
      (inducedHHMap (hochschildMap f) (hochschildMap_comp_boundary _) n (HH.mk k A z))
  simp only [inducedHHMap_mk]
  congr 1; ext; simp [hochschildMap_comp]

/-- An algebra equivalence induces a `k`-linear equivalence on Hochschild homology. -/
def HHEquivOfAlgEquiv (e : A ≃ₐ[k] B) (n : ℕ) : HH k A n ≃ₗ[k] HH k B n :=
  LinearEquiv.ofLinearMap (HHMap e.toAlgHom n) (HHMap e.symm.toAlgHom n)
    (by rw [← HHMap_comp]; convert HHMap_id n; ext x; simp)
    (by rw [← HHMap_comp]; convert HHMap_id n; ext x; simp)

end Functoriality

/-! ### Degree-0 Identification `HH_0(A) ≃ₗ[k] A ⧸ [A, A]` -/

/-- The `k`-submodule of `A` spanned by commutators `a * b - b * a`. -/
def commutatorSpan : Submodule k A :=
  Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}

/-- The degree-0 Hochschild chain space `C_0(A) = ⨂_{Fin 1} A` is canonically `A`. -/
def chainZeroEquiv : HochschildChain k A 0 ≃ₗ[k] A :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

@[simp]
theorem chainZeroEquiv_tprod (v : Fin 1 → A) :
    chainZeroEquiv k A (PiTensorProduct.tprod k v) = v 0 := by
  simp [chainZeroEquiv]

theorem chainZeroEquiv_map_boundaries :
    (hochschildBoundaries k A 0).map (chainZeroEquiv k A).toLinearMap =
      commutatorSpan k A := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul, map_smul]
      apply Submodule.smul_mem
      have hb : chainZeroEquiv k A (hochschildBoundary k A 0 (PiTensorProduct.tprod k v)) =
          v 0 * v 1 - v 1 * v 0 := by
        simp [hochschildBoundary_apply, Fin.sum_univ_two, faceFun, sub_eq_add_neg]
      change chainZeroEquiv k A (hochschildBoundary k A 0 (PiTensorProduct.tprod k v)) ∈ _
      rw [hb]
      exact Submodule.subset_span ⟨v 0, v 1, rfl⟩
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · rw [commutatorSpan, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨hochschildBoundary k A 0 (PiTensorProduct.tprod k ![a, b]), ⟨_, rfl⟩, ?_⟩
    simp [hochschildBoundary_apply, Fin.sum_univ_two, faceFun, sub_eq_add_neg]

/-- Degree-0 Hochschild homology is the abelianization `A ⧸ [A, A]`. -/
def HHZeroEquiv : HH k A 0 ≃ₗ[k] A ⧸ commutatorSpan k A :=
  let e1 : HH k A 0 ≃ₗ[k] (HochschildChain k A 0 ⧸ hochschildBoundaries k A 0) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ (hochschildCycles k A 0).subtype (by
        rintro ⟨x, _⟩ hx; exact hx))
      (Submodule.mapQ _ _ (LinearEquiv.ofTop (hochschildCycles k A 0) rfl).symm.toLinearMap (by
        intro x hx; exact hx))
      (by ext x; rfl)
      (by ext ⟨x, hx⟩; rfl)
  let e2 : (HochschildChain k A 0 ⧸ hochschildBoundaries k A 0) ≃ₗ[k]
      (A ⧸ (hochschildBoundaries k A 0).map (chainZeroEquiv k A).toLinearMap) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ (chainZeroEquiv k A).toLinearMap (Submodule.le_comap_map _ _))
      (Submodule.mapQ _ _ (chainZeroEquiv k A).symm.toLinearMap (by
        rintro _ ⟨x, hx, rfl⟩; simpa using hx))
      (by apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun a => by simp)
      (by apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on _ q fun x => by simp)
  e1.trans (e2.trans (Submodule.quotEquivOfEq _ _ (chainZeroEquiv_map_boundaries k A)))

/-! ### Central-Idempotent Splitting and Finite Product Additivity -/

section CentralIdempotents

variable {k} {A}
variable {J : Type*} [Fintype J]

/-- Diagonal projection `a₀ ⊗ ⋯ ⊗ a_n ↦ ∑ j, (e j * a₀) ⊗ ⋯ ⊗ (e j * a_n)` attached to a
finite family `e : J → A` of central idempotents. -/
def centralIdemProj (e : J → A) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k A n :=
  ∑ j : J, liftMkMultilinear (fun (v : Fin (n + 1) → A) r => e j * v r) fun m p => by
    refine ⟨p, LinearMap.mulLeft k (e j), fun z => ?_⟩
    funext r
    by_cases hrp : r = p
    · subst hrp; simp
    · simp [Function.update_of_ne hrp]

@[simp]
theorem centralIdemProj_tprod (e : J → A) {n : ℕ} (v : Fin (n + 1) → A) :
    centralIdemProj e n (PiTensorProduct.tprod k v) =
      ∑ j : J, PiTensorProduct.tprod k (fun r => e j * v r) := by
  simp [centralIdemProj, LinearMap.sum_apply]

/-- Tuple action for the `s`-th central-idempotent homotopy term. -/
def centralIdemHomFun (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A) :
    Fin (n + 2) → A :=
  fun r =>
    if hr : r.val ≤ s.val then e * v ⟨r.val, by omega⟩
    else if r.val = s.val + 1 then e
    else v ⟨r.val - 1, by omega⟩

theorem centralIdemHomFun_le (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A)
    {r : Fin (n + 2)} (hr : r.val ≤ s.val) :
    centralIdemHomFun e s v r = e * v ⟨r.val, by omega⟩ := by
  simp [centralIdemHomFun, hr]

theorem centralIdemHomFun_eq (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A)
    {r : Fin (n + 2)} (hr : r.val = s.val + 1) :
    centralIdemHomFun e s v r = e := by
  have h1 : ¬ r.val ≤ s.val := by omega
  simp [centralIdemHomFun, hr]

theorem centralIdemHomFun_gt (e : A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A)
    {r : Fin (n + 2)} (hr : s.val + 1 < r.val) :
    centralIdemHomFun e s v r = v ⟨r.val - 1, by omega⟩ := by
  have h1 : ¬ r.val ≤ s.val := by omega
  have h2 : r.val ≠ s.val + 1 := by omega
  simp [centralIdemHomFun, h1, h2]

/-- The `s`-th presimplicial homotopy operator for central-idempotent splitting. -/
def centralIdemHomTerm (e : J → A) (n : ℕ) (s : Fin (n + 1)) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  ∑ j : J, liftMkMultilinear (centralIdemHomFun (e j) s) fun m p => by
    by_cases hp : p.val ≤ s.val
    · refine ⟨⟨p.val, by omega⟩, LinearMap.mulLeft k (e j), fun z => ?_⟩
      funext r
      by_cases hr1 : r.val ≤ s.val
      · rw [centralIdemHomFun_le _ _ _ hr1]
        by_cases hrp : r = ⟨p.val, by omega⟩
        · have hpeq : (⟨r.val, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
            have := congrArg Fin.val hrp; dsimp at this ⊢; exact this)
          rw [hpeq, hrp]; simp
        · have hpne : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => hrp (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this ⊢; exact this))
          rw [Function.update_of_ne hrp, centralIdemHomFun_le _ _ _ hr1,
            Function.update_of_ne hpne]
      · by_cases hr2 : r.val = s.val + 1
        · have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [centralIdemHomFun_eq _ _ _ hr2, Function.update_of_ne hrp,
            centralIdemHomFun_eq _ _ _ hr2]
        · have hr3 : s.val + 1 < r.val := by omega
          have hrp : r ≠ ⟨p.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hpne : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [centralIdemHomFun_gt _ _ _ hr3, Function.update_of_ne hrp,
            centralIdemHomFun_gt _ _ _ hr3, Function.update_of_ne hpne]
    · refine ⟨⟨p.val + 1, by omega⟩, LinearMap.id, fun z => ?_⟩
      funext r
      by_cases hr1 : r.val ≤ s.val
      · have hrp : r ≠ ⟨p.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hpne : (⟨r.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [centralIdemHomFun_le _ _ _ hr1, Function.update_of_ne hrp,
          centralIdemHomFun_le _ _ _ hr1, Function.update_of_ne hpne]
      · by_cases hr2 : r.val = s.val + 1
        · have hrp : r ≠ ⟨p.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [centralIdemHomFun_eq _ _ _ hr2, Function.update_of_ne hrp,
            centralIdemHomFun_eq _ _ _ hr2]
        · have hr3 : s.val + 1 < r.val := by omega
          rw [centralIdemHomFun_gt _ _ _ hr3]
          by_cases hrp : r = ⟨p.val + 1, by omega⟩
          · have hpeq : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
              have := congrArg Fin.val hrp; dsimp at this ⊢; omega)
            rw [hpeq, hrp]; simp
          · have hpne : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => hrp (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this ⊢; omega))
            rw [Function.update_of_ne hrp, centralIdemHomFun_gt _ _ _ hr3,
              Function.update_of_ne hpne]

@[simp]
theorem centralIdemHomTerm_tprod (e : J → A) {n : ℕ} (s : Fin (n + 1)) (v : Fin (n + 1) → A) :
    centralIdemHomTerm e n s (PiTensorProduct.tprod k v) =
      ∑ j : J, PiTensorProduct.tprod k (centralIdemHomFun (e j) s v) := by
  simp [centralIdemHomTerm, LinearMap.sum_apply]

/-- The alternating-sum central-idempotent chain homotopy `H_n = ∑ s, (-1)^s • h_{n, s}`. -/
def centralIdemHomotopy (e : J → A) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  ∑ s : Fin (n + 1), ((-1 : k) ^ s.val) • centralIdemHomTerm e n s

/-- The central-idempotent diagonal projection `centralIdemProj e` is chain-homotopic to `id`. -/
theorem centralIdemProj_homotopic_id (e : J → A)
    (he_idem : ∀ j, e j * e j = e j)
    (he_comm : ∀ j a, e j * a = a * e j)
    (he_sum : ∑ j : J, e j = 1) :
    ((hochschildBoundary k A 0).comp (centralIdemHomotopy e 0) =
      LinearMap.id - centralIdemProj e 0) ∧
    (∀ m, (hochschildBoundary k A (m + 1)).comp (centralIdemHomotopy e (m + 1)) +
      (centralIdemHomotopy e m).comp (hochschildBoundary k A m) =
      LinearMap.id - centralIdemProj e (m + 1)) := by
  have hd0 : ∀ n, (faceMap k A 0).comp (centralIdemHomTerm e n 0) = LinearMap.id := by
    intro n
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    have hterm : ∀ j : J,
        faceFun A 0 (centralIdemHomFun (e j) 0 v) = Function.update v 0 (e j * v 0) := by
      intro j; funext r
      have h0lt : (0 : Fin (n + 2)).val < n + 1 := by simp only [Fin.val_zero]; omega
      by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        rw [faceFun_lt_of_eq A h0lt _ (by simp only [Fin.val_zero]; exact hr0),
          centralIdemHomFun_le _ _ _ (by simp only [Fin.val_zero]; exact le_rfl),
          centralIdemHomFun_eq _ _ _ (by simp only [Fin.val_zero]),
          mul_assoc, ← he_comm j (v _), ← mul_assoc, he_idem j]
        simp [hr_eq]
      · have hr_ne : r ≠ 0 := fun h => hr0 (congrArg Fin.val h)
        rw [faceFun_lt_of_gt A h0lt _ (by simp only [Fin.val_zero]; omega),
          centralIdemHomFun_gt _ _ _ (by simp only [Fin.val_succ, Fin.val_zero]; omega),
          Function.update_of_ne hr_ne]
        exact congrArg v (Fin.ext (by simp))
    simp_rw [hterm]
    rw [← (PiTensorProduct.tprod k).map_update_sum, ← Finset.sum_mul, he_sum, one_mul,
      Function.update_eq_self]
  have hdlast : ∀ n, (faceMap k A (Fin.last (n + 1))).comp
      (centralIdemHomTerm e n (Fin.last n)) = centralIdemProj e n := by
    intro n
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, centralIdemProj_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    funext r
    by_cases hr0 : r.val = 0
    · rw [faceFun_last_zero A (by simp) _ hr0,
        centralIdemHomFun_eq _ _ _ (by simp [Fin.last]),
        centralIdemHomFun_le _ _ _ (by simp),
        ← mul_assoc, he_idem j]
      exact congrArg (e j * v ·) (Fin.ext hr0.symm)
    · rw [faceFun_last_pos A (by simp) _ hr0,
        centralIdemHomFun_le _ _ _ (by simp [Fin.last]; omega)]
      exact congrArg (e j * v ·) (Fin.ext (by simp))
  have hlt : ∀ (m : ℕ) (i : Fin (m + 3)) (s : Fin (m + 2)) (_ : i.val < s.val),
      (faceMap k A i).comp (centralIdemHomTerm e (m + 1) s) =
        (centralIdemHomTerm e m ⟨s.val - 1, by omega⟩).comp (faceMap k A ⟨i.val, by omega⟩) := by
    intro m i s his
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    have hi1 : i.val < m + 2 := by omega
    have hi2 : (⟨i.val, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
    funext r
    rcases lt_trichotomy r.val i.val with hri | hri | hri
    · rw [faceFun_lt_of_lt A hi1 _ hri,
        centralIdemHomFun_le _ _ _ (by simp; omega),
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
      exact congrArg (e j * v ·) (Fin.ext (by simp))
    · rw [faceFun_lt_of_eq A hi1 _ hri,
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        centralIdemHomFun_le _ _ _ (by dsimp; omega),
        faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
      have heq : ∀ x y : A, (e j * x) * (e j * y) = e j * (x * y) := fun x y => by
        rw [mul_assoc, ← mul_assoc x (e j), ← he_comm j x, ← mul_assoc, ← mul_assoc (e j),
          he_idem j, mul_assoc]
      rw [heq]
    · rw [faceFun_lt_of_gt A hi1 _ hri]
      by_cases hrs1 : r.val ≤ s.val - 1
      · rw [centralIdemHomFun_le _ _ _ (by simp; omega),
          centralIdemHomFun_le _ _ _ (by dsimp; omega),
          faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
        exact congrArg (e j * v ·) (Fin.ext (by simp))
      · by_cases hrs2 : r.val = s.val
        · rw [centralIdemHomFun_eq _ _ _ (by simp; omega),
            centralIdemHomFun_eq _ _ _ (by dsimp; omega)]
        · rw [centralIdemHomFun_gt _ _ _ (by simp; omega),
            centralIdemHomFun_gt _ _ _ (by dsimp; omega),
            faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
          exact congrArg v (Fin.ext (by simp; omega))
  have hgt : ∀ (m : ℕ) (i : Fin (m + 3)) (s : Fin (m + 2)) (_ : s.val + 1 < i.val),
      (faceMap k A i).comp (centralIdemHomTerm e (m + 1) s) =
        (centralIdemHomTerm e m ⟨s.val, by omega⟩).comp (faceMap k A ⟨i.val - 1, by omega⟩) := by
    intro m i s hsi
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    funext r
    by_cases hi1 : i.val < m + 2
    · have hi2 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
      by_cases hrs1 : r.val ≤ s.val
      · rw [faceFun_lt_of_lt A hi1 _ (by omega),
          centralIdemHomFun_le _ _ _ (by simp; omega),
          centralIdemHomFun_le _ _ _ (by dsimp; omega),
          faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
        exact congrArg (e j * v ·) (Fin.ext (by simp))
      · by_cases hrs2 : r.val = s.val + 1
        · rw [faceFun_lt_of_lt A hi1 _ (by omega),
            centralIdemHomFun_eq _ _ _ (by simp; omega),
            centralIdemHomFun_eq _ _ _ (by dsimp; omega)]
        · rcases lt_trichotomy r.val i.val with hri | hri | hri
          · rw [faceFun_lt_of_lt A hi1 _ hri,
              centralIdemHomFun_gt _ _ _ (by simp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by simp))
          · rw [faceFun_lt_of_eq A hi1 _ hri,
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
            exact congrArg₂ (· * ·) (congrArg v (Fin.ext (by dsimp)))
              (congrArg v (Fin.ext (by dsimp; omega)))
          · rw [faceFun_lt_of_gt A hi1 _ hri,
              centralIdemHomFun_gt _ _ _ (by simp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by simp; omega))
    · have hi2 : ¬ (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
      by_cases hr0 : r.val = 0
      · rw [faceFun_last_zero A hi1 _ hr0,
          centralIdemHomFun_gt _ _ _ (by simp [Fin.last]; omega),
          centralIdemHomFun_le _ _ _ (by simp),
          centralIdemHomFun_le _ _ _ (by dsimp; omega),
          faceFun_last_zero A hi2 _ (by dsimp; omega),
          ← mul_assoc, ← he_comm j (v _), mul_assoc]
        exact congrArg (e j * ·) (congrArg₂ (· * ·)
          (congrArg v (Fin.ext (by simp [Fin.last])))
          (congrArg v (Fin.ext (by simp))))
      · by_cases hrs1 : r.val ≤ s.val
        · rw [faceFun_last_pos A hi1 _ hr0,
            centralIdemHomFun_le _ _ _ (by simp; omega),
            centralIdemHomFun_le _ _ _ (by dsimp; omega),
            faceFun_last_pos A hi2 _ (by dsimp; omega)]
          exact congrArg (e j * v ·) (Fin.ext (by simp))
        · by_cases hrs2 : r.val = s.val + 1
          · rw [faceFun_last_pos A hi1 _ hr0,
              centralIdemHomFun_eq _ _ _ (by simp; omega),
              centralIdemHomFun_eq _ _ _ (by dsimp; omega)]
          · rw [faceFun_last_pos A hi1 _ hr0,
              centralIdemHomFun_gt _ _ _ (by simp; omega),
              centralIdemHomFun_gt _ _ _ (by dsimp; omega),
              faceFun_last_pos A hi2 _ (by dsimp; omega)]
            exact congrArg v (Fin.ext (by simp))
  have hdiag : ∀ (n : ℕ) (s : Fin n),
      (faceMap k A s.castSucc.succ).comp (centralIdemHomTerm e n s.castSucc) =
        (faceMap k A s.castSucc.succ).comp (centralIdemHomTerm e n s.succ) := by
    intro n s
    apply PiTensorProduct.ext; ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      centralIdemHomTerm_tprod, map_sum, faceMap_tprod]
    refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
    have hi : s.castSucc.succ.val < n + 1 := by simp
    funext r
    rcases lt_trichotomy r.val (s.val + 1) with hri | hri | hri
    · rw [faceFun_lt_of_lt A hi _ (by simp; omega),
        faceFun_lt_of_lt A hi _ (by simp; omega),
        centralIdemHomFun_le _ _ _ (by simp; omega),
        centralIdemHomFun_le _ _ _ (by simp; omega)]
    · rw [faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hri),
        faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hri),
        centralIdemHomFun_eq _ _ _ (by simp),
        centralIdemHomFun_gt _ _ _ (by simp),
        centralIdemHomFun_le _ _ _ (by simp),
        centralIdemHomFun_eq _ _ _ (by simp),
        mul_assoc, ← he_comm j (v _), ← mul_assoc, he_idem j]
      exact congrArg (e j * v ·) (Fin.ext (by simp))
    · rw [faceFun_lt_of_gt A hi _ (by simp; omega),
        faceFun_lt_of_gt A hi _ (by simp; omega),
        centralIdemHomFun_gt _ _ _ (by simp; omega),
        centralIdemHomFun_gt _ _ _ (by simp; omega)]
  have hmain := presimplicial_homotopy_eq (centralIdemHomTerm e) hlt hgt hdiag
  dsimp only at hmain
  refine ⟨?_, fun m => ?_⟩
  · rw [centralIdemHomotopy, hmain.1, hd0 0]
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h1, h0, hdlast 0]
  · rw [centralIdemHomotopy, centralIdemHomotopy, hmain.2 m, hd0 (m + 1), hdlast (m + 1)]

end CentralIdempotents

end Complex

/-! ### Finite Product Additivity (`HHPiEquiv` and `HHProdEquiv`) -/

section ProductSplitting

variable (k : Type*) [CommRing k]

/-- Non-unital algebra inclusion of the `j`-th factor into a dependent product `∀ j, A j`. -/
def piSingleNonUnitalAlgHom {J : Type*} [DecidableEq J] (A : J → Type*)
    [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] (j : J) :
    A j →ₙₐ[k] (∀ j', A j') where
  toFun a := Pi.single j a
  map_zero' := Pi.single_zero j
  map_add' a b := Pi.single_add j a b
  map_mul' a b := Pi.single_mul j a b
  map_smul' c a := Pi.single_smul j c a

/-- Finite product additivity of Hochschild homology:
`HH k (∀ j, A j) n ≃ₗ[k] ∀ j, HH k (A j) n`. -/
def HHPiEquiv {J : Type*} [Fintype J] [DecidableEq J] (A : J → Type*)
    [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] (n : ℕ) :
    HH k (∀ j, A j) n ≃ₗ[k] (∀ j, HH k (A j) n) :=
  let toF : HH k (∀ j, A j) n →ₗ[k] (∀ j, HH k (A j) n) :=
    LinearMap.pi fun j => HHMap (Pi.evalAlgHom k A j) n
  let invF : (∀ j, HH k (A j) n) →ₗ[k] HH k (∀ j, A j) n :=
    ∑ j : J,
      (inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j))
        (hochschildChainMapOfNonUnital_comp_boundary _) n).comp (LinearMap.proj j)
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; intro c
      funext j
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, LinearMap.id_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · refine Submodule.Quotient.induction_on _ (c j) fun z => ?_
        change HHMap (Pi.evalAlgHom k A j) n
          (inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j))
            _ n (HH.mk k (A j) z)) = HH.mk k (A j) z
        simp only [HHMap, inducedHHMap_mk]
        congr 1; ext
        change hochschildMap (Pi.evalAlgHom k A j) n
          (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j) n z.val) = z.val
        have hcomp : (hochschildMap (Pi.evalAlgHom k A j) n).comp
            (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j) n) = LinearMap.id := by
          apply PiTensorProduct.ext; ext v
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
            hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod]
          congr 1; funext r
          simp [piSingleNonUnitalAlgHom, Pi.evalAlgHom_apply]
        exact LinearMap.congr_fun hcomp z.val
      · intro j' _ hne
        refine Submodule.Quotient.induction_on _ (c j') fun z => ?_
        change HHMap (Pi.evalAlgHom k A j) n
          (inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j'))
            _ n (HH.mk k (A j') z)) = 0
        simp only [HHMap, inducedHHMap_mk, HH.mk_eq_zero_iff]
        have hcomp : (hochschildMap (Pi.evalAlgHom k A j) n).comp
            (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j') n) = 0 := by
          apply PiTensorProduct.ext; ext v
          have hv : (fun r => Pi.evalAlgHom k A j (piSingleNonUnitalAlgHom k A j' (v r))) =
              fun _ => (0 : A j) := by
            funext r
            simp only [piSingleNonUnitalAlgHom, NonUnitalAlgHom.coe_mk, Pi.evalAlgHom_apply]
            exact Pi.single_eq_of_ne hne.symm (v r)
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod, LinearMap.zero_apply, hv]
          exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) rfl
        have hz0 := LinearMap.congr_fun hcomp z.val
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz0
        rw [hz0]; exact Submodule.zero_mem _
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    (by
      let e : J → (∀ j', A j') := fun j => Pi.single j 1
      have he_idem : ∀ j, e j * e j = e j := fun j => by
        funext j'; by_cases h : j' = j
        · subst h; simp [e]
        · simp [e, Pi.single_eq_of_ne h]
      have he_comm : ∀ j a, e j * a = a * e j := fun j a => by
        funext j'; by_cases h : j' = j
        · subst h; simp [e]
        · simp [e, Pi.single_eq_of_ne h]
      have he_sum : ∑ j : J, e j = 1 := by
        funext j'; simp [e]
      have hchain : ∀ m,
          (∑ j : J, (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j) m).comp
            (hochschildMap (Pi.evalAlgHom k A j) m)) = centralIdemProj e m := by
        intro m
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          hochschildMap_tprod, hochschildChainMapOfNonUnital_tprod, centralIdemProj_tprod]
        refine Finset.sum_congr rfl fun j _ => congrArg (PiTensorProduct.tprod k) ?_
        funext r j'
        by_cases h : j' = j
        · subst h; simp [e, piSingleNonUnitalAlgHom, Pi.evalAlgHom_apply]
        · simp [e, piSingleNonUnitalAlgHom, Pi.single_eq_of_ne h]
      have hbd : ∀ m, (hochschildBoundary k (∀ j, A j) m).comp (centralIdemProj e (m + 1)) =
          (centralIdemProj e m).comp (hochschildBoundary k (∀ j, A j) m) := by
        intro m
        rw [← hchain (m + 1), ← hchain m]
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := LinearMap.congr_fun
          (hochschildChainMapOfNonUnital_comp_boundary (piSingleNonUnitalAlgHom k A j) m)
          (hochschildMap (Pi.evalAlgHom k A j) (m + 1) x)
        have h2 := LinearMap.congr_fun
          (hochschildMap_comp_boundary (Pi.evalAlgHom k A j) m) x
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2]
      have hhom := centralIdemProj_homotopic_id (k := k) e he_idem he_comm he_sum
      have heq := inducedHHMap_eq_of_homotopy
        (fun m => (LinearMap.id : HochschildChain k (∀ j, A j) m →ₗ[k] _))
        (centralIdemProj e)
        (fun _ => by simp) hbd (centralIdemHomotopy e) hhom.1 hhom.2 n
      rw [inducedHHMap_id] at heq
      rw [heq]
      apply LinearMap.ext; intro q
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        LinearMap.pi_apply]
      change (∑ j : J, inducedHHMap (hochschildChainMapOfNonUnital (piSingleNonUnitalAlgHom k A j))
          _ n (HHMap (Pi.evalAlgHom k A j) n (HH.mk k _ z))) =
        inducedHHMap (centralIdemProj e) hbd n (HH.mk k _ z)
      simp only [HHMap, inducedHHMap_mk]
      change (∑ j : J, (Submodule.mkQ _) _) = (Submodule.mkQ _) _
      rw [← map_sum (Submodule.mkQ _)]
      congr 1; ext
      simp only [Submodule.coe_sum]
      have hz := LinearMap.congr_fun (hchain n) z.val
      simpa [LinearMap.sum_apply, LinearMap.comp_apply] using hz)

/-- Non-unital inclusion `a ↦ (a, 0)` into a binary product `A × B`. -/
def prodInlNonUnitalAlgHom (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    A →ₙₐ[k] A × B where
  toFun a := (a, 0)
  map_zero' := rfl
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_smul' _ _ := by simp

/-- Non-unital inclusion `b ↦ (0, b)` into a binary product `A × B`. -/
def prodInrNonUnitalAlgHom (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    B →ₙₐ[k] A × B where
  toFun b := (0, b)
  map_zero' := rfl
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_smul' _ _ := by simp

/-- Binary product additivity of Hochschild homology:
`HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n`. -/
def HHProdEquiv (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] (n : ℕ) :
    HH k (A × B) n ≃ₗ[k] HH k A n × HH k B n :=
  let toF : HH k (A × B) n →ₗ[k] HH k A n × HH k B n :=
    (HHMap (AlgHom.fst k A B) n).prod (HHMap (AlgHom.snd k A B) n)
  let invF : HH k A n × HH k B n →ₗ[k] HH k (A × B) n :=
    (inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B))
      (hochschildChainMapOfNonUnital_comp_boundary _) n).comp (LinearMap.fst k _ _) +
    (inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B))
      (hochschildChainMapOfNonUnital_comp_boundary _) n).comp (LinearMap.snd k _ _)
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; rintro ⟨qa, qb⟩
      refine Submodule.Quotient.induction_on _ qa fun za => ?_
      refine Submodule.Quotient.induction_on _ qb fun zb => ?_
      have hfl : (hochschildMap (AlgHom.fst k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n) = LinearMap.id := by
        apply PiTensorProduct.ext; ext v; simp [prodInlNonUnitalAlgHom]
      have hsr : (hochschildMap (AlgHom.snd k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n) = LinearMap.id := by
        apply PiTensorProduct.ext; ext v; simp [prodInrNonUnitalAlgHom]
      have hfr : (hochschildMap (AlgHom.fst k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n) = 0 := by
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod, LinearMap.zero_apply,
          prodInrNonUnitalAlgHom, NonUnitalAlgHom.coe_mk, AlgHom.fst_apply]
        exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) rfl
      have hsl : (hochschildMap (AlgHom.snd k A B) n).comp
          (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n) = 0 := by
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          hochschildChainMapOfNonUnital_tprod, hochschildMap_tprod, LinearMap.zero_apply,
          prodInlNonUnitalAlgHom, NonUnitalAlgHom.coe_mk, AlgHom.snd_apply]
        exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) rfl
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.prod_apply, LinearMap.id_apply, map_add]
      ext
      · change HHMap (AlgHom.fst k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B)) _ n
              (HH.mk k A za)) +
          HHMap (AlgHom.fst k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B)) _ n
              (HH.mk k B zb)) = HH.mk k A za
        simp only [HHMap, inducedHHMap_mk]
        have h1 : hochschildMap (AlgHom.fst k A B) n
            (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n za.val) = za.val :=
          LinearMap.congr_fun hfl za.val
        have h2 : hochschildMap (AlgHom.fst k A B) n
            (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n zb.val) = 0 :=
          LinearMap.congr_fun hfr zb.val
        rw [← add_zero (HH.mk k A za)]
        exact congrArg₂ (· + ·) (HH.mk_eq_of_val_eq k A h1)
          (HH.mk_eq_zero_of_val_eq_zero k A h2)
      · change HHMap (AlgHom.snd k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B)) _ n
              (HH.mk k A za)) +
          HHMap (AlgHom.snd k A B) n
            (inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B)) _ n
              (HH.mk k B zb)) = HH.mk k B zb
        simp only [HHMap, inducedHHMap_mk]
        have h1 : hochschildMap (AlgHom.snd k A B) n
            (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) n za.val) = 0 :=
          LinearMap.congr_fun hsl za.val
        have h2 : hochschildMap (AlgHom.snd k A B) n
            (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) n zb.val) = zb.val :=
          LinearMap.congr_fun hsr zb.val
        rw [← zero_add (HH.mk k B zb)]
        exact congrArg₂ (· + ·) (HH.mk_eq_zero_of_val_eq_zero k B h1)
          (HH.mk_eq_of_val_eq k B h2))
    (by
      let e : Bool → A × B := fun b => if b then (0, 1) else (1, 0)
      have he_idem : ∀ b, e b * e b = e b := by rintro (_ | _) <;> simp [e]
      have he_comm : ∀ b x, e b * x = x * e b := by rintro (_ | _) ⟨a, b⟩ <;> simp [e]
      have he_sum : ∑ b : Bool, e b = 1 := by simp [e]
      have hchain : ∀ m,
          (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B) m).comp
            (hochschildMap (AlgHom.fst k A B) m) +
          (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B) m).comp
            (hochschildMap (AlgHom.snd k A B) m) = centralIdemProj e m := by
        intro m
        apply PiTensorProduct.ext; ext v
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
          hochschildMap_tprod, hochschildChainMapOfNonUnital_tprod, centralIdemProj_tprod,
          Fintype.sum_bool, add_comm]
        congr 1
        · congr 1; funext r; ext <;> simp [e, prodInlNonUnitalAlgHom]
        · congr 1; funext r; ext <;> simp [e, prodInrNonUnitalAlgHom]
      have hbd : ∀ m, (hochschildBoundary k (A × B) m).comp (centralIdemProj e (m + 1)) =
          (centralIdemProj e m).comp (hochschildBoundary k (A × B) m) := by
        intro m
        rw [← hchain (m + 1), ← hchain m]
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
        have h1 := LinearMap.congr_fun
          (hochschildChainMapOfNonUnital_comp_boundary (prodInlNonUnitalAlgHom k A B) m)
          (hochschildMap (AlgHom.fst k A B) (m + 1) x)
        have h2 := LinearMap.congr_fun (hochschildMap_comp_boundary (AlgHom.fst k A B) m) x
        have h3 := LinearMap.congr_fun
          (hochschildChainMapOfNonUnital_comp_boundary (prodInrNonUnitalAlgHom k A B) m)
          (hochschildMap (AlgHom.snd k A B) (m + 1) x)
        have h4 := LinearMap.congr_fun (hochschildMap_comp_boundary (AlgHom.snd k A B) m) x
        simp only [LinearMap.comp_apply] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      have hhom := centralIdemProj_homotopic_id (k := k) e he_idem he_comm he_sum
      have heq := inducedHHMap_eq_of_homotopy
        (fun m => (LinearMap.id : HochschildChain k (A × B) m →ₗ[k] _))
        (centralIdemProj e)
        (fun _ => by simp) hbd (centralIdemHomotopy e) hhom.1 hhom.2 n
      rw [inducedHHMap_id] at heq
      rw [heq]
      apply LinearMap.ext; intro q
      refine Submodule.Quotient.induction_on _ q fun z => ?_
      simp only [toF, invF, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearMap.prod_apply]
      change inducedHHMap (hochschildChainMapOfNonUnital (prodInlNonUnitalAlgHom k A B)) _ n
            (HHMap (AlgHom.fst k A B) n (HH.mk k _ z)) +
          inducedHHMap (hochschildChainMapOfNonUnital (prodInrNonUnitalAlgHom k A B)) _ n
            (HHMap (AlgHom.snd k A B) n (HH.mk k _ z)) =
        inducedHHMap (centralIdemProj e) hbd n (HH.mk k _ z)
      simp only [HHMap, inducedHHMap_mk]
      change (Submodule.mkQ _) _ + (Submodule.mkQ _) _ = (Submodule.mkQ _) _
      rw [← map_add (Submodule.mkQ _)]
      congr 1; ext
      have hz := LinearMap.congr_fun (hchain n) z.val
      simpa [LinearMap.add_apply, LinearMap.comp_apply] using hz)

end ProductSplitting

/-! ### Ground Ring Hochschild Homology `HH k k n` -/

section BaseRing

variable (k : Type*) [CommRing k]

/-- For the ground ring `k`, `HochschildChain k k n ≃ₗ[k] k` via `tprod v ↦ ∏ i, v i`. -/
def baseChainEquiv (n : ℕ) : HochschildChain k k n ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (liftMultilinear (MultilinearMap.mkPiAlgebraFin k (n + 1) k))
    (LinearMap.smulRight LinearMap.id (PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k))))
    (by
      apply LinearMap.ext; intro c
      simp [MultilinearMap.mkPiAlgebraFin_apply])
    (by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        liftMultilinear_tprod, LinearMap.smulRight_apply, MultilinearMap.mkPiAlgebraFin_apply]
      have hv : PiTensorProduct.tprod k v =
          (List.ofFn v).prod • PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
        rw [List.prod_ofFn]
        have hmul : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → k),
            PiTensorProduct.tprod k (fun i => if i ∈ s then w i else 1) =
              (∏ i ∈ s, w i) • PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
          intro s
          induction s using Finset.induction with
          | empty => intro w; simp
          | insert a s ha ih =>
            intro w
            have hupd : (fun i => if i ∈ insert a s then w i else 1) =
                Function.update (fun i => if i ∈ s then w i else 1) a (w a • (1 : k)) := by
              funext i
              by_cases hia : i = a
              · subst hia; simp
              · simp [hia]
            rw [hupd, (PiTensorProduct.tprod k).map_update_smul]
            have hupd1 : Function.update (fun i => if i ∈ s then w i else 1) a 1 =
                fun i => if i ∈ s then w i else 1 := by
              funext i
              by_cases hia : i = a
              · subst hia; simp [ha]
              · simp [Function.update_of_ne hia]
            rw [hupd1, ih w, smul_smul, Finset.prod_insert ha]
            rfl
        simpa using hmul Finset.univ v
      exact hv.symm)

theorem alternating_sum_fin (n : ℕ) :
    (∑ i : Fin (n + 2), (-1 : k) ^ i.val) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp [Fin.sum_univ_two]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hm : Even m
    · have hnm : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
      have hpow : (-1 : k) ^ (m + 2) = 1 := by
        obtain ⟨t, rfl⟩ := hm
        rw [show t + t + 2 = 2 * (t + 1) by omega, pow_mul]
        have hsq : (-1 : k) ^ 2 = 1 := by ring
        rw [hsq, one_pow]
      simp [hm, hnm, hpow]
    · have hnm : Even (m + 1) := by rwa [Nat.even_add_one]
      have hpow : (-1 : k) ^ (m + 2) = -1 := by
        have hodd : Odd m := Nat.not_even_iff_odd.mp hm
        obtain ⟨t, rfl⟩ := hodd
        rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]
        have hsq : (-1 : k) ^ 2 = 1 := by ring
        rw [hsq, one_pow, one_mul]
      simp [hm, hnm, hpow]

theorem hochschildBoundary_base_tprod_one (n : ℕ) :
    hochschildBoundary k k n (PiTensorProduct.tprod k (fun _ : Fin (n + 2) => (1 : k))) =
      (if Even n then (0 : k) else 1) •
        PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
  rw [hochschildBoundary_apply]
  have hface : ∀ i : Fin (n + 2),
      faceMap k k i (PiTensorProduct.tprod k (fun _ : Fin (n + 2) => (1 : k))) =
        PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k)) := by
    intro i
    rw [faceMap_tprod]
    congr 1; funext r
    by_cases hi : i.val < n + 1
    · rcases lt_trichotomy r.val i.val with h | h | h
      · rw [faceFun_lt_of_lt k hi _ h]
      · rw [faceFun_lt_of_eq k hi _ h, one_mul]
      · rw [faceFun_lt_of_gt k hi _ h]
    · by_cases hr0 : r.val = 0
      · rw [faceFun_last_zero k hi _ hr0, one_mul]
      · rw [faceFun_last_pos k hi _ hr0]
  simp_rw [hface]
  have hsum_smul : ∀ (s : Finset (Fin (n + 2))) (x : HochschildChain k k n),
      (∑ i ∈ s, ((-1 : k) ^ i.val) • x) = (∑ i ∈ s, (-1 : k) ^ i.val) • x := by
    intro s x
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]
  rw [hsum_smul, alternating_sum_fin]

theorem hochschildBoundary_base_eq (n : ℕ) (x : HochschildChain k k (n + 1)) :
    baseChainEquiv k n (hochschildBoundary k k n x) =
      (if Even n then 0 else 1) * baseChainEquiv k (n + 1) x := by
  have hx : x = baseChainEquiv k (n + 1) x •
      PiTensorProduct.tprod k (fun _ : Fin (n + 2) => (1 : k)) := by
    have := (baseChainEquiv k (n + 1)).symm_apply_apply x
    simpa [baseChainEquiv] using this.symm
  conv_lhs => rw [hx]
  rw [map_smul, map_smul, hochschildBoundary_base_tprod_one, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : baseChainEquiv k n (PiTensorProduct.tprod k (fun _ : Fin (n + 1) => (1 : k))) = 1 := by
    simp [baseChainEquiv, MultilinearMap.mkPiAlgebraFin_apply]
  rw [h1, mul_one, mul_comm]

/-- Degree-0 Hochschild homology of the ground ring `k` is canonically `k`. -/
def hochschildHomologyBaseZero : HH k k 0 ≃ₗ[k] k :=
  (HHZeroEquiv k k).trans <|
    (Submodule.quotEquivOfEq (commutatorSpan k k) ⊥ (by
      rw [commutatorSpan, Submodule.span_eq_bot]
      rintro _ ⟨a, b, rfl⟩
      rw [mul_comm, sub_self])).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- Positive-degree Hochschild homology of the ground ring `k` vanishes. -/
theorem hochschildHomology_base_succ (n : ℕ) : Subsingleton (HH k k (n + 1)) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  refine Submodule.Quotient.induction_on _ q₁ fun z₁ => ?_
  refine Submodule.Quotient.induction_on _ q₂ fun z₂ => ?_
  change HH.mk k k z₁ = HH.mk k k z₂
  rw [HH.mk_eq_mk_iff]
  by_cases hn : Even n
  · -- n even ⇒ n + 1 odd ⇒ b (n + 1) is surjective
    have hn1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
    refine ⟨(baseChainEquiv k (n + 2)).symm (baseChainEquiv k (n + 1) (z₁.val - z₂.val)), ?_⟩
    apply (baseChainEquiv k (n + 1)).injective
    rw [hochschildBoundary_base_eq, ite_eq_right_iff.mpr (fun h => absurd h hn1), one_mul,
      LinearEquiv.apply_symm_apply]
  · -- n odd ⇒ b n is injective ⇒ Z (n + 1) = ⊥
    have hz : ∀ z : hochschildCycles k k (n + 1), z.val = 0 := fun z => by
      apply (baseChainEquiv k (n + 1)).injective
      have h0 : hochschildBoundary k k n z.val = 0 := z.property
      have h := hochschildBoundary_base_eq k n z.val
      rw [h0, map_zero, ite_eq_right_iff.mpr (fun h => absurd h hn), one_mul] at h
      simpa using h.symm
    rw [hz z₁, hz z₂, sub_self]
    exact Submodule.zero_mem _

end BaseRing

/-! ### Section 2: Generalized Trace (`cotraceMap`) and Corner Inclusion (`cornerIncl`) -/

section MatrixMaps

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pure tensor of elementary matrices `E_{r_0, s_0}(a_0) ⊗ ⋯ ⊗ E_{r_n, s_n}(a_n)`. -/
def matrixSingleTprod {n : ℕ} (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    HochschildChain k (Matrix ι ι A) n :=
  PiTensorProduct.tprod k (fun t => Matrix.single (r t) (s t) (a t))

theorem matrixSingleTprod_congr {n : ℕ} {r₁ r₂ s₁ s₂ : Fin (n + 1) → ι} {a₁ a₂ : Fin (n + 1) → A}
    (hr : ∀ t, r₁ t = r₂ t) (hs : ∀ t, s₁ t = s₂ t) (ha : ∀ t, a₁ t = a₂ t) :
    matrixSingleTprod k A r₁ s₁ a₁ = matrixSingleTprod k A r₂ s₂ a₂ := by
  simp only [matrixSingleTprod, funext hr, funext hs, funext ha]

theorem matrix_eq_sum_single (M : Matrix ι ι A) :
    M = ∑ p : ι × ι, Matrix.single p.1 p.2 (M p.1 p.2) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Two `k`-linear maps out of `HochschildChain k (Matrix ι ι A) n` are equal if they agree
on all elementary matrix pure tensors `E_{r_0, s_0}(a_0) ⊗ ⋯ ⊗ E_{r_n, s_n}(a_n)`. -/
theorem matrix_piTensorProduct_ext {E : Type*} [AddCommMonoid E] [Module k E]
    {n : ℕ} {f g : HochschildChain k (Matrix ι ι A) n →ₗ[k] E}
    (h : ∀ (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A),
      f (matrixSingleTprod k A r s a) = g (matrixSingleTprod k A r s a)) :
    f = g := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext; intro M
  have hM : M = fun t => ∑ p : ι × ι, Matrix.single p.1 p.2 (M t p.1 p.2) := by
    funext t; exact matrix_eq_sum_single A (M t)
  simp only [LinearMap.compMultilinearMap_apply]
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  rw [(PiTensorProduct.tprod k).map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun rs _ => ?_
  exact h (fun t => (rs t).1) (fun t => (rs t).2) (fun t => M t (rs t).1 (rs t).2)

/-- Action of `faceMap i` (`i < n + 1`) on an elementary matrix pure tensor. -/
theorem faceMap_matrixSingleTprod_lt {n : ℕ} {i : Fin (n + 2)} (hi : i.val < n + 1)
    (r s : Fin (n + 2) → ι) (a : Fin (n + 2) → A) :
    faceMap k (Matrix ι ι A) i (matrixSingleTprod k A r s a) =
      if s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩ then
        matrixSingleTprod k A
          (fun t => if t.val ≤ i.val then r t.castSucc else r t.succ)
          (fun t => if t.val < i.val then s t.castSucc else s t.succ)
          (faceFun A i a)
      else 0 := by
  rw [matrixSingleTprod, faceMap_tprod]
  by_cases hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩
  · simp only [hsr, ↓reduceIte, matrixSingleTprod]
    congr 1; funext t
    rcases lt_trichotomy t.val i.val with hti | hti | hti
    · have hle : t.val ≤ i.val := by omega
      rw [faceFun_lt_of_lt _ hi _ hti, faceFun_lt_of_lt _ hi _ hti]
      simp [hti, hle]
    · have hle : t.val ≤ i.val := by omega
      have hnl : ¬ t.val < i.val := by omega
      rw [faceFun_lt_of_eq _ hi _ hti, faceFun_lt_of_eq _ hi _ hti, hsr,
        Matrix.single_mul_single_same]
      simp only [hle, ↓reduceIte, hnl]
      congr 1
      · exact congrArg r (Fin.ext (by simp [hti]))
      · exact congrArg s (Fin.ext (by simp [hti]))
    · have hnl : ¬ t.val ≤ i.val := by omega
      have hnlt : ¬ t.val < i.val := by omega
      rw [faceFun_lt_of_gt _ hi _ hti, faceFun_lt_of_gt _ hi _ hti]
      simp [hnl, hnlt]
  · simp only [hsr, ↓reduceIte]
    refine (PiTensorProduct.tprod k).map_coord_zero ⟨i.val, hi⟩ ?_
    rw [faceFun_lt_of_eq _ hi _ rfl]
    simp [hsr]

/-- Action of the last face map `faceMap (n + 1)` on an elementary matrix pure tensor. -/
theorem faceMap_matrixSingleTprod_last {n : ℕ} {i : Fin (n + 2)} (hi : ¬ i.val < n + 1)
    (r s : Fin (n + 2) → ι) (a : Fin (n + 2) → A) :
    faceMap k (Matrix ι ι A) i (matrixSingleTprod k A r s a) =
      if s (Fin.last (n + 1)) = r 0 then
        matrixSingleTprod k A
          (fun t => if t.val = 0 then r (Fin.last (n + 1)) else r t.castSucc)
          (fun t => s t.castSucc)
          (faceFun A i a)
      else 0 := by
  rw [matrixSingleTprod, faceMap_tprod]
  by_cases hsr : s (Fin.last (n + 1)) = r 0
  · simp only [hsr, ↓reduceIte, matrixSingleTprod]
    congr 1; funext t
    by_cases ht0 : t.val = 0
    · rw [faceFun_last_zero _ hi _ ht0, faceFun_last_zero _ hi _ ht0, hsr,
        Matrix.single_mul_single_same]
      simp only [ht0, ↓reduceIte]
      congr 1
      exact congrArg s (Fin.ext (by simp [ht0]))
    · rw [faceFun_last_pos _ hi _ ht0, faceFun_last_pos _ hi _ ht0]
      simp [ht0]
  · simp only [hsr, ↓reduceIte]
    refine (PiTensorProduct.tprod k).map_coord_zero (0 : Fin (n + 1)) ?_
    rw [faceFun_last_zero _ hi _ rfl]
    simp [hsr]

/-- Non-unital algebra inclusion `a ↦ E_{i₀, i₀}(a)` into the `(i₀, i₀)` matrix corner. -/
def cornerNonUnitalAlgHom (i₀ : ι) : A →ₙₐ[k] Matrix ι ι A where
  toFun a := Matrix.single i₀ i₀ a
  map_zero' := by simp
  map_add' a b := by simp [Matrix.single_add]
  map_mul' a b := by simp
  map_smul' c a := by simp

/-- Top-left (or `(i₀, i₀)`-corner) inclusion on Hochschild chains:
`a_0 ⊗ ⋯ ⊗ a_n ↦ E_{i₀, i₀}(a_0) ⊗ ⋯ ⊗ E_{i₀, i₀}(a_n)`. -/
def cornerIncl (i₀ : ι) (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k (Matrix ι ι A) n :=
  hochschildChainMapOfNonUnital (cornerNonUnitalAlgHom k A i₀) n

@[simp]
theorem cornerIncl_tprod (i₀ : ι) {n : ℕ} (v : Fin (n + 1) → A) :
    cornerIncl k A i₀ n (PiTensorProduct.tprod k v) =
      matrixSingleTprod k A (fun _ => i₀) (fun _ => i₀) v := by
  simp [cornerIncl, cornerNonUnitalAlgHom, matrixSingleTprod]

theorem cornerIncl_comp_faceMap (i₀ : ι) {n : ℕ} (i : Fin (n + 2)) :
    (cornerIncl k A i₀ n).comp (faceMap k A i) =
      (faceMap k (Matrix ι ι A) i).comp (cornerIncl k A i₀ (n + 1)) :=
  hochschildChainMapOfNonUnital_comp_faceMap (cornerNonUnitalAlgHom k A i₀) i

theorem cornerIncl_comp_boundary (i₀ : ι) (n : ℕ) :
    (hochschildBoundary k (Matrix ι ι A) n).comp (cornerIncl k A i₀ (n + 1)) =
      (cornerIncl k A i₀ n).comp (hochschildBoundary k A n) :=
  hochschildChainMapOfNonUnital_comp_boundary (cornerNonUnitalAlgHom k A i₀) n

/-- Generalized trace (cotrace) map on Hochschild chains of a matrix algebra:
`M_0 ⊗ ⋯ ⊗ M_n ↦ ∑_{α : Fin (n + 1) → ι} (M_0)_{α 0, α 1} ⊗ ⋯ ⊗ (M_n)_{α n, α 0}`. -/
def cotraceMap (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    HochschildChain k (Matrix ι ι A) n →ₗ[k] HochschildChain k A n :=
  ∑ α : Fin (n + 1) → ι,
    liftMkMultilinear (fun (M : Fin (n + 1) → Matrix ι ι A) r => M r (α r) (α (cycSucc r)))
      fun m p => by
        refine ⟨p, { toFun := fun X => X (α p) (α (cycSucc p))
                     map_add' := fun _ _ => rfl
                     map_smul' := fun _ _ => rfl }, fun z => ?_⟩
        funext r
        by_cases hrp : r = p
        · subst hrp; simp; rfl
        · simp [Function.update_of_ne hrp]

@[simp]
theorem cotraceMap_tprod (ι : Type*) [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Fin (n + 1) → Matrix ι ι A) :
    cotraceMap k A ι n (PiTensorProduct.tprod k M) =
      ∑ α : Fin (n + 1) → ι, PiTensorProduct.tprod k (fun r => M r (α r) (α (cycSucc r))) := by
  simp [cotraceMap, LinearMap.sum_apply]

/-- Evaluation of `cotraceMap` on an elementary matrix pure tensor. -/
theorem cotraceMap_matrixSingleTprod {n : ℕ} (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    cotraceMap k A ι n (matrixSingleTprod k A r s a) =
      if ∀ t : Fin (n + 1), s t = r (cycSucc t) then PiTensorProduct.tprod k a else 0 := by
  rw [matrixSingleTprod, cotraceMap_tprod]
  by_cases hcyc : ∀ t : Fin (n + 1), s t = r (cycSucc t)
  · rw [ite_eq_left_iff.mpr fun h => absurd hcyc h]
    rw [Finset.sum_eq_single r]
    · exact congrArg (PiTensorProduct.tprod k) (funext fun t => by
        rw [← hcyc t]; simp)
    · intro α _ hne
      have hex : ∃ t : Fin (n + 1), α t ≠ r t := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨t, ht⟩ := hex
      refine (PiTensorProduct.tprod k).map_coord_zero t ?_
      simp [Ne.symm ht]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · rw [ite_eq_right_iff.mpr fun h => absurd h hcyc]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hα : α = r
    · subst hα
      push Not at hcyc
      obtain ⟨t, ht⟩ := hcyc
      refine (PiTensorProduct.tprod k).map_coord_zero t ?_
      simp [ht]
    · have hex : ∃ t : Fin (n + 1), α t ≠ r t := by
        by_contra hall
        push Not at hall
        exact hα (funext hall)
      obtain ⟨t, ht⟩ := hex
      refine (PiTensorProduct.tprod k).map_coord_zero t ?_
      simp [Ne.symm ht]

/-- `cotraceMap` commutes with every Hochschild face map `d_i`. -/
theorem cotrace_comp_faceMap {n : ℕ} (i : Fin (n + 2)) :
    (cotraceMap k A ι n).comp (faceMap k (Matrix ι ι A) i) =
      (faceMap k A i).comp (cotraceMap k A ι (n + 1)) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, cotraceMap_matrixSingleTprod]
  by_cases hi : i.val < n + 1
  · rw [faceMap_matrixSingleTprod_lt k A hi r s a]
    by_cases hcyc : ∀ u : Fin (n + 2), s u = r (cycSucc u)
    · have hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩ := by
        have h := hcyc ⟨i.val, by omega⟩
        have hcs : cycSucc (⟨i.val, by omega⟩ : Fin (n + 2)) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by rw [cycSucc_val_of_lt (by dsimp; omega)])
        rwa [hcs] at h
      rw [ite_eq_left_iff.mpr (fun h => absurd hsr h),
        ite_eq_left_iff.mpr (fun h => absurd hcyc h),
        cotraceMap_matrixSingleTprod, faceMap_tprod]
      have hcyc' : ∀ t : Fin (n + 1),
          (if t.val < i.val then s t.castSucc else s t.succ) =
          (if (cycSucc t).val ≤ i.val then r (cycSucc t).castSucc else r (cycSucc t).succ) := by
        intro t
        by_cases hti : t.val < i.val
        · have hle : (cycSucc t).val ≤ i.val := by
            rw [cycSucc_val_of_lt (by omega)]; omega
          simp only [hti, ↓reduceIte, hle]
          have h := hcyc t.castSucc
          have hcs : cycSucc t.castSucc = (cycSucc t).castSucc := by
            apply Fin.ext
            rw [cycSucc_val_of_lt (by simp only [Fin.val_castSucc]; omega),
              Fin.val_castSucc, Fin.val_castSucc, cycSucc_val_of_lt (by omega)]
          rwa [hcs] at h
        · simp only [hti, ↓reduceIte]
          by_cases htn : t.val < n
          · have hnle : ¬ (cycSucc t).val ≤ i.val := by
              rw [cycSucc_val_of_lt htn]; omega
            simp only [hnle, ↓reduceIte]
            have h := hcyc t.succ
            have hcs : cycSucc t.succ = (cycSucc t).succ := by
              apply Fin.ext
              rw [cycSucc_val_of_lt (by simp only [Fin.val_succ]; omega),
                Fin.val_succ, Fin.val_succ, cycSucc_val_of_lt htn]
            rwa [hcs] at h
          · have htlast : t = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
            subst htlast
            simp only [cycSucc_last, Fin.val_zero, Nat.zero_le, ↓reduceIte]
            have h := hcyc (Fin.last n).succ
            have hcs : cycSucc (Fin.last n).succ = (0 : Fin (n + 1)).castSucc := by
              have hfl : (Fin.last n).succ = Fin.last (n + 1) := rfl
              rw [hfl, cycSucc_last]; rfl
            rwa [hcs] at h
      rw [ite_eq_left_iff.mpr fun h => absurd hcyc' h]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcyc), map_zero]
      by_cases hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩
      · rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), cotraceMap_matrixSingleTprod]
        have hncyc' : ¬ ∀ t : Fin (n + 1),
            (if t.val < i.val then s t.castSucc else s t.succ) =
            (if (cycSucc t).val ≤ i.val then r (cycSucc t).castSucc else r (cycSucc t).succ) := by
          intro h'
          apply hcyc; intro u
          rcases lt_trichotomy u.val i.val with hui | hui | hui
          · have h := h' ⟨u.val, by omega⟩
            have hlt : (⟨u.val, by omega⟩ : Fin (n + 1)).val < i.val := hui
            have hle : (cycSucc (⟨u.val, by omega⟩ : Fin (n + 1))).val ≤ i.val := by
              rw [cycSucc_val_of_lt (by dsimp; omega)]; dsimp; omega
            simp only [hlt, ↓reduceIte, hle] at h
            have hs_eq : s u = s (⟨u.val, by omega⟩ : Fin (n + 1)).castSucc :=
              congrArg s (Fin.ext rfl)
            have hr_eq : r (cycSucc u) =
                r (cycSucc (⟨u.val, by omega⟩ : Fin (n + 1))).castSucc :=
              congrArg r (Fin.ext (by
                rw [cycSucc_val_of_lt (by omega), Fin.val_castSucc,
                  cycSucc_val_of_lt (by dsimp; omega)]))
            rw [hs_eq, hr_eq]; exact h
          · have hcs : cycSucc u = ⟨i.val + 1, by omega⟩ :=
              Fin.ext (by rw [cycSucc_val_of_lt (by omega)]; dsimp; omega)
            have hs_eq : s u = s ⟨i.val, by omega⟩ := congrArg s (Fin.ext hui)
            rw [hcs, hs_eq]; exact hsr
          · have h := h' ⟨u.val - 1, by omega⟩
            have hnl : ¬ (⟨u.val - 1, by omega⟩ : Fin (n + 1)).val < i.val := by dsimp; omega
            simp only [hnl, ↓reduceIte] at h
            by_cases hun : u.val < n + 1
            · have hnle : ¬ (cycSucc (⟨u.val - 1, by omega⟩ : Fin (n + 1))).val ≤ i.val := by
                rw [cycSucc_val_of_lt (by dsimp; omega)]; dsimp; omega
              simp only [hnle, ↓reduceIte] at h
              have hs_eq : s u = s (⟨u.val - 1, by omega⟩ : Fin (n + 1)).succ :=
                congrArg s (Fin.ext (by simp; omega))
              have hr_eq : r (cycSucc u) =
                  r (cycSucc (⟨u.val - 1, by omega⟩ : Fin (n + 1))).succ :=
                congrArg r (Fin.ext (by
                  rw [cycSucc_val_of_lt hun, Fin.val_succ, cycSucc_val_of_lt (by dsimp; omega)]
                  dsimp; omega))
              rw [hs_eq, hr_eq]; exact h
            · have hulast : u = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
              have htlast : (⟨u.val - 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext (by simp [Fin.last]; omega)
              rw [htlast, cycSucc_last] at h
              simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte] at h
              rw [hulast, cycSucc_last]
              have hs_eq : s (Fin.last (n + 1)) = s (Fin.last n).succ := rfl
              have hr_eq : r (0 : Fin (n + 2)) = r (0 : Fin (n + 1)).castSucc := rfl
              rw [hs_eq, hr_eq]; exact h
        rw [ite_eq_right_iff.mpr fun h => absurd h hncyc']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
  · rw [faceMap_matrixSingleTprod_last k A hi r s a]
    by_cases hcyc : ∀ u : Fin (n + 2), s u = r (cycSucc u)
    · have hsr : s (Fin.last (n + 1)) = r 0 := by
        simpa [cycSucc_last] using hcyc (Fin.last (n + 1))
      rw [ite_eq_left_iff.mpr (fun h => absurd hsr h),
        ite_eq_left_iff.mpr (fun h => absurd hcyc h),
        cotraceMap_matrixSingleTprod, faceMap_tprod]
      have hcyc' : ∀ t : Fin (n + 1),
          s t.castSucc =
          (if (cycSucc t).val = 0 then r (Fin.last (n + 1)) else r (cycSucc t).castSucc) := by
        intro t
        by_cases htn : t.val < n
        · have hne0 : (cycSucc t).val ≠ 0 := by rw [cycSucc_val_of_lt htn]; omega
          simp only [hne0, ↓reduceIte]
          have h := hcyc t.castSucc
          have hcs : cycSucc t.castSucc = (cycSucc t).castSucc := by
            apply Fin.ext
            rw [cycSucc_val_of_lt (by simp only [Fin.val_castSucc]; omega),
              Fin.val_castSucc, Fin.val_castSucc, cycSucc_val_of_lt htn]
          rwa [hcs] at h
        · have htlast : t = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          subst htlast
          simp only [cycSucc_last, Fin.val_zero, ↓reduceIte]
          have h := hcyc (Fin.last n).castSucc
          have hcs : cycSucc (Fin.last n).castSucc = Fin.last (n + 1) := by
            apply Fin.ext
            rw [cycSucc_val_of_lt (by simp [Fin.last]), Fin.val_castSucc, Fin.val_last,
              Fin.val_last]
          rwa [hcs] at h
      rw [ite_eq_left_iff.mpr fun h => absurd hcyc' h]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcyc), map_zero]
      by_cases hsr : s (Fin.last (n + 1)) = r 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), cotraceMap_matrixSingleTprod]
        have hncyc' : ¬ ∀ t : Fin (n + 1),
            s t.castSucc =
            (if (cycSucc t).val = 0 then r (Fin.last (n + 1)) else r (cycSucc t).castSucc) := by
          intro h'
          apply hcyc; intro u
          by_cases hun : u.val < n + 1
          · have h := h' ⟨u.val, hun⟩
            by_cases hun' : u.val < n
            · have hne0 : (cycSucc (⟨u.val, hun⟩ : Fin (n + 1))).val ≠ 0 := by
                rw [cycSucc_val_of_lt (by dsimp; exact hun')]; dsimp; omega
              simp only [hne0, ↓reduceIte] at h
              have hs_eq : s u = s (⟨u.val, hun⟩ : Fin (n + 1)).castSucc :=
                congrArg s (Fin.ext rfl)
              have hr_eq : r (cycSucc u) =
                  r (cycSucc (⟨u.val, hun⟩ : Fin (n + 1))).castSucc :=
                congrArg r (Fin.ext (by
                  rw [cycSucc_val_of_lt hun, Fin.val_castSucc,
                    cycSucc_val_of_lt (by dsimp; exact hun')]))
              rw [hs_eq, hr_eq]; exact h
            · have htlast : (⟨u.val, hun⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext (by simp [Fin.last]; omega)
              rw [htlast, cycSucc_last] at h
              simp only [Fin.val_zero, ↓reduceIte] at h
              have hs_eq : s u = s (Fin.last n).castSucc :=
                congrArg s (Fin.ext (by simp [Fin.last]; omega))
              have hr_eq : r (cycSucc u) = r (Fin.last (n + 1)) :=
                congrArg r (Fin.ext (by rw [cycSucc_val_of_lt hun, Fin.val_last]; omega))
              rw [hs_eq, hr_eq]; exact h
          · have hulast : u = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [hulast, cycSucc_last]
            exact hsr
        rw [ite_eq_right_iff.mpr fun h => absurd h hncyc']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]

/-- `cotraceMap` is a chain map commuting with `hochschildBoundary`. -/
theorem cotrace_comp_boundary (n : ℕ) :
    (hochschildBoundary k A n).comp (cotraceMap k A ι (n + 1)) =
      (cotraceMap k A ι n).comp (hochschildBoundary k (Matrix ι ι A) n) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, hochschildBoundary_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := LinearMap.congr_fun (cotrace_comp_faceMap k A i) x
  simpa [LinearMap.comp_apply] using congrArg (fun t => ((-1 : k) ^ i.val) • t) h.symm

/-- Strict one-sided inverse at the chain level: `cotraceMap ∘ cornerIncl = id`. -/
theorem cotrace_comp_cornerIncl (i₀ : ι) (n : ℕ) :
    (cotraceMap k A ι n).comp (cornerIncl k A i₀ n) = LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext; intro v
  simp [cotraceMap_matrixSingleTprod]

/-! ### Section 3: Dennis–Igusa Chain Homotopy (`moritaHomotopy`) -/

/-- Tuple action of the `j`-th Dennis–Igusa homotopy term for index sequence
`α : Fin (j.val + 2) → ι`. -/
def moritaHomotopyFun (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) : Fin (n + 2) → Matrix ι ι A :=
  fun t =>
    if ht0 : t.val = 0 then
      Matrix.single (α 0) i₀ (M 0 (α 0) (α ⟨1, by omega⟩))
    else if htj : t.val ≤ j.val then
      Matrix.single i₀ i₀ (M ⟨t.val, by omega⟩ (α ⟨t.val, by omega⟩) (α ⟨t.val + 1, by omega⟩))
    else if t.val = j.val + 1 then
      Matrix.single i₀ (α (Fin.last (j.val + 1))) 1
    else
      M ⟨t.val - 1, by omega⟩

omit [Fintype ι] in
theorem moritaHomotopyFun_zero (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht : t.val = 0) :
    moritaHomotopyFun A i₀ j α M t =
      Matrix.single (α 0) i₀ (M 0 (α 0) (α ⟨1, by omega⟩)) := by
  simp [moritaHomotopyFun, ht]

omit [Fintype ι] in
theorem moritaHomotopyFun_mid (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht0 : t.val ≠ 0) (htj : t.val ≤ j.val) :
    moritaHomotopyFun A i₀ j α M t =
      Matrix.single i₀ i₀
        (M ⟨t.val, by omega⟩ (α ⟨t.val, by omega⟩) (α ⟨t.val + 1, by omega⟩)) := by
  simp [moritaHomotopyFun, ht0, htj]

omit [Fintype ι] in
theorem moritaHomotopyFun_ins (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht : t.val = j.val + 1) :
    moritaHomotopyFun A i₀ j α M t = Matrix.single i₀ (α (Fin.last (j.val + 1))) 1 := by
  have h2 : ¬ t.val ≤ j.val := by omega
  simp [moritaHomotopyFun, ht]

omit [Fintype ι] in
theorem moritaHomotopyFun_gt (i₀ : ι) {n : ℕ} (j : Fin (n + 1)) (α : Fin (j.val + 2) → ι)
    (M : Fin (n + 1) → Matrix ι ι A) {t : Fin (n + 2)} (ht : j.val + 1 < t.val) :
    moritaHomotopyFun A i₀ j α M t = M ⟨t.val - 1, by omega⟩ := by
  have h1 : t.val ≠ 0 := by omega
  have h2 : ¬ t.val ≤ j.val := by omega
  have h3 : t.val ≠ j.val + 1 := by omega
  simp [moritaHomotopyFun, h1, h2, h3]

/-- The `j`-th Dennis–Igusa presimplicial homotopy operator
`h_j : C_n(M_ι(A)) →ₗ[k] C_{n+1}(M_ι(A))`. -/
def moritaHomotopyTerm (i₀ : ι) (n : ℕ) (j : Fin (n + 1)) :
    HochschildChain k (Matrix ι ι A) n →ₗ[k] HochschildChain k (Matrix ι ι A) (n + 1) :=
  ∑ α : Fin (j.val + 2) → ι,
    liftMkMultilinear (moritaHomotopyFun A i₀ j α) fun m p => by
      by_cases hp0 : p.val = 0
      · refine ⟨0, { toFun := fun X => Matrix.single (α 0) i₀ (X (α 0) (α ⟨1, by omega⟩))
                     map_add' := fun _ _ => by simp [Matrix.single_add]
                     map_smul' := fun _ _ => by simp }, fun z => ?_⟩
        funext t
        by_cases ht0 : t.val = 0
        · have ht_eq : t = 0 := Fin.ext ht0
          have hp_eq : (0 : Fin (n + 1)) = p := Fin.ext hp0.symm
          rw [moritaHomotopyFun_zero A i₀ j α _ ht0, ht_eq, Function.update_self, hp_eq,
            Function.update_self]
          rfl
        · have ht_ne : t ≠ 0 := fun h => ht0 (congrArg Fin.val h)
          by_cases htj : t.val ≤ j.val
          · have hp_ne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne ht_ne,
              moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne hp_ne]
          · by_cases hteq : t.val = j.val + 1
            · rw [moritaHomotopyFun_ins A i₀ j α _ hteq, Function.update_of_ne ht_ne,
                moritaHomotopyFun_ins A i₀ j α _ hteq]
            · have htgt : j.val + 1 < t.val := by omega
              have hp_ne : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne ht_ne,
                moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne hp_ne]
      · by_cases hpj : p.val ≤ j.val
        · refine ⟨⟨p.val, by omega⟩,
            { toFun := fun X => Matrix.single i₀ i₀ (X (α ⟨p.val, by omega⟩)
                (α ⟨p.val + 1, by omega⟩))
              map_add' := fun _ _ => by simp [Matrix.single_add]
              map_smul' := fun _ _ => by simp }, fun z => ?_⟩
          funext t
          by_cases ht0 : t.val = 0
          · have ht_ne : t ≠ ⟨p.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hp_ne : (0 : Fin (n + 1)) ≠ p := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne ht_ne,
              moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne hp_ne]
          · by_cases htj : t.val ≤ j.val
            · rw [moritaHomotopyFun_mid A i₀ j α _ ht0 htj]
              by_cases htp : t = ⟨p.val, by omega⟩
              · have hp_eq : (⟨t.val, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
                  have := congrArg Fin.val htp; dsimp at this ⊢; exact this)
                have htv : t.val = p.val := congrArg Fin.val htp
                rw [hp_eq, Function.update_self]
                simp only [htp, Function.update_self, LinearMap.coe_mk, AddHom.coe_mk]
              · have hp_ne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => htp (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this ⊢; exact this))
                rw [Function.update_of_ne htp, moritaHomotopyFun_mid A i₀ j α _ ht0 htj,
                  Function.update_of_ne hp_ne]
            · by_cases hteq : t.val = j.val + 1
              · have ht_ne : t ≠ ⟨p.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [moritaHomotopyFun_ins A i₀ j α _ hteq, Function.update_of_ne ht_ne,
                  moritaHomotopyFun_ins A i₀ j α _ hteq]
              · have htgt : j.val + 1 < t.val := by omega
                have ht_ne : t ≠ ⟨p.val, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                have hp_ne : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne ht_ne,
                  moritaHomotopyFun_gt A i₀ j α _ htgt, Function.update_of_ne hp_ne]
        · refine ⟨⟨p.val + 1, by omega⟩, LinearMap.id, fun z => ?_⟩
          funext t
          by_cases ht0 : t.val = 0
          · have ht_ne : t ≠ ⟨p.val + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hp_ne : (0 : Fin (n + 1)) ≠ p := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne ht_ne,
              moritaHomotopyFun_zero A i₀ j α _ ht0, Function.update_of_ne hp_ne]
          · by_cases htj : t.val ≤ j.val
            · have ht_ne : t ≠ ⟨p.val + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hp_ne : (⟨t.val, by omega⟩ : Fin (n + 1)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne ht_ne,
                moritaHomotopyFun_mid A i₀ j α _ ht0 htj, Function.update_of_ne hp_ne]
            · by_cases hteq : t.val = j.val + 1
              · have ht_ne : t ≠ ⟨p.val + 1, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [moritaHomotopyFun_ins A i₀ j α _ hteq, Function.update_of_ne ht_ne,
                  moritaHomotopyFun_ins A i₀ j α _ hteq]
              · have htgt : j.val + 1 < t.val := by omega
                rw [moritaHomotopyFun_gt A i₀ j α _ htgt]
                by_cases htp : t = ⟨p.val + 1, by omega⟩
                · have hp_eq : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) = p := Fin.ext (by
                    have := congrArg Fin.val htp; dsimp at this ⊢; omega)
                  rw [hp_eq, htp]; simp
                · have hp_ne : (⟨t.val - 1, by omega⟩ : Fin (n + 1)) ≠ p := fun h =>
                    htp (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
                  rw [Function.update_of_ne htp, moritaHomotopyFun_gt A i₀ j α _ htgt,
                    Function.update_of_ne hp_ne]

@[simp]
theorem moritaHomotopyTerm_tprod (i₀ : ι) {n : ℕ} (j : Fin (n + 1))
    (M : Fin (n + 1) → Matrix ι ι A) :
    moritaHomotopyTerm k A i₀ n j (PiTensorProduct.tprod k M) =
      ∑ α : Fin (j.val + 2) → ι, PiTensorProduct.tprod k (moritaHomotopyFun A i₀ j α M) := by
  simp [moritaHomotopyTerm, LinearMap.sum_apply]

/-- The Dennis–Igusa chain homotopy `h_n = ∑_{j=0}^n (-1)^j • h_{n, j}`. -/
def moritaHomotopy (i₀ : ι) (n : ℕ) :
    HochschildChain k (Matrix ι ι A) n →ₗ[k] HochschildChain k (Matrix ι ι A) (n + 1) :=
  ∑ j : Fin (n + 1), ((-1 : k) ^ j.val) • moritaHomotopyTerm k A i₀ n j

/-- Initial chain-matching condition `s_0 = r_1 ∧ ⋯ ∧ s_{j-1} = r_j`. -/
def chainMatch {n : ℕ} (j : Fin (n + 1)) (r s : Fin (n + 1) → ι) : Prop :=
  ∀ t : Fin j.val, s ⟨t.val, by omega⟩ = r ⟨t.val + 1, by omega⟩

instance instDecidableChainMatch {n : ℕ} (j : Fin (n + 1)) (r s : Fin (n + 1) → ι) :
    Decidable (chainMatch j r s) :=
  Fintype.decidableForallFintype

/-- Explicit evaluation of `moritaHomotopyTerm` on an elementary matrix pure tensor. -/
theorem moritaHomotopyTerm_matrixSingleTprod (i₀ : ι) {n : ℕ} (j : Fin (n + 1))
    (r s : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    moritaHomotopyTerm k A i₀ n j (matrixSingleTprod k A r s a) =
      if chainMatch j r s then
        matrixSingleTprod k A
          (fun t => if t.val = 0 then r 0 else if t.val ≤ j.val + 1 then i₀
            else r ⟨t.val - 1, by omega⟩)
          (fun t => if t.val ≤ j.val then i₀ else if t.val = j.val + 1 then s j
            else s ⟨t.val - 1, by omega⟩)
          (fun t => if ht : t.val ≤ j.val then a ⟨t.val, by omega⟩
            else if t.val = j.val + 1 then 1 else a ⟨t.val - 1, by omega⟩)
      else 0 := by
  rw [matrixSingleTprod, moritaHomotopyTerm_tprod]
  let M : Fin (n + 1) → Matrix ι ι A := fun t => Matrix.single (r t) (s t) (a t)
  by_cases hcm : chainMatch j r s
  · simp only [hcm, ↓reduceIte, matrixSingleTprod]
    let α₀ : Fin (j.val + 2) → ι := fun u =>
      if hu : u.val ≤ j.val then r ⟨u.val, by omega⟩ else s j
    rw [Finset.sum_eq_single α₀]
    · exact congrArg (PiTensorProduct.tprod k) (funext fun t => by
        by_cases ht0 : t.val = 0
        · have hα0 : α₀ 0 = r 0 := by simp [α₀]
          have hα1 : α₀ ⟨1, by omega⟩ = s 0 := by
            by_cases hj0 : j.val = 0
            · have hj_eq : j = 0 := Fin.ext hj0
              simp [α₀, hj_eq]
            · have hle : (1 : ℕ) ≤ j.val := by omega
              have h1 := hcm ⟨0, by omega⟩
              simpa [α₀, hle] using h1.symm
          rw [moritaHomotopyFun_zero A i₀ j α₀ M ht0]
          simp only [ht0, ↓reduceIte, M, hα0, hα1, Matrix.single_apply_same]
          rfl
        · by_cases htj : t.val ≤ j.val
          · have hle1 : t.val ≤ j.val + 1 := by omega
            have hαt : α₀ ⟨t.val, by omega⟩ = r ⟨t.val, by omega⟩ := by simp [α₀, htj]
            have hαt1 : α₀ ⟨t.val + 1, by omega⟩ = s ⟨t.val, by omega⟩ := by
              by_cases htj' : t.val + 1 ≤ j.val
              · have h1 := hcm ⟨t.val, by omega⟩
                simpa [α₀, htj'] using h1.symm
              · have ht_eq : (⟨t.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
                simp [α₀, htj', ht_eq]
            rw [moritaHomotopyFun_mid A i₀ j α₀ M ht0 htj]
            simp only [ht0, ↓reduceIte, dite_true, hle1, htj, M, hαt, hαt1,
              Matrix.single_apply_same]
          · by_cases hteq : t.val = j.val + 1
            · have hαlast : α₀ (Fin.last (j.val + 1)) = s j := by simp [α₀, Fin.last]
              rw [moritaHomotopyFun_ins A i₀ j α₀ M hteq]
              simp [hteq, hαlast]
            · have htgt : j.val + 1 < t.val := by omega
              have hnle1 : ¬ t.val ≤ j.val + 1 := by omega
              rw [moritaHomotopyFun_gt A i₀ j α₀ M htgt]
              simp [ht0, hnle1, htj, hteq, M])
    · intro α _ hne
      have hex : ∃ u : Fin (j.val + 2), α u ≠ α₀ u := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨u, hu⟩ := hex
      by_cases huj : u.val ≤ j.val
      · have hne_r : α u ≠ r ⟨u.val, by omega⟩ := by simpa [α₀, huj] using hu
        refine (PiTensorProduct.tprod k).map_coord_zero ⟨u.val, by omega⟩ ?_
        by_cases hu0 : u.val = 0
        · rw [moritaHomotopyFun_zero A i₀ j α M hu0]
          have hα0 : α 0 = α u := congrArg α (Fin.ext hu0.symm)
          have hr0 : r 0 = r ⟨u.val, by omega⟩ := congrArg r (Fin.ext hu0.symm)
          have hne0 : r 0 ≠ α 0 := by rw [hα0, hr0]; exact hne_r.symm
          simp [M, hne0]
        · rw [moritaHomotopyFun_mid A i₀ j α M hu0 huj]
          have hne' : r ⟨u.val, by omega⟩ ≠ α ⟨u.val, by omega⟩ := fun h => hne_r h.symm
          simp [M, hne']
      · have hu_last : u = Fin.last (j.val + 1) := Fin.ext (by simp [Fin.last]; omega)
        have hne_s : α (Fin.last (j.val + 1)) ≠ s j := by
          simpa [α₀, hu_last, Fin.last] using hu
        refine (PiTensorProduct.tprod k).map_coord_zero ⟨j.val, by omega⟩ ?_
        by_cases hj0 : j.val = 0
        · rw [moritaHomotopyFun_zero A i₀ j α M hj0]
          have hα1 : α 1 = α (Fin.last (j.val + 1)) :=
            congrArg α (Fin.ext (by simp [Fin.last, hj0]))
          have hs0 : s 0 = s j := congrArg s (Fin.ext hj0.symm)
          have hne' : s 0 ≠ α 1 := by rw [hα1, hs0]; exact hne_s.symm
          have h1eq : (⟨1, by omega⟩ : Fin (j.val + 2)) = 1 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < j.val + 2)])
          rw [h1eq]
          simp [M, hne']
        · rw [moritaHomotopyFun_mid A i₀ j α M hj0 le_rfl]
          have hne' : s ⟨j.val, by omega⟩ ≠ α ⟨j.val + 1, by omega⟩ := by
            intro h; apply hne_s
            have h1 : α ⟨j.val + 1, by omega⟩ = α (Fin.last (j.val + 1)) :=
              congrArg α (Fin.ext (by simp [Fin.last]))
            rw [← h1, ← h]
          simp [M, hne']
    · intro h; exact absurd (Finset.mem_univ α₀) h
  · simp only [hcm, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ => ?_
    unfold chainMatch at hcm
    push Not at hcm
    obtain ⟨u, hu⟩ := hcm
    by_cases hαs : α ⟨u.val + 1, by omega⟩ = s ⟨u.val, by omega⟩
    · have hne : r ⟨u.val + 1, by omega⟩ ≠ α ⟨u.val + 1, by omega⟩ :=
        fun h => hu (hαs.symm.trans h.symm)
      refine (PiTensorProduct.tprod k).map_coord_zero ⟨u.val + 1, by omega⟩ ?_
      rw [moritaHomotopyFun_mid A i₀ j α M (by dsimp; omega) (by dsimp; omega)]
      simp [M, hne]
    · refine (PiTensorProduct.tprod k).map_coord_zero ⟨u.val, by omega⟩ ?_
      by_cases hu0 : u.val = 0
      · rw [moritaHomotopyFun_zero A i₀ j α M hu0]
        have h1eq : (⟨1, by omega⟩ : Fin (j.val + 2)) = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < j.val + 2)])
        have h1 : α 1 = α ⟨u.val + 1, by omega⟩ :=
          congrArg α (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < j.val + 2), hu0]))
        have h2 : s 0 = s ⟨u.val, by omega⟩ := congrArg s (Fin.ext hu0.symm)
        have hne : s 0 ≠ α 1 := by rw [h1, h2]; exact Ne.symm hαs
        rw [h1eq]
        simp [M, hne]
      · rw [moritaHomotopyFun_mid A i₀ j α M hu0 (by dsimp; omega)]
        simp [M, Ne.symm hαs]

/-- Simplicial homotopy endpoint 1: `d_0 ∘ h_0 = id`. -/
theorem face_zero_comp_moritaHomotopyTerm_zero (i₀ : ι) (n : ℕ) :
    (faceMap k (Matrix ι ι A) 0).comp (moritaHomotopyTerm k A i₀ n 0) = LinearMap.id := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, moritaHomotopyTerm_matrixSingleTprod]
  have hcm : chainMatch (0 : Fin (n + 1)) r s := fun t => Fin.elim0 t
  simp only [hcm, ↓reduceIte]
  have h0lt : (0 : Fin (n + 2)).val < n + 1 := by simp only [Fin.val_zero]; omega
  rw [faceMap_matrixSingleTprod_lt k A h0lt, ite_eq_left_iff.mpr (by simp)]
  refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · by_cases ht0 : t.val = 0
    · simp only [Fin.val_zero, ht0, le_refl, ↓reduceIte, Fin.val_castSucc]
      exact congrArg r (Fin.ext ht0.symm)
    · simp [ht0]
  · by_cases ht0 : t.val = 0
    · simp only [Fin.val_zero, ht0, lt_irrefl, ↓reduceIte, Fin.val_succ, zero_add]
      exact congrArg s (Fin.ext ht0.symm)
    · simp [ht0]
  · by_cases ht0 : t.val = 0
    · rw [faceFun_lt_of_eq A h0lt _ (by simp [ht0])]
      have h1 : (0 : ℕ) ≤ 0 := le_rfl
      have h2 : ¬ ((0 : ℕ) + 1 ≤ 0) := Nat.not_succ_le_zero 0
      simp only [Fin.val_zero, h1, h2, dite_false, ↓reduceIte, mul_one]
      exact congrArg a (Fin.ext ht0.symm)
    · rw [faceFun_lt_of_gt A h0lt _ (by simp only [Fin.val_zero]; omega)]
      have h1 : ¬ (t.val + 1 ≤ 0) := by omega
      have h2 : t.val + 1 ≠ 1 := by omega
      simp only [Fin.val_succ, Fin.val_zero, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact congrArg a (Fin.ext (by simp))

/-- Simplicial homotopy endpoint 2: `d_{n+1} ∘ h_n = cornerIncl i₀ ∘ cotraceMap`. -/
theorem face_last_comp_moritaHomotopyTerm_last (i₀ : ι) (n : ℕ) :
    (faceMap k (Matrix ι ι A) (Fin.last (n + 1))).comp
      (moritaHomotopyTerm k A i₀ n (Fin.last n)) =
    (cornerIncl k A i₀ n).comp (cotraceMap k A ι n) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod,
    cotraceMap_matrixSingleTprod]
  have hlast : ¬ (Fin.last (n + 1) : Fin (n + 2)).val < n + 1 := by simp [Fin.last]
  by_cases hcyc : ∀ t : Fin (n + 1), s t = r (cycSucc t)
  · have hcm : chainMatch (Fin.last n) r s := by
      intro t
      have htlt : t.val < n := t.isLt
      have h := hcyc ⟨t.val, by omega⟩
      have hcs : cycSucc (⟨t.val, by omega⟩ : Fin (n + 1)) = ⟨t.val + 1, by omega⟩ :=
        Fin.ext (by rw [cycSucc_val_of_lt (by dsimp; exact htlt)])
      rwa [hcs] at h
    have hs0 : s (Fin.last n) = r 0 := by simpa [cycSucc_last] using hcyc (Fin.last n)
    rw [ite_eq_left_iff.mpr (fun h => absurd hcm h),
      ite_eq_left_iff.mpr (fun h => absurd hcyc h), cornerIncl_tprod,
      faceMap_matrixSingleTprod_last k A hlast]
    have hcond : (if (Fin.last (n + 1)).val ≤ (Fin.last n).val then i₀
        else if (Fin.last (n + 1)).val = (Fin.last n).val + 1 then s (Fin.last n)
        else s ⟨(Fin.last (n + 1)).val - 1, by omega⟩) =
        (if (0 : Fin (n + 2)).val = 0 then r 0
        else if (0 : Fin (n + 2)).val ≤ (Fin.last n).val + 1 then i₀
        else r ⟨(0 : Fin (n + 2)).val - 1, by omega⟩) := by
      simp only [Fin.val_last, Fin.val_zero, Nat.not_succ_le_self, ↓reduceIte]
      exact hs0
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · by_cases ht0 : t.val = 0
      · simp [ht0, Fin.val_last]
      · simp [ht0, Fin.val_last]
    · simp only [Fin.val_castSucc, Fin.val_last, show t.val ≤ n by omega, ↓reduceIte]
    · by_cases ht0 : t.val = 0
      · rw [faceFun_last_zero A hlast _ ht0]
        simp only [Fin.val_last, Fin.val_zero, Nat.not_succ_le_self,
          dite_false, ↓reduceIte, Nat.zero_le, one_mul]
        exact congrArg a (Fin.ext ht0.symm)
      · rw [faceFun_last_pos A hlast _ ht0]
        have hle : t.castSucc.val ≤ (Fin.last n).val := by simp [Fin.val_last]; omega
        simp only [hle, dite_true]
        rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcyc), map_zero]
    by_cases hcm : chainMatch (Fin.last n) r s
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcm h),
        faceMap_matrixSingleTprod_last k A hlast]
      have hne : s (Fin.last n) ≠ r 0 := by
        intro hs0
        apply hcyc; intro t
        by_cases htn : t.val < n
        · have h := hcm ⟨t.val, by simp [Fin.val_last]; omega⟩
          have hcs : cycSucc t = ⟨t.val + 1, by omega⟩ :=
            Fin.ext (by rw [cycSucc_val_of_lt htn])
          rwa [hcs]
        · have htlast : t = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
          rw [htlast, cycSucc_last]
          exact hs0
      have hcond : ¬ ((if (Fin.last (n + 1)).val ≤ (Fin.last n).val then i₀
          else if (Fin.last (n + 1)).val = (Fin.last n).val + 1 then s (Fin.last n)
          else s ⟨(Fin.last (n + 1)).val - 1, by omega⟩) =
          (if (0 : Fin (n + 2)).val = 0 then r 0
          else if (0 : Fin (n + 2)).val ≤ (Fin.last n).val + 1 then i₀
          else r ⟨(0 : Fin (n + 2)).val - 1, by omega⟩)) := by
        simp only [Fin.val_last, Fin.val_zero, Nat.not_succ_le_self, ↓reduceIte]
        exact hne
      rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]

/-- Simplicial homotopy identity (H1): `d_i ∘ h_j = h_{j-1} ∘ d_i` for `i < j`. -/
theorem face_comp_moritaHomotopyTerm_lt (i₀ : ι) (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2))
    (hij : i.val < j.val) :
    (faceMap k (Matrix ι ι A) i).comp (moritaHomotopyTerm k A i₀ (m + 1) j) =
      (moritaHomotopyTerm k A i₀ m ⟨j.val - 1, by omega⟩).comp
        (faceMap k (Matrix ι ι A) ⟨i.val, by omega⟩) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  have hi1 : i.val < m + 2 := by omega
  have hi2 : (⟨i.val, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod,
    faceMap_matrixSingleTprod_lt k A hi2]
  by_cases hcm : chainMatch j r s
  · have hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩ := hcm ⟨i.val, hij⟩
    have hcm' : chainMatch (⟨j.val - 1, by omega⟩ : Fin (m + 1))
        (fun t : Fin (m + 1) => if t.val ≤ i.val then r t.castSucc else r t.succ)
        (fun t : Fin (m + 1) => if t.val < i.val then s t.castSucc else s t.succ) := by
      intro t
      have htlt : t.val < j.val - 1 := t.isLt
      rcases lt_trichotomy t.val i.val with hti | hti | hti
      · have hle : t.val + 1 ≤ i.val := by omega
        simp only [hti, ↓reduceIte, hle]
        exact hcm ⟨t.val, by omega⟩
      · have hnl : ¬ t.val < i.val := by omega
        have hnle : ¬ t.val + 1 ≤ i.val := by omega
        simp only [hnl, ↓reduceIte, hnle]
        exact hcm ⟨t.val + 1, by omega⟩
      · have hnl : ¬ t.val < i.val := by omega
        have hnle : ¬ t.val + 1 ≤ i.val := by omega
        simp only [hnl, ↓reduceIte, hnle]
        exact hcm ⟨t.val + 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcm h),
      ite_eq_left_iff.mpr (fun h => absurd hsr h),
      moritaHomotopyTerm_matrixSingleTprod,
      ite_eq_left_iff.mpr (fun h => absurd hcm' h),
      faceMap_matrixSingleTprod_lt k A hi1]
    have hcond : (if i.val ≤ j.val then i₀ else if i.val = j.val + 1 then s j
        else s ⟨i.val - 1, by omega⟩) =
        (if i.val + 1 = 0 then r 0 else if i.val + 1 ≤ j.val + 1 then i₀
        else r ⟨i.val + 1 - 1, by omega⟩) := by
      have h1 : i.val ≤ j.val := by omega
      have h3 : i.val + 1 ≤ j.val + 1 := by omega
      simp [h1, h3]
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · by_cases ht0 : t.val = 0
      · simp [ht0]
      · by_cases htj : t.val ≤ j.val
        · by_cases hti : t.val ≤ i.val
          · simp [ht0, hti, show t.val ≤ j.val + 1 by omega, show t.val ≤ j.val - 1 + 1 by omega]
          · simp [ht0, hti, show t.val + 1 ≤ j.val + 1 by omega,
              show t.val ≤ j.val - 1 + 1 by omega]
        · have hti : ¬ t.val ≤ i.val := by omega
          have h1 : ¬ t.val + 1 ≤ j.val + 1 := by omega
          have h2 : ¬ t.val ≤ j.val - 1 + 1 := by omega
          have h3 : ¬ t.val - 1 ≤ i.val := by omega
          simp only [ht0, hti, h1, h2, h3, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte]
          exact congrArg r (Fin.ext (by simp; omega))
    · by_cases htj : t.val ≤ j.val - 1
      · by_cases hti : t.val < i.val
        · simp [hti, htj, show t.val ≤ j.val by omega]
        · simp [hti, htj, show t.val + 1 ≤ j.val by omega]
      · by_cases hteq : t.val = j.val
        · have h1 : ¬ t.val < i.val := by omega
          have h3 : t.val + 1 = j.val + 1 := by omega
          have h5 : t.val = j.val - 1 + 1 := by omega
          have h6 : ¬ j.val - 1 < i.val := by omega
          simp only [Fin.val_succ, h1, h3, htj, ↓reduceIte]
          rw [ite_eq_left_iff.mpr (fun h => absurd h5 h),
            ite_eq_right_iff.mpr (fun h => absurd h h6),
            ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_succ_le_self j.val))]
          exact congrArg s (Fin.ext (by simp only [Fin.val_succ]; omega))
        · simp only [Fin.val_succ, show ¬ t.val < i.val by omega,
            show ¬ t.val + 1 ≤ j.val by omega, show t.val + 1 ≠ j.val + 1 by omega,
            show ¬ t.val ≤ j.val - 1 by omega, show t.val ≠ j.val - 1 + 1 by omega,
            show ¬ t.val - 1 < i.val by omega, ↓reduceIte]
          exact congrArg s (Fin.ext (by dsimp; omega))
    · rcases lt_trichotomy t.val i.val with hti | hti | hti
      · rw [faceFun_lt_of_lt A hi1 _ hti]
        have h1 : t.val ≤ j.val := by omega
        have h2 : t.val ≤ j.val - 1 := by omega
        simp only [Fin.val_castSucc, h1, h2, dite_true]
        rw [faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
        exact congrArg a (Fin.ext (by simp))
      · rw [faceFun_lt_of_eq A hi1 _ hti]
        have h1 : i.val ≤ j.val := by omega
        have h2 : i.val + 1 ≤ j.val := by omega
        have h3 : t.val ≤ j.val - 1 := by omega
        simp only [h1, h2, h3, dite_true]
        rw [faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
      · rw [faceFun_lt_of_gt A hi1 _ hti]
        by_cases htj : t.val ≤ j.val - 1
        · have h1 : t.val + 1 ≤ j.val := by omega
          simp only [Fin.val_succ, h1, htj, dite_true]
          rw [faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
          exact congrArg a (Fin.ext (by simp))
        · by_cases hteq : t.val = j.val
          · have h1 : ¬ t.val + 1 ≤ j.val := by omega
            have h2 : t.val + 1 = j.val + 1 := by omega
            have h4 : t.val = j.val - 1 + 1 := by omega
            simp only [Fin.val_succ, h1, htj, dite_false]
            rw [ite_eq_left_iff.mpr (fun h => absurd h2 h),
              ite_eq_left_iff.mpr (fun h => absurd h4 h)]
          · have h1 : ¬ t.val + 1 ≤ j.val := by omega
            have h2 : t.val + 1 ≠ j.val + 1 := by omega
            have h3 : t.val ≠ j.val - 1 + 1 := by omega
            simp only [Fin.val_succ, h1, h2, htj, h3, dite_false, ↓reduceIte]
            rw [faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
            exact congrArg a (Fin.ext (by simp; omega))
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]
    by_cases hsr : s ⟨i.val, by omega⟩ = r ⟨i.val + 1, by omega⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), moritaHomotopyTerm_matrixSingleTprod]
      have hncm' : ¬ chainMatch (⟨j.val - 1, by omega⟩ : Fin (m + 1))
          (fun t : Fin (m + 1) => if t.val ≤ i.val then r t.castSucc else r t.succ)
          (fun t : Fin (m + 1) => if t.val < i.val then s t.castSucc else s t.succ) := by
        intro hcm'
        apply hcm; intro u
        have hult : u.val < j.val := u.isLt
        rcases lt_trichotomy u.val i.val with hui | hui | hui
        · have h := hcm' ⟨u.val, by dsimp; omega⟩
          have hle : u.val + 1 ≤ i.val := by omega
          simp only [hui, ↓reduceIte, hle] at h
          exact h
        · have hu1 : (⟨u.val, by omega⟩ : Fin (m + 2)) = ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hu2 : (⟨u.val + 1, by omega⟩ : Fin (m + 2)) = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hu1, hu2]; exact hsr
        · have h := hcm' ⟨u.val - 1, by dsimp; omega⟩
          have hnl : ¬ u.val - 1 < i.val := by omega
          have hnle : ¬ u.val - 1 + 1 ≤ i.val := by omega
          simp only [hnl, ↓reduceIte, hnle] at h
          convert h using 1
          · exact congrArg s (Fin.ext (by simp; omega))
          · exact congrArg r (Fin.ext (by simp; omega))
      rw [ite_eq_right_iff.mpr fun h => absurd h hncm']
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]

/-- Simplicial homotopy identity (H2): `d_i ∘ h_j = h_j ∘ d_{i-1}` for `j + 1 < i`. -/
theorem face_comp_moritaHomotopyTerm_gt (i₀ : ι) (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2))
    (hji : j.val + 1 < i.val) :
    (faceMap k (Matrix ι ι A) i).comp (moritaHomotopyTerm k A i₀ (m + 1) j) =
      (moritaHomotopyTerm k A i₀ m ⟨j.val, by omega⟩).comp
        (faceMap k (Matrix ι ι A) ⟨i.val - 1, by omega⟩) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod]
  by_cases hi1 : i.val < m + 2
  · have hi2 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
    rw [faceMap_matrixSingleTprod_lt k A hi2]
    have hcm_iff : chainMatch j r s ↔
        chainMatch (⟨j.val, by omega⟩ : Fin (m + 1))
          (fun t : Fin (m + 1) => if t.val ≤ i.val - 1 then r t.castSucc else r t.succ)
          (fun t : Fin (m + 1) => if t.val < i.val - 1 then s t.castSucc else s t.succ) := by
      constructor
      · intro hcm t
        have htlt : t.val < j.val := t.isLt
        have h1 : t.val < i.val - 1 := by omega
        have h2 : t.val + 1 ≤ i.val - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hcm ⟨t.val, htlt⟩
      · intro hcm' t
        have htlt : t.val < j.val := t.isLt
        have h := hcm' ⟨t.val, htlt⟩
        have h1 : t.val < i.val - 1 := by omega
        have h2 : t.val + 1 ≤ i.val - 1 := by omega
        simp only [h1, h2, ↓reduceIte] at h
        exact h
    by_cases hcm : chainMatch j r s
    · have hcm' := hcm_iff.mp hcm
      rw [ite_eq_left_iff.mpr (fun h => absurd hcm h), faceMap_matrixSingleTprod_lt k A hi1]
      have hnlj : ¬ i.val ≤ j.val := by omega
      have hnej : i.val ≠ j.val + 1 := by omega
      have hni0 : i.val + 1 ≠ 0 := by omega
      have hnlj1 : ¬ i.val + 1 ≤ j.val + 1 := by omega
      simp only [hnlj, hnej, hni0, hnlj1, ↓reduceIte]
      by_cases hsr : s ⟨i.val - 1, by omega⟩ = r ⟨i.val - 1 + 1, by omega⟩
      · have hsr' : s ⟨i.val - 1, by omega⟩ = r ⟨i.val + 1 - 1, by omega⟩ := by
          convert hsr using 2; exact Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr' h),
          ite_eq_left_iff.mpr (fun h => absurd hsr h),
          moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_left_iff.mpr (fun h => absurd hcm' h)]
        refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
        · by_cases ht0 : t.val = 0
          · simp [ht0]
          · by_cases htj : t.val ≤ j.val + 1
            · simp [ht0, htj, show t.val ≤ i.val by omega]
            · by_cases hti : t.val ≤ i.val
              · simp [ht0, htj, hti, show t.val - 1 ≤ i.val - 1 by omega]
              · have h1 : ¬ t.val - 1 ≤ i.val - 1 := by omega
                have h2 : ¬ t.val + 1 ≤ j.val + 1 := by omega
                simp only [ht0, htj, hti, h1, h2, Fin.val_succ, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false, ↓reduceIte]
                exact congrArg r (Fin.ext (by simp; omega))
        · by_cases htj : t.val ≤ j.val
          · simp [htj, show t.val < i.val by omega]
          · by_cases hteq : t.val = j.val + 1
            · simp [hteq, hji, show j.val < i.val - 1 by omega]
            · by_cases hti : t.val < i.val
              · simp [htj, hteq, hti, show t.val - 1 < i.val - 1 by omega]
              · have h1 : ¬ t.val - 1 < i.val - 1 := by omega
                have h2 : ¬ t.val + 1 ≤ j.val := by omega
                have h3 : t.val + 1 ≠ j.val + 1 := by omega
                simp only [htj, hteq, hti, h1, h2, h3, Fin.val_succ, ↓reduceIte]
                exact congrArg s (Fin.ext (by dsimp; omega))
        · by_cases htj : t.val ≤ j.val
          · rw [faceFun_lt_of_lt A hi1 _ (by omega)]
            simp only [Fin.val_castSucc, htj, dite_true]
            rw [faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
            exact congrArg a (Fin.ext (by simp))
          · by_cases hteq : t.val = j.val + 1
            · rw [faceFun_lt_of_lt A hi1 _ (by omega)]
              simp [Fin.val_castSucc, hteq]
            · rcases lt_trichotomy t.val i.val with hti | hti | hti
              · rw [faceFun_lt_of_lt A hi1 _ hti]
                simp only [Fin.val_castSucc, htj, hteq, dite_false, ↓reduceIte]
                rw [faceFun_lt_of_lt A hi2 _ (by dsimp; omega)]
                exact congrArg a (Fin.ext (by simp))
              · rw [faceFun_lt_of_eq A hi1 _ hti]
                simp only [htj, hteq, hnlj, hnej, dite_false, ↓reduceIte,
                  show ¬ i.val + 1 ≤ j.val by omega, show i.val + 1 ≠ j.val + 1 by omega]
                rw [faceFun_lt_of_eq A hi2 _ (by dsimp; omega)]
                exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by dsimp)))
                  (congrArg a (Fin.ext (by dsimp; omega)))
              · rw [faceFun_lt_of_gt A hi1 _ hti]
                simp only [Fin.val_succ, htj, hteq, dite_false, ↓reduceIte,
                  show ¬ t.val + 1 ≤ j.val by omega, show t.val + 1 ≠ j.val + 1 by omega]
                rw [faceFun_lt_of_gt A hi2 _ (by dsimp; omega)]
                exact congrArg a (Fin.ext (by simp; omega))
      · have hsr' : s ⟨i.val - 1, by omega⟩ ≠ r ⟨i.val + 1 - 1, by omega⟩ := by
          intro h; apply hsr; convert h using 2; exact Fin.ext (by dsimp; omega)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hsr'),
          ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]
      by_cases hsr : s ⟨i.val - 1, by omega⟩ = r ⟨i.val - 1 + 1, by omega⟩
      · have hncm' : ¬ chainMatch (⟨j.val, by omega⟩ : Fin (m + 1)) _ _ :=
          fun h => hcm (hcm_iff.mpr h)
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_right_iff.mpr fun h => absurd h hncm']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
  · -- Last face map case: i = m + 2, i - 1 = m + 1
    have hi2 : ¬ (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val < m + 1 := by dsimp; omega
    rw [faceMap_matrixSingleTprod_last k A hi2]
    have hcm_iff : chainMatch j r s ↔
        chainMatch (⟨j.val, by omega⟩ : Fin (m + 1))
          (fun t : Fin (m + 1) => if t.val = 0 then r (Fin.last (m + 1)) else r t.castSucc)
          (fun t : Fin (m + 1) => s t.castSucc) := by
      constructor
      · intro hcm t
        have htlt : t.val < j.val := t.isLt
        have hne0 : t.val + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        exact hcm ⟨t.val, htlt⟩
      · intro hcm' t
        have htlt : t.val < j.val := t.isLt
        have h := hcm' ⟨t.val, htlt⟩
        have hne0 : t.val + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at h
        exact h
    by_cases hcm : chainMatch j r s
    · have hcm' := hcm_iff.mp hcm
      rw [ite_eq_left_iff.mpr (fun h => absurd hcm h), faceMap_matrixSingleTprod_last k A hi1]
      have hnlj : ¬ (Fin.last (m + 2)).val ≤ j.val := by simp [Fin.val_last]
      have hnej : (Fin.last (m + 2)).val ≠ j.val + 1 := by simp [Fin.val_last]; omega
      simp only [hnlj, hnej, Fin.val_zero, ↓reduceIte]
      by_cases hsr : s (Fin.last (m + 1)) = r 0
      · have hsr' : s ⟨(Fin.last (m + 2)).val - 1, by omega⟩ = r 0 := by
          convert hsr using 2; exact Fin.ext (by simp [Fin.val_last])
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr' h),
          ite_eq_left_iff.mpr (fun h => absurd hsr h),
          moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_left_iff.mpr (fun h => absurd hcm' h)]
        refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
        · by_cases ht0 : t.val = 0
          · have h1 : ¬ m + 1 ≤ j.val := by omega
            simp only [ht0, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              add_le_add_iff_right, h1, ↓reduceIte]
            exact congrArg r (Fin.ext (by simp [Fin.val_last]))
          · by_cases htj : t.val ≤ j.val + 1
            · simp [ht0, htj]
            · simp [ht0, htj, show t.val - 1 ≠ 0 by omega]
        · by_cases htj : t.val ≤ j.val
          · simp [htj]
          · by_cases hteq : t.val = j.val + 1
            · simp [hteq]
            · simp [htj, hteq]
        · by_cases ht0 : t.val = 0
          · rw [faceFun_last_zero A hi1 _ ht0]
            simp only [ht0, Nat.zero_le, dite_true, dite_false, ↓reduceIte, hnlj, hnej,
              Fin.val_zero]
            rw [faceFun_last_zero A hi2 _ (by dsimp)]
            exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp [Fin.val_last]))) rfl
          · rw [faceFun_last_pos A hi1 _ ht0]
            by_cases htj : t.val ≤ j.val
            · simp only [Fin.val_castSucc, htj, dite_true]
              rw [faceFun_last_pos A hi2 _ (by dsimp; exact ht0)]
              exact congrArg a (Fin.ext (by simp))
            · by_cases hteq : t.val = j.val + 1
              · simp [Fin.val_castSucc, hteq]
              · simp only [Fin.val_castSucc, htj, hteq, dite_false, ↓reduceIte]
                rw [faceFun_last_pos A hi2 _ (by dsimp; omega)]
                exact congrArg a (Fin.ext (by simp))
      · have hsr' : s ⟨(Fin.last (m + 2)).val - 1, by omega⟩ ≠ r 0 := by
          intro h; apply hsr; convert h using 2; exact Fin.ext (by simp [Fin.last])
        rw [ite_eq_right_iff.mpr (fun h => absurd h hsr'),
          ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcm), map_zero]
      by_cases hsr : s (Fin.last (m + 1)) = r 0
      · have hncm' : ¬ chainMatch (⟨j.val, by omega⟩ : Fin (m + 1)) _ _ :=
          fun h => hcm (hcm_iff.mpr h)
        rw [ite_eq_left_iff.mpr (fun h => absurd hsr h), moritaHomotopyTerm_matrixSingleTprod,
          ite_eq_right_iff.mpr fun h => absurd h hncm']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsr), map_zero]

/-- Simplicial homotopy identity (H3): `d_{j+1} ∘ h_j = d_{j+1} ∘ h_{j+1}` for `j < n`. -/
theorem face_comp_moritaHomotopyTerm_diag (i₀ : ι) (n : ℕ) (j : Fin n) :
    (faceMap k (Matrix ι ι A) j.castSucc.succ).comp (moritaHomotopyTerm k A i₀ n j.castSucc) =
      (faceMap k (Matrix ι ι A) j.castSucc.succ).comp (moritaHomotopyTerm k A i₀ n j.succ) := by
  apply matrix_piTensorProduct_ext k A
  intro r s a
  have hi : j.castSucc.succ.val < n + 1 := by simp
  simp only [LinearMap.comp_apply, moritaHomotopyTerm_matrixSingleTprod]
  have hcm_succ_iff : chainMatch j.succ r s ↔
      chainMatch j.castSucc r s ∧ s j.castSucc = r j.succ := by
    constructor
    · intro h
      refine ⟨fun t => h ⟨t.val, by simp; omega⟩, ?_⟩
      have h1 := h ⟨j.val, by simp⟩
      exact h1
    · rintro ⟨h1, h2⟩ t
      have htlt : t.val < j.val + 1 := t.isLt
      by_cases htj : t.val < j.val
      · exact h1 ⟨t.val, htj⟩
      · have ht_eq : t.val = j.val := by omega
        convert h2 using 1
        · exact congrArg s (Fin.ext (by simp [ht_eq]))
        · exact congrArg r (Fin.ext (by simp [ht_eq]))
  by_cases hcm : chainMatch j.castSucc r s
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcm h), faceMap_matrixSingleTprod_lt k A hi]
    have hnl : ¬ (j.val + 1 ≤ j.val) := by omega
    have hne0 : j.val + 1 + 1 ≠ 0 := by omega
    have hnl1 : ¬ (j.val + 1 + 1 ≤ j.val + 1) := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, hnl, hne0, hnl1, ↓reduceIte]
    by_cases hsr : s j.castSucc = r j.succ
    · have hcm_succ : chainMatch j.succ r s := hcm_succ_iff.mpr ⟨hcm, hsr⟩
      have hsr' : s j.castSucc = r ⟨j.val + 1 + 1 - 1, by omega⟩ := by
        convert hsr using 2; exact Fin.ext (by simp)
      rw [ite_eq_left_iff.mpr (fun h => absurd hsr' h),
        ite_eq_left_iff.mpr (fun h => absurd hcm_succ h),
        faceMap_matrixSingleTprod_lt k A hi]
      have h1 : j.val + 1 ≤ j.val + 1 := le_rfl
      have h2 : j.val + 1 + 1 ≤ j.val + 1 + 1 := le_rfl
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, hne0, ↓reduceIte]
      refine matrixSingleTprod_congr k A (fun t => ?_) (fun t => ?_) (fun t => ?_)
      · by_cases ht0 : t.val = 0
        · simp [ht0]
        · by_cases htj : t.val ≤ j.val + 1
          · simp [ht0, htj, show t.val ≤ j.val + 1 + 1 by omega]
          · simp [ht0, htj, show ¬ t.val + 1 ≤ j.val + 1 by omega,
              show ¬ t.val + 1 ≤ j.val + 1 + 1 by omega]
      · rcases lt_trichotomy t.val (j.val + 1) with htj | htj | htj
        · simp [htj, show t.val ≤ j.val by omega, show t.val ≤ j.val + 1 by omega]
        · have h1 : ¬ j.val + 1 + 1 ≤ j.val := by omega
          have h2 : j.val + 1 + 1 ≠ j.val + 1 := by omega
          simp only [htj, lt_irrefl, h1, h2, hnl1, ↓reduceIte]
          exact congrArg s (Fin.ext (by simp [Fin.val_succ]))
        · simp [show ¬ t.val < j.val + 1 by omega,
            show ¬ t.val + 1 ≤ j.val by omega,
            show ¬ t.val + 1 ≤ j.val + 1 by omega,
            show t.val ≠ j.val by omega,
            show t.val ≠ j.val + 1 by omega]
      · rcases lt_trichotomy t.val (j.val + 1) with htj | htj | htj
        · rw [faceFun_lt_of_lt A hi _ (by simp; omega), faceFun_lt_of_lt A hi _ (by simp; omega)]
          simp [show t.val ≤ j.val by omega, show t.val ≤ j.val + 1 by omega]
        · rw [faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact htj),
            faceFun_lt_of_eq A hi _ (by simp only [Fin.val_succ, Fin.val_castSucc]; exact htj)]
          simp only [Fin.val_succ, Fin.val_castSucc, hnl, hnl1, h1, dite_true, dite_false,
            ↓reduceIte, show ¬ j.val + 1 + 1 ≤ j.val by omega,
            show j.val + 1 + 1 ≠ j.val + 1 by omega, one_mul, mul_one]
          exact congrArg a (Fin.ext (by simp))
        · rw [faceFun_lt_of_gt A hi _ (by simp; omega), faceFun_lt_of_gt A hi _ (by simp; omega)]
          simp [show ¬ t.val + 1 ≤ j.val by omega,
            show ¬ t.val + 1 ≤ j.val + 1 by omega,
            show t.val ≠ j.val by omega,
            show t.val ≠ j.val + 1 by omega]
    · have hncm_succ : ¬ chainMatch j.succ r s := fun h => hsr (hcm_succ_iff.mp h).2
      have hsr' : s j.castSucc ≠ r ⟨j.val + 1 + 1 - 1, by omega⟩ := by
        intro h; apply hsr; convert h using 2; exact Fin.ext (by simp)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hsr'),
        ite_eq_right_iff.mpr (fun h => absurd h hncm_succ), map_zero]
  · have hncm_succ : ¬ chainMatch j.succ r s := fun h => hcm (hcm_succ_iff.mp h).1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcm),
      ite_eq_right_iff.mpr (fun h => absurd h hncm_succ), map_zero]

/-- Dennis–Igusa chain homotopy identity in degree 0:
`b_0 ∘ h_0 = id - cornerIncl i₀ 0 ∘ cotraceMap 0`. -/
theorem morita_homotopy_identity_zero (i₀ : ι) :
    (hochschildBoundary k (Matrix ι ι A) 0).comp (moritaHomotopy k A i₀ 0) =
      LinearMap.id - (cornerIncl k A i₀ 0).comp (cotraceMap k A ι 0) := by
  have hmain := presimplicial_homotopy_eq (moritaHomotopyTerm k A i₀)
    (face_comp_moritaHomotopyTerm_lt k A i₀)
    (face_comp_moritaHomotopyTerm_gt k A i₀)
    (face_comp_moritaHomotopyTerm_diag k A i₀)
  dsimp only at hmain
  change (hochschildBoundary k (Matrix ι ι A) 0).comp (moritaHomotopy k A i₀ 0) = _
  rw [moritaHomotopy, hmain.1, face_zero_comp_moritaHomotopyTerm_zero k A i₀ 0]
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h1, h0, face_last_comp_moritaHomotopyTerm_last k A i₀ 0]

/-- Dennis–Igusa chain homotopy identity in positive degrees:
`b_{m+1} ∘ h_{m+1} + h_m ∘ b_m = id - cornerIncl i₀ (m + 1) ∘ cotraceMap (m + 1)`. -/
theorem morita_homotopy_identity (i₀ : ι) (m : ℕ) :
    (hochschildBoundary k (Matrix ι ι A) (m + 1)).comp (moritaHomotopy k A i₀ (m + 1)) +
      (moritaHomotopy k A i₀ m).comp (hochschildBoundary k (Matrix ι ι A) m) =
      LinearMap.id - (cornerIncl k A i₀ (m + 1)).comp (cotraceMap k A ι (m + 1)) := by
  have hmain := presimplicial_homotopy_eq (moritaHomotopyTerm k A i₀)
    (face_comp_moritaHomotopyTerm_lt k A i₀)
    (face_comp_moritaHomotopyTerm_gt k A i₀)
    (face_comp_moritaHomotopyTerm_diag k A i₀)
  dsimp only at hmain
  rw [moritaHomotopy, moritaHomotopy, hmain.2 m,
    face_zero_comp_moritaHomotopyTerm_zero k A i₀ (m + 1),
    face_last_comp_moritaHomotopyTerm_last k A i₀ (m + 1)]

end MatrixMaps

/-! ### Section 4: Main Morita Invariance Theorems and Corollaries -/

section MoritaTheorems

variable (k : Type*) [CommRing k]

/-- **Dennis–Igusa Morita Invariance of Hochschild Homology**:
for any nonempty finite index type `ι` and associative `k`-algebra `A`, the generalized trace
`cotraceMap` and corner inclusion `cornerIncl` induce a `k`-linear equivalence
`HH k (Matrix ι ι A) n ≃ₗ[k] HH k A n`. -/
def hochschildHomologyMatrixEquiv (A : Type*) [Ring A] [Algebra k A]
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    HH k (Matrix ι ι A) n ≃ₗ[k] HH k A n :=
  let i₀ : ι := Classical.arbitrary ι
  LinearEquiv.ofLinearMap
    (inducedHHMap (cotraceMap k A ι) (cotrace_comp_boundary k A) n)
    (inducedHHMap (cornerIncl k A i₀) (cornerIncl_comp_boundary k A i₀) n)
    (by
      rw [inducedHHMap_comp]
      have hcomp : ∀ m, (cotraceMap k A ι m).comp (cornerIncl k A i₀ m) = LinearMap.id :=
        cotrace_comp_cornerIncl k A i₀
      have h1 : inducedHHMap (fun m => (cotraceMap k A ι m).comp (cornerIncl k A i₀ m))
          (fun m => by rw [← LinearMap.comp_assoc, cotrace_comp_boundary, LinearMap.comp_assoc,
            cornerIncl_comp_boundary, ← LinearMap.comp_assoc]) n =
          inducedHHMap (fun m => (LinearMap.id : HochschildChain k A m →ₗ[k] _))
            (fun _ => by simp) n := by
        apply LinearMap.ext; intro q
        refine Submodule.Quotient.induction_on _ q fun z => ?_
        exact HH.mk_eq_of_val_eq k A (LinearMap.congr_fun (hcomp n) z.val)
      rw [h1, inducedHHMap_id])
    (by
      rw [inducedHHMap_comp]
      have heq := inducedHHMap_eq_of_homotopy
        (fun m => (LinearMap.id : HochschildChain k (Matrix ι ι A) m →ₗ[k] _))
        (fun m => (cornerIncl k A i₀ m).comp (cotraceMap k A ι m))
        (fun _ => by simp)
        (fun m => by rw [← LinearMap.comp_assoc, cornerIncl_comp_boundary, LinearMap.comp_assoc,
          cotrace_comp_boundary, ← LinearMap.comp_assoc])
        (moritaHomotopy k A i₀)
        (morita_homotopy_identity_zero k A i₀)
        (morita_homotopy_identity k A i₀) n
      rw [inducedHHMap_id] at heq
      exact heq.symm)

/-- The map on `HH` induced by `cornerIncl i₀` is independent of the choice of corner `i₀ : ι`. -/
theorem inducedHHMap_cornerIncl_eq (A : Type*) [Ring A] [Algebra k A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ i₁ : ι) (n : ℕ) :
    inducedHHMap (cornerIncl k A i₀) (cornerIncl_comp_boundary k A i₀) n =
      inducedHHMap (cornerIncl k A i₁) (cornerIncl_comp_boundary k A i₁) n := by
  have : Nonempty ι := ⟨i₀⟩
  let e := hochschildHomologyMatrixEquiv k A ι n
  apply LinearMap.ext; intro q
  apply e.injective
  have happly : ∀ i : ι, e (inducedHHMap (cornerIncl k A i)
      (cornerIncl_comp_boundary k A i) n q) = q := fun i => by
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    change inducedHHMap (cotraceMap k A ι) (cotrace_comp_boundary k A) n
      (inducedHHMap (cornerIncl k A i) (cornerIncl_comp_boundary k A i) n (HH.mk k A z)) =
      HH.mk k A z
    simp only [inducedHHMap_mk]
    exact HH.mk_eq_of_val_eq k A (LinearMap.congr_fun (cotrace_comp_cornerIncl k A i n) z.val)
  rw [happly i₀, happly i₁]

/-- Chain-level naturality of `cotraceMap` with respect to algebra homomorphisms `f : A →ₐ[k] B`. -/
theorem cotraceMap_natural {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (f : A →ₐ[k] B) (n : ℕ) :
    (hochschildMap f n).comp (cotraceMap k A ι n) =
      (cotraceMap k B ι n).comp (hochschildMap (f.mapMatrix (m := ι)) n) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext; intro M
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    cotraceMap_tprod, hochschildMap_tprod, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rfl

/-- Naturality of the Morita equivalence `hochschildHomologyMatrixEquiv` under `AlgHom k A B`. -/
theorem hochschildHomologyMatrixEquiv_natural
    {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : A →ₐ[k] B) (n : ℕ) :
    (HHMap f n).comp (hochschildHomologyMatrixEquiv k A ι n).toLinearMap =
      (hochschildHomologyMatrixEquiv k B ι n).toLinearMap.comp
        (HHMap (f.mapMatrix (m := ι)) n) := by
  apply LinearMap.ext; intro q
  refine Submodule.Quotient.induction_on _ q fun z => ?_
  change HHMap f n (inducedHHMap (cotraceMap k A ι) (cotrace_comp_boundary k A) n (HH.mk k _ z)) =
    inducedHHMap (cotraceMap k B ι) (cotrace_comp_boundary k B) n
      (HHMap (f.mapMatrix (m := ι)) n (HH.mk k _ z))
  simp only [HHMap, inducedHHMap_mk]
  exact HH.mk_eq_of_val_eq k B (LinearMap.congr_fun (cotraceMap_natural k ι f n) z.val)

/-- Degree-0 Hochschild homology of the matrix algebra `M_ι(k)` over the ground ring is `k`. -/
def hochschildHomologyMatrixBaseZero
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    HH k (Matrix ι ι k) 0 ≃ₗ[k] k :=
  (hochschildHomologyMatrixEquiv k k ι 0).trans (hochschildHomologyBaseZero k)

/-- Positive-degree Hochschild homology of the matrix algebra `M_ι(k)` vanishes. -/
theorem hochschildHomology_matrix_base_succ
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ) :
    Subsingleton (HH k (Matrix ι ι k) (n + 1)) :=
  (hochschildHomologyMatrixEquiv k k ι (n + 1)).toEquiv.subsingleton_congr.mpr
    (hochschildHomology_base_succ k n)

/-- Binary product Morita invariance:
`HH k (Matrix ι ι A × Matrix κ κ B) n ≃ₗ[k] HH k A n × HH k B n`. -/
def hochschildHomologyProdMatrix
    (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (n : ℕ) :
    HH k (Matrix ι ι A × Matrix κ κ B) n ≃ₗ[k] HH k A n × HH k B n :=
  (HHProdEquiv k (Matrix ι ι A) (Matrix κ κ B) n).trans
    ((hochschildHomologyMatrixEquiv k A ι n).prodCongr
      (hochschildHomologyMatrixEquiv k B κ n))

/-- Multi-block Morita invariance for finite products of matrix algebras:
`HH k (∀ j, Matrix (ι j) (ι j) (A j)) n ≃ₗ[k] ∀ j, HH k (A j) n`. -/
def hochschildHomologyPiMatrix
    {J : Type*} [Fintype J] [DecidableEq J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    (A : J → Type*) [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] (n : ℕ) :
    HH k (∀ j, Matrix (ι j) (ι j) (A j)) n ≃ₗ[k] (∀ j, HH k (A j) n) :=
  (HHPiEquiv k (fun j => Matrix (ι j) (ι j) (A j)) n).trans
    (LinearEquiv.piCongrRight fun j => hochschildHomologyMatrixEquiv k (A j) (ι j) n)

/-- Degree-0 Hochschild homology of a finite product of matrix algebras over `k`:
`HH k (∀ j, Matrix (ι j) (ι j) k) 0 ≃ₗ[k] (J → k)`. -/
def hochschildHomologyPiMatrixBaseZero
    {J : Type*} [Fintype J] [DecidableEq J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] :
    HH k (∀ j, Matrix (ι j) (ι j) k) 0 ≃ₗ[k] (J → k) :=
  (hochschildHomologyPiMatrix k ι (fun _ => k) 0).trans
    (LinearEquiv.piCongrRight fun _ => hochschildHomologyBaseZero k)

/-- Positive-degree Hochschild homology of a finite product of matrix algebras over `k` vanishes. -/
theorem hochschildHomology_pi_matrix_base_succ
    {J : Type*} [Finite J]
    (ι : J → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    (n : ℕ) :
    Subsingleton (HH k (∀ j, Matrix (ι j) (ι j) k) (n + 1)) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have : ∀ j : J, Subsingleton (HH k k (n + 1)) := fun _ => hochschildHomology_base_succ k n
  exact (hochschildHomologyPiMatrix k ι (fun _ => k) (n + 1)).toEquiv.subsingleton_congr.mpr
    inferInstance

end MoritaTheorems

end ExoticS4.Hochschild.MatrixMorita
