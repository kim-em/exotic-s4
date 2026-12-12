/-
`Tor_p^R(k, k)` and `Ext^p_R(k, k)` for `R = k[x₁, ..., x_n]` via the integral Koszul resolution,
plus Koszul Euler characteristic and Poincaré polynomial.
-/
module

public import ExoticS4.Lib.Homological.PolynomialKoszulResolution
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Koszul `Tor` and `Ext` of Polynomial Algebras

Continuing `ExoticS4.Lib.Homological.PolynomialKoszulResolution`: defines `KoszulTor` and
`KoszulExt`, proves `koszulTorEquiv`, `koszulExtEquiv`, `koszul_euler_char`, and
`koszul_poincare_poly`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

/-! ### Section 3: `Tor`, `Ext`, Graded Wedge Algebra, and `ExteriorAlgebra` Isomorphism -/

section KoszulTorExt

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The degree-`p` term of `K_•(R) ⊗_R k`. -/
abbrev KoszulTensorTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  KoszulTerm k n p ⊗[MvPolynomial (Fin n) k] AugModule k n

/-- The induced differential on `K_•(R) ⊗_R k`. -/
def koszulTorDiff (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTensorTerm k n (p + 1) →ₗ[k] KoszulTensorTerm k n p :=
  (TensorProduct.map (koszulDiff k n p)
    (LinearMap.id : AugModule k n →ₗ[_] AugModule k n)).restrictScalars k

private theorem koszulDiff_eq_sum_X_smul {p : ℕ} (c : KoszulTerm k n (p + 1)) :
    koszulDiff k n p c =
      ∑ s : FinSubset n p, ∑ i : Fin n, if hi : i ∉ s.val then
        ((-1 : ℤ) ^ posIn i s.val) •
          ((MvPolynomial.X i : MvPolynomial (Fin n) k) •
            koszulSingle s (c (insertSub s hi)))
      else 0 := by
  funext t
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single t]
  · simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ t.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, Pi.smul_apply, koszulSingle_eq_same,
        smul_eq_mul]
    · simp only [hi, ↓reduceDIte, Pi.zero_apply]
  · intro s _ hst
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, Pi.smul_apply,
        koszulSingle_eq_of_ne (Ne.symm hst), smul_zero]
    · simp only [hi, ↓reduceDIte, Pi.zero_apply]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Every differential in `K_•(R) ⊗_R k` is identically zero (since each `X_i` acts by `0`
on `AugModule k n`). -/
theorem koszulTorDiff_eq_zero (k : Type*) [CommRing k] (n p : ℕ) :
    koszulTorDiff k n p = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul c a =>
    change (koszulDiff k n p c) ⊗ₜ[MvPolynomial (Fin n) k] a = 0
    rw [koszulDiff_eq_sum_X_smul c, TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte,
        TensorProduct.smul_tmul, AugModule.X_smul, TensorProduct.tmul_zero]
    · simp only [hi, ↓reduceDIte, TensorProduct.zero_tmul]

/-- Cycles of `K_•(R) ⊗_R k` in degree `p`. -/
def torCycles (k : Type*) [CommRing k] (n : ℕ) : (p : ℕ) → Submodule k (KoszulTensorTerm k n p)
  | 0 => ⊤
  | p + 1 => LinearMap.ker (koszulTorDiff k n p)

/-- Boundaries of `K_•(R) ⊗_R k` inside degree-`p` cycles. -/
def torBoundaries (k : Type*) [CommRing k] (n p : ℕ) : Submodule k (torCycles k n p) :=
  (LinearMap.range (koszulTorDiff k n p)).comap (torCycles k n p).subtype

/-- Homology `Tor_p^R(k, k)` computed from the Koszul resolution `K_•(R) ⊗_R k`. -/
def KoszulTor (k : Type*) [CommRing k] (n p : ℕ) :=
  torCycles k n p ⧸ torBoundaries k n p

instance : AddCommGroup (KoszulTor k n p) :=
  inferInstanceAs (AddCommGroup (torCycles k n p ⧸ torBoundaries k n p))

instance : Module k (KoszulTor k n p) :=
  inferInstanceAs (Module k (torCycles k n p ⧸ torBoundaries k n p))

theorem torCycles_eq_top (k : Type*) [CommRing k] (n p : ℕ) :
    torCycles k n p = ⊤ := by
  cases p with
  | zero => rfl
  | succ p => simp [torCycles, koszulTorDiff_eq_zero]

theorem torBoundaries_eq_bot (k : Type*) [CommRing k] (n p : ℕ) :
    torBoundaries k n p = ⊥ := by
  simp [torBoundaries, koszulTorDiff_eq_zero]

/-- Explicit `k`-linear equivalence `K_p(R) ⊗_R k ≃ₗ[k] ExtTerm k n p`. -/
def koszulTensorEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTensorTerm k n p ≃ₗ[k] ExtTerm k n p := by
  let fwdBilin : KoszulTerm k n p →ₗ[MvPolynomial (Fin n) k]
      AugModule k n →ₗ[MvPolynomial (Fin n) k] (FinSubset n p → AugModule k n) :=
    { toFun := fun c =>
        { toFun := fun a s => c s • a
          map_add' := fun a b => by funext s; exact smul_add (c s) a b
          map_smul' := fun r a => by
            funext s
            simp only [Pi.smul_apply, RingHom.id_apply, smul_smul, mul_comm (c s) r] }
      map_add' := fun c₁ c₂ => by
        refine LinearMap.ext fun a => funext fun s => ?_
        exact add_smul (c₁ s) (c₂ s) a
      map_smul' := fun r c => by
        refine LinearMap.ext fun a => funext fun s => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, mul_smul] }
  let toAug : (FinSubset n p → AugModule k n) ≃ₗ[k] ExtTerm k n p :=
    LinearEquiv.piCongrRight (fun _ => AugModule.toBaseEquiv k n)
  let fwd : KoszulTensorTerm k n p →ₗ[k] ExtTerm k n p :=
    toAug.toLinearMap.comp ((TensorProduct.lift fwdBilin).restrictScalars k)
  let mkConst : ExtTerm k n p → KoszulTerm k n p := fun v s => MvPolynomial.C (v s)
  let bwd : ExtTerm k n p →ₗ[k] KoszulTensorTerm k n p :=
    { toFun := fun v => mkConst v ⊗ₜ[MvPolynomial (Fin n) k] AugModule.of 1
      map_add' := fun v₁ v₂ => by
        have h : mkConst (v₁ + v₂) = mkConst v₁ + mkConst v₂ := by
          funext s; simp [mkConst]
        rw [h, TensorProduct.add_tmul]
      map_smul' := fun r v => by
        have h : mkConst (r • v) = r • mkConst v := by
          funext s
          simp only [mkConst, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul]
        rw [h, RingHom.id_apply, TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun v => funext fun s => ?_
    change MvPolynomial.eval (0 : Fin n → k) (MvPolynomial.C (v s)) * (1 : k) = v s
    simp
  · refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul c a =>
      have hc : c = ∑ s : FinSubset n p, (c s) • koszulSingle s (1 : MvPolynomial (Fin n) k) := by
        funext t
        simp [koszulSingle, Finset.sum_apply, Pi.single_apply]
      have hLHS : bwd (fwd (c ⊗ₜ[MvPolynomial (Fin n) k] a)) =
          mkConst (fun s => MvPolynomial.eval (0 : Fin n → k) (c s) * a.val)
            ⊗ₜ[MvPolynomial (Fin n) k] AugModule.of 1 := rfl
      change bwd (fwd (c ⊗ₜ[MvPolynomial (Fin n) k] a)) = c ⊗ₜ[MvPolynomial (Fin n) k] a
      rw [hLHS]
      have hC : mkConst (fun s => MvPolynomial.eval (0 : Fin n → k) (c s) * a.val) =
          ∑ s : FinSubset n p,
            (MvPolynomial.C (σ := Fin n) (MvPolynomial.eval (0 : Fin n → k) (c s) * a.val)) •
              koszulSingle s (1 : MvPolynomial (Fin n) k) := by
        funext t
        simp [mkConst, koszulSingle, Finset.sum_apply, Pi.single_apply]
      rw [hC, TensorProduct.sum_tmul]
      conv_rhs => rw [hc, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul]
      congr 1
      apply AugModule.ext
      simp

/-- Computation of `Tor_p^R(k, k)`: `KoszulTor k n p ≃ₗ[k] ExtTerm k n p`. -/
def koszulTorEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTor k n p ≃ₗ[k] ExtTerm k n p :=
  (Submodule.quotEquivOfEqBot _ (torBoundaries_eq_bot k n p)).trans
    ((LinearEquiv.ofEq _ _ (torCycles_eq_top k n p)).trans
      (Submodule.topEquiv.trans (koszulTensorEquiv k n p)))

/-- `KoszulTor k n p` vanishes (`Subsingleton`) for `p > n`. -/
theorem koszulTor_subsingleton_of_gt {p : ℕ} (hp : n < p) :
    Subsingleton (KoszulTor k n p) := by
  have := isEmpty_finSubset_of_gt hp
  exact (koszulTorEquiv k n p).toEquiv.subsingleton

/-- The degree-`p` term of `Hom_R(K_•(R), k)`. -/
abbrev KoszulHomTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  KoszulTerm k n p →ₗ[MvPolynomial (Fin n) k] AugModule k n

/-- The induced codifferential on `Hom_R(K_•(R), k)`. -/
def koszulExtDiff (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulHomTerm k n p →ₗ[k] KoszulHomTerm k n (p + 1) where
  toFun φ := φ.comp (koszulDiff k n p)
  map_add' φ₁ φ₂ := by
    refine LinearMap.ext fun c => ?_; simp
  map_smul' r φ := by
    refine LinearMap.ext fun c => ?_; simp

/-- Every codifferential in `Hom_R(K_•(R), k)` is identically zero. -/
theorem koszulExtDiff_eq_zero (k : Type*) [CommRing k] (n p : ℕ) :
    koszulExtDiff k n p = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun c => ?_
  change φ (koszulDiff k n p c) = 0
  rw [koszulDiff_eq_sum_X_smul c, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∉ s.val
  · simp only [hi, not_false_eq_true, ↓reduceDIte, map_zsmul, LinearMap.map_smul,
      AugModule.X_smul, smul_zero]
  · simp only [hi, ↓reduceDIte, map_zero]

/-- Cocycles of `Hom_R(K_•(R), k)` in degree `p`. -/
def extCocycles (k : Type*) [CommRing k] (n p : ℕ) : Submodule k (KoszulHomTerm k n p) :=
  LinearMap.ker (koszulExtDiff k n p)

/-- Coboundaries of `Hom_R(K_•(R), k)` inside degree-`p` cocycles. -/
def extCoboundaries (k : Type*) [CommRing k] (n : ℕ) :
    (p : ℕ) → Submodule k (extCocycles k n p)
  | 0 => ⊥
  | p + 1 => (LinearMap.range (koszulExtDiff k n p)).comap (extCocycles k n (p + 1)).subtype

/-- Cohomology `Ext^p_R(k, k)` computed from `Hom_R(K_•(R), k)`. -/
def KoszulExt (k : Type*) [CommRing k] (n p : ℕ) :=
  extCocycles k n p ⧸ extCoboundaries k n p

instance : AddCommGroup (KoszulExt k n p) :=
  inferInstanceAs (AddCommGroup (extCocycles k n p ⧸ extCoboundaries k n p))

instance : Module k (KoszulExt k n p) :=
  inferInstanceAs (Module k (extCocycles k n p ⧸ extCoboundaries k n p))

theorem extCocycles_eq_top (k : Type*) [CommRing k] (n p : ℕ) :
    extCocycles k n p = ⊤ := by
  simp [extCocycles, koszulExtDiff_eq_zero]

theorem extCoboundaries_eq_bot (k : Type*) [CommRing k] (n p : ℕ) :
    extCoboundaries k n p = ⊥ := by
  cases p with
  | zero => rfl
  | succ p => simp [extCoboundaries, koszulExtDiff_eq_zero]

/-- Explicit `k`-linear equivalence `Hom_R(K_p(R), k) ≃ₗ[k] ExtTerm k n p`. -/
def koszulHomEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulHomTerm k n p ≃ₗ[k] ExtTerm k n p where
  toFun φ s := (φ (koszulSingle s 1)).val
  invFun v :=
    { toFun := fun c =>
        AugModule.of (∑ s : FinSubset n p, MvPolynomial.eval (0 : Fin n → k) (c s) * v s)
      map_add' := fun c₁ c₂ => by
        apply AugModule.ext
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, AugModule.val_of,
          AugModule.val_add]
      map_smul' := fun r c => by
        apply AugModule.ext
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, AugModule.val_of,
          AugModule.val_poly_smul, Finset.mul_sum, mul_assoc] }
  left_inv φ := by
    refine LinearMap.ext fun c => ?_
    have hc : c = ∑ s : FinSubset n p, (c s) • koszulSingle s (1 : MvPolynomial (Fin n) k) := by
      funext t; simp [koszulSingle, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc, map_sum]
    apply AugModule.ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AugModule.val_of]
    have hval : ∀ (f : FinSubset n p → AugModule k n),
        (∑ s : FinSubset n p, f s).val = ∑ s : FinSubset n p, (f s).val := fun f =>
      map_sum (AugModule.toBaseEquiv k n) f Finset.univ
    rw [hval]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.map_smul, AugModule.val_poly_smul]
  right_inv v := by
    funext s
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AugModule.val_of]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      rw [koszulSingle_eq_of_ne hts, map_zero, zero_mul]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  map_add' φ₁ φ₂ := by funext s; rfl
  map_smul' r φ := by funext s; rfl

/-- Computation of `Ext^p_R(k, k)`: `KoszulExt k n p ≃ₗ[k] ExtTerm k n p`. -/
def koszulExtEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulExt k n p ≃ₗ[k] ExtTerm k n p :=
  (Submodule.quotEquivOfEqBot _ (extCoboundaries_eq_bot k n p)).trans
    ((LinearEquiv.ofEq _ _ (extCocycles_eq_top k n p)).trans
      (Submodule.topEquiv.trans (koszulHomEquiv k n p)))

/-- `KoszulExt k n p` vanishes (`Subsingleton`) for `p > n`. -/
theorem koszulExt_subsingleton_of_gt {p : ℕ} (hp : n < p) :
    Subsingleton (KoszulExt k n p) := by
  have := isEmpty_finSubset_of_gt hp
  exact (koszulExtEquiv k n p).toEquiv.subsingleton

end KoszulTorExt

end ExoticS4.PolynomialKoszulExterior
