/-
Scalar extension (base change) of finite-indexed multilinear maps, `PiTensorProduct`s,
and internal direct sum decompositions along a field extension `K → L`.
-/
module

public import ExoticS4.Lib.Homological.BaseChange
public import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# Base change of multilinear maps and internal direct sums

Given a field extension `K → L` (`[Field K] [Field L] [Algebra K L]`), we construct:

* `multilinearBaseChange`: canonical scalar extension of `K`-multilinear maps on `Fin n`-indexed
  families to `L`-multilinear maps on `L ⊗[K] -`;
* `piTensorBaseChangeEquiv`: canonical `L`-linear isomorphism
  `(⨂[L] i : Fin n, L ⊗[K] M i) ≃ₗ[L] (L ⊗[K] (⨂[K] i : Fin n, M i))`;
* `isInternal_baseChange`: scalar extension preserves `DirectSum.IsInternal`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open scoped TensorProduct BigOperators
open TensorProduct DirectSum

open TensorProduct DirectSum

/-! ### 1. Base change of `Fin n`-indexed multilinear maps and `PiTensorProduct` -/

section MultilinearBaseChange

variable {K : Type} [Field K]

/-- Lift an additive map `g : M → P` into an `L`-module `P` satisfying
`g (r • x) = algebraMap K L r • g x` to an `L`-linear map `(L ⊗[K] M) →ₗ[L] P`. -/
def liftToLMod {L : Type} [Field L] [Algebra K L]
    {M P : Type} [AddCommGroup M] [Module K M] [AddCommGroup P] [Module L P]
    (g : M → P) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (r : K) (x : M), g (r • x) = (algebraMap K L r) • g x) :
    (L ⊗[K] M) →ₗ[L] P :=
  letI : Module K P := Module.compHom P (algebraMap K L)
  letI : IsScalarTower K L P := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  LinearMap.liftBaseChange L { toFun := g, map_add' := hadd, map_smul' := hsmul }

@[simp] theorem liftToLMod_tmul {L : Type} [Field L] [Algebra K L]
    {M P : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup P] [Module L P]
    (g : M → P) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (r : K) (x : M), g (r • x) = (algebraMap K L r) • g x) (c : L) (x : M) :
    liftToLMod (K := K) (L := L) g hadd hsmul (c ⊗ₜ[K] x) = c • g x :=
  let : Module K P := Module.compHom P (algebraMap K L)
  let : IsScalarTower K L P := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  LinearMap.liftBaseChange_tmul (R := K) L _ c x

/-- Lift a `K`-multilinear map into an `L`-module `P` to an `L`-linear map
`(L ⊗[K] (⨂[K] i : Fin n, M i)) →ₗ[L] P`. -/
def liftPiTensorToLMod {L : Type} [Field L] [Algebra K L]
    {n : ℕ} {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {P : Type} [AddCommGroup P] [Module L P]
    (g : (∀ i, M i) → P)
    (hadd : ∀ (m : ∀ i, M i) (i : Fin n) (x y : M i),
      g (Function.update m i (x + y)) = g (Function.update m i x) + g (Function.update m i y))
    (hsmul : ∀ (m : ∀ i, M i) (i : Fin n) (r : K) (x : M i),
      g (Function.update m i (r • x)) = (algebraMap K L r) • g (Function.update m i x)) :
    (L ⊗[K] (⨂[K] i : Fin n, M i)) →ₗ[L] P :=
  letI : Module K P := Module.compHom P (algebraMap K L)
  letI : IsScalarTower K L P := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  LinearMap.liftBaseChange L (PiTensorProduct.lift
    { toFun := g
      map_update_add' := @fun inst m i x y => by
        cases Subsingleton.elim inst (instDecidableEqFin n)
        exact hadd m i x y
      map_update_smul' := @fun inst m i r x => by
        cases Subsingleton.elim inst (instDecidableEqFin n)
        exact hsmul m i r x })

@[simp] theorem liftPiTensorToLMod_tmul {L : Type} [Field L] [Algebra K L]
    {n : ℕ} {M : Fin n → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {P : Type} [AddCommGroup P] [Module L P]
    (g : (∀ i, M i) → P)
    (hadd : ∀ (m : ∀ i, M i) (i : Fin n) (x y : M i),
      g (Function.update m i (x + y)) = g (Function.update m i x) + g (Function.update m i y))
    (hsmul : ∀ (m : ∀ i, M i) (i : Fin n) (r : K) (x : M i),
      g (Function.update m i (r • x)) = (algebraMap K L r) • g (Function.update m i x))
    (c : L) (v : ∀ i, M i) :
    liftPiTensorToLMod (K := K) (L := L) g hadd hsmul (c ⊗ₜ[K] (⨂ₜ[K] i, v i)) = c • g v := by
  let _ : Module K P := Module.compHom P (algebraMap K L)
  let _ : IsScalarTower K L P := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  dsimp only [liftPiTensorToLMod]
  rw [LinearMap.liftBaseChange_tmul, PiTensorProduct.lift.tprod]
  rfl

/-- Two `L`-multilinear maps out of `(L ⊗[K] M i)` agree as soon as they agree on pure tensors
`fun i => 1 ⊗ₜ[K] v i`. -/
theorem multilinearMap_baseChange_ext {L : Type} [Field L] [Algebra K L] :
    ∀ {n : ℕ} {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
      {P : Type} [AddCommGroup P] [Module L P]
      {F G : MultilinearMap (RingHom.id L) (fun i => L ⊗[K] M i) P},
      (∀ v : ∀ i, M i, F (fun i => (1 : L) ⊗ₜ[K] v i) = G (fun i => (1 : L) ⊗ₜ[K] v i)) →
      F = G
  | 0, M, _, _, P, _, _, F, G, h => by
    ext w
    have hw : w = fun i => (1 : L) ⊗ₜ[K] (Fin.elim0 i : M i) := funext fun i => i.elim0
    rw [hw]
    exact h (fun i => i.elim0)
  | n + 1, M, _, _, P, _, _, F, G, h => by
    have hcurry : F.curryLeft = G.curryLeft := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        have hc : c ⊗ₜ[K] x = c • ((1 : L) ⊗ₜ[K] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc, map_smul, map_smul]
        congr 1
        refine multilinearMap_baseChange_ext (M := fun i : Fin n => M i.succ) fun v => ?_
        have hcons := h (Fin.cons x v)
        have hseq : (fun i : Fin (n + 1) => (1 : L) ⊗ₜ[K] Fin.cons x v i) =
            Fin.cons ((1 : L) ⊗ₜ[K] x) (fun i : Fin n => (1 : L) ⊗ₜ[K] v i) := by
          funext i
          refine Fin.cases rfl (fun j => rfl) i
        simpa only [MultilinearMap.curryLeft_apply, hseq] using hcons
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
    ext w
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw]
    exact congrArg (fun φ : MultilinearMap (RingHom.id L) (fun i : Fin n => L ⊗[K] M i.succ) P =>
      φ (Fin.tail w)) (LinearMap.congr_fun hcurry (w 0))

/-- An `L`-multilinear map out of `(L ⊗[K] M i)` lands in a submodule `S` as soon as it maps
every pure tensor `fun i => 1 ⊗ₜ[K] v i` into `S`. -/
theorem multilinearMap_baseChange_mem {L : Type} [Field L] [Algebra K L]
    {n : ℕ} {M : Fin n → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {P : Type} [AddCommGroup P] [Module L P]
    (F : MultilinearMap (RingHom.id L) (fun i => L ⊗[K] M i) P) (S : Submodule L P)
    (h : ∀ v : ∀ i, M i, F (fun i => (1 : L) ⊗ₜ[K] v i) ∈ S)
    (w : ∀ i, L ⊗[K] M i) : F w ∈ S := by
  have hzero : S.mkQ.compMultilinearMap F = 0 :=
    multilinearMap_baseChange_ext fun v => (Submodule.Quotient.mk_eq_zero S).mpr (h v)
  exact (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun φ => φ w) hzero)

/-- Auxiliary recursive bundle carrying scalar extension of `Fin n`-indexed `K`-multilinear maps
together with its linearity and action on pure tensors. -/
structure MultilinearBaseChangeRec (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) where
  /-- Scalar extension on `Fin n`-indexed `K`-multilinear maps. -/
  map : ∀ {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N],
    MultilinearMap (RingHom.id K) M N →
      MultilinearMap (RingHom.id L) (fun i => L ⊗[K] M i) (L ⊗[K] N)
  map_add : ∀ {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N] (f g : MultilinearMap (RingHom.id K) M N),
    map (f + g) = map f + map g
  map_smul : ∀ {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N] (r : K) (f : MultilinearMap (RingHom.id K) M N),
    map (r • f) = (algebraMap K L r) • map f
  map_tmul : ∀ {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N] (f : MultilinearMap (RingHom.id K) M N)
    (c : Fin n → L) (v : ∀ i, M i),
    map f (fun i => c i ⊗ₜ[K] v i) = (∏ i, c i) ⊗ₜ[K] f v

/-- Recursive construction of scalar extension on `Fin n`-indexed multilinear maps. -/
def multilinearBaseChangeRec {L : Type} [Field L] [Algebra K L] :
    ∀ n : ℕ, MultilinearBaseChangeRec K L n
  | 0 =>
    { map := fun {_ _ _ _ _ _} f =>
        MultilinearMap.constOfIsEmpty (RingHom.id L) _ ((1 : L) ⊗ₜ[K] f (fun i => i.elim0))
      map_add := fun f g => by
        ext w
        change (1 : L) ⊗ₜ[K] (f (fun i => i.elim0) + g (fun i => i.elim0)) =
          (1 : L) ⊗ₜ[K] f (fun i => i.elim0) + (1 : L) ⊗ₜ[K] g (fun i => i.elim0)
        exact TensorProduct.tmul_add _ _ _
      map_smul := fun r f => by
        ext w
        change (1 : L) ⊗ₜ[K] (r • f (fun i => i.elim0)) =
          (algebraMap K L r) • ((1 : L) ⊗ₜ[K] f (fun i => i.elim0))
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        symm
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      map_tmul := fun f c v => by
        have hv : v = fun i => i.elim0 := funext fun i => i.elim0
        subst hv
        simp }
  | n + 1 =>
    let ih := multilinearBaseChangeRec n
    let step : ∀ {M : Fin (n + 1) → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
        {N : Type} [AddCommGroup N] [Module K N],
        MultilinearMap (RingHom.id K) M N →
          MultilinearMap (RingHom.id L) (fun i => L ⊗[K] M i) (L ⊗[K] N) :=
      fun {M _ _ N _ _} f =>
        LinearMap.uncurryLeft <|
          liftToLMod (K := K) (L := L)
            (P := MultilinearMap (RingHom.id L) (fun i : Fin n => L ⊗[K] M i.succ) (L ⊗[K] N))
            (fun x => ih.map (f.curryLeft x))
            (fun x₁ x₂ => by rw [map_add, ih.map_add])
            (fun r x => by rw [map_smul, ih.map_smul])
    have htmul : ∀ {M : Fin (n + 1) → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
        {N : Type} [AddCommGroup N] [Module K N] (f : MultilinearMap (RingHom.id K) M N)
        (c : Fin (n + 1) → L) (v : ∀ i, M i),
        step f (fun i => c i ⊗ₜ[K] v i) = (∏ i, c i) ⊗ₜ[K] f v := by
      intro M _ _ N _ _ f c v
      dsimp only [step]
      rw [LinearMap.uncurryLeft_apply, liftToLMod_tmul]
      change c 0 • ih.map (f.curryLeft (v 0)) (fun i : Fin n => c i.succ ⊗ₜ[K] v i.succ) = _
      rw [ih.map_tmul, TensorProduct.smul_tmul', smul_eq_mul, ← Fin.prod_univ_succ]
      change (∏ i, c i) ⊗ₜ[K] f (Fin.cons (v 0) (Fin.tail v)) = (∏ i, c i) ⊗ₜ[K] f v
      rw [Fin.cons_self_tail]
    { map := step
      map_add := fun f g => multilinearMap_baseChange_ext fun v => by
        have h1 := htmul (f + g) (fun _ => 1) v
        have h2 := htmul f (fun _ => 1) v
        have h3 := htmul g (fun _ => 1) v
        simp only [Finset.prod_const_one] at h1 h2 h3
        change step (f + g) (fun i => 1 ⊗ₜ[K] v i) =
          step f (fun i => 1 ⊗ₜ[K] v i) + step g (fun i => 1 ⊗ₜ[K] v i)
        rw [h1, h2, h3, _root_.add_apply, TensorProduct.tmul_add]
      map_smul := fun r f => multilinearMap_baseChange_ext fun v => by
        have h1 := htmul (r • f) (fun _ => 1) v
        have h2 := htmul f (fun _ => 1) v
        simp only [Finset.prod_const_one] at h1 h2
        change step (r • f) (fun i => 1 ⊗ₜ[K] v i) =
          (algebraMap K L r) • step f (fun i => 1 ⊗ₜ[K] v i)
        rw [h1, h2, _root_.smul_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        symm
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      map_tmul := htmul }

/-- Scalar extension of a `Fin n`-indexed `K`-multilinear map along a field extension `K → L`. -/
def multilinearBaseChange (L : Type) [Field L] [Algebra K L]
    {n : ℕ} {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N]
    (f : MultilinearMap (RingHom.id K) M N) :
    MultilinearMap (RingHom.id L) (fun i => L ⊗[K] M i) (L ⊗[K] N) :=
  (multilinearBaseChangeRec (K := K) (L := L) n).map f

@[simp] theorem multilinearBaseChange_tmul {L : Type} [Field L] [Algebra K L]
    {n : ℕ} {M : Fin n → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N]
    (f : MultilinearMap (RingHom.id K) M N) (c : Fin n → L) (v : ∀ i, M i) :
    multilinearBaseChange L f (fun i => c i ⊗ₜ[K] v i) = (∏ i, c i) ⊗ₜ[K] f v :=
  (multilinearBaseChangeRec (K := K) (L := L) n).map_tmul f c v

theorem multilinearBaseChange_one_tmul {L : Type} [Field L] [Algebra K L]
    {n : ℕ} {M : Fin n → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type} [AddCommGroup N] [Module K N]
    (f : MultilinearMap (RingHom.id K) M N) (v : ∀ i, M i) :
    multilinearBaseChange L f (fun i => (1 : L) ⊗ₜ[K] v i) = (1 : L) ⊗ₜ[K] f v := by
  simpa only [Finset.prod_const_one] using multilinearBaseChange_tmul (L := L) f (fun _ => 1) v

/-- Inverse linear map for `piTensorBaseChangeEquiv`. -/
def piTensorBaseChangeInv (L : Type) [Field L] [Algebra K L]
    {n : ℕ} (M : Fin n → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] :
    (L ⊗[K] (⨂[K] i : Fin n, M i)) →ₗ[L] (⨂[L] i : Fin n, L ⊗[K] M i) :=
  liftPiTensorToLMod (K := K) (L := L)
    (fun v => ⨂ₜ[L] i, (1 : L) ⊗ₜ[K] v i)
    (fun m i x y => by
      have h : (fun j => (1 : L) ⊗ₜ[K] Function.update m i (x + y) j) =
          Function.update (fun j => (1 : L) ⊗ₜ[K] m j) i
            ((1 : L) ⊗ₜ[K] x + (1 : L) ⊗ₜ[K] y) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, TensorProduct.tmul_add]
        · simp only [Function.update_of_ne hj]
      have hx : (fun j => (1 : L) ⊗ₜ[K] Function.update m i x j) =
          Function.update (fun j => (1 : L) ⊗ₜ[K] m j) i ((1 : L) ⊗ₜ[K] x) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
        · simp only [Function.update_of_ne hj]
      have hy : (fun j => (1 : L) ⊗ₜ[K] Function.update m i y j) =
          Function.update (fun j => (1 : L) ⊗ₜ[K] m j) i ((1 : L) ⊗ₜ[K] y) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
        · simp only [Function.update_of_ne hj]
      rw [h, hx, hy, MultilinearMap.map_update_add])
    (fun m i r x => by
      have h : (fun j => (1 : L) ⊗ₜ[K] Function.update m i (r • x) j) =
          Function.update (fun j => (1 : L) ⊗ₜ[K] m j) i
            ((algebraMap K L r) • ((1 : L) ⊗ₜ[K] x)) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          symm
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        · simp only [Function.update_of_ne hj]
      have hx : (fun j => (1 : L) ⊗ₜ[K] Function.update m i x j) =
          Function.update (fun j => (1 : L) ⊗ₜ[K] m j) i ((1 : L) ⊗ₜ[K] x) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
        · simp only [Function.update_of_ne hj]
      rw [h, hx, MultilinearMap.map_update_smul]
      rfl)

/-- Canonical `L`-linear isomorphism
`(⨂[L] i : Fin n, L ⊗[K] M i) ≃ₗ[L] (L ⊗[K] (⨂[K] i : Fin n, M i))`. -/
def piTensorBaseChangeEquiv (L : Type) [Field L] [Algebra K L]
    {n : ℕ} (M : Fin n → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] :
    (⨂[L] i : Fin n, L ⊗[K] M i) ≃ₗ[L] (L ⊗[K] (⨂[K] i : Fin n, M i)) := by
  let toFun : (⨂[L] i : Fin n, L ⊗[K] M i) →ₗ[L] (L ⊗[K] (⨂[K] i : Fin n, M i)) :=
    PiTensorProduct.lift (multilinearBaseChange L (PiTensorProduct.tprod K (s := M)))
  let invFun := piTensorBaseChangeInv (K := K) L M
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c u =>
      induction u using PiTensorProduct.induction_on' with
      | tprodCoeff r v =>
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
        have hr : c ⊗ₜ[K] (r • ⨂ₜ[K] i, v i) = (c * algebraMap K L r) ⊗ₜ[K] (⨂ₜ[K] i, v i) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        change toFun (invFun (c ⊗ₜ[K] (r • ⨂ₜ[K] i, v i))) = c ⊗ₜ[K] (r • ⨂ₜ[K] i, v i)
        rw [hr]
        simp only [invFun, piTensorBaseChangeInv, liftPiTensorToLMod_tmul, map_smul, toFun,
          PiTensorProduct.lift.tprod, multilinearBaseChange_one_tmul, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      | add u₁ u₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₁ h₂ ⊢
        rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  · apply PiTensorProduct.ext
    refine multilinearMap_baseChange_ext (K := K) (L := L) (M := M)
      (P := ⨂[L] i : Fin n, L ⊗[K] M i) fun v => ?_
    change piTensorBaseChangeInv (K := K) L M
      (PiTensorProduct.lift (multilinearBaseChange L (PiTensorProduct.tprod K (s := M)))
        (⨂ₜ[L] i, (1 : L) ⊗ₜ[K] v i)) = ⨂ₜ[L] i, (1 : L) ⊗ₜ[K] v i
    rw [PiTensorProduct.lift.tprod, multilinearBaseChange_one_tmul, piTensorBaseChangeInv,
      liftPiTensorToLMod_tmul, one_smul]

@[simp] theorem piTensorBaseChangeEquiv_tprod {L : Type} [Field L] [Algebra K L]
    {n : ℕ} (M : Fin n → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (c : Fin n → L) (v : ∀ i, M i) :
    piTensorBaseChangeEquiv L M (⨂ₜ[L] i, c i ⊗ₜ[K] v i) = (∏ i, c i) ⊗ₜ[K] (⨂ₜ[K] i, v i) := by
  change PiTensorProduct.lift (multilinearBaseChange L (PiTensorProduct.tprod K (s := M)))
    (⨂ₜ[L] i, c i ⊗ₜ[K] v i) = _
  rw [PiTensorProduct.lift.tprod, multilinearBaseChange_tmul]

@[simp] theorem piTensorBaseChangeEquiv_symm_tmul {L : Type} [Field L] [Algebra K L]
    {n : ℕ} (M : Fin n → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (c : L) (v : ∀ i, M i) :
    (piTensorBaseChangeEquiv L M).symm (c ⊗ₜ[K] (⨂ₜ[K] i, v i)) =
      c • (⨂ₜ[L] i, (1 : L) ⊗ₜ[K] v i) := by
  change piTensorBaseChangeInv L M (c ⊗ₜ[K] (⨂ₜ[K] i, v i)) = _
  exact liftPiTensorToLMod_tmul _ _ _ c v

end MultilinearBaseChange

/-! ### 2. Base change of `DirectSum.IsInternal` -/

section InternalDirectSumBaseChange

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Scalar extension along a field extension preserves internal direct sum decompositions. -/
theorem isInternal_baseChange {ι : Type} [DecidableEq ι] {M : Type}
    [AddCommGroup M] [Module K M] (p : ι → Submodule K M) (hp : DirectSum.IsInternal p) :
    DirectSum.IsInternal (fun i => LinearMap.range ((p i).subtype.baseChange L)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  let e : (⨁ i, p i) ≃ₗ[K] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap p) hp
  let proj : ι → (M →ₗ[K] M) := fun i =>
    (p i).subtype.comp ((DirectSum.component K ι (fun j => p j) i).comp e.symm.toLinearMap)
  have hproj_same : ∀ i (x : p i), proj i x.val = x.val := fun i x => by
    have he : e.symm x.val = DirectSum.lof K ι (fun j => p j) i x := by
      apply e.injective
      rw [e.apply_symm_apply]
      symm
      change DirectSum.coeLinearMap p (DirectSum.of (fun j => p j) i x) = x.val
      rw [DirectSum.coeLinearMap_of]
    change (DirectSum.component K ι (fun j => p j) i (e.symm x.val) : M) = x.val
    rw [he, DirectSum.component.of, dite_eq_left rfl]
  have hproj_ne : ∀ {i j : ι}, i ≠ j → ∀ (x : p j), proj i x.val = 0 := fun {i j} hij x => by
    have he : e.symm x.val = DirectSum.lof K ι (fun k => p k) j x := by
      apply e.injective
      rw [e.apply_symm_apply]
      symm
      change DirectSum.coeLinearMap p (DirectSum.of (fun k => p k) j x) = x.val
      rw [DirectSum.coeLinearMap_of]
    change (DirectSum.component K ι (fun k => p k) i (e.symm x.val) : M) = 0
    rw [he, DirectSum.component.of, dite_eq_right hij.symm]
    rfl
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff, eq_bot_iff]
    rintro z ⟨hz₁, hz₂⟩
    have hsame : (proj i).baseChange L z = z := by
      obtain ⟨t, rfl⟩ := hz₁
      clear hz₂
      induction t using TensorProduct.inductionOn with
      | tmul c x =>
        change c ⊗ₜ[K] proj i x.val = c ⊗ₜ[K] x.val
        rw [hproj_same]
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
    have hzero : (proj i).baseChange L z = 0 := by
      have hle : (⨆ (j : ι) (_ : j ≠ i), LinearMap.range ((p j).subtype.baseChange L)) ≤
          LinearMap.ker ((proj i).baseChange L) := by
        refine iSup₂_le fun j hji => ?_
        rintro _ ⟨t, rfl⟩
        change (proj i).baseChange L ((p j).subtype.baseChange L t) = 0
        induction t using TensorProduct.inductionOn with
        | tmul c x =>
          change c ⊗ₜ[K] proj i x.val = 0
          rw [hproj_ne hji.symm x, TensorProduct.tmul_zero]
        | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂, add_zero]
      exact hle hz₂
    rw [Submodule.mem_bot, ← hsame, hzero]
  · rw [eq_top_iff]
    intro z _
    have htop : (⨆ i, p i) = ⊤ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (A := p)).mp hp |>.2
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      have hle : (⊤ : Submodule K M) ≤
          ((⨆ i, LinearMap.range ((p i).subtype.baseChange L)).restrictScalars K).comap
            (TensorProduct.mk K L M c) := by
        rw [← htop]
        exact iSup_le fun i y hy => Submodule.mem_iSup_of_mem i ⟨c ⊗ₜ[K] ⟨y, hy⟩, rfl⟩
      exact hle trivial
    | add z₁ z₂ h₁ h₂ => exact Submodule.add_mem _ (h₁ trivial) (h₂ trivial)

end InternalDirectSumBaseChange

end ExoticS4
