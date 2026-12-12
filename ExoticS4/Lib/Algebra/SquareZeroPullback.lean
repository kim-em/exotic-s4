/-
Square-zero extensions, fiber-product pullback `B⁺ = B ×_C B`,
first-order iterate Leibniz law, and central idempotent lifting.
-/
module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Square-zero extensions, fiber-product pullback, iterate Leibniz law, and idempotent lifting

This pure-Mathlib module provides four closely related algebraic tools supporting Paper X
(Lemma 12.5, l. 7824–7910, eq. `(12.2)`; §§8.2–8.3, l. 5074–5154; §13.1, l. 8087; see
`blueprint/notes-D-sec11-15.md` §C.14):

1. **Automorphisms of `DualNumber A` ↔ `Derivation R A A`:**
   For any `R`-algebra `A`, `dualAut D` sends `a + bε ↦ a + (b + D a)ε`. The subgroup
   `dualAutSubgroup R A` of `R`-algebra automorphisms `α` of `DualNumber A` satisfying
   `(α x).fst = x.fst` and `α ε = ε` (equivalently, `R[ε]`-algebra automorphisms reducing to `id`
   mod `ε`) is canonically isomorphic via `dualAutEquivDerivation` to
   `Multiplicative (Derivation R A A)`. We also classify general `R`-algebra automorphisms reducing
   to `id` mod `ε` (`dualAut_of_fst_eq`), showing how `α ε = ε` cuts out the derivation subgroup.

2. **Fiber-product pullback `B⁺ = B ×_C B`:**
   For `π : B →ₐ[R] C`, `FiberPullback π` is the subalgebra `{p : B × B | π p.1 = π p.2}`,
   equipped with projections `fst`, `snd`, diagonal section `diag`, universal property `lift`
   (`lift_fst`, `lift_snd`, `lift_unique`), and involution `swap`. The short exact sequence
   `0 → ker π → FiberPullback π → B → 0` splits via `diag` (`kerFstEquivKer`,
   `fiberPullback_split_decomp`), and `(ker (fst π))² = 0` whenever `(ker π)² = 0`
   (`ker_fst_sq_zero`). When `(ker π)² = 0`, `fiberPullbackEquivTrivSqZeroExt` identifies
   `FiberPullback π ≃ₐ[R] TrivSqZeroExt B (RingHom.ker (π : B →+* C))`. Specializing to
   `DualNumber A → A` yields `dualFiberPullbackEquiv : FiberPullback (fstHom R A A) ≃ₐ[R]
   TrivSqZeroExt A (A × A)`, i.e. `A[ε₁, ε₂]/(ε₁², ε₂², ε₁ε₂)`.

3. **First-order iterate Leibniz law and chain deformations:**
   For an `R`-module `M` and `T, δ : Module.End R M`, `dualEndLift T δ` models `T + ε δ` on
   `M × M`. We prove composition (`dualEndLift_comp`), the exact iterate Leibniz formula
   `dualEndLift_pow_leibniz`, the differential deformation criterion `dualChainMap_sq_zero_iff`,
   the commutation criterion `dualEndLift_comm_iff`, the Koszul-signed iterate Leibniz law
   `koszulIterateLeibniz` / `signedDualEndLift_pow_leibniz` for odd-degree shifts (Paper X
   Lemma 12.5 eq. `(12.2)`), and invertibility with explicit inverse `T⁻¹ - ε (T⁻¹ ∘ δ ∘ T⁻¹)`
   (`dualEndLiftEquiv`, `dualEndLift_isUnit_of_isUnit`, `dualEndLift_isUnit_iff`).

4. **Central idempotent lifting and uniqueness through square-zero ideals:**
   For any ring `S` and `e : S`, `idempotentLift e := 3 * e ^ 2 - 2 * e ^ 3` lifts approximate
   idempotents through any square-zero ideal (`idempotent_lift_formula`), preserves centrality
   (`idempotent_lift_central`), and yields uniqueness whenever the lift commutes with the
   difference (`central_idempotent_lift_unique`) and explicit unit conjugacy in general
   (`idempotent_lift_conj`). Complete families of orthogonal idempotents lift uniquely to complete
   families of orthogonal idempotents (`orthogonal_idempotent_lift`). Specializing to
   `FiberPullback π` with `(ker π)² = 0` shows every central (or commutative) idempotent lies on
   the diagonal (`fiberPullback_idempotent_lift`, `fiberPullback_idempotent_eq_diag`).
-/

@[expose] public section

namespace ExoticS4.SquareZeroPullback

open DualNumber TrivSqZeroExt

/-! ### Section 1: Automorphisms of `DualNumber A` and derivations -/

section DualAut

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The `R`-algebra automorphism of `DualNumber A` attached to an `R`-derivation
`D : Derivation R A A`, sending `a + bε ↦ a + (b + D a)ε`. -/
def dualAut (D : Derivation R A A) : DualNumber A ≃ₐ[R] DualNumber A where
  toFun x := inl x.fst + inr (x.snd + D x.fst)
  invFun x := inl x.fst + inr (x.snd - D x.fst)
  left_inv x := by
    apply TrivSqZeroExt.ext <;> simp
  right_inv x := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add,
        DualNumber.snd_mul, fst_mul, Derivation.leibniz, smul_eq_mul]
      ring
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [fst_add, snd_add, snd_inl, snd_inr, zero_add, map_add]
      ring
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [smul_add]

@[simp]
theorem dualAut_fst (D : Derivation R A A) (x : DualNumber A) :
    (dualAut D x).fst = x.fst := by
  simp [dualAut]

@[simp]
theorem dualAut_snd (D : Derivation R A A) (x : DualNumber A) :
    (dualAut D x).snd = x.snd + D x.fst := by
  simp [dualAut]

@[simp]
theorem dualAut_inl (D : Derivation R A A) (a : A) :
    dualAut D (inl a) = inl a + inr (D a) := by
  apply TrivSqZeroExt.ext <;> simp

theorem dualAut_inr (D : Derivation R A A) (b : A) :
    dualAut D (inr b) = inr b := by
  apply TrivSqZeroExt.ext <;> simp

@[simp]
theorem dualAut_eps (D : Derivation R A A) :
    dualAut D (DualNumber.eps : DualNumber A) = DualNumber.eps := by
  apply TrivSqZeroExt.ext <;> simp

/-- The zero derivation induces the identity automorphism of `DualNumber A`. -/
@[simp]
theorem dualAut_zero_eq_id :
    dualAut (0 : Derivation R A A) = AlgEquiv.refl := by
  ext x
  · simp
  · simp

/-- Composing `dualAut D₁ ∘ dualAut D₂` corresponds to adding derivations `D₁ + D₂`. -/
theorem dualAut_comp_eq_add (D₁ D₂ : Derivation R A A) :
    (dualAut D₂).trans (dualAut D₁) = dualAut (D₁ + D₂) := by
  ext x
  · simp
  · simp [add_assoc, add_comm (D₂ x.fst)]

/-- In the automorphism group `DualNumber A ≃ₐ[R] DualNumber A`, multiplication corresponds to
addition of derivations. -/
theorem dualAut_mul_eq_add (D₁ D₂ : Derivation R A A) :
    dualAut D₁ * dualAut D₂ = dualAut (D₁ + D₂) :=
  dualAut_comp_eq_add D₁ D₂

/-- The inverse of `dualAut D` is `dualAut (-D)`. -/
theorem dualAut_inv_eq_neg (D : Derivation R A A) :
    (dualAut D).symm = dualAut (-D) := by
  ext x
  · simp [dualAut]
  · simp [dualAut, sub_eq_add_neg]

/-- Group-inverse form of `dualAut_inv_eq_neg`. -/
theorem dualAut_inv (D : Derivation R A A) :
    (dualAut D)⁻¹ = dualAut (-D) :=
  dualAut_inv_eq_neg D

/-- `dualAut` is injective on `Derivation R A A`. -/
theorem dualAut_injective : Function.Injective (dualAut (R := R) (A := A)) := by
  intro D₁ D₂ h
  ext a
  have h' := congrArg (fun α : DualNumber A ≃ₐ[R] DualNumber A ↦ (α (inl a)).snd) h
  simpa using h'

variable (R A)

/-- The subgroup of `R`-algebra automorphisms of `DualNumber A` that reduce to the identity
modulo `ε` and fix `ε` (equivalently, `R[ε]`-algebra automorphisms reducing to `id` mod `ε`). -/
def dualAutSubgroup : Subgroup (DualNumber A ≃ₐ[R] DualNumber A) where
  carrier := {α | (∀ x, (α x).fst = x.fst) ∧ α DualNumber.eps = DualNumber.eps}
  one_mem' := ⟨fun _ ↦ rfl, rfl⟩
  mul_mem' {α β} hα hβ :=
    ⟨fun x ↦ by simp [AlgEquiv.mul_apply, hα.1, hβ.1],
      by simp [AlgEquiv.mul_apply, hβ.2, hα.2]⟩
  inv_mem' {α} hα :=
    ⟨fun x ↦ by
        have h := hα.1 (α.symm x)
        simpa [AlgEquiv.coe_inv] using h.symm,
      by
        have h := congrArg α.symm hα.2
        simpa [AlgEquiv.coe_inv] using h.symm⟩

variable {R A}

@[simp]
theorem mem_dualAutSubgroup_iff (α : DualNumber A ≃ₐ[R] DualNumber A) :
    α ∈ dualAutSubgroup R A ↔ (∀ x, (α x).fst = x.fst) ∧ α DualNumber.eps = DualNumber.eps :=
  Iff.rfl

theorem dualAut_mem_dualAutSubgroup (D : Derivation R A A) :
    dualAut D ∈ dualAutSubgroup R A :=
  ⟨dualAut_fst D, dualAut_eps D⟩

/-- Extract the underlying `R`-derivation `a ↦ (α (inl a)).snd` from an automorphism reducing to
the identity modulo `ε`. -/
def derivationOfDualAut (α : dualAutSubgroup R A) : Derivation R A A where
  toFun a := (α.val (inl a)).snd
  map_add' a b := by
    rw [inl_add, map_add, snd_add]
  map_smul' r a := by
    have hsmul : inl (r • a) = (r • inl a : DualNumber A) := by
      apply TrivSqZeroExt.ext <;> simp
    rw [hsmul, map_smul, RingHom.id_apply, snd_smul]
  map_one_eq_zero' := by
    change (α.val (inl 1)).snd = 0
    rw [inl_one, map_one, snd_one]
  leibniz' a b := by
    change (α.val (inl (a * b))).snd =
      a • (α.val (inl b)).snd + b • (α.val (inl a)).snd
    rw [inl_mul, map_mul, DualNumber.snd_mul, α.property.1 (inl a), α.property.1 (inl b),
      fst_inl, fst_inl, smul_eq_mul, smul_eq_mul, mul_comm b]

@[simp]
theorem derivationOfDualAut_apply (α : dualAutSubgroup R A) (a : A) :
    derivationOfDualAut α a = (α.val (inl a)).snd :=
  rfl

theorem dualAut_derivationOfDualAut (α : dualAutSubgroup R A) :
    dualAut (derivationOfDualAut α) = α.val := by
  ext x
  · simp [α.property.1]
  · have hx : x = inl x.fst + inl x.snd * (DualNumber.eps : DualNumber A) := by
      apply TrivSqZeroExt.ext <;> simp
    conv_rhs => rw [hx]
    rw [map_add, map_mul, α.property.2, snd_add, DualNumber.snd_mul, α.property.1 (inl x.snd),
      fst_inl, fst_eps, snd_eps, mul_one, mul_zero, add_zero, add_comm]
    simp

/-- The canonical group isomorphism between `dualAutSubgroup R A` and
`Multiplicative (Derivation R A A)`, matching `α_D(a + bε) = a + (b + D a)ε`. -/
def dualAutEquivDerivation :
    dualAutSubgroup R A ≃* Multiplicative (Derivation R A A) where
  toFun α := Multiplicative.ofAdd (derivationOfDualAut α)
  invFun D := ⟨dualAut (Multiplicative.toAdd D), dualAut_mem_dualAutSubgroup _⟩
  left_inv α := Subtype.ext (dualAut_derivationOfDualAut α)
  right_inv D := by
    apply Multiplicative.toAdd.injective
    ext a
    simp
  map_mul' α β := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    ext a
    have hβ : β.val (inl a) = inl a + inr (derivationOfDualAut β a) := by
      apply TrivSqZeroExt.ext
      · simp [β.property.1]
      · simp
    have hα : α.val = dualAut (derivationOfDualAut α) := (dualAut_derivationOfDualAut α).symm
    have hmul : derivationOfDualAut (α * β) a = (α.val (β.val (inl a))).snd := rfl
    rw [hmul, hβ, hα, dualAut_snd]
    simp [add_comm]

@[simp]
theorem dualAutEquivDerivation_apply (α : dualAutSubgroup R A) :
    dualAutEquivDerivation α = Multiplicative.ofAdd (derivationOfDualAut α) :=
  rfl

@[simp]
theorem dualAutEquivDerivation_symm_apply (D : Multiplicative (Derivation R A A)) :
    (dualAutEquivDerivation.symm D : DualNumber A ≃ₐ[R] DualNumber A) =
      dualAut (Multiplicative.toAdd D) :=
  rfl

/-- Classification of all `R`-algebra automorphisms of `DualNumber A` reducing to `id` modulo `ε`:
every such automorphism has the form `a + bε ↦ a + (u * b + D a)ε` for a unique unit `u : Aˣ` and
derivation `D : Derivation R A A`, with `u = 1` iff `α ε = ε`. -/
theorem dualAut_of_fst_eq (α : DualNumber A ≃ₐ[R] DualNumber A)
    (hfst : ∀ x, (α x).fst = x.fst) :
    ∃ (u : Aˣ) (D : Derivation R A A),
      (∀ x, (α x).snd = (u : A) * x.snd + D x.fst) ∧
      ((u : A) = 1 ↔ α DualNumber.eps = DualNumber.eps) := by
  have hfst_symm : ∀ x, (α.symm x).fst = x.fst := fun x ↦ by
    have h := hfst (α.symm x)
    simpa using h.symm
  have hmul_eps : ∀ (φ : DualNumber A ≃ₐ[R] DualNumber A),
      (∀ x, (φ x).fst = x.fst) → ∀ y : DualNumber A,
        (φ (inr y.snd)).snd = y.snd * (φ DualNumber.eps).snd := fun φ hφ y ↦ by
    have hy : inr y.snd = inl y.snd * (DualNumber.eps : DualNumber A) := by
      apply TrivSqZeroExt.ext <;> simp
    rw [hy, map_mul, DualNumber.snd_mul, hφ (inl y.snd), hφ DualNumber.eps, fst_inl, fst_eps,
      mul_zero, add_zero]
  have hαeps : α DualNumber.eps = inr (α DualNumber.eps).snd := by
    apply TrivSqZeroExt.ext
    · rw [hfst, fst_eps, fst_inr]
    · simp
  have hu_mul : (α DualNumber.eps).snd * (α.symm DualNumber.eps).snd = 1 := by
    have h1 : (α.symm (α DualNumber.eps)).snd = 1 := by simp
    rw [hαeps, hmul_eps α.symm hfst_symm (α DualNumber.eps)] at h1
    exact h1
  let u : Aˣ :=
    { val := (α DualNumber.eps).snd
      inv := (α.symm DualNumber.eps).snd
      val_inv := hu_mul
      inv_val := by rw [mul_comm, hu_mul] }
  let D : Derivation R A A :=
    { toFun := fun a ↦ (α (inl a)).snd
      map_add' := fun a b ↦ by rw [inl_add, map_add, snd_add]
      map_smul' := fun r a ↦ by
        have hsmul : inl (r • a) = (r • inl a : DualNumber A) := by
          apply TrivSqZeroExt.ext <;> simp
        rw [hsmul, map_smul, RingHom.id_apply, snd_smul]
      map_one_eq_zero' := by
        change (α (inl 1)).snd = 0
        rw [inl_one, map_one, snd_one]
      leibniz' := fun a b ↦ by
        change (α (inl (a * b))).snd = a • (α (inl b)).snd + b • (α (inl a)).snd
        rw [inl_mul, map_mul, DualNumber.snd_mul, hfst (inl a), hfst (inl b), fst_inl, fst_inl,
          smul_eq_mul, smul_eq_mul, mul_comm b] }
  refine ⟨u, D, ?_, ?_⟩
  · intro x
    have hx : x = inl x.fst + inr x.snd := by
      apply TrivSqZeroExt.ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, snd_add, hmul_eps α hfst x]
    change D x.fst + x.snd * (u : A) = (u : A) * x.snd + D x.fst
    ring
  · constructor
    · intro hu1
      apply TrivSqZeroExt.ext
      · rw [hfst, fst_eps]
      · exact hu1
    · intro hfix
      change (α DualNumber.eps).snd = 1
      rw [hfix, snd_eps]

end DualAut

/-! ### Section 2: Fiber-product pullback `B⁺ = B ×_C B` -/

section FiberPullbackGeneral

variable {R B C D : Type*} [CommRing R] [Ring B] [Ring C] [Ring D]
variable [Algebra R B] [Algebra R C] [Algebra R D]

/-- The fiber-product pullback `B⁺ = B ×_C B` of an `R`-algebra homomorphism `π : B →ₐ[R] C`,
realized as the subalgebra of `B × B` where the two coordinates have the same image under `π`. -/
def FiberPullback (π : B →ₐ[R] C) : Subalgebra R (B × B) where
  carrier := {p : B × B | π p.fst = π p.snd}
  mul_mem' {p q} hp hq := by
    change π (p.fst * q.fst) = π (p.snd * q.snd)
    rw [map_mul, map_mul, hp, hq]
  one_mem' := by
    change π 1 = π 1
    rfl
  add_mem' {p q} hp hq := by
    change π (p.fst + q.fst) = π (p.snd + q.snd)
    rw [map_add, map_add, hp, hq]
  zero_mem' := by
    change π 0 = π 0
    rfl
  algebraMap_mem' r := by
    change π (algebraMap R B r) = π (algebraMap R B r)
    rfl

namespace FiberPullback

@[simp]
theorem mem_iff (π : B →ₐ[R] C) (p : B × B) :
    p ∈ FiberPullback π ↔ π p.fst = π p.snd :=
  Iff.rfl

@[ext]
theorem ext {π : B →ₐ[R] C} {x y : FiberPullback π}
    (h1 : x.val.fst = y.val.fst) (h2 : x.val.snd = y.val.snd) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

/-- First projection `FiberPullback π →ₐ[R] B`. -/
def fst (π : B →ₐ[R] C) : FiberPullback π →ₐ[R] B :=
  (AlgHom.fst R B B).comp (FiberPullback π).val

/-- Second projection `FiberPullback π →ₐ[R] B`. -/
def snd (π : B →ₐ[R] C) : FiberPullback π →ₐ[R] B :=
  (AlgHom.snd R B B).comp (FiberPullback π).val

theorem fst_apply (π : B →ₐ[R] C) (x : FiberPullback π) : fst π x = x.val.fst :=
  rfl

theorem snd_apply (π : B →ₐ[R] C) (x : FiberPullback π) : snd π x = x.val.snd :=
  rfl

/-- The two projections agree after composing with `π`. -/
theorem comp_fst_eq_comp_snd (π : B →ₐ[R] C) :
    π.comp (fst π) = π.comp (snd π) :=
  AlgHom.ext fun x ↦ x.property

/-- The diagonal section `B →ₐ[R] FiberPullback π`, `b ↦ (b, b)`. -/
def diag (π : B →ₐ[R] C) : B →ₐ[R] FiberPullback π where
  toFun b := ⟨(b, b), rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem fst_diag (π : B →ₐ[R] C) (b : B) : fst π (diag π b) = b :=
  rfl

@[simp]
theorem snd_diag (π : B →ₐ[R] C) (b : B) : snd π (diag π b) = b :=
  rfl

@[simp]
theorem fst_comp_diag (π : B →ₐ[R] C) : (fst π).comp (diag π) = AlgHom.id R B :=
  AlgHom.ext fun _ ↦ rfl

@[simp]
theorem snd_comp_diag (π : B →ₐ[R] C) : (snd π).comp (diag π) = AlgHom.id R B :=
  AlgHom.ext fun _ ↦ rfl

/-- Universal property of `FiberPullback π`: any pair `f, g : D →ₐ[R] B` with `π ∘ f = π ∘ g`
lifts uniquely to `D →ₐ[R] FiberPullback π`. -/
def lift (π : B →ₐ[R] C) (f g : D →ₐ[R] B) (h : π.comp f = π.comp g) :
    D →ₐ[R] FiberPullback π where
  toFun d := ⟨(f d, g d), AlgHom.congr_fun h d⟩
  map_one' := by apply FiberPullback.ext <;> simp
  map_mul' d₁ d₂ := by apply FiberPullback.ext <;> simp
  map_zero' := by apply FiberPullback.ext <;> simp
  map_add' d₁ d₂ := by apply FiberPullback.ext <;> simp
  commutes' r := by apply FiberPullback.ext <;> simp

@[simp]
theorem lift_apply (π : B →ₐ[R] C) (f g : D →ₐ[R] B) (h : π.comp f = π.comp g) (d : D) :
    (lift π f g h d).val = (f d, g d) :=
  rfl

@[simp]
theorem lift_fst (π : B →ₐ[R] C) (f g : D →ₐ[R] B) (h : π.comp f = π.comp g) :
    (fst π).comp (lift π f g h) = f :=
  AlgHom.ext fun _ ↦ rfl

@[simp]
theorem lift_snd (π : B →ₐ[R] C) (f g : D →ₐ[R] B) (h : π.comp f = π.comp g) :
    (snd π).comp (lift π f g h) = g :=
  AlgHom.ext fun _ ↦ rfl

/-- Uniqueness in the universal property of `FiberPullback π`. -/
theorem lift_unique (π : B →ₐ[R] C) (f g : D →ₐ[R] B) (h : π.comp f = π.comp g)
    (φ : D →ₐ[R] FiberPullback π) (hf : (fst π).comp φ = f) (hg : (snd π).comp φ = g) :
    φ = lift π f g h := by
  ext d
  · exact AlgHom.congr_fun hf d
  · exact AlgHom.congr_fun hg d

/-- The canonical coordinate-swapping involution `FiberPullback π ≃ₐ[R] FiberPullback π`. -/
def swap (π : B →ₐ[R] C) : FiberPullback π ≃ₐ[R] FiberPullback π where
  toFun x := ⟨(x.val.snd, x.val.fst), x.property.symm⟩
  invFun x := ⟨(x.val.snd, x.val.fst), x.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem swap_symm (π : B →ₐ[R] C) : (swap π).symm = swap π :=
  rfl

@[simp]
theorem swap_swap (π : B →ₐ[R] C) (x : FiberPullback π) : swap π (swap π x) = x :=
  rfl

@[simp]
theorem fst_swap (π : B →ₐ[R] C) (x : FiberPullback π) : fst π (swap π x) = snd π x :=
  rfl

@[simp]
theorem snd_swap (π : B →ₐ[R] C) (x : FiberPullback π) : snd π (swap π x) = fst π x :=
  rfl

@[simp]
theorem swap_diag (π : B →ₐ[R] C) (b : B) : swap π (diag π b) = diag π b :=
  rfl

/-- Inclusion of `ker π` into `FiberPullback π` as the second-coordinate fiber `z ↦ (0, z)`. -/
def inrKer (π : B →ₐ[R] C) : RingHom.ker (π : B →+* C) →ₗ[R] FiberPullback π where
  toFun z := ⟨(0, z.val), by
    have hz : π z.val = 0 := z.property
    change π 0 = π z.val
    rw [map_zero, hz]⟩
  map_add' _ _ := by
    apply FiberPullback.ext
    · change (0 : B) = 0 + 0; simp
    · rfl
  map_smul' r z := by
    apply FiberPullback.ext
    · change (0 : B) = r • 0; simp
    · rfl

@[simp]
theorem fst_inrKer (π : B →ₐ[R] C) (z : RingHom.ker (π : B →+* C)) :
    fst π (inrKer π z) = 0 :=
  rfl

@[simp]
theorem snd_inrKer (π : B →ₐ[R] C) (z : RingHom.ker (π : B →+* C)) :
    snd π (inrKer π z) = z.val :=
  rfl

theorem inrKer_injective (π : B →ₐ[R] C) : Function.Injective (inrKer π) := by
  intro z₁ z₂ h
  ext
  exact congrArg (snd π) h

/-- The kernel of `fst π` is canonically `R`-linearly isomorphic to `ker π`, yielding the short
exact sequence `0 → ker π → FiberPullback π → B → 0`. -/
def kerFstEquivKer (π : B →ₐ[R] C) :
    RingHom.ker (fst π : FiberPullback π →+* B) ≃ₗ[R] RingHom.ker (π : B →+* C) where
  toFun x :=
    ⟨snd π x.val, by
      have hx0 : x.val.val.fst = 0 := x.property
      change π x.val.val.snd = 0
      rw [← x.val.property, hx0, map_zero]⟩
  invFun z := ⟨inrKer π z, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply FiberPullback.ext
    · exact (show x.val.val.fst = 0 from x.property).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit splitting of `0 → ker π → FiberPullback π → B → 0` by the diagonal section:
every `(x, y)` decomposes as `diag x + (0, y - x)`. -/
theorem fiberPullback_split_decomp (π : B →ₐ[R] C) (x : FiberPullback π) :
    x = diag π (fst π x) +
      inrKer π ⟨snd π x - fst π x, by
        change π (x.val.snd - x.val.fst) = 0
        rw [map_sub, x.property, sub_self]⟩ := by
  apply FiberPullback.ext
  · change x.val.fst = x.val.fst + 0
    simp
  · change x.val.snd = x.val.fst + (x.val.snd - x.val.fst)
    abel

/-- If every product of two elements of `ker π` vanishes, then every product of two elements of
`ker (fst π)` vanishes. -/
theorem ker_fst_mul_eq_zero (π : B →ₐ[R] C)
    (hπ : ∀ a ∈ RingHom.ker (π : B →+* C), ∀ b ∈ RingHom.ker (π : B →+* C), a * b = 0)
    {x y : FiberPullback π}
    (hx : x ∈ RingHom.ker (fst π : FiberPullback π →+* B))
    (hy : y ∈ RingHom.ker (fst π : FiberPullback π →+* B)) :
    x * y = 0 := by
  have hx1 : x.val.fst = 0 := hx
  have hy1 : y.val.fst = 0 := hy
  have hx2 : x.val.snd ∈ RingHom.ker (π : B →+* C) := by
    change π x.val.snd = 0
    rw [← x.property, hx1, map_zero]
  have hy2 : y.val.snd ∈ RingHom.ker (π : B →+* C) := by
    change π y.val.snd = 0
    rw [← y.property, hy1, map_zero]
  apply FiberPullback.ext
  · change x.val.fst * y.val.fst = 0
    simp [hx1]
  · exact hπ x.val.snd hx2 y.val.snd hy2

end FiberPullback

end FiberPullbackGeneral

section FiberPullbackComm

variable {R B C : Type*} [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C]

/-- Constructor for `TrivSqZeroExt R M` from its base and square-zero components `(r, m)`,
preserving the `TrivSqZeroExt R M` type rather than unfolding to `R × M`. -/
def mkTrivSqZeroExt {R M : Type*} (r : R) (m : M) : TrivSqZeroExt R M := (r, m)

@[simp]
theorem fst_mkTrivSqZeroExt {R M : Type*} (r : R) (m : M) :
    (mkTrivSqZeroExt r m).fst = r :=
  rfl

@[simp]
theorem snd_mkTrivSqZeroExt {R M : Type*} (r : R) (m : M) :
    (mkTrivSqZeroExt r m).snd = m :=
  rfl

namespace FiberPullback

/-- In the commutative setting, `(ker π)² = ⊥` implies `(ker (fst π))² = ⊥`. -/
theorem ker_fst_sq_zero (π : B →ₐ[R] C) (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥) :
    (RingHom.ker (fst π : FiberPullback π →+* B)) ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  refine ker_fst_mul_eq_zero π (fun a ha b hb ↦ ?_) hx hy
  have hab : a * b ∈ (RingHom.ker (π : B →+* C)) ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  rwa [hπ, Ideal.mem_bot] at hab

/-- When `π : B →ₐ[R] C` has square-zero kernel `I = ker π`, the fiber-product pullback
`FiberPullback π` is canonically `R`-algebra isomorphic to the trivial square-zero extension
`TrivSqZeroExt B (RingHom.ker (π : B →+* C))` via `(x, y) ↦ x + (y - x)ε`. -/
def fiberPullbackEquivTrivSqZeroExt (π : B →ₐ[R] C)
    (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥) :
    FiberPullback π ≃ₐ[R] TrivSqZeroExt B (RingHom.ker (π : B →+* C)) where
  toFun x :=
    mkTrivSqZeroExt (fst π x) ⟨snd π x - fst π x, by
      change π (x.val.snd - x.val.fst) = 0
      rw [map_sub, x.property, sub_self]⟩
  invFun z :=
    ⟨(z.fst, z.fst + z.snd.val), by
      have hz : π z.snd.val = 0 := z.snd.property
      change π z.fst = π (z.fst + z.snd.val)
      rw [map_add, hz, add_zero]⟩
  left_inv x := by
    apply FiberPullback.ext
    · rfl
    · change x.val.fst + (x.val.snd - x.val.fst) = x.val.snd
      abel
  right_inv z := by
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      change (z.fst + z.snd.val) - z.fst = z.snd.val
      abel
  map_mul' x y := by
    have hmul : (x.val.snd - x.val.fst) * (y.val.snd - y.val.fst) = 0 := by
      have hx : x.val.snd - x.val.fst ∈ RingHom.ker (π : B →+* C) := by
        change π (x.val.snd - x.val.fst) = 0
        rw [map_sub, x.property, sub_self]
      have hy : y.val.snd - y.val.fst ∈ RingHom.ker (π : B →+* C) := by
        change π (y.val.snd - y.val.fst) = 0
        rw [map_sub, y.property, sub_self]
      have hxy : (x.val.snd - x.val.fst) * (y.val.snd - y.val.fst) ∈
          (RingHom.ker (π : B →+* C)) ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul hx hy
      rwa [hπ, Ideal.mem_bot] at hxy
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      rw [TrivSqZeroExt.snd_mul]
      simp only [fst_mkTrivSqZeroExt, snd_mkTrivSqZeroExt, Submodule.coe_add,
        SetLike.val_smul, smul_eq_mul, fst_apply, snd_apply]
      change x.val.snd * y.val.snd - x.val.fst * y.val.fst =
        x.val.fst * (y.val.snd - y.val.fst) + (x.val.snd - x.val.fst) * y.val.fst
      have hident :
          x.val.snd * y.val.snd - x.val.fst * y.val.fst -
            (x.val.fst * (y.val.snd - y.val.fst) + (x.val.snd - x.val.fst) * y.val.fst) =
            (x.val.snd - x.val.fst) * (y.val.snd - y.val.fst) := by ring
      rw [hmul] at hident
      exact sub_eq_zero.mp hident
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      change x.val.snd + y.val.snd - (x.val.fst + y.val.fst) =
        (x.val.snd - x.val.fst) + (y.val.snd - y.val.fst)
      ring
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      change r • x.val.snd - r • x.val.fst = r • (x.val.snd - x.val.fst)
      rw [smul_sub]

@[simp]
theorem fiberPullbackEquivTrivSqZeroExt_fst (π : B →ₐ[R] C)
    (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥) (x : FiberPullback π) :
    (fiberPullbackEquivTrivSqZeroExt π hπ x).fst = fst π x :=
  rfl

@[simp]
theorem fiberPullbackEquivTrivSqZeroExt_diag (π : B →ₐ[R] C)
    (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥) (b : B) :
    fiberPullbackEquivTrivSqZeroExt π hπ (diag π b) = inl b := by
  apply TrivSqZeroExt.ext
  · rfl
  · apply Subtype.ext
    change b - b = 0
    exact sub_self b

@[simp]
theorem fiberPullbackEquivTrivSqZeroExt_symm_inl (π : B →ₐ[R] C)
    (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥) (b : B) :
    (fiberPullbackEquivTrivSqZeroExt π hπ).symm (inl b) = diag π b := by
  apply FiberPullback.ext
  · rfl
  · change b + 0 = b
    exact add_zero b

end FiberPullback

/-- For `B = DualNumber A` and `π = TrivSqZeroExt.fstHom R A A : DualNumber A →ₐ[R] A`, the
fiber-product pullback `DualNumber A ×_A DualNumber A` is canonically `R`-algebra isomorphic to
`TrivSqZeroExt A (A × A)`, i.e. `A[ε₁, ε₂]/(ε₁², ε₂², ε₁ε₂)`. -/
def dualFiberPullbackEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    FiberPullback (TrivSqZeroExt.fstHom R A A) ≃ₐ[R] TrivSqZeroExt A (A × A) where
  toFun x := mkTrivSqZeroExt x.val.fst.fst (x.val.fst.snd, x.val.snd.snd)
  invFun z := ⟨(mkTrivSqZeroExt z.fst z.snd.fst, mkTrivSqZeroExt z.fst z.snd.snd), rfl⟩
  left_inv x := by
    apply FiberPullback.ext
    · apply TrivSqZeroExt.ext <;> rfl
    · apply TrivSqZeroExt.ext
      · exact x.property
      · rfl
  right_inv _ := rfl
  map_mul' x y := by
    have hx : x.val.snd.fst = x.val.fst.fst := x.property.symm
    have hy : y.val.snd.fst = y.val.fst.fst := y.property.symm
    apply TrivSqZeroExt.ext
    · rfl
    · rw [TrivSqZeroExt.snd_mul]
      apply Prod.ext
      · simp only [snd_mkTrivSqZeroExt, fst_mkTrivSqZeroExt, Prod.fst_add,
          Prod.smul_fst, smul_eq_mul, op_smul_eq_mul]
        change (x.val.fst * y.val.fst).snd =
          x.val.fst.fst * y.val.fst.snd + x.val.fst.snd * y.val.fst.fst
        exact DualNumber.snd_mul x.val.fst y.val.fst
      · simp only [snd_mkTrivSqZeroExt, fst_mkTrivSqZeroExt, Prod.snd_add,
          Prod.smul_snd, smul_eq_mul, op_smul_eq_mul]
        change (x.val.snd * y.val.snd).snd =
          x.val.fst.fst * y.val.snd.snd + x.val.snd.snd * y.val.fst.fst
        rw [DualNumber.snd_mul, hx, hy]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem dualFiberPullbackEquiv_diag {A : Type*} [CommRing A] [Algebra R A] (x : DualNumber A) :
    dualFiberPullbackEquiv R A (FiberPullback.diag (TrivSqZeroExt.fstHom R A A) x) =
      inl x.fst + inr (x.snd, x.snd) := by
  apply TrivSqZeroExt.ext
  · change x.fst = x.fst + 0
    simp
  · apply Prod.ext
    · change x.snd = 0 + x.snd
      simp
    · change x.snd = 0 + x.snd
      simp

@[simp]
theorem dualFiberPullbackEquiv_swap {A : Type*} [CommRing A] [Algebra R A]
    (x : FiberPullback (TrivSqZeroExt.fstHom R A A)) :
    dualFiberPullbackEquiv R A (FiberPullback.swap (TrivSqZeroExt.fstHom R A A) x) =
      inl x.val.fst.fst + inr (x.val.snd.snd, x.val.fst.snd) := by
  apply TrivSqZeroExt.ext
  · change x.val.snd.fst = x.val.fst.fst + 0
    rw [add_zero]
    exact x.property.symm
  · apply Prod.ext
    · change x.val.snd.snd = 0 + x.val.snd.snd
      simp
    · change x.val.fst.snd = 0 + x.val.fst.snd
      simp

/-- The two square-zero generators `ε₁ = inr (1, 0)` and `ε₂ = inr (0, 1)` of
`TrivSqZeroExt A (A × A)` satisfy `ε₁² = ε₂² = ε₁ε₂ = 0`. -/
theorem dualFiberPullback_eps_relations {A : Type*} [CommRing A] :
    (inr (1, 0) : TrivSqZeroExt A (A × A)) * inr (1, 0) = 0 ∧
    (inr (0, 1) : TrivSqZeroExt A (A × A)) * inr (0, 1) = 0 ∧
    (inr (1, 0) : TrivSqZeroExt A (A × A)) * inr (0, 1) = 0 :=
  ⟨inr_mul_inr _ _ _, inr_mul_inr _ _ _, inr_mul_inr _ _ _⟩

end FiberPullbackComm

/-! ### Section 3: First-order iterate Leibniz law and chain deformations -/

section DualEndLift

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The first-order deformed endomorphism `T + ε δ` acting on `M × M` (modeling `M[ε]/(ε²)`)
by `(x, y) ↦ (T x, T y + δ x)`. -/
def dualEndLift (T δ : Module.End R M) : Module.End R (M × M) where
  toFun p := (T p.fst, T p.snd + δ p.fst)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' r p := by
    apply Prod.ext <;> simp

@[simp]
theorem dualEndLift_apply (T δ : Module.End R M) (x y : M) :
    dualEndLift T δ (x, y) = (T x, T y + δ x) :=
  rfl

/-- `dualEndLift T δ` uniquely determines both `T` and `δ`. -/
theorem dualEndLift_eq_iff {T₁ δ₁ T₂ δ₂ : Module.End R M} :
    dualEndLift T₁ δ₁ = dualEndLift T₂ δ₂ ↔ T₁ = T₂ ∧ δ₁ = δ₂ := by
  constructor
  · intro h
    constructor
    · ext x
      have hx := congrArg (fun f : Module.End R (M × M) ↦ (f (x, 0)).fst) h
      simpa using hx
    · ext x
      have hx := congrArg (fun f : Module.End R (M × M) ↦ (f (x, 0)).snd) h
      simpa using hx
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem dualEndLift_zero : dualEndLift (0 : Module.End R M) 0 = 0 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp

@[simp]
theorem dualEndLift_one : dualEndLift (1 : Module.End R M) 0 = 1 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp

theorem dualEndLift_add (T₁ δ₁ T₂ δ₂ : Module.End R M) :
    dualEndLift T₁ δ₁ + dualEndLift T₂ δ₂ = dualEndLift (T₁ + T₂) (δ₁ + δ₂) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  apply Prod.ext
  · simp
  · simp only [LinearMap.add_apply, dualEndLift_apply, Prod.snd_add]
    abel

/-- Composition law for first-order deformed endomorphisms:
`(T₁ + ε δ₁) ∘ (T₂ + ε δ₂) = (T₁ ∘ T₂) + ε (T₁ ∘ δ₂ + δ₁ ∘ T₂)`. -/
theorem dualEndLift_comp (T₁ δ₁ T₂ δ₂ : Module.End R M) :
    (dualEndLift T₁ δ₁) ∘ₗ (dualEndLift T₂ δ₂) =
      dualEndLift (T₁ ∘ₗ T₂) (T₁ ∘ₗ δ₂ + δ₁ ∘ₗ T₂) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  apply Prod.ext
  · simp
  · simp [add_assoc]

/-- Multiplicative form of `dualEndLift_comp` in `Module.End R (M × M)`. -/
theorem dualEndLift_mul (T₁ δ₁ T₂ δ₂ : Module.End R M) :
    dualEndLift T₁ δ₁ * dualEndLift T₂ δ₂ =
      dualEndLift (T₁ * T₂) (T₁ * δ₂ + δ₁ * T₂) :=
  dualEndLift_comp T₁ δ₁ T₂ δ₂

/-- The `n`-th iterate Leibniz sum `∑ j ∈ range n, T^j ∘ δ ∘ T^(n - 1 - j)`. -/
def iterateLeibniz (T δ : Module.End R M) (n : ℕ) : Module.End R M :=
  ∑ j ∈ Finset.range n, (T ^ j) ∘ₗ δ ∘ₗ (T ^ (n - 1 - j))

@[simp]
theorem iterateLeibniz_zero (T δ : Module.End R M) : iterateLeibniz T δ 0 = 0 := by
  simp [iterateLeibniz]

@[simp]
theorem iterateLeibniz_one (T δ : Module.End R M) : iterateLeibniz T δ 1 = δ := by
  ext x
  simp [iterateLeibniz]

theorem iterateLeibniz_two (T δ : Module.End R M) :
    iterateLeibniz T δ 2 = δ ∘ₗ T + T ∘ₗ δ := by
  ext x
  simp [iterateLeibniz, Finset.sum_range_succ]

theorem iterateLeibniz_succ (T δ : Module.End R M) (n : ℕ) :
    iterateLeibniz T δ (n + 1) = T ∘ₗ iterateLeibniz T δ n + δ ∘ₗ (T ^ n) := by
  ext x
  unfold iterateLeibniz
  rw [Finset.sum_range_succ']
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, pow_zero,
    Nat.add_sub_cancel, Nat.sub_zero, one_apply_eq_self, Nat.sub_add_eq, Nat.sub_right_comm,
    pow_succ', Module.End.mul_eq_comp]

/-- Endomorphism-level first-order iterate Leibniz law:
`(T + ε δ)^n = T^n + ε (∑ j < n, T^j ∘ δ ∘ T^(n - 1 - j))`. -/
theorem dualEndLift_pow (T δ : Module.End R M) (n : ℕ) :
    (dualEndLift T δ) ^ n = dualEndLift (T ^ n) (iterateLeibniz T δ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, dualEndLift_mul, ← pow_succ', iterateLeibniz_succ]
    rfl

/-- Exact first-order iterate Leibniz formula on elements of `M × M` for all `n : ℕ`. -/
theorem dualEndLift_pow_leibniz (T δ : Module.End R M) (n : ℕ) (x y : M) :
    ((dualEndLift T δ) ^ n) (x, y) =
      ((T ^ n) x,
        (T ^ n) y + ∑ j ∈ Finset.range n, (T ^ j) (δ ((T ^ (n - 1 - j)) x))) := by
  rw [dualEndLift_pow, dualEndLift_apply]
  congr 1
  simp [iterateLeibniz]

/-- First-order differential deformations `(d + ε δ)² = 0` are precisely degree-`+1` cocycles
`d² = 0` and `d ∘ δ + δ ∘ d = 0`. -/
theorem dualChainMap_sq_zero_iff (d δ : Module.End R M) :
    (dualEndLift d δ) ^ 2 = 0 ↔ d ^ 2 = 0 ∧ d ∘ₗ δ + δ ∘ₗ d = 0 := by
  rw [pow_two, dualEndLift_mul, ← pow_two, ← dualEndLift_zero, dualEndLift_eq_iff]
  rfl

/-- First-order commutation criterion: `T₁ + ε δ₁` commutes with `T₂ + ε δ₂` iff `T₁` commutes
with `T₂` and `T₁ ∘ δ₂ + δ₁ ∘ T₂ = T₂ ∘ δ₁ + δ₂ ∘ T₁`. -/
theorem dualEndLift_comm_iff (T₁ δ₁ T₂ δ₂ : Module.End R M) :
    Commute (dualEndLift T₁ δ₁) (dualEndLift T₂ δ₂) ↔
      Commute T₁ T₂ ∧ T₁ ∘ₗ δ₂ + δ₁ ∘ₗ T₂ = T₂ ∘ₗ δ₁ + δ₂ ∘ₗ T₁ := by
  simp only [Commute, SemiconjBy, dualEndLift_mul, dualEndLift_eq_iff]
  rfl

/-- The Koszul-signed first-order deformed endomorphism modeling `T + σ δ` where `σ` is an
odd-degree square-zero parameter anti-commuting with `T`: `(x, y) ↦ (T x, -T y + δ x)`. -/
def signedDualEndLift (T δ : Module.End R M) : Module.End R (M × M) where
  toFun p := (T p.fst, -T p.snd + δ p.fst)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add]
      abel
  map_smul' r p := by
    apply Prod.ext <;> simp

@[simp]
theorem signedDualEndLift_apply (T δ : Module.End R M) (x y : M) :
    signedDualEndLift T δ (x, y) = (T x, -T y + δ x) :=
  rfl

/-- The Koszul-signed iterate Leibniz sum `∑ j ∈ range n, (-1)^j • (T^j ∘ δ ∘ T^(n - 1 - j))`
appearing in Paper X, Lemma 12.5, eq. `(12.2)`. -/
def koszulIterateLeibniz (T δ : Module.End R M) (n : ℕ) : Module.End R M :=
  ∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j) • ((T ^ j) ∘ₗ δ ∘ₗ (T ^ (n - 1 - j)))

@[simp]
theorem koszulIterateLeibniz_zero (T δ : Module.End R M) :
    koszulIterateLeibniz T δ 0 = 0 := by
  simp [koszulIterateLeibniz]

@[simp]
theorem koszulIterateLeibniz_one (T δ : Module.End R M) :
    koszulIterateLeibniz T δ 1 = δ := by
  ext x
  simp [koszulIterateLeibniz]

theorem koszulIterateLeibniz_two (T δ : Module.End R M) :
    koszulIterateLeibniz T δ 2 = δ ∘ₗ T - T ∘ₗ δ := by
  ext x
  simp [koszulIterateLeibniz, Finset.sum_range_succ, sub_eq_add_neg]

theorem koszulIterateLeibniz_succ (T δ : Module.End R M) (n : ℕ) :
    koszulIterateLeibniz T δ (n + 1) =
      -(T ∘ₗ koszulIterateLeibniz T δ n) + δ ∘ₗ (T ^ n) := by
  ext x
  unfold koszulIterateLeibniz
  rw [Finset.sum_range_succ']
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, map_sum, ← Finset.sum_neg_distrib, pow_zero, one_zsmul,
    Nat.add_sub_cancel, Nat.sub_zero, one_apply_eq_self, Nat.sub_add_eq, Nat.sub_right_comm,
    pow_succ', Module.End.mul_eq_comp, neg_one_mul, neg_zsmul, map_zsmul]

/-- Exact Koszul-signed iterate Leibniz law for `signedDualEndLift T δ` for all `n : ℕ`
(Paper X, Lemma 12.5, eq. `(12.2)`). -/
theorem signedDualEndLift_pow_leibniz (T δ : Module.End R M) (n : ℕ) (x y : M) :
    ((signedDualEndLift T δ) ^ n) (x, y) =
      ((T ^ n) x,
        ((-1 : ℤ) ^ n) • (T ^ n) y + koszulIterateLeibniz T δ n x) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, signedDualEndLift_apply]
    apply Prod.ext
    · rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    · simp only [koszulIterateLeibniz_succ, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, pow_succ', Module.End.mul_eq_comp, map_add, map_zsmul, neg_add,
        neg_one_mul, neg_zsmul]
      abel

/-- For an odd-degree deformation `d + σ δ`, `(signedDualEndLift d δ)² = 0` iff `d² = 0` and
`d ∘ δ = δ ∘ d`. -/
theorem signedDualEndLift_sq_zero_iff (d δ : Module.End R M) :
    (signedDualEndLift d δ) ^ 2 = 0 ↔ d ^ 2 = 0 ∧ d ∘ₗ δ = δ ∘ₗ d := by
  constructor
  · intro h
    constructor
    · ext x
      have hx := congrArg (fun f : Module.End R (M × M) ↦ (f (x, 0)).fst) h
      rw [signedDualEndLift_pow_leibniz] at hx
      simpa using hx
    · ext x
      have hx := congrArg (fun f : Module.End R (M × M) ↦ (f (x, 0)).snd) h
      rw [signedDualEndLift_pow_leibniz, koszulIterateLeibniz_two] at hx
      simp only [map_zero, smul_zero, zero_add, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, Prod.snd_zero] at hx
      exact (sub_eq_zero.mp hx).symm
  · rintro ⟨hd, hcomm⟩
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · rw [signedDualEndLift_pow_leibniz]
      simp [hd]
    · rw [signedDualEndLift_pow_leibniz, koszulIterateLeibniz_two]
      simp [hd, hcomm]

/-- Left/right sandwiching of `iterateLeibniz` by arbitrary linear maps `f, g`. -/
theorem comp_iterateLeibniz_comp {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    [Module R N] [Module R P] (f : M →ₗ[R] P) (g : N →ₗ[R] M)
    (T δ : Module.End R M) (n : ℕ) :
    f ∘ₗ iterateLeibniz T δ n ∘ₗ g =
      ∑ j ∈ Finset.range n, f ∘ₗ (T ^ j) ∘ₗ δ ∘ₗ (T ^ (n - 1 - j)) ∘ₗ g := by
  ext x
  unfold iterateLeibniz
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

/-- Left/right sandwiching of `koszulIterateLeibniz` by arbitrary linear maps `f, g`, matching
Paper X, Lemma 12.5, eq. `(12.2)`. -/
theorem comp_koszulIterateLeibniz_comp {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    [Module R N] [Module R P] (f : M →ₗ[R] P) (g : N →ₗ[R] M)
    (T δ : Module.End R M) (n : ℕ) :
    f ∘ₗ koszulIterateLeibniz T δ n ∘ₗ g =
      ∑ j ∈ Finset.range n,
        ((-1 : ℤ) ^ j) • (f ∘ₗ (T ^ j) ∘ₗ δ ∘ₗ (T ^ (n - 1 - j)) ∘ₗ g) := by
  ext x
  unfold koszulIterateLeibniz
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]

/-- If `e : M ≃ₗ[R] M` is an invertible linear endomorphism, then `e + ε δ` is invertible with
exact inverse `e⁻¹ - ε (e⁻¹ ∘ δ ∘ e⁻¹)`. -/
def dualEndLiftEquiv (e : M ≃ₗ[R] M) (δ : Module.End R M) : (M × M) ≃ₗ[R] (M × M) :=
  LinearEquiv.ofLinearMap
    (dualEndLift e.toLinearMap δ)
    (dualEndLift e.symm.toLinearMap (-(e.symm.toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap)))
    (by
      rw [dualEndLift_comp]
      have he : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := e.comp_symm
      rw [he, LinearMap.comp_neg, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, he,
        LinearMap.id_comp, neg_add_cancel]
      exact dualEndLift_one)
    (by
      rw [dualEndLift_comp]
      have he : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := e.symm_comp
      rw [he, LinearMap.neg_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, he,
        LinearMap.comp_id, add_neg_cancel]
      exact dualEndLift_one)

@[simp]
theorem dualEndLiftEquiv_toLinearMap (e : M ≃ₗ[R] M) (δ : Module.End R M) :
    (dualEndLiftEquiv e δ).toLinearMap = dualEndLift e.toLinearMap δ :=
  rfl

@[simp]
theorem dualEndLiftEquiv_symm_toLinearMap (e : M ≃ₗ[R] M) (δ : Module.End R M) :
    (dualEndLiftEquiv e δ).symm.toLinearMap =
      dualEndLift e.symm.toLinearMap (-(e.symm.toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap)) :=
  rfl

/-- If `T : Module.End R M` is a unit, then `dualEndLift T δ` is a unit with explicit inverse
`dualEndLift T⁻¹ (-(T⁻¹ ∘ δ ∘ T⁻¹))`. -/
theorem dualEndLift_isUnit_of_isUnit {T : Module.End R M} (hT : IsUnit T) (δ : Module.End R M) :
    IsUnit (dualEndLift T δ) := by
  rcases hT with ⟨u, rfl⟩
  let e : M ≃ₗ[R] M :=
    LinearEquiv.ofLinearMap (u : Module.End R M) (↑u⁻¹ : Module.End R M) u.mul_inv u.inv_mul
  refine ⟨⟨dualEndLift (u : Module.End R M) δ,
      (dualEndLiftEquiv e δ).symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · exact (dualEndLiftEquiv e δ).comp_symm
  · exact (dualEndLiftEquiv e δ).symm_comp

/-- `dualEndLift T δ` is invertible in `Module.End R (M × M)` if and only if `T` is invertible in
`Module.End R M`. -/
theorem dualEndLift_isUnit_iff (T δ : Module.End R M) :
    IsUnit (dualEndLift T δ) ↔ IsUnit T := by
  refine ⟨?_, fun hT ↦ dualEndLift_isUnit_of_isUnit hT δ⟩
  rintro ⟨u, hu⟩
  let U : Module.End R (M × M) := ↑u⁻¹
  have hTU : dualEndLift T δ ∘ₗ U = 1 := by
    change dualEndLift T δ * U = 1
    rw [← hu]
    exact u.mul_inv
  have hUT : U ∘ₗ dualEndLift T δ = 1 := by
    change U * dualEndLift T δ = 1
    rw [← hu]
    exact u.inv_mul
  let A : Module.End R M := LinearMap.fst R M M ∘ₗ U ∘ₗ LinearMap.inl R M M
  let D : Module.End R M := LinearMap.snd R M M ∘ₗ U ∘ₗ LinearMap.inr R M M
  have hTA : T * A = 1 := by
    ext x
    have h := LinearMap.congr_fun hTU (x, 0)
    exact congrArg Prod.fst h
  have hDT : D * T = 1 := by
    ext y
    have h := LinearMap.congr_fun hUT (0, y)
    have hy := congrArg Prod.snd h
    simpa [D] using hy
  have hDA : D = A := by
    calc D = D * 1 := (mul_one D).symm
      _ = D * (T * A) := by rw [hTA]
      _ = (D * T) * A := (mul_assoc D T A).symm
      _ = 1 * A := by rw [hDT]
      _ = A := one_mul A
  rw [hDA] at hDT
  exact ⟨⟨T, A, hTA, hDT⟩, rfl⟩

end DualEndLift

/-! ### Section 4: Central idempotent lifting and uniqueness through square-zero ideals -/

section IdempotentLifting

variable {S : Type*} [Ring S]

/-- The Newton-step idempotent lifting polynomial `e' := 3e² - 2e³`. -/
def idempotentLift (e : S) : S :=
  3 * e ^ 2 - 2 * e ^ 3

/-- Exact remainder formula `e' - e = (1 - 2e)(e² - e)` in any ring. -/
theorem idempotentLift_sub_self (e : S) :
    idempotentLift e - e = (1 - 2 * e) * (e ^ 2 - e) := by
  unfold idempotentLift
  noncomm_ring

/-- Exact idempotency defect `(e')² - e' = (4e² - 4e - 3)(e² - e)²` in any ring. -/
theorem idempotentLift_sq_sub_self (e : S) :
    idempotentLift e ^ 2 - idempotentLift e = (4 * e ^ 2 - 4 * e - 3) * (e ^ 2 - e) ^ 2 := by
  unfold idempotentLift
  noncomm_ring

/-- `idempotentLift` fixes every genuine idempotent. -/
theorem idempotentLift_eq_self {e : S} (he : IsIdempotentElem e) :
    idempotentLift e = e := by
  have hsub : e ^ 2 - e = 0 := by rw [pow_two, he.eq, sub_self]
  have h := idempotentLift_sub_self e
  rw [hsub, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Lifting formula through any square-zero ideal `I`: if `e² - e ∈ I`, then
`e' = 3e² - 2e³` is an exact idempotent satisfying `e' - e ∈ I`. -/
theorem idempotent_lift_formula (I : Ideal S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {e : S} (he : e ^ 2 - e ∈ I) :
    IsIdempotentElem (idempotentLift e) ∧ idempotentLift e - e ∈ I := by
  constructor
  · have hsq : (e ^ 2 - e) ^ 2 = 0 := by
      rw [pow_two]
      exact hI _ he _ he
    have h := idempotentLift_sq_sub_self e
    rw [hsq, mul_zero] at h
    rw [IsIdempotentElem, ← pow_two]
    exact sub_eq_zero.mp h
  · rw [idempotentLift_sub_self]
    exact I.mul_mem_left (1 - 2 * e) he

/-- Any element commuting with `e` also commutes with `idempotentLift e`. -/
theorem idempotentLift_commute {e s : S} (h : Commute e s) :
    Commute (idempotentLift e) s := by
  unfold idempotentLift
  exact ((Commute.ofNat_left 3 s).mul_left (h.pow_left 2)).sub_left
    ((Commute.ofNat_left 2 s).mul_left (h.pow_left 3))

/-- Centrality is preserved by `idempotentLift`: if `e ∈ Subring.center S`, then
`3e² - 2e³ ∈ Subring.center S`. -/
theorem idempotent_lift_central {e : S} (he : e ∈ Subring.center S) :
    idempotentLift e ∈ Subring.center S := by
  rw [Subring.mem_center_iff]
  intro s
  exact (idempotentLift_commute (Subring.mem_center_iff.mp he s).symm).symm

/-- Uniqueness of commuting idempotent lifts through square-zero elements (valid in every ring,
with no characteristic or `2`-invertibility hypothesis): if `e₁, e₂` are idempotents with
`(e₁ - e₂)² = 0` and `e₁` commutes with `e₁ - e₂`, then `e₁ = e₂`. -/
theorem central_idempotent_lift_unique {e₁ e₂ : S}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (hsq : (e₁ - e₂) * (e₁ - e₂) = 0) (hcomm : Commute e₁ (e₁ - e₂)) :
    e₁ = e₂ := by
  set d := e₁ - e₂ with hd_def
  have he₂ : e₂ = e₁ - d := by simp [hd_def]
  have hstep : e₁ - d = e₁ - (e₁ * d + e₁ * d) := by
    calc e₁ - d = e₂ := he₂.symm
      _ = e₂ * e₂ := h₂.eq.symm
      _ = (e₁ - d) * (e₁ - d) := by rw [he₂]
      _ = e₁ * e₁ - e₁ * d - d * e₁ + d * d := by noncomm_ring
      _ = e₁ - e₁ * d - e₁ * d + 0 := by rw [h₁.eq, hcomm.eq, hsq]
      _ = e₁ - (e₁ * d + e₁ * d) := by abel
  have hd_eq : d = e₁ * d + e₁ * d := sub_right_inj.mp hstep
  have he₁d : e₁ * d = d := by
    calc e₁ * d = e₁ * (e₁ * d + e₁ * d) := by conv_lhs => rw [hd_eq]
      _ = (e₁ * e₁) * d + (e₁ * e₁) * d := by rw [mul_add, ← mul_assoc]
      _ = e₁ * d + e₁ * d := by rw [h₁.eq]
      _ = d := hd_eq.symm
  have h2d : d = d + d := by
    calc d = e₁ * d + e₁ * d := hd_eq
      _ = d + d := by rw [he₁d]
  have hd0 : d = 0 := by
    have h := add_left_cancel (show d + 0 = d + d by rw [add_zero]; exact h2d)
    exact h.symm
  exact sub_eq_zero.mp hd0

/-- Uniqueness of central idempotent lifts through a square-zero ideal `I`. -/
theorem central_idempotent_lift_unique_of_mem (I : Ideal S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {e₁ e₂ : S}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (hdiff : e₁ - e₂ ∈ I) (hc : e₁ ∈ Subring.center S) :
    e₁ = e₂ :=
  central_idempotent_lift_unique h₁ h₂ (hI _ hdiff _ hdiff)
    ((Subring.mem_center_iff.mp hc (e₁ - e₂)).symm)

/-- In any (possibly noncommutative) ring, two idempotents `e₁, e₂` whose difference `d = e₂ - e₁`
squares to zero are conjugate by the explicit unit `1 + (e₁ d - d e₁)`. -/
theorem idempotent_lift_conj {e₁ e₂ : S}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (hsq : (e₂ - e₁) * (e₂ - e₁) = 0) :
    let a := e₁ * (e₂ - e₁) - (e₂ - e₁) * e₁
    (1 - a) * (1 + a) = 1 ∧ (1 + a) * (1 - a) = 1 ∧ (1 - a) * e₁ * (1 + a) = e₂ := by
  set d := e₂ - e₁ with hd_def
  set a := e₁ * d - d * e₁ with ha_def
  have he₂ : e₂ = e₁ + d := by simp [hd_def]
  have hed : e₁ * d + d * e₁ = d := by
    have h : e₁ + d = e₁ + (e₁ * d + d * e₁) := by
      calc e₁ + d = e₂ := he₂.symm
        _ = e₂ * e₂ := h₂.eq.symm
        _ = (e₁ + d) * (e₁ + d) := by rw [he₂]
        _ = e₁ * e₁ + (e₁ * d + d * e₁) + d * d := by noncomm_ring
        _ = e₁ + (e₁ * d + d * e₁) := by rw [h₁.eq, hsq, add_zero]
    exact (add_left_cancel h).symm
  have hede : e₁ * d * e₁ = 0 := by
    have h : e₁ * d * e₁ + e₁ * d * e₁ = e₁ * d * e₁ := by
      calc e₁ * d * e₁ + e₁ * d * e₁
          = e₁ * (e₁ * d + d * e₁) * e₁ := by
            simp only [mul_add, add_mul, ← mul_assoc, h₁.eq]
            simp only [mul_assoc, h₁.eq]
        _ = e₁ * d * e₁ := by rw [hed]
    exact add_left_cancel (by rw [add_zero]; exact h)
  have hded : d * e₁ * d = 0 := by
    have h1 : e₁ * d = d - d * e₁ := eq_sub_of_add_eq hed
    calc d * e₁ * d = d * (e₁ * d) := mul_assoc d e₁ d
      _ = d * (d - d * e₁) := by rw [h1]
      _ = d * d - (d * d) * e₁ := by rw [mul_sub, ← mul_assoc]
      _ = 0 := by rw [hsq, zero_mul, sub_self]
  have hae : a * e₁ = -(d * e₁) := by
    rw [ha_def, sub_mul, hede, mul_assoc, h₁.eq, zero_sub]
  have hea : e₁ * a = e₁ * d := by
    rw [ha_def, mul_sub, ← mul_assoc, h₁.eq, ← mul_assoc, hede, sub_zero]
  have haa : a * a = 0 := by
    have hsplit : (e₁ * d - d * e₁) * d = e₁ * (d * d) - d * e₁ * d := by noncomm_ring
    calc a * a = a * (e₁ * d - d * e₁) := by rw [ha_def]
      _ = (a * e₁) * d - (a * d) * e₁ := by rw [mul_sub, mul_assoc, mul_assoc]
      _ = -(d * e₁) * d - ((e₁ * d - d * e₁) * d) * e₁ := by rw [hae, ha_def]
      _ = -(d * e₁ * d) - (e₁ * (d * d) - d * e₁ * d) * e₁ := by rw [neg_mul, hsplit]
      _ = 0 := by rw [hded, hsq, mul_zero, sub_self, zero_mul, neg_zero, sub_self]
  have haea : a * e₁ * a = 0 := by
    calc a * e₁ * a = (-(d * e₁)) * a := by rw [hae]
      _ = -(d * (e₁ * a)) := by rw [neg_mul, mul_assoc]
      _ = -(d * (e₁ * d)) := by rw [hea]
      _ = -(d * e₁ * d) := by rw [mul_assoc]
      _ = 0 := by rw [hded, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · calc (1 - a) * (1 + a) = 1 - a * a := by noncomm_ring
      _ = 1 := by rw [haa, sub_zero]
  · calc (1 + a) * (1 - a) = 1 - a * a := by noncomm_ring
      _ = 1 := by rw [haa, sub_zero]
  · calc (1 - a) * e₁ * (1 + a)
        = e₁ - a * e₁ + e₁ * a - a * e₁ * a := by noncomm_ring
      _ = e₁ - -(d * e₁) + e₁ * d - 0 := by rw [haea, hae, hea]
      _ = e₁ + (e₁ * d + d * e₁) := by abel
      _ = e₁ + d := by rw [hed]
      _ = e₂ := he₂.symm

/-- Pairwise orthogonality is preserved by `idempotentLift`: if `e₁` and `e₂` commute and
`(e₁ * e₂)² = 0`, then `idempotentLift e₁ * idempotentLift e₂ = 0`. -/
theorem idempotentLift_mul_eq_zero {e₁ e₂ : S}
    (hc : Commute e₁ e₂) (hsq : (e₁ * e₂) ^ 2 = 0) :
    idempotentLift e₁ * idempotentLift e₂ = 0 := by
  have h1 : idempotentLift e₁ = (3 - 2 * e₁) * e₁ ^ 2 := by
    unfold idempotentLift
    noncomm_ring
  have h2 : idempotentLift e₂ = (3 - 2 * e₂) * e₂ ^ 2 := by
    unfold idempotentLift
    noncomm_ring
  have hcomm_fac : Commute (e₁ ^ 2) (3 - 2 * e₂) :=
    ((Commute.ofNat_right (e₁ ^ 2) 3).sub_right
      ((Commute.ofNat_right (e₁ ^ 2) 2).mul_right (hc.pow_left 2)))
  have hpow : e₁ ^ 2 * e₂ ^ 2 = (e₁ * e₂) ^ 2 := (hc.mul_pow 2).symm
  rw [h1, h2, mul_assoc, ← mul_assoc (e₁ ^ 2), hcomm_fac.eq, mul_assoc, hpow, hsq, mul_zero,
    mul_zero]

end IdempotentLifting

section CommIdempotentLifting

variable {S : Type*} [CommRing S]

/-- Commutative-ring version of `idempotent_lift_formula` using `I ^ 2 = ⊥`. -/
theorem idempotent_lift_formula_of_sq_eq_bot (I : Ideal S) (hI : I ^ 2 = ⊥) {e : S}
    (he : e ^ 2 - e ∈ I) :
    IsIdempotentElem (idempotentLift e) ∧ idempotentLift e - e ∈ I :=
  idempotent_lift_formula I
    (fun x hx y hy ↦ by
      have hxy : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
      rwa [hI, Ideal.mem_bot] at hxy)
    he

/-- In a commutative ring, idempotent lifts through a square-zero ideal `I` are unique. -/
theorem commRing_idempotent_lift_unique (I : Ideal S) (hI : I ^ 2 = ⊥) {e₁ e₂ : S}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) (hdiff : e₁ - e₂ ∈ I) :
    e₁ = e₂ := by
  have hsq : (e₁ - e₂) * (e₁ - e₂) = 0 := by
    have hmem : (e₁ - e₂) * (e₁ - e₂) ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hdiff hdiff
    rwa [hI, Ideal.mem_bot] at hmem
  exact central_idempotent_lift_unique h₁ h₂ hsq (Commute.all e₁ (e₁ - e₂))

/-- Complete systems of orthogonal idempotents lift uniquely through any square-zero ideal `I`:
if `e : ι → S` is an approximate complete orthogonal idempotent system modulo `I`, then
`e' i := idempotentLift (e i)` is the unique family of idempotents congruent to `e` modulo `I`,
and it is automatically pairwise orthogonal and sums to `1`. -/
theorem orthogonal_idempotent_lift {ι : Type*} [Fintype ι] (I : Ideal S) (hI : I ^ 2 = ⊥)
    (e : ι → S)
    (hidem : ∀ i, e i ^ 2 - e i ∈ I)
    (horth : ∀ i j, i ≠ j → e i * e j ∈ I)
    (hsum : (∑ i, e i) - 1 ∈ I) :
    let e' := fun i ↦ idempotentLift (e i)
    (∀ i, IsIdempotentElem (e' i)) ∧
    (∀ i, e' i - e i ∈ I) ∧
    (∀ i j, i ≠ j → e' i * e' j = 0) ∧
    (∑ i, e' i = 1) ∧
    (∀ f : ι → S, (∀ i, IsIdempotentElem (f i)) → (∀ i, f i - e i ∈ I) → f = e') := by
  intro e'
  have hlift : ∀ i, IsIdempotentElem (e' i) ∧ e' i - e i ∈ I :=
    fun i ↦ idempotent_lift_formula_of_sq_eq_bot I hI (hidem i)
  have horth' : ∀ i j, i ≠ j → e' i * e' j = 0 := by
    intro i j hij
    have hsq : (e i * e j) ^ 2 = 0 := by
      have hmem : (e i * e j) ^ 2 ∈ I ^ 2 := by
        rw [pow_two, pow_two]
        exact Ideal.mul_mem_mul (horth i j hij) (horth i j hij)
      rwa [hI, Ideal.mem_bot] at hmem
    exact idempotentLift_mul_eq_zero (Commute.all _ _) hsq
  have hsum_idem : IsIdempotentElem (∑ i, e' i) := by
    rw [IsIdempotentElem, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact (hlift i).1.eq
    · intro j _ hji
      exact horth' i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsum_mem : (∑ i, e' i) - 1 ∈ I := by
    have hdecomp : (∑ i, e' i) - 1 = (∑ i, (e' i - e i)) + ((∑ i, e i) - 1) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hdecomp]
    exact I.add_mem (I.sum_mem fun i _ ↦ (hlift i).2) hsum
  have hsum_eq : ∑ i, e' i = 1 :=
    commRing_idempotent_lift_unique I hI hsum_idem IsIdempotentElem.one hsum_mem
  have huniq : ∀ f : ι → S,
      (∀ i, IsIdempotentElem (f i)) → (∀ i, f i - e i ∈ I) → f = e' := by
    intro f hf hfe
    ext i
    have hdiff : f i - e' i ∈ I := by
      have h : f i - e' i = (f i - e i) - (e' i - e i) := by ring
      rw [h]
      exact I.sub_mem (hfe i) (hlift i).2
    exact commRing_idempotent_lift_unique I hI (hf i) (hlift i).1 hdiff
  exact ⟨fun i ↦ (hlift i).1, fun i ↦ (hlift i).2, horth', hsum_eq, huniq⟩

end CommIdempotentLifting

section FiberPullbackIdempotent

variable {R B C : Type*} [CommRing R]

/-- Noncommutative specialization: in `FiberPullback π` with square-zero kernel, any central
idempotent lies on the diagonal (`fst = snd` and fixed by `swap`). -/
theorem fiberPullback_central_idempotent_eq_diag [Ring B] [Ring C]
    [Algebra R B] [Algebra R C] (π : B →ₐ[R] C)
    (hπ : ∀ a ∈ RingHom.ker (π : B →+* C), ∀ b ∈ RingHom.ker (π : B →+* C), a * b = 0)
    {x : FiberPullback π} (hx : IsIdempotentElem x)
    (hc : x ∈ Subring.center (FiberPullback π)) :
    x = FiberPullback.diag π (FiberPullback.fst π x) := by
  have hdiag : IsIdempotentElem (FiberPullback.diag π (FiberPullback.fst π x)) :=
    hx.map ((FiberPullback.diag π).comp (FiberPullback.fst π))
  have hdiff : x - FiberPullback.diag π (FiberPullback.fst π x) ∈
      RingHom.ker (FiberPullback.fst π : FiberPullback π →+* B) := by
    change FiberPullback.fst π (x - FiberPullback.diag π (FiberPullback.fst π x)) = 0
    rw [map_sub, FiberPullback.fst_diag, sub_self]
  exact central_idempotent_lift_unique_of_mem
    (RingHom.ker (FiberPullback.fst π : FiberPullback π →+* B))
    (fun a ha b hb ↦ FiberPullback.ker_fst_mul_eq_zero π hπ ha hb) hx hdiag hdiff hc

/-- In a commutative fiber-product pullback `FiberPullback π` with `(ker π)² = ⊥`, every
idempotent `x` lies on the diagonal `diag π (fst π x)` (hence `fst π x = snd π x` and
`swap π x = x`). -/
theorem fiberPullback_idempotent_eq_diag [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (π : B →ₐ[R] C)
    (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥)
    {x : FiberPullback π} (hx : IsIdempotentElem x) :
    x = FiberPullback.diag π (FiberPullback.fst π x) := by
  have hdiag : IsIdempotentElem (FiberPullback.diag π (FiberPullback.fst π x)) :=
    hx.map ((FiberPullback.diag π).comp (FiberPullback.fst π))
  have hdiff : x - FiberPullback.diag π (FiberPullback.fst π x) ∈
      RingHom.ker (FiberPullback.fst π : FiberPullback π →+* B) := by
    change FiberPullback.fst π (x - FiberPullback.diag π (FiberPullback.fst π x)) = 0
    rw [map_sub, FiberPullback.fst_diag, sub_self]
  exact commRing_idempotent_lift_unique
    (RingHom.ker (FiberPullback.fst π : FiberPullback π →+* B))
    (FiberPullback.ker_fst_sq_zero π hπ) hx hdiag hdiff

/-- Specialization of idempotent lifting to `FiberPullback π` when `(ker π)² = ⊥`:
any `x : FiberPullback π` whose first projection `fst π x` is idempotent lifts uniquely via
`idempotentLift x` to an idempotent of `FiberPullback π`, which equals `diag π (fst π x)`. -/
theorem fiberPullback_idempotent_lift [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (π : B →ₐ[R] C)
    (hπ : (RingHom.ker (π : B →+* C)) ^ 2 = ⊥)
    {x : FiberPullback π} (hx : IsIdempotentElem (FiberPullback.fst π x)) :
    IsIdempotentElem (idempotentLift x) ∧
    FiberPullback.fst π (idempotentLift x) = FiberPullback.fst π x ∧
    idempotentLift x = FiberPullback.diag π (FiberPullback.fst π x) ∧
    ∀ y : FiberPullback π, IsIdempotentElem y →
      FiberPullback.fst π y = FiberPullback.fst π x → y = idempotentLift x := by
  have hmem : x ^ 2 - x ∈ RingHom.ker (FiberPullback.fst π : FiberPullback π →+* B) := by
    change FiberPullback.fst π (x ^ 2 - x) = 0
    rw [map_sub, map_pow, pow_two, hx.eq, sub_self]
  have hlift := idempotent_lift_formula_of_sq_eq_bot
    (RingHom.ker (FiberPullback.fst π : FiberPullback π →+* B))
    (FiberPullback.ker_fst_sq_zero π hπ) hmem
  have hfst : FiberPullback.fst π (idempotentLift x) = FiberPullback.fst π x := by
    have h0 : FiberPullback.fst π (idempotentLift x - x) = 0 := hlift.2
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hdiag : idempotentLift x = FiberPullback.diag π (FiberPullback.fst π x) := by
    rw [← hfst]
    exact fiberPullback_idempotent_eq_diag π hπ hlift.1
  refine ⟨hlift.1, hfst, hdiag, fun y hy hyfst ↦ ?_⟩
  rw [hdiag, ← hyfst]
  exact fiberPullback_idempotent_eq_diag π hπ hy

end FiberPullbackIdempotent

end ExoticS4.SquareZeroPullback
