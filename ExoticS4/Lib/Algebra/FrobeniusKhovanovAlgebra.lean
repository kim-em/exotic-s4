/-
Karoubi envelope idempotents, general root/discriminant splitting, and Lee specialization
for `KhFrobEq R h t` and `KhFrob R T` (Paper F Lem. 2.2, l.1198–1368; Paper X §4 & §7.2).
-/
module

public import ExoticS4.Lib.Algebra.KhovanovFrobenius

/-!
# Karoubi Envelope Idempotents and Lee Specialization

Continuing `ExoticS4.Lib.Algebra.KhovanovFrobenius` (and publicly re-exporting the symmetric
Frobenius and Khovanov / Bar-Natan algebra library): constructs `rootFrobEquivProd`,
`discSqrtFrobEquivProd`, Lee idempotents `leeIdemPos`/`leeIdemNeg`, `khFrobLeeFrobEquivProd`,
and `khFrob_lee_maschke_splitting` (Paper F Lem. 2.2, l.1198–1368).
-/

@[expose] public noncomputable section

namespace ExoticS4.FrobeniusKhovanovAlgebra

open TensorProduct LinearMap
open scoped Polynomial

namespace KhFrobEq

/-! ### Section 9: Karoubi envelope idempotents, general splitting, and Lee specialization -/

section KaroubiSplitting

variable {R : Type*} [CommRing R] {h t : R}

/-- First Karoubi idempotent `e_α = u⁻¹ • (X - β • 1)` associated to a factorization
`X² - h X - t = (X - α)(X - β)` with `u = α - β` invertible. -/
def karoubiIdem₁ (u : Rˣ) (β : R) : KhFrobEq R h t :=
  (↑u⁻¹ : R) • (X - β • (1 : KhFrobEq R h t))

/-- Second Karoubi idempotent `e_β = u⁻¹ • (α • 1 - X)` associated to a factorization
`X² - h X - t = (X - α)(X - β)` with `u = α - β` invertible. -/
def karoubiIdem₂ (u : Rˣ) (α : R) : KhFrobEq R h t :=
  (↑u⁻¹ : R) • (α • (1 : KhFrobEq R h t) - X)

theorem karoubiIdem₁_add_idem₂ {α β : R} (u : Rˣ) (hu : (u : R) = α - β) :
    karoubiIdem₁ (h := h) (t := t) u β + karoubiIdem₂ u α = 1 := by
  ext
  · simp only [karoubiIdem₁, karoubiIdem₂, c₀_add, c₀_smul, c₀_sub, c₀_X, c₀_one, mul_one,
      zero_sub, sub_zero]
    calc
      (↑u⁻¹ : R) * -β + (↑u⁻¹ : R) * α = (↑u⁻¹ : R) * (α - β) := by ring
      _ = (↑u⁻¹ : R) * (u : R) := by rw [hu]
      _ = 1 := Units.inv_mul u
  · simp [karoubiIdem₁, karoubiIdem₂]

theorem karoubiIdem₁_mul_idem₂ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₁ (h := h) (t := t) u β * karoubiIdem₂ u α = 0 := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  ext <;> simp only [karoubiIdem₁, karoubiIdem₂, c₀_mul, c₁_mul, c₀_smul, c₁_smul, c₀_sub,
    c₁_sub, c₀_X, c₁_X, c₀_one, c₁_one, c₀_zero, c₁_zero, mul_one, mul_zero, zero_sub, sub_zero,
    ← hsum, ht] <;> ring

theorem karoubiIdem₂_mul_idem₁ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₂ (h := h) (t := t) u α * karoubiIdem₁ u β = 0 := by
  rw [mul_comm]
  exact karoubiIdem₁_mul_idem₂ u hsum hprod

theorem karoubiIdem₁_mul_self {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₁ (h := h) (t := t) u β * karoubiIdem₁ u β = karoubiIdem₁ u β := by
  have h1 := congrArg (karoubiIdem₁ (h := h) (t := t) u β * ·)
    (karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu)
  rw [mul_add, karoubiIdem₁_mul_idem₂ u hsum hprod, add_zero, mul_one] at h1
  exact h1

theorem karoubiIdem₂_mul_self {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₂ (h := h) (t := t) u α * karoubiIdem₂ u α = karoubiIdem₂ u α := by
  have h1 := congrArg (karoubiIdem₂ (h := h) (t := t) u α * ·)
    (karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu)
  rw [mul_add, karoubiIdem₂_mul_idem₁ u hsum hprod, zero_add, mul_one] at h1
  exact h1

theorem X_mul_karoubiIdem₁ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    X * karoubiIdem₁ (h := h) (t := t) u β = α • karoubiIdem₁ u β := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  ext <;> simp only [karoubiIdem₁, c₀_mul, c₁_mul, c₀_smul, c₁_smul, c₀_sub, c₁_sub, c₀_X, c₁_X,
    c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero, ← hsum, ht] <;> ring

theorem X_mul_karoubiIdem₂ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    X * karoubiIdem₂ (h := h) (t := t) u α = β • karoubiIdem₂ u α := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  ext <;> simp only [karoubiIdem₂, c₀_mul, c₁_mul, c₀_smul, c₁_smul, c₀_sub, c₁_sub, c₀_X, c₁_X,
    c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero, ← hsum, ht] <;> ring

theorem X_eq_karoubi_combo {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    (X : KhFrobEq R h t) = α • karoubiIdem₁ u β + β • karoubiIdem₂ u α := by
  have h1 := congrArg (X * ·) (karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu)
  rw [mul_add, mul_one, X_mul_karoubiIdem₁ u hsum hprod, X_mul_karoubiIdem₂ u hsum hprod] at h1
  exact h1.symm

theorem counit_karoubiIdem₁ (u : Rˣ) (β : R) :
    (frob R h t).counit (karoubiIdem₁ u β) = (↑u⁻¹ : R) := by
  simp [karoubiIdem₁]

theorem counit_karoubiIdem₂ (u : Rˣ) (α : R) :
    (frob R h t).counit (karoubiIdem₂ u α) = -(↑u⁻¹ : R) := by
  simp [karoubiIdem₂]

/-- Comultiplication of the first Karoubi idempotent:
`Δ(e_α) = (α - β) • (e_α ⊗ₜ e_α)`. -/
theorem frobComul_karoubiIdem₁ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    (frob R h t).frobComul (karoubiIdem₁ u β) =
      (u : R) • (karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β) := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
  have hL : (frob R h t).frobComul (karoubiIdem₁ u β) =
      (↑u⁻¹ : R) • (X ⊗ₜ[R] X - β • (X ⊗ₜ[R] (1 : KhFrobEq R h t)) -
        β • ((1 : KhFrobEq R h t) ⊗ₜ[R] X) + (β * β) • ((1 : KhFrobEq R h t) ⊗ₜ[R] 1)) := by
    rw [karoubiIdem₁, map_smul, map_sub, map_smul, frob_frobComul_X, frob_frobComul_one]
    congr 1
    have hcoeff : t + β * h = β * β := by rw [ht, ← hsum]; ring
    rw [← hcoeff]
    simp only [smul_sub, smul_add, smul_smul, add_smul]
    abel
  have hR : (u : R) • (karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β) =
      (↑u⁻¹ : R) • (X ⊗ₜ[R] X - β • (X ⊗ₜ[R] (1 : KhFrobEq R h t)) -
        β • ((1 : KhFrobEq R h t) ⊗ₜ[R] X) + (β * β) • ((1 : KhFrobEq R h t) ⊗ₜ[R] 1)) := by
    have h1 : karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β =
        ((↑u⁻¹ : R) * (↑u⁻¹ : R)) •
          ((X - β • (1 : KhFrobEq R h t)) ⊗ₜ[R] (X - β • (1 : KhFrobEq R h t))) := by
      rw [karoubiIdem₁, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    rw [h1, smul_smul, ← mul_assoc, huinv, one_mul]
    congr 1
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul, smul_smul, smul_sub]
    abel
  rw [hL, hR]

/-- Comultiplication of the second Karoubi idempotent:
`Δ(e_β) = -(α - β) • (e_β ⊗ₜ e_β)`. -/
theorem frobComul_karoubiIdem₂ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    (frob R h t).frobComul (karoubiIdem₂ u α) =
      -(u : R) • (karoubiIdem₂ (h := h) (t := t) u α ⊗ₜ[R] karoubiIdem₂ u α) := by
  have h1 : karoubiIdem₂ (h := h) (t := t) u α = karoubiIdem₁ (-u) α := by
    ext <;> simp [karoubiIdem₁, karoubiIdem₂]
  rw [h1, frobComul_karoubiIdem₁ (-u) (by rw [add_comm, hsum]) (by rw [mul_comm, hprod])]
  simp

/-- Decomposition of the handle element in the Karoubi basis:
`handleElem = (α - β) • (e_α - e_β)`. -/
theorem handleElem_eq_karoubi {α β : R} (u : Rˣ) (hsum : α + β = h) :
    (frob R h t).handleElem = (u : R) • (karoubiIdem₁ u β - karoubiIdem₂ u α) := by
  rw [frob_handleElem]
  have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
  ext
  · simp only [karoubiIdem₁, karoubiIdem₂, c₀_sub, c₀_smul, c₀_X, c₀_one, mul_zero, mul_one,
      zero_sub, sub_zero]
    calc
      -h = -(α + β) := by rw [hsum]
      _ = (u : R) * ((↑u⁻¹ : R) * -β - (↑u⁻¹ : R) * α) := by
            have : (u : R) * ((↑u⁻¹ : R) * -β - (↑u⁻¹ : R) * α) =
                ((u : R) * (↑u⁻¹ : R)) * -(α + β) := by ring
            rw [this, huinv, one_mul]
  · simp only [karoubiIdem₁, karoubiIdem₂, c₁_sub, c₁_smul, c₁_X, c₁_one, mul_one, mul_zero,
      sub_zero, zero_sub]
    calc
      (2 : R) = ((u : R) * (↑u⁻¹ : R)) * 2 := by rw [huinv, one_mul]
      _ = (u : R) * ((↑u⁻¹ : R) - (↑u⁻¹ : R) * -1) := by ring

/-- The Karoubi separability idempotent `e_α ⊗ₜ e_α + e_β ⊗ₜ e_β` for `KhFrobEq R h t`. -/
theorem karoubi_separabilityIdempotent {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    IsSeparabilityIdempotent R (KhFrobEq R h t)
      (karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β +
        karoubiIdem₂ u α ⊗ₜ[R] karoubiIdem₂ u α) where
  mul'_eq_one := by
    simp only [map_add, LinearMap.mul'_apply, karoubiIdem₁_mul_self u hu hsum hprod,
      karoubiIdem₂_mul_self u hu hsum hprod, karoubiIdem₁_add_idem₂ u hu]
  leftAct_eq_rightAct x := by
    have hx1 : x * karoubiIdem₁ (h := h) (t := t) u β = (x.c₀ + x.c₁ * α) • karoubiIdem₁ u β := by
      conv_lhs => rw [eq_c₀_one_add_c₁_X x]
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        X_mul_karoubiIdem₁ u hsum hprod, smul_smul, add_smul]
    have hx2 : x * karoubiIdem₂ (h := h) (t := t) u α = (x.c₀ + x.c₁ * β) • karoubiIdem₂ u α := by
      conv_lhs => rw [eq_c₀_one_add_c₁_X x]
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        X_mul_karoubiIdem₂ u hsum hprod, smul_smul, add_smul]
    simp only [map_add, leftAct_tmul, rightAct_tmul, mul_comm (karoubiIdem₁ u β) x,
      mul_comm (karoubiIdem₂ u α) x, hx1, hx2, TensorProduct.smul_tmul]

/-- **General equivariant Karoubi algebra splitting** (Paper F Lem. 2.2):
when `X² - h X - t = (X - α)(X - β)` with `u = α - β` a unit, evaluation at `(α, β)` gives an
`R`-algebra isomorphism `KhFrobEq R h t ≃ₐ[R] R × R`. -/
def rootEquivProd {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    KhFrobEq R h t ≃ₐ[R] R × R :=
  AlgEquiv.ofAlgHom
    (lift (α, β) (by
      have ht : t = -(α * β) := by rw [hprod, neg_neg]
      ext <;> simp only [sq, Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one, smul_eq_mul, mul_one,
        ← hsum, ht] <;> ring))
    { toFun := fun p => p.1 • karoubiIdem₁ u β + p.2 • karoubiIdem₂ u α
      map_one' := by simpa using karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          karoubiIdem₁_mul_self u hu hsum hprod, karoubiIdem₂_mul_self u hu hsum hprod,
          karoubiIdem₁_mul_idem₂ u hsum hprod, karoubiIdem₂_mul_idem₁ u hsum hprod,
          smul_zero, add_zero, zero_add, smul_smul]
        rw [mul_comm p.1 q.1, mul_comm p.2 q.2]
      map_zero' := by simp
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      commutes' := fun r => by
        change r • karoubiIdem₁ u β + r • karoubiIdem₂ u α = algebraMap R _ r
        rw [← smul_add, karoubiIdem₁_add_idem₂ u hu, Algebra.algebraMap_eq_smul_one] }
    (by
      apply AlgHom.ext
      intro p
      have huinv : (↑u⁻¹ : R) * (α - β) = 1 := by rw [← hu, Units.inv_mul]
      ext
      · change (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₀ +
            (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₁ * α = p.1
        simp only [karoubiIdem₁, karoubiIdem₂, c₀_add, c₁_add, c₀_smul, c₁_smul, c₀_sub, c₁_sub,
          c₀_X, c₁_X, c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero]
        calc
          p.1 * ((↑u⁻¹ : R) * -β) + p.2 * ((↑u⁻¹ : R) * α) +
              (p.1 * (↑u⁻¹ : R) + p.2 * ((↑u⁻¹ : R) * -1)) * α
              = p.1 * ((↑u⁻¹ : R) * (α - β)) := by ring
          _ = p.1 := by rw [huinv, mul_one]
      · change (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₀ +
            (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₁ * β = p.2
        simp only [karoubiIdem₁, karoubiIdem₂, c₀_add, c₁_add, c₀_smul, c₁_smul, c₀_sub, c₁_sub,
          c₀_X, c₁_X, c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero]
        calc
          p.1 * ((↑u⁻¹ : R) * -β) + p.2 * ((↑u⁻¹ : R) * α) +
              (p.1 * (↑u⁻¹ : R) + p.2 * ((↑u⁻¹ : R) * -1)) * β
              = p.2 * ((↑u⁻¹ : R) * (α - β)) := by ring
          _ = p.2 := by rw [huinv, mul_one])
    (by
      apply algHom_ext
      simp only [AlgHom.comp_apply, lift_X, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, AlgHom.id_apply]
      exact (X_eq_karoubi_combo u hu hsum hprod).symm)

@[simp]
theorem rootEquivProd_apply {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) (x : KhFrobEq R h t) :
    rootEquivProd u hu hsum hprod x = (x.c₀ + x.c₁ * α, x.c₀ + x.c₁ * β) := by
  ext <;> simp [rootEquivProd, lift, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem rootEquivProd_symm_apply {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) (p : R × R) :
    (rootEquivProd (h := h) (t := t) u hu hsum hprod).symm p =
      p.1 • karoubiIdem₁ u β + p.2 • karoubiIdem₂ u α :=
  rfl

/-- **Frobenius algebra isomorphism** between `KhFrobEq R h t` and `R × R` equipped with the
rescaled product trace `(a, b) ↦ u⁻¹ * (a - b)`. -/
def rootFrobEquivProd {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    FrobeniusAlgEquiv (frob R h t)
      (((SymmetricFrobeniusAlgebra.trivial R).scale u⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-u⁻¹))) where
  toAlgEquiv := rootEquivProd u hu hsum hprod
  counit_map x := by
    simp only [SymmetricFrobeniusAlgebra.prod_counit_apply,
      SymmetricFrobeniusAlgebra.scale_counit_apply, SymmetricFrobeniusAlgebra.trivial_counit,
      LinearMap.id_apply, rootEquivProd_apply, Units.val_neg, frob_counit_apply]
    have huinv : (↑u⁻¹ : R) * (α - β) = 1 := by rw [← hu, Units.inv_mul]
    calc
      (↑u⁻¹ : R) * (x.c₀ + x.c₁ * α) + -(↑u⁻¹ : R) * (x.c₀ + x.c₁ * β)
          = x.c₁ * ((↑u⁻¹ : R) * (α - β)) := by ring
      _ = x.c₁ := by rw [huinv, mul_one]

/-- **Discriminant square-root splitting**: if `2` is invertible and `δ` is a unit satisfying
`δ ^ 2 = h ^ 2 + 4 * t`, then `KhFrobEq R h t ≃ₐ[R] R × R` via the roots
`α = (h + δ) / 2, β = (h - δ) / 2`. -/
def discSqrtEquivProd [Invertible (2 : R)] {δ : R} (u : Rˣ) (hu : (u : R) = δ)
    (hδ : δ ^ 2 = h ^ 2 + 4 * t) :
    KhFrobEq R h t ≃ₐ[R] R × R :=
  rootEquivProd (α := ⅟(2 : R) * (h + δ)) (β := ⅟(2 : R) * (h - δ)) u
    (by
      calc
        (u : R) = δ := hu
        _ = (⅟(2 : R) * 2) * δ := by rw [invOf_mul_self, one_mul]
        _ = ⅟(2 : R) * (h + δ) - ⅟(2 : R) * (h - δ) := by ring)
    (by
      calc
        ⅟(2 : R) * (h + δ) + ⅟(2 : R) * (h - δ) = (⅟(2 : R) * 2) * h := by ring
        _ = h := by rw [invOf_mul_self, one_mul])
    (by
      have h4 : (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = 1 := by
        calc
          (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
          _ = 1 := by rw [invOf_mul_self, mul_one]
      calc
        (⅟(2 : R) * (h + δ)) * (⅟(2 : R) * (h - δ))
            = (⅟(2 : R) * ⅟(2 : R)) * (h ^ 2 - δ ^ 2) := by ring
        _ = (⅟(2 : R) * ⅟(2 : R)) * (4 : R) * (-t) := by rw [hδ]; ring
        _ = -t := by rw [h4, one_mul])

/-- Frobenius algebra isomorphism for the discriminant square-root splitting. -/
def discSqrtFrobEquivProd [Invertible (2 : R)] {δ : R} (u : Rˣ) (hu : (u : R) = δ)
    (hδ : δ ^ 2 = h ^ 2 + 4 * t) :
    FrobeniusAlgEquiv (frob R h t)
      (((SymmetricFrobeniusAlgebra.trivial R).scale u⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-u⁻¹))) :=
  rootFrobEquivProd (α := ⅟(2 : R) * (h + δ)) (β := ⅟(2 : R) * (h - δ)) u
    (by
      calc
        (u : R) = δ := hu
        _ = (⅟(2 : R) * 2) * δ := by rw [invOf_mul_self, one_mul]
        _ = ⅟(2 : R) * (h + δ) - ⅟(2 : R) * (h - δ) := by ring)
    (by
      calc
        ⅟(2 : R) * (h + δ) + ⅟(2 : R) * (h - δ) = (⅟(2 : R) * 2) * h := by ring
        _ = h := by rw [invOf_mul_self, one_mul])
    (by
      have h4 : (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = 1 := by
        calc
          (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
          _ = 1 := by rw [invOf_mul_self, mul_one]
      calc
        (⅟(2 : R) * (h + δ)) * (⅟(2 : R) * (h - δ))
            = (⅟(2 : R) * ⅟(2 : R)) * (h ^ 2 - δ ^ 2) := by ring
        _ = (⅟(2 : R) * ⅟(2 : R)) * (4 : R) * (-t) := by rw [hδ]; ring
        _ = -t := by rw [h4, one_mul])

end KaroubiSplitting

section LeeSpecialization

variable (R : Type*) [CommRing R]

/-- The positive Lee / Karoubi idempotent `e₊ = (1 + X) / 2` in `KhFrob R 1`. -/
def leeIdemPos [Invertible (2 : R)] : KhFrob R 1 :=
  ⅟(2 : R) • ((1 : KhFrob R 1) + X)

/-- The negative Lee / Karoubi idempotent `e₋ = (1 - X) / 2` in `KhFrob R 1`. -/
def leeIdemNeg [Invertible (2 : R)] : KhFrob R 1 :=
  ⅟(2 : R) • ((1 : KhFrob R 1) - X)

variable {R}

theorem leeIdemPos_eq_karoubiIdem₁ [Invertible (2 : R)] :
    leeIdemPos R = karoubiIdem₁ (h := (0 : R)) (t := 1) (unitOfInvertible (2 : R)) (-1) := by
  ext <;> simp [leeIdemPos, karoubiIdem₁]

theorem leeIdemNeg_eq_karoubiIdem₂ [Invertible (2 : R)] :
    leeIdemNeg R = karoubiIdem₂ (h := (0 : R)) (t := 1) (unitOfInvertible (2 : R)) 1 := by
  ext <;> simp [leeIdemNeg, karoubiIdem₂]

@[simp]
theorem leeIdemPos_add_neg [Invertible (2 : R)] :
    leeIdemPos R + leeIdemNeg R = 1 := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  exact karoubiIdem₁_add_idem₂ (unitOfInvertible (2 : R)) (by norm_num)

@[simp]
theorem leeIdemPos_mul_neg [Invertible (2 : R)] :
    leeIdemPos R * leeIdemNeg R = 0 := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  exact karoubiIdem₁_mul_idem₂ (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

@[simp]
theorem leeIdemNeg_mul_pos [Invertible (2 : R)] :
    leeIdemNeg R * leeIdemPos R = 0 := by
  rw [mul_comm, leeIdemPos_mul_neg]

@[simp]
theorem leeIdemPos_mul_self [Invertible (2 : R)] :
    leeIdemPos R * leeIdemPos R = leeIdemPos R := by
  rw [leeIdemPos_eq_karoubiIdem₁]
  exact karoubiIdem₁_mul_self (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

@[simp]
theorem leeIdemNeg_mul_self [Invertible (2 : R)] :
    leeIdemNeg R * leeIdemNeg R = leeIdemNeg R := by
  rw [leeIdemNeg_eq_karoubiIdem₂]
  exact karoubiIdem₂_mul_self (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

@[simp]
theorem X_mul_leeIdemPos [Invertible (2 : R)] :
    (X : KhFrob R 1) * leeIdemPos R = leeIdemPos R := by
  rw [leeIdemPos_eq_karoubiIdem₁]
  simpa using X_mul_karoubiIdem₁ (h := (0 : R)) (t := 1) (α := (1 : R)) (β := -1)
    (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

@[simp]
theorem X_mul_leeIdemNeg [Invertible (2 : R)] :
    (X : KhFrob R 1) * leeIdemNeg R = -leeIdemNeg R := by
  rw [leeIdemNeg_eq_karoubiIdem₂]
  simpa using X_mul_karoubiIdem₂ (h := (0 : R)) (t := 1) (α := (1 : R)) (β := -1)
    (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

theorem X_eq_leeIdemPos_sub_neg [Invertible (2 : R)] :
    (X : KhFrob R 1) = leeIdemPos R - leeIdemNeg R := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  simpa [sub_eq_add_neg] using X_eq_karoubi_combo (h := (0 : R)) (t := 1) (α := (1 : R))
    (β := -1) (unitOfInvertible (2 : R)) (by norm_num) (by norm_num) (by norm_num)

theorem counit_leeIdemPos [Invertible (2 : R)] :
    (khFrobFrob R 1).counit (leeIdemPos R) = ⅟(2 : R) := by
  simp [leeIdemPos]

theorem counit_leeIdemNeg [Invertible (2 : R)] :
    (khFrobFrob R 1).counit (leeIdemNeg R) = -⅟(2 : R) := by
  simp [leeIdemNeg]

/-- Comultiplication of `e₊`: `Δ(e₊) = 2 • (e₊ ⊗ₜ e₊)`. -/
theorem frobComul_leeIdemPos [Invertible (2 : R)] :
    (khFrobFrob R 1).frobComul (leeIdemPos R) = (2 : R) • (leeIdemPos R ⊗ₜ[R] leeIdemPos R) := by
  rw [leeIdemPos_eq_karoubiIdem₁]
  simpa [khFrobFrob] using frobComul_karoubiIdem₁ (h := (0 : R)) (t := 1) (α := (1 : R))
    (β := -1) (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

/-- Comultiplication of `e₋`: `Δ(e₋) = -2 • (e₋ ⊗ₜ e₋)`. -/
theorem frobComul_leeIdemNeg [Invertible (2 : R)] :
    (khFrobFrob R 1).frobComul (leeIdemNeg R) = -(2 : R) • (leeIdemNeg R ⊗ₜ[R] leeIdemNeg R) := by
  rw [leeIdemNeg_eq_karoubiIdem₂]
  simpa [khFrobFrob] using frobComul_karoubiIdem₂ (h := (0 : R)) (t := 1) (α := (1 : R))
    (β := -1) (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

/-- Handle element of Lee's Frobenius algebra: `handleElem = 2 • (e₊ - e₋)`. -/
theorem handleElem_lee [Invertible (2 : R)] :
    (khFrobFrob R 1).handleElem = (2 : R) • (leeIdemPos R - leeIdemNeg R) := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  simpa [khFrobFrob] using handleElem_eq_karoubi (h := (0 : R)) (t := 1)
    (unitOfInvertible (2 : R)) (by norm_num)

/-- Odd-genus evaluation of Lee's Frobenius algebra: `Z_{Lee}(Σ_{2k+1}) = 2 ^ (2 * k + 1)`. -/
theorem khFrob_lee_genusEval_odd (k : ℕ) :
    (khFrobFrob R 1).genusEval (2 * k + 1) = 2 ^ (2 * k + 1) := by
  rw [khFrob_genusEval_odd, one_pow, mul_one]

/-- **Lee algebra splitting**: when `2` is invertible in `R`, `KhFrob R 1 ≃ₐ[R] R × R`. -/
def khFrobLeeEquivProd (R : Type*) [CommRing R] [Invertible (2 : R)] :
    KhFrob R 1 ≃ₐ[R] R × R :=
  rootEquivProd (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

/-- `IsUnit (2 : R)` version of the Lee algebra splitting `KhFrob R 1 ≃ₐ[R] R × R`. -/
def khFrobLeeEquivProdOfIsUnit (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    KhFrob R 1 ≃ₐ[R] R × R :=
  letI : Invertible (2 : R) := h2.invertible
  khFrobLeeEquivProd R

/-- **Lee Frobenius algebra splitting**: when `2` is invertible in `R`, `khFrobFrob R 1` is
isomorphic as a symmetric Frobenius algebra to `R × R` equipped with the scaled trace
`(a, b) ↦ ⅟2 * (a - b)`. -/
def khFrobLeeFrobEquivProd (R : Type*) [CommRing R] [Invertible (2 : R)] :
    FrobeniusAlgEquiv (khFrobFrob R 1)
      (((SymmetricFrobeniusAlgebra.trivial R).scale (unitOfInvertible (2 : R))⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-(unitOfInvertible (2 : R))⁻¹))) :=
  rootFrobEquivProd (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

/-- The separability idempotent `e₊ ⊗ₜ e₊ + e₋ ⊗ₜ e₋` of Lee's Frobenius algebra. -/
theorem khFrob_lee_separabilityIdempotent [Invertible (2 : R)] :
    IsSeparabilityIdempotent R (KhFrob R 1)
      (leeIdemPos R ⊗ₜ[R] leeIdemPos R + leeIdemNeg R ⊗ₜ[R] leeIdemNeg R) := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  exact karoubi_separabilityIdempotent (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit formula: `e₊ ⊗ₜ e₊ + e₋ ⊗ₜ e₋ = ⅟2 • (1 ⊗ₜ 1 + X ⊗ₜ X)`. -/
theorem khFrob_lee_separabilityIdempotent_eq [Invertible (2 : R)] :
    leeIdemPos R ⊗ₜ[R] leeIdemPos R + leeIdemNeg R ⊗ₜ[R] leeIdemNeg R =
      ⅟(2 : R) • ((1 : KhFrob R 1) ⊗ₜ[R] 1 + X ⊗ₜ[R] X) := by
  have h2 : (⅟(2 : R) * ⅟(2 : R)) + (⅟(2 : R) * ⅟(2 : R)) = ⅟(2 : R) := by
    calc
      ⅟(2 : R) * ⅟(2 : R) + ⅟(2 : R) * ⅟(2 : R)
          = (⅟(2 : R) * 2) * ⅟(2 : R) := by ring
      _ = ⅟(2 : R) := by rw [invOf_mul_self, one_mul]
  have hpos : leeIdemPos R ⊗ₜ[R] leeIdemPos R =
      (⅟(2 : R) * ⅟(2 : R)) •
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 + (1 : KhFrob R 1) ⊗ₜ[R] X +
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) := by
    rw [leeIdemPos, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    congr 1
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hneg : leeIdemNeg R ⊗ₜ[R] leeIdemNeg R =
      (⅟(2 : R) * ⅟(2 : R)) •
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 - (1 : KhFrob R 1) ⊗ₜ[R] X -
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) := by
    rw [leeIdemNeg, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    congr 1
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  rw [hpos, hneg, ← smul_add]
  have hsum :
      ((1 : KhFrob R 1) ⊗ₜ[R] 1 + (1 : KhFrob R 1) ⊗ₜ[R] X +
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) +
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 - (1 : KhFrob R 1) ⊗ₜ[R] X -
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) =
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 + X ⊗ₜ[R] X) +
          ((1 : KhFrob R 1) ⊗ₜ[R] 1 + X ⊗ₜ[R] X) := by
    abel
  rw [hsum, smul_add, ← add_smul, h2]

/-- Maschke splitting for Lee's Frobenius algebra `KhFrob R 1` when `IsUnit (2 : R)`. -/
theorem khFrob_lee_maschke_splitting {M N : Type*}
    [AddCommGroup M] [Module R M] [Module (KhFrob R 1) M] [IsScalarTower R (KhFrob R 1) M]
    [AddCommGroup N] [Module R N] [Module (KhFrob R 1) N] [IsScalarTower R (KhFrob R 1) N]
    (h2 : IsUnit (2 : R))
    (π : M →ₗ[KhFrob R 1] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[KhFrob R 1] M, π ∘ₗ s' = LinearMap.id := by
  let _ : Invertible (2 : R) := h2.invertible
  exact (khFrob_lee_separabilityIdempotent (R := R)).exists_linearMap_section π hs

/-- **Square-parameter splitting**: for `T = w ^ 2` with `u = 2 * w` a unit,
`KhFrob R (w ^ 2) ≃ₐ[R] R × R`. -/
def khFrobSqEquivProd {w : R} (u : Rˣ) (hu : (u : R) = 2 * w) :
    KhFrob R (w ^ 2) ≃ₐ[R] R × R :=
  rootEquivProd (α := w) (β := -w) u (by rw [hu]; ring) (by ring) (by ring)

/-- Frobenius algebra isomorphism for `KhFrob R (w ^ 2)` when `2 * w` is a unit. -/
def khFrobSqFrobEquivProd {w : R} (u : Rˣ) (hu : (u : R) = 2 * w) :
    FrobeniusAlgEquiv (khFrobFrob R (w ^ 2))
      (((SymmetricFrobeniusAlgebra.trivial R).scale u⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-u⁻¹))) :=
  rootFrobEquivProd (α := w) (β := -w) u (by rw [hu]; ring) (by ring) (by ring)

end LeeSpecialization

end KhFrobEq

end ExoticS4.FrobeniusKhovanovAlgebra
