/-
Universal and equivariant Khovanov / Bar-Natan Frobenius algebras `KhFrobEq R h t` and
`KhFrob R T`: polynomial quotient models, genus evaluations, neck-cutting, dot migration,
4Tu relations, and exact separability criterion (Paper F Lem. 2.2, l.1198–1260).
-/
module

public import ExoticS4.Lib.Algebra.FrobeniusExamples

/-!
# Equivariant and Universal Khovanov / Bar-Natan Frobenius Algebras

Continuing `ExoticS4.Lib.Algebra.FrobeniusExamples` (Paper F Lem. 2.2, l.1198–1260): defines
`KhFrobEq R h t` and `KhFrob R T`, proves `khFrobEq_algEquiv_quotient`, genus evaluation formulas,
neck-cutting, dot-migration, 4Tu relations, and `khFrobEq_isUnit_handleElem_iff`.
-/

@[expose] public noncomputable section

namespace ExoticS4.FrobeniusKhovanovAlgebra

open TensorProduct LinearMap
open scoped Polynomial

/-! ### Section 8: Equivariant and universal Khovanov / Bar-Natan Frobenius algebras -/

/-- The **equivariant Khovanov / Bar-Natan Frobenius algebra** `KhFrobEq R h t ≅ R[X]/(X²-hX-t)`,
represented explicitly as the rank-2 free `R`-module with basis `{1, X}` where `⟨c₀, c₁⟩` denotes
`c₀ • 1 + c₁ • X`. -/
@[ext]
structure KhFrobEq (R : Type*) (h t : R) where
  /-- The coefficient of `1`. -/
  c₀ : R
  /-- The coefficient of `X`. -/
  c₁ : R

/-- The **universal Khovanov Frobenius algebra** `KhFrob R T ≅ R[X]/(X² - T)`, obtained by
specializing `KhFrobEq R h t` to `h = 0, t = T`. -/
abbrev KhFrob (R : Type*) [Zero R] (T : R) : Type _ :=
  KhFrobEq R 0 T

namespace KhFrobEq

section RingStructure

variable {R : Type*} [CommRing R] {h t : R}

instance instZero : Zero (KhFrobEq R h t) := ⟨⟨0, 0⟩⟩
instance instOne : One (KhFrobEq R h t) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (KhFrobEq R h t) := ⟨fun x y => ⟨x.c₀ + y.c₀, x.c₁ + y.c₁⟩⟩
instance instNeg : Neg (KhFrobEq R h t) := ⟨fun x => ⟨-x.c₀, -x.c₁⟩⟩
instance instSub : Sub (KhFrobEq R h t) := ⟨fun x y => ⟨x.c₀ - y.c₀, x.c₁ - y.c₁⟩⟩
instance instMul : Mul (KhFrobEq R h t) :=
  ⟨fun x y => ⟨x.c₀ * y.c₀ + t * x.c₁ * y.c₁, x.c₀ * y.c₁ + x.c₁ * y.c₀ + h * x.c₁ * y.c₁⟩⟩
instance instSMul : SMul R (KhFrobEq R h t) := ⟨fun r x => ⟨r * x.c₀, r * x.c₁⟩⟩

@[simp] theorem c₀_zero : (0 : KhFrobEq R h t).c₀ = 0 := rfl
@[simp] theorem c₁_zero : (0 : KhFrobEq R h t).c₁ = 0 := rfl
@[simp] theorem c₀_one : (1 : KhFrobEq R h t).c₀ = 1 := rfl
@[simp] theorem c₁_one : (1 : KhFrobEq R h t).c₁ = 0 := rfl
@[simp] theorem c₀_add (x y : KhFrobEq R h t) : (x + y).c₀ = x.c₀ + y.c₀ := rfl
@[simp] theorem c₁_add (x y : KhFrobEq R h t) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem c₀_neg (x : KhFrobEq R h t) : (-x).c₀ = -x.c₀ := rfl
@[simp] theorem c₁_neg (x : KhFrobEq R h t) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem c₀_sub (x y : KhFrobEq R h t) : (x - y).c₀ = x.c₀ - y.c₀ := rfl
@[simp] theorem c₁_sub (x y : KhFrobEq R h t) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem c₀_mul (x y : KhFrobEq R h t) :
    (x * y).c₀ = x.c₀ * y.c₀ + t * x.c₁ * y.c₁ := rfl
@[simp] theorem c₁_mul (x y : KhFrobEq R h t) :
    (x * y).c₁ = x.c₀ * y.c₁ + x.c₁ * y.c₀ + h * x.c₁ * y.c₁ := rfl
@[simp] theorem c₀_smul (r : R) (x : KhFrobEq R h t) : (r • x).c₀ = r * x.c₀ := rfl
@[simp] theorem c₁_smul (r : R) (x : KhFrobEq R h t) : (r • x).c₁ = r * x.c₁ := rfl

instance instCommRing : CommRing (KhFrobEq R h t) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := ⟨n • x.c₀, n • x.c₁⟩
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul n x := ⟨n • x.c₀, n • x.c₁⟩
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance instAlgebra : Algebra R (KhFrobEq R h t) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp }
  commutes' r x := mul_comm _ _
  smul_def' r x := by ext <;> simp

@[simp]
theorem c₀_algebraMap (r : R) : (algebraMap R (KhFrobEq R h t) r).c₀ = r :=
  rfl

@[simp]
theorem c₁_algebraMap (r : R) : (algebraMap R (KhFrobEq R h t) r).c₁ = 0 :=
  rfl

/-- The distinguished dot / polynomial generator `X ∈ KhFrobEq R h t`. -/
def X : KhFrobEq R h t := ⟨0, 1⟩

@[simp] theorem c₀_X : (X (h := h) (t := t)).c₀ = 0 := rfl
@[simp] theorem c₁_X : (X (h := h) (t := t)).c₁ = 1 := rfl

/-- Decomposition of every element `x : KhFrobEq R h t` in the basis `{1, X}`. -/
theorem eq_c₀_one_add_c₁_X (x : KhFrobEq R h t) :
    x = x.c₀ • (1 : KhFrobEq R h t) + x.c₁ • X := by
  ext <;> simp

/-- The defining quadratic relation `X ^ 2 = h • X + t • 1` in `KhFrobEq R h t`. -/
theorem X_sq : (X (h := h) (t := t)) ^ 2 = h • X + t • (1 : KhFrobEq R h t) := by
  rw [sq]
  ext <;> simp

/-- For `KhFrob R T = KhFrobEq R 0 T`, the quadratic relation simplifies to `X ^ 2 = T • 1`. -/
theorem khFrob_X_sq {T : R} :
    (X (h := (0 : R)) (t := T)) ^ 2 = T • (1 : KhFrob R T) := by
  rw [X_sq, zero_smul, zero_add]

/-- The canonical `R`-basis `{1, X}` of `KhFrobEq R h t` indexed by `Fin 2`. -/
def basis : Module.Basis (Fin 2) R (KhFrobEq R h t) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i => if i = 0 then x.c₀ else x.c₁
      map_add' := fun x y => by ext i; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun r x => by ext i; by_cases hi : i = 0 <;> simp [hi]
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun x => by ext <;> simp
      right_inv := fun f => by ext i; fin_cases i <;> simp }

@[simp]
theorem basis_zero : basis (R := R) (h := h) (t := t) 0 = 1 := by
  ext <;> simp [basis]

@[simp]
theorem basis_one : basis (R := R) (h := h) (t := t) 1 = X := by
  ext <;> simp [basis]

/-- Universal property of `KhFrobEq R h t`: any element `a` of a commutative `R`-algebra `B`
satisfying `a ^ 2 = h • a + t • 1` induces a unique `R`-algebra homomorphism
`KhFrobEq R h t →ₐ[R] B` sending `X` to `a`. -/
def lift {B : Type*} [CommRing B] [Algebra R B] (a : B)
    (ha : a ^ 2 = h • a + t • (1 : B)) : KhFrobEq R h t →ₐ[R] B where
  toFun x := algebraMap R B x.c₀ + x.c₁ • a
  map_one' := by simp
  map_mul' x y := by
    simp only [c₀_mul, c₁_mul, map_add, map_mul, add_smul]
    have ha2 : a * a = h • a + t • (1 : B) := by simpa [sq] using ha
    calc
      algebraMap R B x.c₀ * algebraMap R B y.c₀ +
          algebraMap R B t * algebraMap R B x.c₁ * algebraMap R B y.c₁ +
          ((x.c₀ * y.c₁) • a + (x.c₁ * y.c₀) • a + (h * x.c₁ * y.c₁) • a)
          = algebraMap R B x.c₀ * algebraMap R B y.c₀ +
            (x.c₀ * y.c₁) • a + (x.c₁ * y.c₀) • a +
            (x.c₁ * y.c₁) • (h • a + t • (1 : B)) := by
              simp only [Algebra.smul_def, map_mul]
              ring
      _ = algebraMap R B x.c₀ * algebraMap R B y.c₀ +
            (x.c₀ * y.c₁) • a + (x.c₁ * y.c₀) • a + (x.c₁ * y.c₁) • (a * a) := by
              rw [← ha2]
      _ = (algebraMap R B x.c₀ + x.c₁ • a) * (algebraMap R B y.c₀ + y.c₁ • a) := by
              simp only [Algebra.smul_def, map_mul]
              ring
  map_zero' := by simp
  map_add' x y := by simp only [c₀_add, c₁_add, map_add, add_smul]; ring
  commutes' r := by simp

@[simp]
theorem lift_X {B : Type*} [CommRing B] [Algebra R B] (a : B)
    (ha : a ^ 2 = h • a + t • (1 : B)) :
    lift (h := h) (t := t) a ha X = a := by
  simp [lift]

/-- Extensionality for `R`-algebra homomorphisms out of `KhFrobEq R h t`: two homomorphisms
agree iff they agree on `X`. -/
theorem algHom_ext {B : Type*} [CommRing B] [Algebra R B]
    {f g : KhFrobEq R h t →ₐ[R] B} (hX : f X = g X) : f = g := by
  ext x
  rw [eq_c₀_one_add_c₁_X x, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_one, map_one, hX]

/-- **Polynomial quotient presentation**: `R[X] / (X² - h X - t) ≃ₐ[R] KhFrobEq R h t`. -/
def algEquivQuotient (R : Type*) [CommRing R] (h t : R) :
    (R[X] ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t} :
      Set R[X])) ≃ₐ[R] KhFrobEq R h t := by
  let P : R[X] := Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t
  let I : Ideal R[X] := Ideal.span ({P} : Set R[X])
  have hP_eval : Polynomial.aeval (X (h := h) (t := t)) P = 0 := by
    simp only [P, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      ← Algebra.smul_def, X_sq]
    rw [sub_eq_zero, add_sub_cancel_left]
    simp [Algebra.smul_def]
  let toMap : (R[X] ⧸ I) →ₐ[R] KhFrobEq R h t :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (X (h := h) (t := t))) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [hP_eval]
  have hmk_sq :
      (Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2 =
        h • Ideal.Quotient.mkₐ R I Polynomial.X + t • (1 : R[X] ⧸ I) := by
    have hzero : Ideal.Quotient.mkₐ R I P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P))
    have hsub :
        (Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2 -
          h • Ideal.Quotient.mkₐ R I Polynomial.X - t • (1 : R[X] ⧸ I) = 0 := by
      simpa [P, Polynomial.C_eq_algebraMap, Algebra.smul_def] using hzero
    calc
      (Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2
          = ((Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2 -
              h • Ideal.Quotient.mkₐ R I Polynomial.X - t • (1 : R[X] ⧸ I)) +
              (h • Ideal.Quotient.mkₐ R I Polynomial.X + t • (1 : R[X] ⧸ I)) := by ring
      _ = h • Ideal.Quotient.mkₐ R I Polynomial.X + t • (1 : R[X] ⧸ I) := by
            rw [hsub, zero_add]
  let invMap : KhFrobEq R h t →ₐ[R] (R[X] ⧸ I) :=
    lift (Ideal.Quotient.mkₐ R I Polynomial.X) hmk_sq
  refine AlgEquiv.ofAlgHom toMap invMap ?_ ?_
  · apply algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toMap, invMap, lift_X]
    change Ideal.Quotient.lift I (Polynomial.aeval (X (h := h) (t := t))).toRingHom _
      (Ideal.Quotient.mk I Polynomial.X) = X
    rw [Ideal.Quotient.lift_mk]
    simp
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toMap, invMap]
    change lift (Ideal.Quotient.mkₐ R I Polynomial.X) hmk_sq
      (Ideal.Quotient.lift I (Polynomial.aeval (X (h := h) (t := t))).toRingHom _
        (Ideal.Quotient.mk I Polynomial.X)) = Ideal.Quotient.mkₐ R I Polynomial.X
    rw [Ideal.Quotient.lift_mk]
    simp

/-- **Polynomial quotient presentation for `KhFrob R T`**:
`R[X] / (X² - T) ≃ₐ[R] KhFrob R T`. -/
def khFrobAlgEquivQuotient (R : Type*) [CommRing R] (T : R) :
    (R[X] ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C T} : Set R[X])) ≃ₐ[R] KhFrob R T := by
  have hP : Polynomial.X ^ 2 - Polynomial.C (0 : R) * Polynomial.X - Polynomial.C T =
      Polynomial.X ^ 2 - Polynomial.C T := by
    simp
  rw [← hP]
  exact algEquivQuotient R 0 T

end RingStructure

section FrobeniusStructure

variable (R : Type*) [CommRing R] (h t : R)

/-- The canonical Frobenius counit `ε(c₀ + c₁ X) = c₁` on `KhFrobEq R h t`. -/
def counitLinearMap : KhFrobEq R h t →ₗ[R] R where
  toFun x := x.c₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem counitLinearMap_apply (x : KhFrobEq R h t) :
    counitLinearMap R h t x = x.c₁ :=
  rfl

/-- The **symmetric Frobenius algebra structure** `khFrobEqFrob R h t` on `KhFrobEq R h t`, with
counit `ε(1) = 0, ε(X) = 1` and Casimir element `1 ⊗ₜ X + X ⊗ₜ 1 - h • (1 ⊗ₜ 1)`. -/
def frob : SymmetricFrobeniusAlgebra R (KhFrobEq R h t) where
  counit := counitLinearMap R h t
  casimirElem :=
    (1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t) -
      h • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t))
  counit_mul_comm x y := by rw [mul_comm]
  leftContract_leftAct_casimir x := by
    simp only [map_sub, map_add, map_smul, leftAct_tmul, leftContract_tmul, counitLinearMap_apply]
    ext <;> simp
  rightContract_rightAct_casimir x := by
    simp only [map_sub, map_add, map_smul, rightAct_tmul, rightContract_tmul, counitLinearMap_apply]
    ext <;> simp

/-- The symmetric Frobenius algebra structure on `KhFrob R T = KhFrobEq R 0 T`. -/
abbrev khFrobFrob (T : R) : SymmetricFrobeniusAlgebra R (KhFrob R T) :=
  frob R 0 T

variable {R h t}

@[simp]
theorem frob_counit_apply (x : KhFrobEq R h t) : (frob R h t).counit x = x.c₁ :=
  rfl

@[simp]
theorem frob_counit_one : (frob R h t).counit 1 = 0 :=
  rfl

@[simp]
theorem frob_counit_X : (frob R h t).counit X = 1 :=
  rfl

theorem frob_casimirElem :
    (frob R h t).casimirElem =
      (1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) :=
  rfl

theorem khFrobFrob_casimirElem {T : R} :
    (khFrobFrob R T).casimirElem =
      (1 : KhFrob R T) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrob R T) := by
  simp [khFrobFrob, frob_casimirElem]

/-- Comultiplication of `1` in `KhFrobEq R h t`: `Δ(1) = 1 ⊗ X + X ⊗ 1 - h • (1 ⊗ 1)`. -/
theorem frob_frobComul_one :
    (frob R h t).frobComul 1 =
      (1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) := by
  simp [frob_casimirElem]

/-- Comultiplication of `X` in `KhFrobEq R h t`: `Δ(X) = X ⊗ X + t • (1 ⊗ 1)`. -/
theorem frob_frobComul_X :
    (frob R h t).frobComul X =
      X ⊗ₜ[R] X + t • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) := by
  rw [SymmetricFrobeniusAlgebra.frobComul_apply, frob_casimirElem]
  simp only [map_sub, map_add, map_smul, leftAct_tmul, mul_one]
  have hXX : (X (h := h) (t := t)) * X = h • X + t • (1 : KhFrobEq R h t) := by
    simpa [sq] using X_sq (h := h) (t := t)
  rw [hXX, TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul']
  abel

theorem khFrobFrob_frobComul_one {T : R} :
    (khFrobFrob R T).frobComul 1 =
      (1 : KhFrob R T) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrob R T) := by
  simp [khFrobFrob, frob_casimirElem]

theorem khFrobFrob_frobComul_X {T : R} :
    (khFrobFrob R T).frobComul X =
      X ⊗ₜ[R] X + T • ((1 : KhFrob R T) ⊗ₜ[R] (1 : KhFrob R T)) :=
  frob_frobComul_X

/-- The dual basis to `{1, X}` in `KhFrobEq R h t` is `{X - h • 1, 1}`. -/
theorem frob_dualBasis_biorthogonal (i j : Fin 2) :
    (frob R h t).counit (basis i * (if j = 0 then X - h • (1 : KhFrobEq R h t) else 1)) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- The handle element of `KhFrobEq R h t` is `2 • X - h • 1`. -/
theorem frob_handleElem :
    (frob R h t).handleElem = (2 : R) • X - h • (1 : KhFrobEq R h t) := by
  rw [SymmetricFrobeniusAlgebra.handleElem, frob_casimirElem]
  simp only [map_sub, map_add, map_smul, LinearMap.mul'_apply, one_mul, mul_one]
  ext
  · simp
  · simp; ring

/-- The handle element of `KhFrob R T` is `2 • X`. -/
theorem khFrobFrob_handleElem {T : R} :
    (khFrobFrob R T).handleElem = (2 : R) • (X : KhFrob R T) := by
  simp [khFrobFrob, frob_handleElem]

/-- The square of the handle element is `(h ^ 2 + 4 * t) • 1` (the quadratic discriminant). -/
theorem frob_handleElem_sq :
    (frob R h t).handleElem ^ 2 = (h ^ 2 + 4 * t) • (1 : KhFrobEq R h t) := by
  rw [frob_handleElem, sq]
  ext <;> simp <;> ring

/-- Even powers of the handle element are scalar multiples of `1`:
`handleElem ^ (2 * k) = (h ^ 2 + 4 * t) ^ k • 1`. -/
theorem frob_handleElem_pow_even (k : ℕ) :
    (frob R h t).handleElem ^ (2 * k) = (h ^ 2 + 4 * t) ^ k • (1 : KhFrobEq R h t) := by
  rw [pow_mul, frob_handleElem_sq, smul_pow, one_pow]

/-- Odd powers of the handle element satisfy
`handleElem ^ (2 * k + 1) = (h ^ 2 + 4 * t) ^ k • handleElem`. -/
theorem frob_handleElem_pow_odd (k : ℕ) :
    (frob R h t).handleElem ^ (2 * k + 1) = (h ^ 2 + 4 * t) ^ k • (frob R h t).handleElem := by
  rw [pow_succ, frob_handleElem_pow_even, smul_mul_assoc, one_mul]

/-- **Even-genus vanishing for `KhFrobEq R h t`**: every closed surface of even genus evaluates
to `0`. -/
theorem khFrobEq_genusEval_even_zero (k : ℕ) :
    (frob R h t).genusEval (2 * k) = 0 := by
  rw [SymmetricFrobeniusAlgebra.genusEval, frob_handleElem_pow_even, map_smul, frob_counit_one,
    smul_zero]

/-- **Odd-genus evaluation for `KhFrobEq R h t`**:
`Z(Σ_{2k+1}) = 2 * (h ^ 2 + 4 * t) ^ k`. -/
theorem khFrobEq_genusEval_odd (k : ℕ) :
    (frob R h t).genusEval (2 * k + 1) = 2 * (h ^ 2 + 4 * t) ^ k := by
  rw [SymmetricFrobeniusAlgebra.genusEval, frob_handleElem_pow_odd, map_smul, frob_handleElem]
  simp only [map_sub, map_smul, frob_counit_X, frob_counit_one, smul_eq_mul, mul_one, mul_zero,
    sub_zero]
  ring

/-- **Even-genus vanishing for `KhFrob R T`**: `Z(Σ_{2k}) = 0`. -/
theorem khFrob_genusEval_even_zero {T : R} (k : ℕ) :
    (khFrobFrob R T).genusEval (2 * k) = 0 :=
  khFrobEq_genusEval_even_zero k

/-- **Odd-genus evaluation for `KhFrob R T`**:
`Z(Σ_{2k+1}) = 2 ^ (2 * k + 1) * T ^ k`. -/
theorem khFrob_genusEval_odd {T : R} (k : ℕ) :
    (khFrobFrob R T).genusEval (2 * k + 1) = 2 ^ (2 * k + 1) * T ^ k := by
  rw [khFrobFrob, khFrobEq_genusEval_odd]
  have h4 : (0 : R) ^ 2 + 4 * T = 2 ^ 2 * T := by ring
  rw [h4, mul_pow, ← pow_mul, pow_succ']
  ring

/-- Sphere relation: `Z(S²) = 0`. -/
theorem khFrob_genusEval_zero {T : R} : (khFrobFrob R T).genusEval 0 = 0 :=
  khFrob_genusEval_even_zero 0

/-- Torus relation: `Z(T²) = 2`. -/
theorem khFrob_genusEval_one {T : R} : (khFrobFrob R T).genusEval 1 = 2 := by
  simpa using khFrob_genusEval_odd (T := T) 0

/-- Genus-3 evaluation: `Z(Σ₃) = 8 * T`. -/
theorem khFrob_genusEval_three {T : R} : (khFrobFrob R T).genusEval 3 = 8 * T := by
  have h := khFrob_genusEval_odd (T := T) 1
  norm_num at h
  exact h

/-- **Original Khovanov specialization (`T = 0`)**: every closed surface of genus `g ≥ 2`
evaluates to `0`. -/
theorem khFrob_zero_genusEval_ge_two {g : ℕ} (hg : 2 ≤ g) :
    (khFrobFrob R (0 : R)).genusEval g = 0 := by
  rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact khFrob_genusEval_even_zero k
  · have hk : k ≠ 0 := by omega
    rw [khFrob_genusEval_odd, zero_pow hk, mul_zero]

/-! #### Bar-Natan local cobordism relations: neck-cutting, dot migration, and 4Tu -/

/-- **Equivariant neck-cutting (NC) relation**:
`x = ε(x) • (X - h • 1) + ε(x * X) • 1` for every `x : KhFrobEq R h t`. -/
theorem khFrobEq_neck_cutting (x : KhFrobEq R h t) :
    x = (frob R h t).counit x • (X - h • (1 : KhFrobEq R h t)) +
      (frob R h t).counit (x * X) • (1 : KhFrobEq R h t) := by
  ext
  · simp; ring
  · simp

/-- **Bar-Natan neck-cutting (NC) relation** for `KhFrob R T`:
`x = ε(x) • X + ε(x * X) • 1`. -/
theorem khFrob_neck_cutting {T : R} (x : KhFrob R T) :
    x = (khFrobFrob R T).counit x • X + (khFrobFrob R T).counit (x * X) • (1 : KhFrob R T) := by
  simpa [khFrobFrob] using khFrobEq_neck_cutting (h := (0 : R)) (t := T) x

/-- Operator form of the Bar-Natan neck-cutting relation on `KhFrob R T`:
`id = (ε ·) • X + (ε (· * X)) • 1`. -/
theorem khFrob_neck_cutting_id {T : R} :
    (LinearMap.id : KhFrob R T →ₗ[R] KhFrob R T) =
      (khFrobFrob R T).counit.smulRight X +
        ((khFrobFrob R T).counit ∘ₗ LinearMap.mulRight R X).smulRight 1 := by
  apply LinearMap.ext
  intro x
  exact khFrob_neck_cutting x

/-- **Dot migration across a saddle / tube**: multiplying by `X` on the left tensor factor of
`Δ(x)` equals multiplying by `X` on the right tensor factor. -/
theorem khFrobEq_dot_migration (x : KhFrobEq R h t) :
    leftAct (R := R) X ((frob R h t).frobComul x) =
      rightAct (R := R) X ((frob R h t).frobComul x) := by
  rw [← (frob R h t).frobComul_mul_left, ← (frob R h t).frobComul_mul_right, mul_comm]

/-- Product-ring form of dot migration: `(X ⊗ₜ 1) * Δ(x) = (1 ⊗ₜ X) * Δ(x)`. -/
theorem khFrobEq_dot_migration_mul (x : KhFrobEq R h t) :
    ((X : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) * (frob R h t).frobComul x =
      ((1 : KhFrobEq R h t) ⊗ₜ[R] X) * (frob R h t).frobComul x := by
  have hL : ∀ z : KhFrobEq R h t ⊗[R] KhFrobEq R h t,
      ((X : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) * z = leftAct (R := R) X z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add z₁ z₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hR : ∀ z : KhFrobEq R h t ⊗[R] KhFrobEq R h t,
      ((1 : KhFrobEq R h t) ⊗ₜ[R] X) * z = rightAct (R := R) X z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  rw [hL, hR]
  exact khFrobEq_dot_migration x

/-- **Tube insertion** between two sheets represented by `R`-algebra homomorphisms
`f g : KhFrobEq R h t →ₐ[R] B` into a commutative `R`-algebra `B`: evaluating `casimirElem` via
`Algebra.TensorProduct.lift f g` yields `f X + g X - h • 1`. -/
def tubeInsertion {B : Type*} [CommRing B] [Algebra R B]
    (f g : KhFrobEq R h t →ₐ[R] B) : B :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) (frob R h t).casimirElem

theorem tubeInsertion_eq {B : Type*} [CommRing B] [Algebra R B]
    (f g : KhFrobEq R h t →ₐ[R] B) :
    tubeInsertion f g = f X + g X - h • (1 : B) := by
  simp [tubeInsertion, frob_casimirElem, add_comm]

/-- **Bar-Natan 4Tu (Four-Tube) relation**: for any four sheets `f₁, f₂, f₃, f₄` into a
commutative `R`-algebra `B`, attaching tubes satisfies
`T₁₂ + T₃₄ = T₁₃ + T₂₄`. -/
theorem khFrobEq_four_tube {B : Type*} [CommRing B] [Algebra R B]
    (f₁ f₂ f₃ f₄ : KhFrobEq R h t →ₐ[R] B) :
    tubeInsertion f₁ f₂ + tubeInsertion f₃ f₄ =
      tubeInsertion f₁ f₃ + tubeInsertion f₂ f₄ := by
  simp only [tubeInsertion_eq]
  ring

/-! #### Exact separability criterion for `KhFrobEq R h t` and `KhFrob R T` -/

/-- **Exact handle-unit characterization**: the handle element `2 • X - h • 1` of
`KhFrobEq R h t` is a unit if and only if the discriminant `h ^ 2 + 4 * t` is a unit in `R`. -/
theorem khFrobEq_isUnit_handleElem_iff :
    IsUnit (frob R h t).handleElem ↔ IsUnit (h ^ 2 + 4 * t) := by
  constructor
  · intro hu
    have hsq : IsUnit ((frob R h t).handleElem ^ 2) := hu.pow 2
    rw [frob_handleElem_sq] at hsq
    obtain ⟨v, hv⟩ := hsq
    have hmul : (↑v⁻¹ : KhFrobEq R h t) * ((h ^ 2 + 4 * t) • (1 : KhFrobEq R h t)) = 1 := by
      rw [← hv, Units.inv_mul]
    have hc₀ := congrArg KhFrobEq.c₀ hmul
    simp only [c₀_mul, c₀_smul, c₀_one, mul_one, c₁_smul, c₁_one, mul_zero, add_zero] at hc₀
    exact isUnit_iff_exists_inv'.mpr ⟨(↑v⁻¹ : KhFrobEq R h t).c₀, hc₀⟩
  · intro hd
    obtain ⟨u, hu⟩ := hd
    refine isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : R) • (frob R h t).handleElem, ?_⟩
    rw [mul_smul_comm, ← sq, frob_handleElem_sq, smul_smul, mul_comm, ← hu, Units.mul_inv, one_smul]

/-- For `KhFrob R T`, the handle element `2 • X` is a unit iff `4 * T` is a unit in `R`. -/
theorem khFrob_isUnit_handleElem_iff {T : R} :
    IsUnit (khFrobFrob R T).handleElem ↔ IsUnit (4 * T) := by
  simpa [khFrobFrob] using khFrobEq_isUnit_handleElem_iff (h := (0 : R)) (t := T)

/-- Explicit separability idempotent of `KhFrobEq R h t` when the discriminant `h ^ 2 + 4 * t`
is a unit `u : Rˣ`:
`e = u⁻¹ • (2 • (X ⊗ X) - h • (1 ⊗ X + X ⊗ 1) + (h² + 2 t) • (1 ⊗ 1))`. -/
theorem khFrobEq_separabilityIdempotent (u : Rˣ) (hu : (u : R) = h ^ 2 + 4 * t) :
    IsSeparabilityIdempotent R (KhFrobEq R h t)
      ((↑u⁻¹ : R) • ((2 : R) • (X ⊗ₜ[R] X) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t)) +
        (h ^ 2 + 2 * t) • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)))) := by
  let hU : (KhFrobEq R h t)ˣ :=
    { val := (frob R h t).handleElem
      inv := (↑u⁻¹ : R) • (frob R h t).handleElem
      val_inv := by
        rw [mul_smul_comm, ← sq, frob_handleElem_sq, smul_smul, mul_comm, ← hu, Units.mul_inv,
          one_smul]
      inv_val := by
        rw [smul_mul_assoc, ← sq, frob_handleElem_sq, smul_smul, mul_comm, ← hu, Units.mul_inv,
          one_smul] }
  have hsep := separabilityIdempotent_of_isUnit_handle (frob R h t) hU rfl
  have heq : leftAct (R := R) (↑hU⁻¹ : KhFrobEq R h t) (frob R h t).casimirElem =
      (↑u⁻¹ : R) • ((2 : R) • (X ⊗ₜ[R] X) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t)) +
        (h ^ 2 + 2 * t) • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t))) := by
    change leftAct (R := R) ((↑u⁻¹ : R) • (frob R h t).handleElem) (frob R h t).casimirElem = _
    rw [leftAct_smul]
    congr 1
    rw [frob_handleElem, leftAct_sub, leftAct_smul, leftAct_smul, leftAct_one, LinearMap.id_apply,
      ← SymmetricFrobeniusAlgebra.frobComul_apply, frob_frobComul_X, frob_casimirElem]
    simp only [smul_add, smul_sub, smul_smul]
    module
  rwa [heq] at hsep

end FrobeniusStructure

end KhFrobEq

end ExoticS4.FrobeniusKhovanovAlgebra
