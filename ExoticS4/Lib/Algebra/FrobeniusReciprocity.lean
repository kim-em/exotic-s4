/-
Frobenius reciprocity, `A`-module self-duality, handle elements, 2D TQFT genus evaluations,
separability idempotents, and Maschke-style splitting.
-/
module

public import ExoticS4.Lib.Algebra.SymmetricFrobenius

/-!
# Frobenius Reciprocity, 2D TQFT Genus Evaluations, and Separability

Continuing `ExoticS4.Lib.Algebra.SymmetricFrobenius`: proves `frobeniusReciprocityEquiv`,
`selfDualAlgLinearEquiv`, `handleElem`, `surfaceOp`, `genusEval`, `FrobeniusAlgEquiv`,
`IsSeparabilityIdempotent`, Maschke averaging, and `separabilityIdempotent_of_isUnit_handle`.
-/

@[expose] public noncomputable section

namespace ExoticS4.FrobeniusKhovanovAlgebra

open TensorProduct LinearMap
open scoped Polynomial

namespace SymmetricFrobeniusAlgebra

/-! ### Section 4: Frobenius reciprocity and `A`-module self-duality -/

section FrobeniusReciprocity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Auxiliary `R`-bilinear pairing `(u, v) ↦ (m ↦ ψ (v • m) • u)` lifted to `A ⊗[R] A`,
used to invert post-composition with the Frobenius counit. -/
def reciprocityLift {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ψ : M →ₗ[R] R) : A ⊗[R] A →ₗ[R] (M →ₗ[R] A) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v =>
            { toFun := fun m => ψ (v • m) • u
              map_add' := fun m₁ m₂ => by simp [smul_add, add_smul]
              map_smul' := fun r m => by
                have hsm : v • (r • m) = r • (v • m) := by
                  rw [← algebraMap_smul A r m, ← mul_smul, ← Algebra.commutes, mul_smul,
                    algebraMap_smul]
                simp only [RingHom.id_apply, hsm, map_smul, smul_eq_mul]
                exact mul_smul r (ψ (v • m)) u }
          map_add' := fun v₁ v₂ => by ext m; simp [add_smul]
          map_smul' := fun r v => by
            ext m
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              smul_assoc, map_smul, smul_eq_mul]
            exact mul_smul r (ψ (v • m)) u }
      map_add' := fun u₁ u₂ => by ext v m; simp [smul_add]
      map_smul' := fun r u => by
        ext v m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_comm (ψ (v • m)) r u }

@[simp]
theorem reciprocityLift_tmul {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (u v : A) (m : M) :
    reciprocityLift (R := R) ψ (u ⊗ₜ[R] v) m = ψ (v • m) • u :=
  rfl

theorem reciprocityLift_rightAct {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (a : A) (w : A ⊗[R] A) (m : M) :
    reciprocityLift (R := R) ψ (rightAct (R := R) a w) m =
      reciprocityLift (R := R) ψ w (a • m) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [rightAct_tmul, reciprocityLift_tmul, reciprocityLift_tmul, mul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem reciprocityLift_leftAct {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (a : A) (w : A ⊗[R] A) (m : M) :
    reciprocityLift (R := R) ψ (leftAct (R := R) a w) m =
      a * reciprocityLift (R := R) ψ w m := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [leftAct_tmul, reciprocityLift_tmul, reciprocityLift_tmul, mul_smul_comm]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, mul_add]

variable (F : SymmetricFrobeniusAlgebra R A)

/-- Given an `R`-linear functional `ψ : M →ₗ[R] R` on a left `A`-module `M`, its Frobenius
reciprocity lift `M →ₗ[A] A` defined via the Casimir element. -/
def frobeniusLift {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ψ : M →ₗ[R] R) : M →ₗ[A] A where
  toFun m := reciprocityLift (R := R) ψ F.casimirElem m
  map_add' m₁ m₂ := map_add (reciprocityLift (R := R) ψ F.casimirElem) m₁ m₂
  map_smul' a m := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← reciprocityLift_rightAct, ← F.leftAct_casimirElem_eq_rightAct, reciprocityLift_leftAct]

@[simp]
theorem frobeniusLift_apply {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (m : M) :
    F.frobeniusLift ψ m = reciprocityLift (R := R) ψ F.casimirElem m :=
  rfl

/-- **Frobenius reciprocity**: for any left `A`-module `M`, post-composition with `F.counit`
yields a natural `R`-linear isomorphism `Hom_A(M, A) ≃ₗ[R] Hom_R(M, R)`. -/
def frobeniusReciprocityEquiv (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] : (M →ₗ[A] A) ≃ₗ[R] (M →ₗ[R] R) where
  toFun φ := F.counit ∘ₗ φ.restrictScalars R
  map_add' φ₁ φ₂ := by ext m; simp
  map_smul' r φ := by ext m; simp
  invFun ψ := F.frobeniusLift ψ
  left_inv φ := by
    ext m
    change reciprocityLift (R := R) (F.counit ∘ₗ φ.restrictScalars R) F.casimirElem m = φ m
    have hstep : ∀ z : A ⊗[R] A,
        reciprocityLift (R := R) (F.counit ∘ₗ φ.restrictScalars R) z m =
          rightContract F.counit (rightAct (R := R) (φ m) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [reciprocityLift_tmul, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          rightAct_tmul, rightContract_tmul]
        rw [map_smul, smul_eq_mul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    rw [hstep, F.rightContract_rightAct_casimir]
  right_inv ψ := by
    ext m
    change F.counit (reciprocityLift (R := R) ψ F.casimirElem m) = ψ m
    have hstep : ∀ z : A ⊗[R] A,
        F.counit (reciprocityLift (R := R) ψ z m) =
          ψ (leftContract F.counit z • m) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        rw [reciprocityLift_tmul, leftContract_tmul, map_smul, smul_eq_mul, mul_comm,
          ← smul_eq_mul, ← map_smul, smul_assoc]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, add_smul]
    rw [hstep, F.leftContract_casimir, one_smul]

@[simp]
theorem frobeniusReciprocityEquiv_apply {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (φ : M →ₗ[A] A) (m : M) :
    F.frobeniusReciprocityEquiv M φ m = F.counit (φ m) :=
  rfl

@[simp]
theorem frobeniusReciprocityEquiv_symm_apply {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] (ψ : M →ₗ[R] R) :
    (F.frobeniusReciprocityEquiv M).symm ψ = F.frobeniusLift ψ :=
  rfl

/-- Naturality of Frobenius reciprocity with respect to `A`-linear maps `f : M →ₗ[A] N`. -/
theorem frobeniusReciprocityEquiv_natural {M N : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : M →ₗ[A] N) (φ : N →ₗ[A] A) :
    F.frobeniusReciprocityEquiv M (φ ∘ₗ f) =
      (F.frobeniusReciprocityEquiv N φ) ∘ₗ f.restrictScalars R := by
  ext m
  simp

/-- The contragredient left `A`-module structure on `Module.Dual R A`, with scalar action
`(a • f)(x) = f(x * a)`. -/
@[ext]
structure FrobDual (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- The underlying `R`-linear functional on `A`. -/
  toDual : Module.Dual R A

instance instAddCommGroupFrobDual : AddCommGroup (FrobDual R A) where
  add f g := ⟨f.toDual + g.toDual⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toDual⟩
  sub f g := ⟨f.toDual - g.toDual⟩
  nsmul n f := ⟨n • f.toDual⟩
  zsmul n f := ⟨n • f.toDual⟩
  add_assoc f g h := by ext x; exact add_assoc _ _ _
  zero_add f := by ext x; exact zero_add _
  add_zero f := by ext x; exact add_zero _
  neg_add_cancel f := by ext x; exact neg_add_cancel _
  add_comm f g := by ext x; exact add_comm _ _
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg _ _
  nsmul_zero f := FrobDual.ext (zero_nsmul f.toDual)
  nsmul_succ n f := FrobDual.ext (succ_nsmul f.toDual n)
  zsmul_zero' f := FrobDual.ext (zero_zsmul f.toDual)
  zsmul_succ' n f := FrobDual.ext (SubNegMonoid.zsmul_succ' n f.toDual)
  zsmul_neg' n f := FrobDual.ext (SubNegMonoid.zsmul_neg' n f.toDual)

@[simp]
theorem FrobDual.toDual_add (f g : FrobDual R A) : (f + g).toDual = f.toDual + g.toDual :=
  rfl

@[simp]
theorem FrobDual.toDual_zero : (0 : FrobDual R A).toDual = 0 :=
  rfl

instance instModuleRFrobDual : Module R (FrobDual R A) where
  smul r f := ⟨r • f.toDual⟩
  one_smul f := by ext x; exact one_mul _
  mul_smul r s f := by ext x; exact mul_assoc _ _ _
  smul_zero r := by ext x; exact mul_zero _
  smul_add r f g := by ext x; exact mul_add _ _ _
  add_smul r s f := by ext x; exact add_mul _ _ _
  zero_smul f := by ext x; exact zero_mul _

@[simp]
theorem FrobDual.toDual_smul_R (r : R) (f : FrobDual R A) : (r • f).toDual = r • f.toDual :=
  rfl

/-- Left `A`-action on `FrobDual R A` via `(a • f)(x) = f(x * a)`. -/
instance instModuleAFrobDual : Module A (FrobDual R A) where
  smul a f := ⟨f.toDual ∘ₗ LinearMap.mulRight R a⟩
  one_smul f := by ext x; change f.toDual (x * 1) = f.toDual x; simp
  mul_smul a b f := by
    ext x; change f.toDual (x * (a * b)) = f.toDual ((x * a) * b); rw [mul_assoc]
  smul_zero a := by ext x; change (0 : Module.Dual R A) (x * a) = 0; simp
  smul_add a f g := by
    ext x; change (f.toDual + g.toDual) (x * a) = f.toDual (x * a) + g.toDual (x * a); rfl
  add_smul a b f := by
    ext x; change f.toDual (x * (a + b)) = f.toDual (x * a) + f.toDual (x * b)
    rw [mul_add, map_add]
  zero_smul f := by ext x; change f.toDual (x * 0) = 0; simp

@[simp]
theorem FrobDual.toDual_smul_A (a : A) (f : FrobDual R A) (x : A) :
    (a • f).toDual x = f.toDual (x * a) :=
  rfl

instance instIsScalarTowerFrobDual : IsScalarTower R A (FrobDual R A) where
  smul_assoc r a f := by
    ext x
    simp only [FrobDual.toDual_smul_A, FrobDual.toDual_smul_R, LinearMap.smul_apply]
    rw [mul_smul_comm, map_smul]

/-- **Self-duality of a symmetric Frobenius algebra as a left `A`-module**:
`a ↦ (x ↦ ε(x * a))` is an isomorphism of left `A`-modules `A ≃ₗ[A] FrobDual R A`. -/
def selfDualAlgLinearEquiv : A ≃ₗ[A] FrobDual R A where
  toFun a := ⟨F.frobPairing.flip a⟩
  map_add' a b := by ext x; simp
  map_smul' a b := by
    ext x
    simp only [FrobDual.toDual_smul_A, RingHom.id_apply, smul_eq_mul, LinearMap.flip_apply,
      frobPairing_apply]
    rw [mul_assoc]
  invFun f := F.selfDualEquiv.symm f.toDual
  left_inv a := by
    have hflip : F.frobPairing.flip a = F.selfDualEquiv a := by
      ext x; exact F.counit_mul_comm x a
    change F.selfDualEquiv.symm (F.frobPairing.flip a) = a
    rw [hflip]
    exact F.selfDualEquiv.symm_apply_apply a
  right_inv f := by
    ext x
    have hflip : F.frobPairing.flip (F.selfDualEquiv.symm f.toDual) =
        F.selfDualEquiv (F.selfDualEquiv.symm f.toDual) := by
      ext y; exact F.counit_mul_comm y _
    change F.frobPairing.flip (F.selfDualEquiv.symm f.toDual) x = f.toDual x
    rw [hflip, F.selfDualEquiv.apply_symm_apply]

@[simp]
theorem selfDualAlgLinearEquiv_apply (a x : A) :
    (F.selfDualAlgLinearEquiv a).toDual x = F.counit (x * a) :=
  rfl

end FrobeniusReciprocity

/-! ### Section 5: Handle element, 2D TQFT genus evaluation, and Frobenius isomorphisms -/

section HandleAndGenus

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- The **handle element** `h = m(Δ(1)) = m(casimirElem) ∈ A` of a symmetric Frobenius algebra,
corresponding to attaching a handle (punctured torus) in the associated 2D TQFT. -/
def handleElem : A :=
  LinearMap.mul' R A F.casimirElem

theorem handleElem_eq_mul'_frobComul_one :
    F.handleElem = LinearMap.mul' R A (F.frobComul 1) := by
  simp [handleElem]

/-- The handle operator `m ∘ Δ` is right multiplication by `F.handleElem`. -/
theorem mul'_frobComul (x : A) :
    LinearMap.mul' R A (F.frobComul x) = x * F.handleElem := by
  rw [frobComul_apply, mul'_leftAct, handleElem]

/-- The handle operator `m ∘ Δ` is also left multiplication by `F.handleElem`. -/
theorem mul'_frobComul_right (x : A) :
    LinearMap.mul' R A (F.frobComul x) = F.handleElem * x := by
  rw [frobComul_eq_rightAct, mul'_rightAct, handleElem]

/-- **Centrality of the handle element**: `F.handleElem` commutes with every element of `A`. -/
theorem handleElem_commute (x : A) : Commute F.handleElem x := by
  change F.handleElem * x = x * F.handleElem
  rw [← F.mul'_frobComul_right, F.mul'_frobComul]

/-- `F.handleElem` lies in the center `Subalgebra.center R A`. -/
theorem handleElem_mem_center : F.handleElem ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro x
  exact (F.handleElem_commute x).symm

/-- Explicit formula for `handleElem` from a dual coordinate system. -/
theorem handleElem_ofDualCoords {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm hleft hright) :
    (ofDualCoords s u v ε hcomm hleft hright).handleElem = ∑ i ∈ s, u i * v i := by
  simp [handleElem, map_sum]

/-- Explicit formula for `handleElem` from a dual basis. -/
theorem handleElem_eq_sum_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.handleElem = ∑ i : ι, bDual i * b i := by
  rw [handleElem, F.casimirElem_eq_sum_of_dualBasis b bDual hdual, map_sum]
  simp

/-- The **punctured genus-`g` surface operator** `A →ₗ[R] A`, acting as multiplication by
`F.handleElem ^ g` (equivalently `(m ∘ Δ) ^ g`). -/
def surfaceOp (g : ℕ) : A →ₗ[R] A :=
  LinearMap.mulLeft R (F.handleElem ^ g)

@[simp]
theorem surfaceOp_apply (g : ℕ) (x : A) :
    F.surfaceOp g x = F.handleElem ^ g * x :=
  rfl

theorem surfaceOp_apply_right (g : ℕ) (x : A) :
    F.surfaceOp g x = x * F.handleElem ^ g := by
  rw [surfaceOp_apply, ((F.handleElem_commute x).pow_left g).eq]

@[simp]
theorem surfaceOp_zero : F.surfaceOp 0 = LinearMap.id := by
  ext x; simp

theorem surfaceOp_one : F.surfaceOp 1 = LinearMap.mul' R A ∘ₗ F.frobComul := by
  ext x
  simp only [surfaceOp_apply, pow_one, LinearMap.comp_apply, F.mul'_frobComul_right]

/-- Handle-gluing law for punctured surface operators: gluing genus `g₁` and genus `g₂` surfaces
gives genus `g₁ + g₂`. -/
theorem surfaceOp_add (g₁ g₂ : ℕ) :
    F.surfaceOp (g₁ + g₂) = F.surfaceOp g₁ ∘ₗ F.surfaceOp g₂ := by
  ext x
  simp [pow_add, mul_assoc]

theorem surfaceOp_succ (g : ℕ) :
    F.surfaceOp (g + 1) = F.surfaceOp 1 ∘ₗ F.surfaceOp g := by
  rw [add_comm, F.surfaceOp_add]

theorem surfaceOp_eq_pow (g : ℕ) :
    F.surfaceOp g = (F.surfaceOp 1) ^ g := by
  induction g with
  | zero => rw [surfaceOp_zero, pow_zero]; rfl
  | succ g ih =>
    rw [F.surfaceOp_succ, ih, pow_succ', Module.End.mul_eq_comp]

theorem surfaceOp_mul_left (g : ℕ) (x y : A) :
    F.surfaceOp g (x * y) = x * F.surfaceOp g y := by
  rw [surfaceOp_apply, surfaceOp_apply, ← mul_assoc,
    ((F.handleElem_commute x).pow_left g).eq, mul_assoc]

theorem surfaceOp_mul_right (g : ℕ) (x y : A) :
    F.surfaceOp g (x * y) = F.surfaceOp g x * y := by
  simp [mul_assoc]

theorem frobComul_surfaceOp (g : ℕ) (x : A) :
    F.frobComul (F.surfaceOp g x) = leftAct (R := R) (F.handleElem ^ g) (F.frobComul x) := by
  rw [surfaceOp_apply, F.frobComul_mul_left]

/-- The **closed genus-`g` 2D TQFT invariant** `Z(Σ_g) = ε(handleElem ^ g) ∈ R`. -/
def genusEval (g : ℕ) : R :=
  F.counit (F.handleElem ^ g)

@[simp]
theorem genusEval_zero : F.genusEval 0 = F.counit 1 := by
  simp [genusEval]

@[simp]
theorem genusEval_one : F.genusEval 1 = F.counit F.handleElem := by
  simp [genusEval]

theorem genusEval_eq_counit_surfaceOp (g : ℕ) :
    F.genusEval g = F.counit (F.surfaceOp g 1) := by
  simp [genusEval]

/-- Gluing two punctured surfaces of genera `g₁` and `g₂` along their boundary circle yields
`Z(Σ_{g₁ + g₂}) = β(surfaceOp g₁ 1, surfaceOp g₂ 1)`. -/
theorem genusEval_add_eq_pairing (g₁ g₂ : ℕ) :
    F.genusEval (g₁ + g₂) = F.frobPairing (F.surfaceOp g₁ 1) (F.surfaceOp g₂ 1) := by
  simp [genusEval, pow_add]

/-- **Torus invariant equals free rank**: for any symmetric Frobenius algebra possessing a finite
`R`-basis `b : Module.Basis ι R A` with a biorthogonal dual family, the genus-1 invariant
`Z(T²) = ε(handleElem)` equals `(Fintype.card ι : R)`. -/
theorem genusEval_one_eq_card_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.genusEval 1 = (Fintype.card ι : R) := by
  rw [genusEval_one, F.handleElem_eq_sum_of_dualBasis b bDual hdual, map_sum]
  calc
    ∑ i : ι, F.counit (bDual i * b i)
        = ∑ i : ι, F.counit (b i * bDual i) := by
          congr 1; ext i; exact F.counit_mul_comm _ _
    _ = ∑ _i : ι, (1 : R) := by
          congr 1; ext i; simp [hdual i i]
    _ = (Fintype.card ι : R) := by simp

end HandleAndGenus

end SymmetricFrobeniusAlgebra

/-- An isomorphism of symmetric Frobenius algebras over `R`: an `R`-algebra isomorphism
`A ≃ₐ[R] B` intertwining the Frobenius counits. As shown below, this automatically preserves
the Casimir element, comultiplication, handle element, surface operators, and all 2D TQFT
genus evaluations. -/
structure FrobeniusAlgEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B]
    (F₁ : SymmetricFrobeniusAlgebra R A) (F₂ : SymmetricFrobeniusAlgebra R B)
    extends A ≃ₐ[R] B where
  /-- Compatibility with the Frobenius counit. -/
  counit_map : ∀ x : A, F₂.counit (toAlgEquiv x) = F₁.counit x

namespace FrobeniusAlgEquiv

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- Reflexivity of `FrobeniusAlgEquiv`. -/
def refl (F : SymmetricFrobeniusAlgebra R A) : FrobeniusAlgEquiv F F where
  toAlgEquiv := AlgEquiv.refl
  counit_map _ := rfl

/-- Symmetry of `FrobeniusAlgEquiv`. -/
def symm {F₁ : SymmetricFrobeniusAlgebra R A} {F₂ : SymmetricFrobeniusAlgebra R B}
    (e : FrobeniusAlgEquiv F₁ F₂) : FrobeniusAlgEquiv F₂ F₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  counit_map y := by
    have h := e.counit_map (e.toAlgEquiv.symm y)
    simpa using h.symm

/-- Transitivity of `FrobeniusAlgEquiv`. -/
def trans {F₁ : SymmetricFrobeniusAlgebra R A} {F₂ : SymmetricFrobeniusAlgebra R B}
    {F₃ : SymmetricFrobeniusAlgebra R C}
    (e₁ : FrobeniusAlgEquiv F₁ F₂) (e₂ : FrobeniusAlgEquiv F₂ F₃) :
    FrobeniusAlgEquiv F₁ F₃ where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  counit_map x := by
    change F₃.counit (e₂.toAlgEquiv (e₁.toAlgEquiv x)) = F₁.counit x
    rw [e₂.counit_map, e₁.counit_map]

variable {F₁ : SymmetricFrobeniusAlgebra R A} {F₂ : SymmetricFrobeniusAlgebra R B}

/-- A Frobenius algebra isomorphism preserves the Casimir element. -/
theorem map_casimirElem (e : FrobeniusAlgEquiv F₁ F₂) :
    TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap F₁.casimirElem =
      F₂.casimirElem := by
  apply F₂.casimirElem_unique_left
  intro y
  have hstep : ∀ z : A ⊗[R] A,
      leftContract F₂.counit
          (leftAct (R := R) y
            (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap z)) =
        e.toAlgEquiv (leftContract F₁.counit (leftAct (R := R) (e.toAlgEquiv.symm y) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, leftAct_tmul,
        leftContract_tmul, map_smul]
      have hmul : y * e.toAlgEquiv u = e.toAlgEquiv (e.toAlgEquiv.symm y * u) := by
        simp [map_mul]
      rw [hmul, e.counit_map]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [hstep, F₁.leftContract_leftAct_casimir, AlgEquiv.apply_symm_apply]

/-- A Frobenius algebra isomorphism intertwines the Frobenius comultiplications. -/
theorem map_frobComul (e : FrobeniusAlgEquiv F₁ F₂) (x : A) :
    F₂.frobComul (e.toAlgEquiv x) =
      TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap (F₁.frobComul x) := by
  rw [SymmetricFrobeniusAlgebra.frobComul_apply, ← e.map_casimirElem]
  have hstep : ∀ z : A ⊗[R] A,
      leftAct (R := R) (e.toAlgEquiv x)
          (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap z) =
        TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap
          (leftAct (R := R) x z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [map_mul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  exact hstep F₁.casimirElem

/-- A Frobenius algebra isomorphism sends `F₁.handleElem` to `F₂.handleElem`. -/
theorem map_handleElem (e : FrobeniusAlgEquiv F₁ F₂) :
    e.toAlgEquiv F₁.handleElem = F₂.handleElem := by
  rw [SymmetricFrobeniusAlgebra.handleElem, SymmetricFrobeniusAlgebra.handleElem,
    ← e.map_casimirElem]
  have hstep : ∀ z : A ⊗[R] A,
      e.toAlgEquiv (LinearMap.mul' R A z) =
        LinearMap.mul' R B
          (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [map_mul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  exact hstep F₁.casimirElem

/-- A Frobenius algebra isomorphism intertwines all punctured surface operators. -/
theorem map_surfaceOp (e : FrobeniusAlgEquiv F₁ F₂) (g : ℕ) (x : A) :
    e.toAlgEquiv (F₁.surfaceOp g x) = F₂.surfaceOp g (e.toAlgEquiv x) := by
  simp [SymmetricFrobeniusAlgebra.surfaceOp_apply, map_mul, map_pow, e.map_handleElem]

/-- **2D TQFT invariance**: isomorphic symmetric Frobenius algebras have identical closed
genus-`g` invariants for every `g : ℕ`. -/
theorem genusEval_eq (e : FrobeniusAlgEquiv F₁ F₂) (g : ℕ) :
    F₂.genusEval g = F₁.genusEval g := by
  rw [SymmetricFrobeniusAlgebra.genusEval, SymmetricFrobeniusAlgebra.genusEval,
    ← e.map_handleElem, ← map_pow, e.counit_map]

end FrobeniusAlgEquiv

/-! ### Section 6: Separability idempotents, handle-unit criterion, and Maschke splitting -/

section Separability

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A **separability idempotent** of an associative `R`-algebra `A` is an element
`e ∈ A ⊗[R] A` satisfying `μ(e) = 1` and `leftAct x e = rightAct x e` for every `x : A`
(i.e. `∑ (x * uᵢ) ⊗ vᵢ = ∑ uᵢ ⊗ (vᵢ * x)`). -/
structure IsSeparabilityIdempotent (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (e : A ⊗[R] A) : Prop where
  /-- The multiplication map sends `e` to `1`. -/
  mul'_eq_one : LinearMap.mul' R A e = 1
  /-- `e` is central in the `A`-bimodule `A ⊗[R] A`. -/
  leftAct_eq_rightAct : ∀ x : A, leftAct (R := R) x e = rightAct (R := R) x e

namespace IsSeparabilityIdempotent

/-- The `A`-bimodule section `a ↦ leftAct a e` of the multiplication map `A ⊗[R] A → A`. -/
def bimoduleSection (e : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A :=
  leftActMap e

@[simp]
theorem bimoduleSection_apply (e : A ⊗[R] A) (a : A) :
    bimoduleSection e a = leftAct (R := R) a e :=
  rfl

theorem bimoduleSection_eq_rightAct {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (a : A) :
    bimoduleSection e a = rightAct (R := R) a e :=
  he.leftAct_eq_rightAct a

/-- `bimoduleSection e` is a section of `LinearMap.mul' R A`. -/
theorem mul'_bimoduleSection {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (a : A) :
    LinearMap.mul' R A (bimoduleSection e a) = a := by
  rw [bimoduleSection_apply, mul'_leftAct, he.mul'_eq_one, mul_one]

/-- Left `A`-linearity of `bimoduleSection e`. -/
theorem bimoduleSection_mul_left (e : A ⊗[R] A) (x a : A) :
    bimoduleSection e (x * a) = leftAct (R := R) x (bimoduleSection e a) := by
  simp [leftAct_mul]

/-- Right `A`-linearity of `bimoduleSection e`. -/
theorem bimoduleSection_mul_right {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (a y : A) :
    bimoduleSection e (a * y) = rightAct (R := R) y (bimoduleSection e a) := by
  rw [he.bimoduleSection_eq_rightAct, he.bimoduleSection_eq_rightAct, rightAct_mul]

/-- Canonical `R`-linear equivalence `A ⊗[R] A ≃ₗ[R] A ⊗[R] Aᵐᵒᵖ` embedding `A ⊗[R] A` into the
enveloping algebra `Aᵉ = A ⊗[R] Aᵐᵒᵖ`, where `(a ⊗ op b) * (u ⊗ op v) = (a * u) ⊗ op (v * b)`. -/
def toEnvAlg (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A ⊗[R] A ≃ₗ[R] A ⊗[R] Aᵐᵒᵖ :=
  LinearEquiv.lTensor A (MulOpposite.opLinearEquiv R)

@[simp]
theorem toEnvAlg_tmul (u v : A) :
    toEnvAlg R A (u ⊗ₜ[R] v) = u ⊗ₜ[R] MulOpposite.op v :=
  rfl

theorem toEnvAlg_mul_left_right (a b : A) (w : A ⊗[R] A) :
    (a ⊗ₜ[R] MulOpposite.op b) * toEnvAlg R A w =
      toEnvAlg R A (rightAct (R := R) b (leftAct (R := R) a w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
  | add w₁ w₂ h₁ h₂ => simp [mul_add, h₁, h₂]

/-- **Idempotence in the enveloping algebra**: for any (possibly noncommutative) `R`-algebra `A`,
every separability idempotent `e` satisfies `(toEnvAlg e) ^ 2 = toEnvAlg e` in `A ⊗[R] Aᵐᵒᵖ`. -/
theorem toEnvAlg_mul_self {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) :
    toEnvAlg R A e * toEnvAlg R A e = toEnvAlg R A e := by
  have hstep : ∀ z : A ⊗[R] A,
      toEnvAlg R A z * toEnvAlg R A e =
        toEnvAlg R A (rightAct (R := R) (LinearMap.mul' R A z) e) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [toEnvAlg_tmul, toEnvAlg_mul_left_right, he.leftAct_eq_rightAct a, ← rightAct_mul,
        LinearMap.mul'_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, add_mul, h₁, h₂, map_add, rightAct_add, map_add]
  rw [hstep e, he.mul'_eq_one, rightAct_one, LinearMap.id_apply]

/-- For a commutative `R`-algebra `A`, a separability idempotent is literally idempotent in
`A ⊗[R] A`: `e * e = e`. -/
theorem mul_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) : e * e = e := by
  have htmul : ∀ a b : A, ∀ w : A ⊗[R] A,
      (a ⊗ₜ[R] b) * w = rightAct (R := R) b (leftAct (R := R) a w) := by
    intro a b w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm b v]
    | add w₁ w₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hstep : ∀ z : A ⊗[R] A,
      z * e = rightAct (R := R) (LinearMap.mul' R A z) e := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [htmul, he.leftAct_eq_rightAct a, ← rightAct_mul, LinearMap.mul'_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [add_mul, h₁, h₂, map_add, rightAct_add]
  rw [hstep e, he.mul'_eq_one, rightAct_one, LinearMap.id_apply]

/-- Bilinear averaging lift sending `u ⊗ₜ v` to `n ↦ u • f (v • n)` for an `R`-linear map
`f : N →ₗ[R] M` between left `A`-modules. -/
def avgLift {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) : A ⊗[R] A →ₗ[R] (N →ₗ[R] M) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v =>
            { toFun := fun n => u • f (v • n)
              map_add' := fun n₁ n₂ => by simp [smul_add]
              map_smul' := fun r n => by
                have hsm : v • (r • n) = r • (v • n) := by
                  rw [← algebraMap_smul A r n, ← mul_smul, ← Algebra.commutes, mul_smul,
                    algebraMap_smul]
                have hsm' : u • (r • f (v • n)) = r • (u • f (v • n)) := by
                  rw [← algebraMap_smul A r (f (v • n)), ← mul_smul, ← Algebra.commutes,
                    mul_smul, algebraMap_smul]
                simp only [RingHom.id_apply, hsm, map_smul, hsm'] }
          map_add' := fun v₁ v₂ => by ext n; simp [add_smul]
          map_smul' := fun r v => by
            ext n
            have hsm' : u • (r • f (v • n)) = r • (u • f (v • n)) := by
              rw [← algebraMap_smul A r (f (v • n)), ← mul_smul, ← Algebra.commutes, mul_smul,
                algebraMap_smul]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              smul_assoc, map_smul, hsm'] }
      map_add' := fun u₁ u₂ => by ext v n; simp [add_smul]
      map_smul' := fun r u => by
        ext v n
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_assoc] }

@[simp]
theorem avgLift_tmul {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) (u v : A) (n : N) :
    avgLift (R := R) f (u ⊗ₜ[R] v) n = u • f (v • n) :=
  rfl

theorem avgLift_rightAct {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) (a : A) (w : A ⊗[R] A) (n : N) :
    avgLift (R := R) f (rightAct (R := R) a w) n = avgLift (R := R) f w (a • n) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [rightAct_tmul, avgLift_tmul, avgLift_tmul, mul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem avgLift_leftAct {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) (a : A) (w : A ⊗[R] A) (n : N) :
    avgLift (R := R) f (leftAct (R := R) a w) n = a • avgLift (R := R) f w n := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [leftAct_tmul, avgLift_tmul, avgLift_tmul, mul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, smul_add]

/-- The **Maschke averaging operator**: given a separability idempotent `e` and any `R`-linear
map `f : N →ₗ[R] M` between left `A`-modules, averaging `f` against `e` produces an `A`-linear
map `N →ₗ[A] M`. -/
def avgMap {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (f : N →ₗ[R] M) : N →ₗ[A] M where
  toFun n := avgLift (R := R) f e n
  map_add' n₁ n₂ := map_add (avgLift (R := R) f e) n₁ n₂
  map_smul' a n := by
    simp only [RingHom.id_apply]
    rw [← avgLift_rightAct, ← he.leftAct_eq_rightAct a, avgLift_leftAct]

@[simp]
theorem avgMap_apply {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (f : N →ₗ[R] M) (n : N) :
    he.avgMap f n = avgLift (R := R) f e n :=
  rfl

/-- **Maschke surjection splitting**: if an `A`-linear map `π : M →ₗ[A] N` admits an `R`-linear
section `s : N →ₗ[R] M` (`∀ n, π (s n) = n`), then `he.avgMap s` is an `A`-linear section of
`π`. -/
theorem comp_avgMap_section {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (π : M →ₗ[A] N) (s : N →ₗ[R] M) (hs : ∀ n : N, π (s n) = n) :
    π ∘ₗ he.avgMap s = LinearMap.id := by
  ext n
  simp only [LinearMap.comp_apply, avgMap_apply, LinearMap.id_apply]
  have hstep : ∀ w : A ⊗[R] A, π (avgLift (R := R) s w n) = LinearMap.mul' R A w • n := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      rw [avgLift_tmul, map_smul, hs, LinearMap.mul'_apply, mul_smul]
    | add w₁ w₂ h₁ h₂ =>
      simp [map_add, h₁, h₂, add_smul]
  rw [hstep e, he.mul'_eq_one, one_smul]

/-- **Maschke injection splitting**: if an `A`-linear map `ι : M →ₗ[A] N` admits an `R`-linear
retraction `r : N →ₗ[R] M` (`∀ m, r (ι m) = m`), then `he.avgMap r` is an `A`-linear retraction
of `ι`. -/
theorem avgMap_retraction_comp {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (ι : M →ₗ[A] N) (r : N →ₗ[R] M) (hr : ∀ m : M, r (ι m) = m) :
    he.avgMap r ∘ₗ ι = LinearMap.id := by
  ext m
  simp only [LinearMap.comp_apply, avgMap_apply, LinearMap.id_apply]
  have hstep : ∀ w : A ⊗[R] A, avgLift (R := R) r w (ι m) = LinearMap.mul' R A w • m := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      rw [avgLift_tmul, ← ι.map_smul v m, hr, LinearMap.mul'_apply, mul_smul]
    | add w₁ w₂ h₁ h₂ =>
      simp [map_add, h₁, h₂, add_smul]
  rw [hstep e, he.mul'_eq_one, one_smul]

/-- Every `R`-split `A`-linear surjection splits `A`-linearly over a separable algebra. -/
theorem exists_linearMap_section {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (π : M →ₗ[A] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[A] M, π ∘ₗ s' = LinearMap.id :=
  let ⟨s, hsec⟩ := hs
  ⟨he.avgMap s, he.comp_avgMap_section π s hsec⟩

/-- Every `R`-split `A`-linear injection splits `A`-linearly over a separable algebra. -/
theorem exists_linearMap_retraction {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (ι : M →ₗ[A] N) (hr : ∃ r : N →ₗ[R] M, ∀ m : M, r (ι m) = m) :
    ∃ r' : N →ₗ[A] M, r' ∘ₗ ι = LinearMap.id :=
  let ⟨r, hret⟩ := hr
  ⟨he.avgMap r, he.avgMap_retraction_comp ι r hret⟩

/-- Over a field `k`, every surjective `A`-linear map splits `A`-linearly when `A` has a
separability idempotent (semisimplicity / Maschke splitting). -/
theorem exists_linearMap_section_of_surjective {k A M N : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    {e : A ⊗[k] A} (he : IsSeparabilityIdempotent k A e)
    (π : M →ₗ[A] N) (hsurj : Function.Surjective π) :
    ∃ s' : N →ₗ[A] M, π ∘ₗ s' = LinearMap.id := by
  have hrange : LinearMap.range (π.restrictScalars k) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  obtain ⟨s, hs⟩ := (π.restrictScalars k).exists_rightInverse_of_surjective hrange
  exact he.exists_linearMap_section π ⟨s, fun n => LinearMap.congr_fun hs n⟩

/-- Over a field `k`, every injective `A`-linear map splits `A`-linearly when `A` has a
separability idempotent. -/
theorem exists_linearMap_retraction_of_injective {k A M N : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    {e : A ⊗[k] A} (he : IsSeparabilityIdempotent k A e)
    (ι : M →ₗ[A] N) (hinj : Function.Injective ι) :
    ∃ r' : N →ₗ[A] M, r' ∘ₗ ι = LinearMap.id := by
  have hker : LinearMap.ker (ι.restrictScalars k) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨r, hr⟩ := (ι.restrictScalars k).exists_leftInverse_of_injective hker
  exact he.exists_linearMap_retraction ι ⟨r, fun m => LinearMap.congr_fun hr m⟩

end IsSeparabilityIdempotent

/-- **Handle-unit separability criterion**: if the handle element `F.handleElem` of a symmetric
Frobenius algebra `F` is a unit `u : Aˣ`, then `leftAct (↑u⁻¹ : A) F.casimirElem` is a
separability idempotent for `A`. -/
theorem separabilityIdempotent_of_isUnit_handle (F : SymmetricFrobeniusAlgebra R A)
    (u : Aˣ) (hu : (u : A) = F.handleElem) :
    IsSeparabilityIdempotent R A (leftAct (R := R) (↑u⁻¹ : A) F.casimirElem) where
  mul'_eq_one := by
    rw [mul'_leftAct, ← SymmetricFrobeniusAlgebra.handleElem, ← hu, Units.inv_mul]
  leftAct_eq_rightAct x := by
    have hcomm : Commute (u : A) x := by rw [hu]; exact F.handleElem_commute x
    have hcomm_inv : Commute (↑u⁻¹ : A) x := hcomm.units_inv_left
    rw [← leftAct_mul, ← hcomm_inv.eq, leftAct_mul, F.leftAct_casimirElem_eq_rightAct x,
      leftAct_rightAct_comm]

/-- Existence form of the handle-unit separability criterion. -/
theorem exists_separabilityIdempotent_of_isUnit_handle (F : SymmetricFrobeniusAlgebra R A)
    (hu : IsUnit F.handleElem) :
    ∃ e : A ⊗[R] A, IsSeparabilityIdempotent R A e := by
  obtain ⟨u, hu⟩ := hu
  exact ⟨leftAct (R := R) (↑u⁻¹ : A) F.casimirElem,
    separabilityIdempotent_of_isUnit_handle F u hu⟩

/-- Maschke surjection splitting directly from invertibility of `F.handleElem`. -/
theorem exists_linearMap_section_of_isUnit_handle {M N : Type*}
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (F : SymmetricFrobeniusAlgebra R A) (hu : IsUnit F.handleElem)
    (π : M →ₗ[A] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[A] M, π ∘ₗ s' = LinearMap.id := by
  obtain ⟨e, he⟩ := exists_separabilityIdempotent_of_isUnit_handle F hu
  exact he.exists_linearMap_section π hs

end Separability

end ExoticS4.FrobeniusKhovanovAlgebra
