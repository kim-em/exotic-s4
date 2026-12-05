/-
The operators `2 L_E - c Ω` on alternating forms and their commutators with interior products.
-/
module

public import ExoticS4.Lib.ArcGroup.Laplacian
public import TauCeti.LinearAlgebra.Alternating.Derivation

/-!
# The right-hand side of the Laplacian identity

Let `L` be a Lie algebra, `E : L → L` a linear map, `e f h : L` and `c` a scalar. On alternating
forms on `L` consider

* `L_E`, the derivation `E.alternatingDerivation` (for `E = u d/du` on `𝔰𝔩₂[u]` this multiplies a
  form of loop-rotation weight `w` by `w`);
* the Casimir operator `Ω = L_e L_f + L_f L_e + c L_h L_h` (`casimirOp`);
* `T = 2 L_E - c Ω` (`laplacianRHS`).

This file computes the commutator of `T` with interior products (`curryLeft_laplacianRHS`), and
the commutator of that commutator (`curryLeft_rhsDefect`), in the form required by
`ExoticS4.ArcGroup.laplacian_eq_of`. This is step C.1 of `ExoticS4/Lib/ArcGroup/STATUS.md`.
-/

@[expose] public section

open AlternatingMap
open scoped TensorProduct

namespace ExoticS4.ArcGroup

variable {R L N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

omit [LieRingModule L N] [LieModule R L N] in
/-- `ι_x L_E ω = L_E ι_x ω + ι_{E x} ω`. -/
theorem curryLeft_alternatingDerivation {n : ℕ} (E : L →ₗ[R] L)
    (ω : L [⋀^Fin (n + 1)]→ₗ[R] N) (x : L) :
    (E.alternatingDerivation ω).curryLeft x =
      E.alternatingDerivation (ω.curryLeft x) + ω.curryLeft (E x) := by
  ext v
  simp [LinearMap.alternatingDerivation_apply, Fin.sum_univ_succ, Matrix.vecCons,
    ← Fin.cons_update, Fin.update_cons_zero]
  abel

/-- Lie derivatives of `0`-forms with values in a trivial module vanish. -/
theorem lie_zeroForm [LieModule.IsTrivial L N] (a : L) (η : L [⋀^Fin 0]→ₗ[R] N) : ⁅a, η⁆ = 0 := by
  ext v
  simp [LieModule.IsTrivial.trivial]

variable (E : L →ₗ[R] L) (e f h : L) (c : R)

/-- The adjoint Casimir `y ↦ ⁅f, ⁅e, y⁆⁆ + ⁅e, ⁅f, y⁆⁆ + c • ⁅h, ⁅h, y⁆⁆`. -/
def casAd : L →ₗ[R] L :=
  LieModule.toEnd R L L f ∘ₗ LieModule.toEnd R L L e +
    LieModule.toEnd R L L e ∘ₗ LieModule.toEnd R L L f +
    c • (LieModule.toEnd R L L h ∘ₗ LieModule.toEnd R L L h)

@[simp]
theorem casAd_apply (y : L) :
    casAd e f h c y = ⁅f, ⁅e, y⁆⁆ + ⁅e, ⁅f, y⁆⁆ + c • ⁅h, ⁅h, y⁆⁆ := rfl

/-- The Casimir operator `Ω = L_e L_f + L_f L_e + c L_h L_h` on `n`-forms. -/
def casimirOp (n : ℕ) : (L [⋀^Fin n]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N :=
  LieModule.toEnd R L _ e ∘ₗ LieModule.toEnd R L _ f +
    LieModule.toEnd R L _ f ∘ₗ LieModule.toEnd R L _ e +
    c • (LieModule.toEnd R L _ h ∘ₗ LieModule.toEnd R L _ h)

@[simp]
theorem casimirOp_apply {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] N) :
    casimirOp e f h c n ω = ⁅e, ⁅f, ω⁆⁆ + ⁅f, ⁅e, ω⁆⁆ + c • ⁅h, ⁅h, ω⁆⁆ := rfl

/-- `V_x ω = L_e ι_{⁅f, x⁆} ω + L_f ι_{⁅e, x⁆} ω + c L_h ι_{⁅h, x⁆} ω`. -/
def vOp (x : L) (n : ℕ) : (L [⋀^Fin (n + 1)]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N where
  toFun ω := ⁅e, ω.curryLeft ⁅f, x⁆⁆ + ⁅f, ω.curryLeft ⁅e, x⁆⁆ + c • ⁅h, ω.curryLeft ⁅h, x⁆⁆
  map_add' ω ω' := by simp only [curryLeft_add, LinearMap.add_apply, lie_add, smul_add]; abel
  map_smul' r ω := by
    simp only [curryLeft_smul, LinearMap.smul_apply, lie_smul, RingHom.id_apply, smul_add,
      smul_comm r c]

@[simp]
theorem vOp_apply (x : L) {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] N) :
    vOp e f h c x n ω =
      ⁅e, ω.curryLeft ⁅f, x⁆⁆ + ⁅f, ω.curryLeft ⁅e, x⁆⁆ + c • ⁅h, ω.curryLeft ⁅h, x⁆⁆ := rfl

/-- `ι_x Ω ω = Ω ι_x ω - 2 V_x ω + ι_{casAd x} ω`. -/
theorem curryLeft_casimirOp {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] N) (x : L) :
    (casimirOp e f h c (n + 1) ω).curryLeft x =
      casimirOp e f h c n (ω.curryLeft x) - (2 : R) • vOp e f h c x n ω +
        ω.curryLeft (casAd e f h c x) := by
  simp only [casimirOp_apply, vOp_apply, casAd_apply, curryLeft_add, curryLeft_smul,
    LinearMap.add_apply, LinearMap.smul_apply, curryLeft_lie, lie_sub, map_add, map_smul]
  module

/-- The operator `T = 2 L_E - c Ω`, the right-hand side of the Laplacian identity. -/
def laplacianRHS (n : ℕ) : (L [⋀^Fin n]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N :=
  (2 : R) • E.alternatingDerivation - c • casimirOp e f h c n

/-- The commutator `U_x` of `T` with the interior product `ι_x`. -/
def rhsDefect (x : L) (n : ℕ) : (L [⋀^Fin (n + 1)]→ₗ[R] N) →ₗ[R] L [⋀^Fin n]→ₗ[R] N :=
  (curryLeftLinearMap (R := R) (M := L) (N := N) (n := n)).flip
      ((2 : R) • E x - c • casAd e f h c x) + (2 * c) • vOp e f h c x n

/-- The tensor whose contraction is the commutator of `U_x` with `ι_y`. -/
def rhsTensor (x y : L) : L ⊗[R] L :=
  -((2 * c) • (⁅f, x⁆ ⊗ₜ[R] ⁅e, y⁆ + ⁅e, x⁆ ⊗ₜ[R] ⁅f, y⁆ + c • (⁅h, x⁆ ⊗ₜ[R] ⁅h, y⁆)))

/-- `T` vanishes on `0`-forms with values in a trivial module. -/
theorem laplacianRHS_zero [LieModule.IsTrivial L N] (ω : L [⋀^Fin 0]→ₗ[R] N) :
    laplacianRHS E e f h c 0 ω = 0 := by
  have hE : E.alternatingDerivation ω = 0 := by
    ext v
    simp [LinearMap.alternatingDerivation_apply]
  simp [laplacianRHS, hE, lie_zeroForm]

/-- `ι_x T ω = T ι_x ω + U_x ω`. -/
theorem curryLeft_laplacianRHS {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] N) (x : L) :
    (laplacianRHS E e f h c (n + 1) ω).curryLeft x =
      laplacianRHS E e f h c n (ω.curryLeft x) + rhsDefect E e f h c x n ω := by
  simp only [laplacianRHS, rhsDefect, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.flip_apply, curryLeftLinearMap_apply, curryLeft_sub,
    curryLeft_smul, curryLeft_alternatingDerivation, curryLeft_casimirOp, map_sub, map_smul]
  module

/-- `ι_y U_x ω = ι_{rhsTensor x y} ω - U_x ι_y ω`. -/
theorem curryLeft_rhsDefect {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[R] N) (x y : L) :
    (rhsDefect E e f h c x (n + 1) ω).curryLeft y =
      contract₂ (rhsTensor e f h c x y) ω - rhsDefect E e f h c x n (ω.curryLeft y) := by
  have h0 := curryLeft_curryLeft_eq_neg ω ((2 : R) • E x - c • casAd e f h c x) y
  have h1 := curryLeft_curryLeft_eq_neg ω ⁅f, x⁆ y
  have h2 := curryLeft_curryLeft_eq_neg ω ⁅e, x⁆ y
  have h3 := curryLeft_curryLeft_eq_neg ω ⁅h, x⁆ y
  simp only [rhsDefect, rhsTensor, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, curryLeftLinearMap_apply, vOp_apply, curryLeft_add, curryLeft_smul,
    curryLeft_lie, h0, h1, h2, h3, lie_neg, map_neg, map_add, map_smul, contract₂_tmul,
    LinearMap.neg_apply]
  module

end ExoticS4.ArcGroup
