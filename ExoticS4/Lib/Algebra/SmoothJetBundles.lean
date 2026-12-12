/-
Localized smooth jet rings `JetRingLoc F e N`, dependent Jacobian invertibility, and one-step
polynomial elimination `jetRingLocSuccEquivMvPolynomial` (Paper X Lemma 10.1, l.6031, l.6090).
-/
module

public import ExoticS4.Lib.Algebra.AlgebraicJetRings
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Localized Smooth Jet Bundles and One-Step Polynomial Elimination

Continuing `ExoticS4.Lib.Algebra.AlgebraicJetRings` (Paper X Lemma 10.1, l.6031, l.6090):
constructs `JetRingLoc F e N` and proves `jetRingLocSuccEquivMvPolynomial`.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

/-! ### Section 4: Paper X Lemma 10.1 — Smooth Jet Bundles & Polynomial Isomorphism -/

section SmoothJetBundles

variable {R : Type*} [CommRing R]

/-- The order-`0` Jacobian minor element `Δ₀ ∈ JetRing F 0` associated to a coordinate split
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
def jetMinor₀ {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : JetRing F 0 :=
  jetRingMk F 0 (lowerEval (jacobianMinor F e))

/-- The Jacobian minor element `Δ_N ∈ JetRing F N` pulled back from `Δ₀ ∈ JetRing F 0`. -/
def jetMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : JetRing F N :=
  jetTransition F (Nat.zero_le N) (jetMinor₀ F e)

theorem jetMinor_eq_mk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetMinor F e N = jetRingMk F N (lowerEval (jacobianMinor F e)) := by
  unfold jetMinor jetMinor₀
  rw [jetTransition_mk]
  congr 1
  change MvPolynomial.rename _ (MvPolynomial.rename _ (jacobianMinor F e)) = _
  rw [MvPolynomial.rename_rename]
  rfl

@[simp]
theorem jetTransition_jetMinor {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    jetTransition F hMN (jetMinor F e M) = jetMinor F e N := by
  unfold jetMinor
  rw [← AlgHom.comp_apply, jetTransition_comp]

/-- The localized `N`-th jet ring `JetRingLoc F e N := Localization.Away (jetMinor F e N)` over
the smooth Jacobian minor locus `{Δ ≠ 0}`. -/
abbrev JetRingLoc {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Type _ :=
  Localization.Away (jetMinor F e N)

/-- Canonical localization `R`-algebra map `JetRing F N →ₐ[R] JetRingLoc F e N`. -/
def jetLocMk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : JetRing F N →ₐ[R] JetRingLoc F e N :=
  IsScalarTower.toAlgHom R (JetRing F N) (JetRingLoc F e N)

/-- The image of the jet variable `X_{j, k}` in `JetRingLoc F e N`. -/
def jetLocVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (j : Fin n) (k : Fin (N + 1)) : JetRingLoc F e N :=
  jetLocMk F e N (jetRingVar F N j k)

/-- Extensionality for `R`-algebra homomorphisms out of `JetRingLoc F e N`: two homomorphisms
are equal iff they agree on all jet variables `jetLocVar F e N j k`. -/
theorem jetRingLoc_algHom_ext {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    {φ ψ : JetRingLoc F e N →ₐ[R] S}
    (h : ∀ j k, φ (jetLocVar F e N j k) = ψ (jetLocVar F e N j k)) :
    φ = ψ := by
  have hjet : φ.comp (jetLocMk F e N) = ψ.comp (jetLocMk F e N) :=
    jetRing_algHom_ext F N h
  have hring : φ.toRingHom.comp (algebraMap (JetRing F N) (JetRingLoc F e N)) =
      ψ.toRingHom.comp (algebraMap (JetRing F N) (JetRingLoc F e N)) :=
    congrArg AlgHom.toRingHom hjet
  exact AlgHom.toRingHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (jetMinor F e N)) hring)

/-- Canonical `R`-algebra transition homomorphism `JetRingLoc F e M →ₐ[R] JetRingLoc F e N`
for `M ≤ N`. -/
def jetTransitionLoc {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    JetRingLoc F e M →ₐ[R] JetRingLoc F e N :=
  IsLocalization.Away.liftAlgHom (jetMinor F e M)
    (f := (jetLocMk F e N).comp (jetTransition F hMN))
    (by
      rw [AlgHom.comp_apply, jetTransition_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (jetMinor F e N))

@[simp]
theorem jetTransitionLoc_mk {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (x : JetRing F M) :
    jetTransitionLoc F e hMN (jetLocMk F e M x) = jetLocMk F e N (jetTransition F hMN x) := by
  unfold jetTransitionLoc jetLocMk
  exact IsLocalization.Away.lift_eq (jetMinor F e M)
    (g := ((jetLocMk F e N).comp (jetTransition F hMN)).toRingHom)
    (by
      change IsUnit (jetLocMk F e N (jetTransition F hMN (jetMinor F e M)))
      rw [jetTransition_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (jetMinor F e N)) x

@[simp]
theorem jetTransitionLoc_var {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (j : Fin n) (k : Fin (M + 1)) :
    jetTransitionLoc F e hMN (jetLocVar F e M j k) =
      jetLocVar F e N j (Fin.castLE (Nat.succ_le_succ hMN) k) := by
  simp [jetLocVar]

theorem jetTransitionLoc_refl {m n d N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    jetTransitionLoc F e (le_refl N) = AlgHom.id R (JetRingLoc F e N) := by
  apply jetRingLoc_algHom_ext
  intro j k
  simp

theorem jetTransitionLoc_comp {m n d L M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hLM : L ≤ M) (hMN : M ≤ N) :
    (jetTransitionLoc F e hMN).comp (jetTransitionLoc F e hLM) =
      jetTransitionLoc F e (le_trans hLM hMN) := by
  apply jetRingLoc_algHom_ext
  intro j k
  simp

/-- Diamond-free `JetRingLoc F e 0`-algebra structure on `JetRingLoc F e N`:
definitionally `Algebra.id` at `N = 0` and induced by `jetTransitionLoc (Nat.zero_le (N + 1))`
for `N + 1`. -/
instance instAlgebraJetRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : (N : ℕ) → Algebra (JetRingLoc F e 0) (JetRingLoc F e N)
  | 0 => Algebra.id (JetRingLoc F e 0)
  | N + 1 => (jetTransitionLoc F e (Nat.zero_le (N + 1))).toRingHom.toAlgebra

theorem algebraMap_jetRingLocBase_apply {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRingLoc F e 0) :
    algebraMap (JetRingLoc F e 0) (JetRingLoc F e N) x =
      jetTransitionLoc F e (Nat.zero_le N) x := by
  cases N with
  | zero =>
    rw [jetTransitionLoc_refl]
    rfl
  | succ N =>
    rfl

instance instIsScalarTowerJetRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    IsScalarTower R (JetRingLoc F e 0) (JetRingLoc F e N) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [algebraMap_jetRingLocBase_apply, (jetTransitionLoc F e (Nat.zero_le N)).commutes]

/-- Transition homomorphism `JetRingLoc F e M →ₐ[JetRingLoc F e 0] JetRingLoc F e N` as a
`JetRingLoc F e 0`-algebra homomorphism. -/
def jetTransitionLocBase {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    JetRingLoc F e M →ₐ[JetRingLoc F e 0] JetRingLoc F e N where
  toRingHom := (jetTransitionLoc F e hMN).toRingHom
  commutes' x := by
    rw [algebraMap_jetRingLocBase_apply, algebraMap_jetRingLocBase_apply]
    change (jetTransitionLoc F e hMN).comp (jetTransitionLoc F e (Nat.zero_le M)) x = _
    rw [jetTransitionLoc_comp]

@[simp]
theorem jetTransitionLocBase_apply {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (x : JetRingLoc F e M) :
    jetTransitionLocBase F e hMN x = jetTransitionLoc F e hMN x :=
  rfl

/-- `JetRingLoc F e 0`-algebra extensionality out of `JetRingLoc F e N`. -/
theorem jetRingLoc_baseAlgHom_ext {m n d : ℕ} {S : Type*} [CommRing S]
    [Algebra R S] (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    {φ ψ : JetRingLoc F e N →ₐ[JetRingLoc F e 0] S}
    (h : ∀ j k, φ (jetLocVar F e N j k) = ψ (jetLocVar F e N j k)) :
    φ = ψ := by
  have hR : φ.restrictScalars R = ψ.restrictScalars R := jetRingLoc_algHom_ext F e N h
  ext x
  exact AlgHom.congr_fun hR x

/-! #### 4.1 Dependent Jacobian Invertibility inside `JetRingLoc F e N` -/

/-- The `m × m` dependent Jacobian matrix evaluated at the order-`0` jet variables inside
`JetRingLoc F e N`. -/
def jetDepJac {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Matrix (Fin m) (Fin m) (JetRingLoc F e N) :=
  evalJacobianDep F e fun j => jetLocVar F e N j 0

/-- The `m × d` free Jacobian matrix evaluated at the order-`0` jet variables inside
`JetRingLoc F e N`. -/
def jetFreeJac {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Matrix (Fin m) (Fin d) (JetRingLoc F e N) :=
  evalJacobianFree F e fun j => jetLocVar F e N j 0

/-- Evaluating any `p : MvPolynomial (Fin n) R` at the order-`0` variables in `JetRingLoc F e N`
agrees with `jetLocMk (jetRingMk (lowerEval p))`. -/
theorem aeval_jetLocVar_zero {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun j => jetLocVar F e N j 0) p =
      jetLocMk F e N (jetRingMk F N (lowerEval p)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [lowerEval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, lowerEval_X]
    rfl

theorem jetDepJac_det {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    (jetDepJac F e N).det = jetLocMk F e N (jetMinor F e N) := by
  rw [jetDepJac, evalJacobianDep_det, aeval_jetLocVar_zero]
  exact congrArg (jetLocMk F e N) (jetMinor_eq_mk F e N).symm

/-- The explicit inverse of the `m × m` dependent Jacobian matrix inside `JetRingLoc F e N`,
given by `Δ_N⁻¹ • adjugate (jetDepJac F e N)`. -/
def jetDepJacInv {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Matrix (Fin m) (Fin m) (JetRingLoc F e N) :=
  IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N) •
    (jetDepJac F e N).adjugate

theorem jetDepJac_mul_inv {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetDepJac F e N * jetDepJacInv F e N = 1 := by
  unfold jetDepJacInv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, jetDepJac_det, smul_smul, mul_comm]
  have hmul : algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
      IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N) = 1 :=
    IsLocalization.Away.mul_invSelf (jetMinor F e N)
  change (algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
    IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N)) • (1 : Matrix _ _ _) = 1
  rw [hmul, one_smul]

theorem jetDepJacInv_mul {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetDepJacInv F e N * jetDepJac F e N = 1 := by
  unfold jetDepJacInv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, jetDepJac_det, smul_smul, mul_comm]
  have hmul : algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
      IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N) = 1 :=
    IsLocalization.Away.mul_invSelf (jetMinor F e N)
  change (algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
    IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N)) • (1 : Matrix _ _ _) = 1
  rw [hmul, one_smul]

theorem jetTransitionLoc_jetDepJac {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (i i' : Fin m) :
    jetTransitionLoc F e hMN (jetDepJac F e M i i') = jetDepJac F e N i i' := by
  simp only [jetDepJac, evalJacobianDep_apply, evalJacobian_apply, aeval_jetLocVar_zero,
    jetTransitionLoc_mk, jetTransition_mk]
  congr 2
  change MvPolynomial.rename _ (MvPolynomial.rename _ _) = _
  rw [MvPolynomial.rename_rename]
  rfl

theorem jetTransitionLoc_jetFreeJac {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (i : Fin m) (l : Fin d) :
    jetTransitionLoc F e hMN (jetFreeJac F e M i l) = jetFreeJac F e N i l := by
  simp only [jetFreeJac, evalJacobianFree_apply, evalJacobian_apply, aeval_jetLocVar_zero,
    jetTransitionLoc_mk, jetTransition_mk]
  congr 2
  change MvPolynomial.rename _ (MvPolynomial.rename _ _) = _
  rw [MvPolynomial.rename_rename]
  rfl

theorem jetTransitionLoc_jetDepJacInv {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (i i' : Fin m) :
    jetTransitionLoc F e hMN (jetDepJacInv F e M i i') = jetDepJacInv F e N i i' := by
  have hmap : (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) * jetDepJac F e N = 1 := by
    have h1 := congrArg (Matrix.map · (jetTransitionLoc F e hMN)) (jetDepJacInv_mul F e M)
    rw [Matrix.map_mul, Matrix.map_one (jetTransitionLoc F e hMN) (map_zero _) (map_one _)] at h1
    have h2 : (jetDepJac F e M).map (jetTransitionLoc F e hMN) = jetDepJac F e N := by
      ext r t
      exact jetTransitionLoc_jetDepJac F e hMN r t
    rwa [h2] at h1
  have heq : (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) = jetDepJacInv F e N := by
    calc
      (jetDepJacInv F e M).map (jetTransitionLoc F e hMN)
          = (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) * 1 := (Matrix.mul_one _).symm
      _ = (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) *
            (jetDepJac F e N * jetDepJacInv F e N) := by rw [jetDepJac_mul_inv]
      _ = ((jetDepJacInv F e M).map (jetTransitionLoc F e hMN) * jetDepJac F e N) *
            jetDepJacInv F e N := (Matrix.mul_assoc _ _ _).symm
      _ = jetDepJacInv F e N := by rw [hmap, Matrix.one_mul]
  exact congrFun (congrFun heq i) i'

/-! #### 4.2 One-Step Polynomial Elimination (`jetRingLocSuccEquivMvPolynomial`) -/

/-- Explicit polynomial expression for the top-order dependent variable `X_{e(inl i), N+1}` in
`MvPolynomial (Fin d) (JetRingLoc F e N)` obtained by linearly inverting `jetDepJac F e N`. -/
def jetTopDepElim {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (i : Fin m) :
    MvPolynomial (Fin d) (JetRingLoc F e N) :=
  -∑ i' : Fin m,
    MvPolynomial.C (jetDepJacInv F e N i i') *
      ((∑ l : Fin d, MvPolynomial.C (jetFreeJac F e N i' l) * MvPolynomial.X l) +
        MvPolynomial.C (jetLocMk F e N (jetRingMk F N (jetLowerTermPrev (F i') N))))

/-- The `R`-algebra homomorphism `JetPoly R n (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N)`
that retains variables of order `≤ N` as constants, sends top-order free variables to `X l`, and
eliminates top-order dependent variables via `jetTopDepElim`. -/
def jetSuccToPolyRaw {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    JetPoly R n (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
  MvPolynomial.aeval fun jk : Fin n × Fin (N + 2) =>
    if hk : (jk.2 : ℕ) < N + 1 then
      MvPolynomial.C (jetLocVar F e N jk.1 ⟨jk.2, hk⟩)
    else
      match e.symm jk.1 with
      | Sum.inl i => jetTopDepElim F e N i
      | Sum.inr l => MvPolynomial.X l

theorem jetSuccToPolyRaw_comp_embed {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : JetPoly R n N) :
    jetSuccToPolyRaw F e N (jetEmbedPoly (Nat.le_succ N) p) =
      MvPolynomial.C (jetLocMk F e N (jetRingMk F N p)) := by
  let ψ₁ : JetPoly R n N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    (jetSuccToPolyRaw F e N).comp (jetEmbedPoly (Nat.le_succ N))
  let cHom : JetRingLoc F e N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    IsScalarTower.toAlgHom R (JetRingLoc F e N) (MvPolynomial (Fin d) (JetRingLoc F e N))
  let ψ₂ : JetPoly R n N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    cHom.comp ((jetLocMk F e N).comp (jetRingMk F N))
  have h : ψ₁ = ψ₂ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    simp only [ψ₁, ψ₂, cHom, AlgHom.comp_apply, jetEmbedPoly_X, jetSuccToPolyRaw,
      MvPolynomial.aeval_X, Fin.val_castLE, dite_eq_left k.isLt]
    rfl
  exact AlgHom.congr_fun h p

theorem jetSuccToPolyRaw_lowerEval {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    jetSuccToPolyRaw F e N (lowerEval p) =
      MvPolynomial.C (jetLocMk F e N (jetRingMk F N (lowerEval p))) := by
  have h : lowerEval (R := R) (N := N + 1) p =
      jetEmbedPoly (Nat.le_succ N) (lowerEval (R := R) (N := N) p) := by
    change MvPolynomial.rename _ p = MvPolynomial.rename _ (MvPolynomial.rename _ p)
    rw [MvPolynomial.rename_rename]
    rfl
  rw [h, jetSuccToPolyRaw_comp_embed]

theorem jetSuccToPolyRaw_kills_jetEq {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (i : Fin m) (k : Fin (N + 2)) :
    jetSuccToPolyRaw F e N (jetEq (F i) k) = 0 := by
  by_cases hk : (k : ℕ) < N + 1
  · have hk_eq : k = Fin.castLE (Nat.succ_le_succ (Nat.le_succ N)) ⟨k.val, hk⟩ := rfl
    rw [hk_eq, ← jetEmbedPoly_jetEq (Nat.le_succ N), jetSuccToPolyRaw_comp_embed,
      jetRingMk_jetEq, map_zero, map_zero]
  · have hk_last : k = Fin.last (N + 1) := by
      ext
      simp only [Fin.val_last]
      omega
    subst hk_last
    rw [jetEq_linear_top_last, map_add, map_sum, jetSuccToPolyRaw_comp_embed]
    have hterm : ∀ j : Fin n,
        jetSuccToPolyRaw F e N
            (lowerEval (MvPolynomial.pderiv j (F i)) * MvPolynomial.X (j, Fin.last (N + 1))) =
          MvPolynomial.C
              (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv j (F i))))) *
            (match e.symm j with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l) := by
      intro j
      rw [map_mul, jetSuccToPolyRaw_lowerEval]
      congr 1
      simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_last,
        dite_eq_right (lt_irrefl (N + 1))]
    simp_rw [hterm]
    have hsum_split :
        (∑ j : Fin n,
          MvPolynomial.C
            (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv j (F i))))) *
            (match e.symm j with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l)) =
          (∑ i' : Fin m,
            MvPolynomial.C
              (jetLocMk F e N
                (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inl i')) (F i))))) *
              jetTopDepElim F e N i') +
          (∑ l : Fin d,
            MvPolynomial.C
              (jetLocMk F e N
                (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inr l)) (F i))))) *
              MvPolynomial.X l) := by
      have hsum_eq := Fintype.sum_equiv e
        (fun s =>
          MvPolynomial.C
            (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e s) (F i))))) *
            (match s with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l))
        (fun j =>
          MvPolynomial.C
            (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv j (F i))))) *
            (match e.symm j with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l))
        (fun s => by simp)
      rw [← hsum_eq, Fintype.sum_sum_type]
    rw [hsum_split]
    set rhs : Fin m → MvPolynomial (Fin d) (JetRingLoc F e N) := fun i' =>
      (∑ l : Fin d, MvPolynomial.C (jetFreeJac F e N i' l) * MvPolynomial.X l) +
        MvPolynomial.C (jetLocMk F e N (jetRingMk F N (jetLowerTermPrev (F i') N)))
    have hdep_sum :
        (∑ i' : Fin m,
            MvPolynomial.C
              (jetLocMk F e N
                (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inl i')) (F i))))) *
              jetTopDepElim F e N i') = -rhs i := by
      have hcoeff : ∀ i' : Fin m,
          jetLocMk F e N
            (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inl i')) (F i)))) =
            jetDepJac F e N i i' := fun i' =>
        (aeval_jetLocVar_zero F e N (MvPolynomial.pderiv (e (Sum.inl i')) (F i))).symm
      simp_rw [hcoeff, jetTopDepElim, mul_neg, Finset.sum_neg_distrib]
      congr 1
      calc
        ∑ i' : Fin m, MvPolynomial.C (jetDepJac F e N i i') *
              ∑ r : Fin m, MvPolynomial.C (jetDepJacInv F e N i' r) * rhs r
            = ∑ i' : Fin m, ∑ r : Fin m,
                MvPolynomial.C (jetDepJac F e N i i' * jetDepJacInv F e N i' r) * rhs r := by
              apply Finset.sum_congr rfl
              intro i' _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r _
              rw [map_mul, mul_assoc]
        _ = ∑ r : Fin m,
              (∑ i' : Fin m, MvPolynomial.C (jetDepJac F e N i i' * jetDepJacInv F e N i' r)) *
                rhs r := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro r _
              rw [Finset.sum_mul]
        _ = ∑ r : Fin m, MvPolynomial.C ((jetDepJac F e N * jetDepJacInv F e N) i r) * rhs r := by
              apply Finset.sum_congr rfl
              intro r _
              rw [← map_sum, Matrix.mul_apply]
        _ = rhs i := by
              rw [jetDepJac_mul_inv]
              have h1 : ∀ r : Fin m,
                  MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) (JetRingLoc F e N)) i r) * rhs r =
                    if r = i then rhs i else 0 := by
                intro r
                by_cases hr : r = i
                · subst hr; simp
                · simp [Ne.symm hr, hr]
              simp_rw [h1, Finset.sum_ite_eq']
              simp
    have hfree_eq : ∀ l : Fin d,
        jetLocMk F e N
          (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inr l)) (F i)))) =
          jetFreeJac F e N i l := fun l =>
      (aeval_jetLocVar_zero F e N (MvPolynomial.pderiv (e (Sum.inr l)) (F i))).symm
    rw [hdep_sum]
    simp_rw [hfree_eq]
    rw [add_assoc]
    exact neg_add_cancel (rhs i)

/-- The `R`-algebra homomorphism
`JetRingLoc F e (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N)`
eliminating top-order dependent jet variables. -/
def jetSuccToPolyR {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    JetRingLoc F e (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
  IsLocalization.Away.liftAlgHom (jetMinor F e (N + 1))
    (f := jetRingLift F (N + 1) (jetSuccToPolyRaw F e N) (jetSuccToPolyRaw_kills_jetEq F e N))
    (by
      have h1 : jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
          (jetSuccToPolyRaw_kills_jetEq F e N) (jetMinor F e (N + 1)) =
          MvPolynomial.C (jetLocMk F e N (jetMinor F e N)) := by
        rw [jetMinor_eq_mk F e (N + 1), jetRingLift_mk, jetSuccToPolyRaw_lowerEval]
        exact congrArg (fun z => MvPolynomial.C (jetLocMk F e N z)) (jetMinor_eq_mk F e N).symm
      rw [h1]
      exact (IsLocalization.Away.algebraMap_isUnit (jetMinor F e N)).map MvPolynomial.C)

theorem jetSuccToPolyR_mk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : JetPoly R n (N + 1)) :
    jetSuccToPolyR F e N (jetLocMk F e (N + 1) (jetRingMk F (N + 1) p)) =
      jetSuccToPolyRaw F e N p := by
  unfold jetSuccToPolyR jetLocMk
  rw [IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq (jetMinor F e (N + 1))
    (g := (jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
      (jetSuccToPolyRaw_kills_jetEq F e N)).toRingHom)
    (by
      have h1 : jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
          (jetSuccToPolyRaw_kills_jetEq F e N) (jetMinor F e (N + 1)) =
          MvPolynomial.C (jetLocMk F e N (jetMinor F e N)) := by
        rw [jetMinor_eq_mk F e (N + 1), jetRingLift_mk, jetSuccToPolyRaw_lowerEval]
        exact congrArg (fun z => MvPolynomial.C (jetLocMk F e N z)) (jetMinor_eq_mk F e N).symm
      change IsUnit (jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
        (jetSuccToPolyRaw_kills_jetEq F e N) (jetMinor F e (N + 1)))
      rw [h1]
      exact (IsLocalization.Away.algebraMap_isUnit (jetMinor F e N)).map MvPolynomial.C)
    (jetRingMk F (N + 1) p)

theorem jetSuccToPolyR_comp_transition {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRingLoc F e N) :
    jetSuccToPolyR F e N (jetTransitionLoc F e (Nat.le_succ N) x) = MvPolynomial.C x := by
  let ψ₁ : JetRingLoc F e N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    (jetSuccToPolyR F e N).comp (jetTransitionLoc F e (Nat.le_succ N))
  let ψ₂ : JetRingLoc F e N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    IsScalarTower.toAlgHom R (JetRingLoc F e N) (MvPolynomial (Fin d) (JetRingLoc F e N))
  have h : ψ₁ = ψ₂ := by
    apply jetRingLoc_algHom_ext
    intro j k
    change jetSuccToPolyR F e N (jetTransitionLoc F e (Nat.le_succ N) (jetLocVar F e N j k)) =
      MvPolynomial.C (jetLocVar F e N j k)
    rw [jetTransitionLoc_var, jetLocVar, jetRingVar, jetSuccToPolyR_mk]
    simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_castLE, dite_eq_left k.isLt]
  exact AlgHom.congr_fun h x

theorem jetSuccToPolyR_freeVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    jetSuccToPolyR F e N (jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) =
      MvPolynomial.X l := by
  rw [jetLocVar, jetRingVar, jetSuccToPolyR_mk]
  simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_last,
    dite_eq_right (lt_irrefl (N + 1)), Equiv.symm_apply_apply]

theorem jetSuccToPolyR_depVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (i : Fin m) :
    jetSuccToPolyR F e N (jetLocVar F e (N + 1) (e (Sum.inl i)) (Fin.last (N + 1))) =
      jetTopDepElim F e N i := by
  rw [jetLocVar, jetRingVar, jetSuccToPolyR_mk]
  simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_last,
    dite_eq_right (lt_irrefl (N + 1)), Equiv.symm_apply_apply]

/-- The inverse `R`-algebra homomorphism
`MvPolynomial (Fin d) (JetRingLoc F e N) →ₐ[R] JetRingLoc F e (N + 1)`
sending constants via `jetTransitionLoc (Nat.le_succ N)` and `X l` to the top-order free jet
variable `X_{e(inr l), N+1}`. -/
def jetSuccFromPolyR {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    MvPolynomial (Fin d) (JetRingLoc F e N) →ₐ[R] JetRingLoc F e (N + 1) where
  toRingHom :=
    MvPolynomial.eval₂Hom (jetTransitionLoc F e (Nat.le_succ N)).toRingHom
      fun l => jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))
  commutes' r := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap R (JetRingLoc F e N) r)) = _
    simp [(jetTransitionLoc F e (Nat.le_succ N)).commutes]

@[simp]
theorem jetSuccFromPolyR_C {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRingLoc F e N) :
    jetSuccFromPolyR F e N (MvPolynomial.C x) = jetTransitionLoc F e (Nat.le_succ N) x :=
  MvPolynomial.eval₂Hom_C _ _ x

@[simp]
theorem jetSuccFromPolyR_X {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    jetSuccFromPolyR F e N (MvPolynomial.X l) =
      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1)) :=
  MvPolynomial.eval₂Hom_X' _ _ l

/-- **One-step polynomial elimination isomorphism (`jetRingLocSuccEquivMvPolynomial`)**:
for every `N : ℕ`, `JetRingLoc F e (N + 1)` is canonically `JetRingLoc F e 0`-algebra isomorphic
to `MvPolynomial (Fin d) (JetRingLoc F e N)`, intertwining `jetTransitionLoc (le_succ N)` with
`MvPolynomial.C` and sending each top-order free jet variable `X_{e(inr l), N+1}` to `X l`. -/
def jetRingLocSuccEquivMvPolynomial {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    JetRingLoc F e (N + 1) ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d) (JetRingLoc F e N) :=
  AlgEquiv.ofAlgHom
    { toRingHom := (jetSuccToPolyR F e N).toRingHom
      commutes' := fun x => by
        rw [algebraMap_jetRingLocBase_apply]
        change jetSuccToPolyR F e N (jetTransitionLoc F e (Nat.zero_le (N + 1)) x) =
          MvPolynomial.C (algebraMap (JetRingLoc F e 0) (JetRingLoc F e N) x)
        have htr : jetTransitionLoc F e (Nat.zero_le (N + 1)) x =
            jetTransitionLoc F e (Nat.le_succ N) (jetTransitionLoc F e (Nat.zero_le N) x) := by
          rw [← AlgHom.comp_apply, jetTransitionLoc_comp]
        rw [htr, jetSuccToPolyR_comp_transition, algebraMap_jetRingLocBase_apply] }
    { toRingHom := (jetSuccFromPolyR F e N).toRingHom
      commutes' := fun x => by
        rw [algebraMap_jetRingLocBase_apply]
        change jetSuccFromPolyR F e N
            (MvPolynomial.C (algebraMap (JetRingLoc F e 0) (JetRingLoc F e N) x)) = _
        rw [jetSuccFromPolyR_C, algebraMap_jetRingLocBase_apply, ← AlgHom.comp_apply,
          jetTransitionLoc_comp] }
    (by
      apply AlgHom.ext
      intro p
      induction p using MvPolynomial.induction_on with
      | C x =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk]
        change jetSuccToPolyR F e N (jetSuccFromPolyR F e N (MvPolynomial.C x)) = MvPolynomial.C x
        rw [jetSuccFromPolyR_C, jetSuccToPolyR_comp_transition]
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p l hp =>
        simp only [map_mul, hp]
        congr 1
        change jetSuccToPolyR F e N (jetSuccFromPolyR F e N (MvPolynomial.X l)) = MvPolynomial.X l
        rw [jetSuccFromPolyR_X, jetSuccToPolyR_freeVar])
    (by
      apply jetRingLoc_baseAlgHom_ext F e (N + 1)
      intro j k
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk]
      change jetSuccFromPolyR F e N (jetSuccToPolyR F e N (jetLocVar F e (N + 1) j k)) =
        jetLocVar F e (N + 1) j k
      by_cases hk : (k : ℕ) < N + 1
      · have hk_eq : k = Fin.castLE (Nat.succ_le_succ (Nat.le_succ N)) ⟨k.val, hk⟩ := rfl
        rw [hk_eq, ← jetTransitionLoc_var F e (Nat.le_succ N),
          jetSuccToPolyR_comp_transition, jetSuccFromPolyR_C, jetTransitionLoc_var]
      · have hk_last : k = Fin.last (N + 1) := by
          ext
          simp only [Fin.val_last]
          omega
        subst hk_last
        have hj := e.apply_symm_apply j
        rw [← hj]
        cases e.symm j with
        | inr l =>
          rw [jetSuccToPolyR_freeVar, jetSuccFromPolyR_X]
        | inl i =>
          rw [jetSuccToPolyR_depVar]
          -- Use the top-order jet relation in `JetRingLoc F e (N + 1)` to express `x_dep`
          have hrel : ∀ i' : Fin m,
              (∑ r : Fin m, jetDepJac F e (N + 1) i' r *
                  jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1))) =
                -((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                    jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                  jetLocMk F e (N + 1)
                    (jetRingMk F (N + 1)
                      (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N)))) := by
            intro i'
            have hzero : jetLocMk F e (N + 1)
                (jetRingMk F (N + 1) (jetEq (F i') (Fin.last (N + 1)))) = 0 := by
              rw [jetRingMk_jetEq, map_zero]
            rw [jetEq_linear_top_last, map_add, map_add, map_sum, map_sum] at hzero
            have hsplit :
                (∑ t : Fin n,
                    jetLocMk F e (N + 1)
                      (jetRingMk F (N + 1)
                        (lowerEval (MvPolynomial.pderiv t (F i')) *
                          MvPolynomial.X (t, Fin.last (N + 1))))) =
                  (∑ r : Fin m, jetDepJac F e (N + 1) i' r *
                      jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1))) +
                  (∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) := by
              rw [← Fintype.sum_equiv e
                (fun s =>
                  jetLocMk F e (N + 1)
                    (jetRingMk F (N + 1)
                      (lowerEval (MvPolynomial.pderiv (e s) (F i')) *
                        MvPolynomial.X (e s, Fin.last (N + 1)))))
                (fun t =>
                  jetLocMk F e (N + 1)
                    (jetRingMk F (N + 1)
                      (lowerEval (MvPolynomial.pderiv t (F i')) *
                        MvPolynomial.X (t, Fin.last (N + 1)))))
                (fun _ => rfl)]
              rw [Fintype.sum_sum_type]
              congr 1
              · apply Finset.sum_congr rfl
                intro r _
                rw [map_mul, map_mul, ← aeval_jetLocVar_zero]
                rfl
              · apply Finset.sum_congr rfl
                intro l _
                rw [map_mul, map_mul, ← aeval_jetLocVar_zero]
                rfl
            rw [hsplit] at hzero
            exact eq_neg_of_add_eq_zero_left (by linear_combination hzero)
          have hfrom :
              jetSuccFromPolyR F e N (jetTopDepElim F e N i) =
                -∑ i' : Fin m,
                  jetDepJacInv F e (N + 1) i i' *
                    ((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                        jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                      jetLocMk F e (N + 1)
                        (jetRingMk F (N + 1)
                          (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N)))) := by
            unfold jetTopDepElim
            simp only [map_neg, map_sum, map_mul, map_add, jetSuccFromPolyR_C, jetSuccFromPolyR_X,
              jetTransitionLoc_jetDepJacInv, jetTransitionLoc_jetFreeJac, jetTransitionLoc_mk,
              jetTransition_mk]
          rw [hfrom]
          calc
            -∑ i' : Fin m,
                jetDepJacInv F e (N + 1) i i' *
                  ((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                    jetLocMk F e (N + 1)
                      (jetRingMk F (N + 1)
                        (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N))))
                = ∑ i' : Fin m,
                    jetDepJacInv F e (N + 1) i i' *
                      (-((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                          jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                        jetLocMk F e (N + 1)
                          (jetRingMk F (N + 1)
                            (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N))))) := by
                  rw [← Finset.sum_neg_distrib]
                  apply Finset.sum_congr rfl
                  intro i' _
                  ring
            _ = ∑ i' : Fin m,
                  jetDepJacInv F e (N + 1) i i' *
                    ∑ r : Fin m, jetDepJac F e (N + 1) i' r *
                      jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1)) := by
                  apply Finset.sum_congr rfl
                  intro i' _
                  rw [hrel i']
            _ = ∑ r : Fin m,
                  (jetDepJacInv F e (N + 1) * jetDepJac F e (N + 1)) i r *
                    jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1)) := by
                  simp_rw [Finset.mul_sum, ← mul_assoc]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro r _
                  rw [← Finset.sum_mul, Matrix.mul_apply]
            _ = jetLocVar F e (N + 1) (e (Sum.inl i)) (Fin.last (N + 1)) := by
                  rw [jetDepJacInv_mul]
                  have h1 : ∀ r : Fin m,
                      (1 : Matrix (Fin m) (Fin m) (JetRingLoc F e (N + 1))) i r *
                          jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1)) =
                        if r = i then
                          jetLocVar F e (N + 1) (e (Sum.inl i)) (Fin.last (N + 1))
                        else 0 := by
                    intro r
                    by_cases hr : r = i
                    · subst hr; simp
                    · simp [Ne.symm hr, hr]
                  simp_rw [h1, Finset.sum_ite_eq']
                  simp)

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_transition {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    jetRingLocSuccEquivMvPolynomial F e N (jetTransitionLoc F e (Nat.le_succ N) x) =
      MvPolynomial.C x :=
  jetSuccToPolyR_comp_transition F e N x

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_freeVar {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    jetRingLocSuccEquivMvPolynomial F e N
        (jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) =
      MvPolynomial.X l :=
  jetSuccToPolyR_freeVar F e N l

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_symm_C {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    (jetRingLocSuccEquivMvPolynomial F e N).symm (MvPolynomial.C x) =
      jetTransitionLoc F e (Nat.le_succ N) x :=
  jetSuccFromPolyR_C F e N x

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_symm_X {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    (jetRingLocSuccEquivMvPolynomial F e N).symm (MvPolynomial.X l) =
      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1)) :=
  jetSuccFromPolyR_X F e N l

/-- The `JetRingLoc F e N`-algebra structure on `JetRingLoc F e (N + 1)` given by
`jetTransitionLoc (Nat.le_succ N)`. -/
@[instance_reducible]
def jetRingLocSuccAlgebra {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) :=
  (jetTransitionLoc F e (Nat.le_succ N)).toRingHom.toAlgebra

/-- One-step polynomial isomorphism stated directly as a `JetRingLoc F e N`-algebra equivalence:
`JetRingLoc F e (N + 1) ≃ₐ[JetRingLoc F e N] MvPolynomial (Fin d) (JetRingLoc F e N)`. -/
def jetRingLocSuccEquivMvPolynomialOver {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    letI : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
    JetRingLoc F e (N + 1) ≃ₐ[JetRingLoc F e N] MvPolynomial (Fin d) (JetRingLoc F e N) := by
  letI : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
  exact AlgEquiv.ofCommutes (jetRingLocSuccEquivMvPolynomial F e N).toRingEquiv
    fun x => jetRingLocSuccEquivMvPolynomial_transition F e N x


end SmoothJetBundles

end ExoticS4.SmoothJetBundleHensel
