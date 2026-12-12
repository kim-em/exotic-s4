/-
Fox free differential calculus, Lyndon–Fox free resolution, concrete Alexander polynomials,
and Magnus expansion / residual nilpotence of free groups.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Fox Free Differential Calculus, Lyndon–Fox Resolution, Alexander Polynomials, and Magnus Theory

This file develops the classical Fox free differential calculus, the 2-term Lyndon–Fox free
resolution of the trivial module over `R[F_α]`, explicit Alexander polynomial computations via
the Fox Jacobian, and Magnus's embedding of a free group into truncated noncommutative power
series together with Magnus's residual nilpotence theorem.

## Main declarations

### Part 1: Group derivations and Fox free derivatives
* `aug`, `augIdeal`: the augmentation `R[G] →ₐ[R] R` sending `g ↦ 1` and its kernel ideal.
* `GroupDerivation`, `groupDerivationEquiv`: `1`-cocycles (crossed homomorphisms) `D : G → M`
  satisfying `D (g * h) = D g + of g • D h`, classified on `FreeGroup α` by `(α → M)` via the
  affine semidirect product `AffinePair`.
* `foxDeriv`, `foxDerivFinsupp`: the `i`-th Fox derivative `∂_i : R[F_α] →ₗ[R] R[F_α]` and its
  finitely supported collection `R[F_α] →ₗ[R] (α →₀ R[F_α])`.
* `foxDeriv_mul`, `foxDeriv_one`, `foxDeriv_of`, `foxDeriv_inv`, `foxDeriv_comp_chainRule`:
  the twisted Leibniz rule, evaluation on generators and inverses, and the Fox chain rule.
* `fox_fundamental_formula`: `u - algebraMap R _ (aug u) = ∑ i, ∂_i u * (x_i - 1)`.

### Part 2: Free basis of the augmentation ideal and Lyndon–Fox resolution
* `augIdealEquiv`, `augIdealBasis`, `augIdeal_free_basis`: left `R[F_α]`-linear isomorphism
  `augIdeal R (FreeGroup α) ≃ₗ[R[F_α]] (α →₀ R[F_α])` showing `{x_i - 1}` is a free basis.
* `lyndonFoxD1`, `lyndonFoxAug`, `lyndonFoxResolution`: the exact 2-term free resolution
  `0 → (α →₀ R[F_α]) → R[F_α] → R → 0`.
* `FreeGroupCohom`, `FreeGroupHom`, `freeGroupCohomZeroEquiv`, `freeGroupCohomOneEquiv`,
  `freeGroup_cohomDim_le_one`: cohomological/homological computations from the Lyndon–Fox
  resolution, including `H^0 ≃ M^{F_α}`, `H^1 ≃ Der / PrinDer`, and `H^k = 0 = H_k` for `k ≥ 2`.

### Part 3: Fox Jacobian and concrete Alexander polynomials
* `evalLaurent`, `foxJacobianMatrix`: abelianization into `LaurentPolynomial ℤ` and the Fox
  Jacobian matrix of a finitely presented group.
* `alexanderPoly_trefoil`: for `⟨a, b | a b a = b a b⟩`, `∂_a(r)|_{ab} = 1 - t + t²`.
* `alexanderPoly_figureEight`: for `⟨a, b | w a = b w⟩` (`w = a b⁻¹ a⁻¹ b`),
  `∂_a(r)|_{ab} = -t⁻¹ + 3 - t`, associated to `t² - 3t + 1`.

### Part 4: Magnus expansion and residual nilpotence of free groups
* `TruncatedFreeAlg`: the truncated free associative algebra `{w : List α // w.length < d} →₀ R`.
* `magnusHom`: the Magnus homomorphism `FreeGroup α →* (TruncatedFreeAlg ℤ α d)ˣ` sending
  `FreeGroup.of i ↦ 1 + X_i`.
* `toSyllables`, `coeff_magnusHom_evalSyllables_self`, `magnus_injective_on_words`: syllable
  decomposition proving that every nontrivial word in `FreeGroup α` has a nonvanishing Magnus
  coefficient at degree `≤` its syllable length.
* `lowerCentralSeries_le_ker_magnusHom`, `freeGroup_residually_nilpotent`,
  `quotient_lowerCentralSeries_isNilpotent`, `exists_nilpotent_quotient_ne_one`: Magnus's
  residual nilpotence theorem `⨅ n, lowerCentralSeries ⊤ n = ⊥`.
-/

@[expose] public noncomputable section

namespace ExoticS4.FoxMagnusCalculus

section FoxAndLyndon

open MonoidAlgebra

/-! ### Part 1: Augmentation, Group Derivations, and Fox Free Derivatives -/

section Augmentation

variable (R : Type*) (G : Type*) [CommRing R] [Monoid G]

/-- The augmentation `R`-algebra homomorphism `R[G] →ₐ[R] R` sending every group element to `1`. -/
def aug : MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.lift R R G (1 : G →* R)

@[simp]
theorem aug_single (g : G) (r : R) : aug R G (single g r) = r := by
  simp [aug]

theorem aug_of (g : G) : aug R G (MonoidAlgebra.of R G g) = 1 := by
  simp [aug]

/-- The augmentation ideal `ker (aug R G)` of the group algebra `R[G]`. -/
def augIdeal : Ideal (MonoidAlgebra R G) :=
  RingHom.ker (aug R G).toRingHom

theorem mem_augIdeal_iff {u : MonoidAlgebra R G} :
    u ∈ augIdeal R G ↔ aug R G u = 0 :=
  Iff.rfl

theorem of_sub_one_mem_augIdeal (g : G) :
    MonoidAlgebra.of R G g - 1 ∈ augIdeal R G := by
  simp [mem_augIdeal_iff]

theorem sub_algebraMap_aug_mem_augIdeal (u : MonoidAlgebra R G) :
    u - algebraMap R (MonoidAlgebra R G) (aug R G u) ∈ augIdeal R G := by
  simp [mem_augIdeal_iff]

end Augmentation

section AffinePairDef

/-- The affine semidirect product `M ⋊ G`, represented as pairs `(val, grp)` with multiplication
`(m₁, g₁) * (m₂, g₂) = (m₁ + of g₁ • m₂, g₁ * g₂)`. -/
structure AffinePair (R : Type*) (G : Type*) (M : Type*) where
  /-- The translation (module) component. -/
  val : M
  /-- The linear (group) component. -/
  grp : G

@[ext]
theorem AffinePair.ext {R G M : Type*} {x y : AffinePair R G M}
    (hv : x.val = y.val) (hg : x.grp = y.grp) : x = y := by
  cases x
  cases y
  congr

end AffinePairDef

section GroupDerivation

variable (R : Type*) (G : Type*) (M : Type*)
variable [CommRing R] [Group G] [AddCommGroup M] [Module (MonoidAlgebra R G) M]

/-- A group derivation (1-cocycle / crossed homomorphism) `D : G → M` with values in a left
`R[G]`-module `M`, satisfying `D (g * h) = D g + of g • D h`. -/
structure GroupDerivation where
  /-- The underlying map `G → M`. -/
  toFun : G → M
  /-- The crossed homomorphism identity `D (g * h) = D g + of g • D h`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + MonoidAlgebra.of R G g • toFun h

instance : FunLike (GroupDerivation R G M) G M where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by
    cases D₁
    cases D₂
    congr

variable {R G M}

@[ext]
theorem GroupDerivation.ext {D₁ D₂ : GroupDerivation R G M} (h : ∀ g, D₁ g = D₂ g) :
    D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

@[simp]
theorem GroupDerivation.map_mul (D : GroupDerivation R G M) (g h : G) :
    D (g * h) = D g + MonoidAlgebra.of R G g • D h :=
  D.map_mul' g h

@[simp]
theorem GroupDerivation.map_one (D : GroupDerivation R G M) : D 1 = 0 := by
  have h : D (1 * 1) = D 1 + MonoidAlgebra.of R G 1 • D 1 := D.map_mul 1 1
  rw [mul_one, MonoidHom.map_one, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero (D 1)).symm)

@[simp]
theorem GroupDerivation.map_inv (D : GroupDerivation R G M) (g : G) :
    D g⁻¹ = -(MonoidAlgebra.of R G g⁻¹ • D g) := by
  have h := D.map_mul g⁻¹ g
  rw [inv_mul_cancel, D.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

instance : AddCommGroup (GroupDerivation R G M) where
  add D₁ D₂ :=
    { toFun := fun g => D₁ g + D₂ g
      map_mul' := fun g h => by
        simp only [GroupDerivation.map_mul, smul_add]
        abel }
  zero :=
    { toFun := fun _ => 0
      map_mul' := fun _ _ => by simp }
  neg D :=
    { toFun := fun g => -D g
      map_mul' := fun g h => by
        simp only [GroupDerivation.map_mul, smul_neg, neg_add] }
  sub D₁ D₂ :=
    { toFun := fun g => D₁ g - D₂ g
      map_mul' := fun g h => by
        simp only [GroupDerivation.map_mul, smul_sub]
        abel }
  nsmul n D :=
    { toFun := fun g => n • D g
      map_mul' := fun g h => by
        rw [GroupDerivation.map_mul, smul_add, smul_comm] }
  zsmul n D :=
    { toFun := fun g => n • D g
      map_mul' := fun g h => by
        rw [GroupDerivation.map_mul, smul_add, smul_comm] }
  add_assoc _ _ _ := GroupDerivation.ext fun _ => add_assoc _ _ _
  zero_add _ := GroupDerivation.ext fun _ => zero_add _
  add_zero _ := GroupDerivation.ext fun _ => add_zero _
  add_comm _ _ := GroupDerivation.ext fun _ => add_comm _ _
  neg_add_cancel _ := GroupDerivation.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := GroupDerivation.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := GroupDerivation.ext fun _ => zero_smul _ _
  nsmul_succ _ _ := GroupDerivation.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := GroupDerivation.ext fun _ => zero_smul _ _
  zsmul_succ' n D := GroupDerivation.ext fun g => by
    change ((n.succ : ℕ) : ℤ) • D g = (n : ℤ) • D g + D g
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n D := GroupDerivation.ext fun g => by
    change Int.negSucc n • D g = -(((n.succ : ℕ) : ℤ) • D g)
    rw [Int.negSucc_eq, neg_smul]
    rfl

@[simp]
theorem GroupDerivation.add_apply (D₁ D₂ : GroupDerivation R G M) (g : G) :
    (D₁ + D₂) g = D₁ g + D₂ g := rfl

@[simp]
theorem GroupDerivation.zero_apply (g : G) :
    (0 : GroupDerivation R G M) g = 0 := rfl

@[simp]
theorem GroupDerivation.neg_apply (D : GroupDerivation R G M) (g : G) :
    (-D) g = -D g := rfl

@[simp]
theorem GroupDerivation.sub_apply (D₁ D₂ : GroupDerivation R G M) (g : G) :
    (D₁ - D₂) g = D₁ g - D₂ g := rfl

instance [Module R M] [IsScalarTower R (MonoidAlgebra R G) M] :
    Module R (GroupDerivation R G M) where
  smul r D :=
    { toFun := fun g => r • D g
      map_mul' := fun g h => by
        have hcomm :
            MonoidAlgebra.of R G g • (r • D h) = r • (MonoidAlgebra.of R G g • D h) := by
          rw [← algebraMap_smul (MonoidAlgebra R G) r (D h),
            ← algebraMap_smul (MonoidAlgebra R G) r (MonoidAlgebra.of R G g • D h),
            smul_smul, smul_smul, Algebra.commutes]
        rw [GroupDerivation.map_mul, smul_add, hcomm] }
  one_smul _ := GroupDerivation.ext fun _ => one_smul R _
  mul_smul _ _ _ := GroupDerivation.ext fun _ => mul_smul _ _ _
  smul_zero _ := GroupDerivation.ext fun _ => smul_zero _
  smul_add _ _ _ := GroupDerivation.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := GroupDerivation.ext fun _ => add_smul _ _ _
  zero_smul _ := GroupDerivation.ext fun _ => zero_smul R _

@[simp]
theorem GroupDerivation.smul_apply [Module R M] [IsScalarTower R (MonoidAlgebra R G) M]
    (r : R) (D : GroupDerivation R G M) (g : G) :
    (r • D) g = r • D g := rfl

/-- The principal (inner) derivation associated to `m : M`: `g ↦ (of g - 1) • m`. -/
def principalDerivation (m : M) : GroupDerivation R G M where
  toFun g := (MonoidAlgebra.of R G g - 1) • m
  map_mul' g h := by
    rw [map_mul, sub_smul, sub_smul, sub_smul, smul_sub, one_smul, mul_smul]
    abel

@[simp]
theorem principalDerivation_apply (m : M) (g : G) :
    principalDerivation (R := R) (G := G) m g = (MonoidAlgebra.of R G g - 1) • m := rfl

instance : Group (AffinePair R G M) where
  mul x y := ⟨x.val + MonoidAlgebra.of R G x.grp • y.val, x.grp * y.grp⟩
  one := ⟨0, 1⟩
  inv x := ⟨-(MonoidAlgebra.of R G x.grp⁻¹ • x.val), x.grp⁻¹⟩
  mul_assoc x y z := by
    apply AffinePair.ext
    · change (x.val + MonoidAlgebra.of R G x.grp • y.val) +
          MonoidAlgebra.of R G (x.grp * y.grp) • z.val =
        x.val + MonoidAlgebra.of R G x.grp • (y.val + MonoidAlgebra.of R G y.grp • z.val)
      rw [map_mul, mul_smul, smul_add, add_assoc]
    · exact mul_assoc x.grp y.grp z.grp
  one_mul x := by
    apply AffinePair.ext
    · change 0 + MonoidAlgebra.of R G 1 • x.val = x.val
      rw [MonoidHom.map_one, one_smul, zero_add]
    · exact one_mul x.grp
  mul_one x := by
    apply AffinePair.ext
    · change x.val + MonoidAlgebra.of R G x.grp • (0 : M) = x.val
      rw [smul_zero, add_zero]
    · exact mul_one x.grp
  inv_mul_cancel x := by
    apply AffinePair.ext
    · change -(MonoidAlgebra.of R G x.grp⁻¹ • x.val) +
          MonoidAlgebra.of R G x.grp⁻¹ • x.val = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel x.grp

/-- Projection from the affine semidirect product `M ⋊ G` to `G`. -/
def AffinePair.proj : AffinePair R G M →* G where
  toFun := AffinePair.grp
  map_one' := rfl
  map_mul' _ _ := rfl

section FreeGroupDeriv

variable {α : Type*}

/-- Lift a map `f : α → M` to a group homomorphism `FreeGroup α →* AffinePair R (FreeGroup α) M`
sending `FreeGroup.of i ↦ ⟨f i, FreeGroup.of i⟩`. -/
def liftAffine (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] (f : α → M) :
    FreeGroup α →* AffinePair R (FreeGroup α) M :=
  FreeGroup.lift fun i => ⟨f i, FreeGroup.of i⟩

theorem liftAffine_grp (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] (f : α → M) (g : FreeGroup α) :
    (liftAffine R α M f g).grp = g := by
  have hcomp : (AffinePair.proj (R := R) (G := FreeGroup α) (M := M)).comp
      (liftAffine R α M f) = MonoidHom.id (FreeGroup α) := by
    apply FreeGroup.ext_hom
    intro i
    simp [liftAffine, AffinePair.proj]
  exact DFunLike.congr_fun hcomp g

/-- The unique `GroupDerivation R (FreeGroup α) M` sending `FreeGroup.of i ↦ f i`. -/
def liftDerivation (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] (f : α → M) :
    GroupDerivation R (FreeGroup α) M where
  toFun g := (liftAffine R α M f g).val
  map_mul' g h := by
    have hm := congrArg AffinePair.val (map_mul (liftAffine R α M f) g h)
    change (liftAffine R α M f (g * h)).val =
      (liftAffine R α M f g).val +
        MonoidAlgebra.of R (FreeGroup α) g • (liftAffine R α M f h).val
    rw [hm]
    change (liftAffine R α M f g).val +
        MonoidAlgebra.of R (FreeGroup α) (liftAffine R α M f g).grp •
          (liftAffine R α M f h).val = _
    rw [liftAffine_grp]

/-- Classification of group derivations on a free group `FreeGroup α`: every derivation
`D : FreeGroup α → M` is uniquely determined by its values on the generators `FreeGroup.of i`. -/
def groupDerivationEquiv (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R (FreeGroup α)) M] :
    GroupDerivation R (FreeGroup α) M ≃ (α → M) where
  toFun D i := D (FreeGroup.of i)
  invFun f := liftDerivation R α M f
  left_inv D := by
    apply GroupDerivation.ext
    intro g
    set D' := liftDerivation R α M (fun i => D (FreeGroup.of i))
    induction g using FreeGroup.induction_on with
    | one =>
      rw [D'.map_one, D.map_one]
    | of i =>
      change (liftAffine R α M (fun j => D (FreeGroup.of j)) (FreeGroup.of i)).val =
        D (FreeGroup.of i)
      simp [liftAffine]
    | inv_of i ih =>
      rw [D'.map_inv, D.map_inv, ih]
    | mul x y ihx ihy =>
      rw [D'.map_mul, D.map_mul, ihx, ihy]
  right_inv f := by
    funext i
    change (liftAffine R α M f (FreeGroup.of i)).val = f i
    simp [liftAffine]

@[simp]
theorem groupDerivationEquiv_apply {R : Type*} [CommRing R] {α : Type*} {M : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra R (FreeGroup α)) M]
    (D : GroupDerivation R (FreeGroup α) M) (i : α) :
    groupDerivationEquiv R α M D i = D (FreeGroup.of i) := rfl

@[simp]
theorem groupDerivationEquiv_symm_of {R : Type*} [CommRing R] {α : Type*} {M : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra R (FreeGroup α)) M]
    (f : α → M) (i : α) :
    (groupDerivationEquiv R α M).symm f (FreeGroup.of i) = f i :=
  congrFun ((groupDerivationEquiv R α M).right_inv f) i

/-- `groupDerivationEquiv` promoted to an `R`-linear equivalence. -/
def groupDerivationLinearEquiv (R : Type*) [CommRing R] (α : Type*) (M : Type*) [AddCommGroup M]
    [Module R M] [Module (MonoidAlgebra R (FreeGroup α)) M]
    [IsScalarTower R (MonoidAlgebra R (FreeGroup α)) M] :
    GroupDerivation R (FreeGroup α) M ≃ₗ[R] (α → M) where
  __ := groupDerivationEquiv R α M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FreeGroupDeriv

end GroupDerivation

section FoxDeriv

variable (R : Type*) [CommRing R] {α : Type*} [DecidableEq α]

/-- The `i`-th Fox derivative on `FreeGroup α` as a `GroupDerivation` valued in `R[F_α]`. -/
def foxDerivGroup (i : α) :
    GroupDerivation R (FreeGroup α) (MonoidAlgebra R (FreeGroup α)) :=
  (groupDerivationEquiv R α (MonoidAlgebra R (FreeGroup α))).symm
    (fun j => if i = j then 1 else 0)

@[simp]
theorem foxDerivGroup_of (i j : α) :
    foxDerivGroup R i (FreeGroup.of j) = if i = j then 1 else 0 :=
  groupDerivationEquiv_symm_of _ j

/-- The `i`-th Fox free derivative `∂_i : R[F_α] →ₗ[R] R[F_α]`, defined as the `R`-linear
extension of `foxDerivGroup R i`. -/
def foxDeriv (i : α) :
    MonoidAlgebra R (FreeGroup α) →ₗ[R] MonoidAlgebra R (FreeGroup α) :=
  (Finsupp.linearCombination R (fun g => foxDerivGroup R i g)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem foxDeriv_single (i : α) (g : FreeGroup α) (r : R) :
    foxDeriv R i (single g r) = r • foxDerivGroup R i g := by
  simp [foxDeriv]

theorem foxDeriv_of_elem (i : α) (g : FreeGroup α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) g) = foxDerivGroup R i g := by
  simp [MonoidAlgebra.of_apply]

@[simp]
theorem foxDeriv_one (i : α) :
    foxDeriv R i (1 : MonoidAlgebra R (FreeGroup α)) = 0 := by
  rw [← map_one (MonoidAlgebra.of R (FreeGroup α)), foxDeriv_of_elem, GroupDerivation.map_one]

theorem foxDeriv_of (i j : α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)) =
      if i = j then 1 else 0 := by
  rw [foxDeriv_of_elem, foxDerivGroup_of]

theorem foxDeriv_inv (i : α) (g : FreeGroup α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) g⁻¹) =
      -(MonoidAlgebra.of R (FreeGroup α) g⁻¹ *
        foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) g)) := by
  rw [foxDeriv_of_elem, GroupDerivation.map_inv, foxDeriv_of_elem]
  rfl

theorem foxDeriv_of_inv (i j : α) :
    foxDeriv R i (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)⁻¹) =
      if i = j then -(MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)⁻¹) else 0 := by
  rw [foxDeriv_inv, foxDeriv_of]
  split_ifs <;> simp

/-- The twisted Leibniz rule for Fox free derivatives:
`∂_i(u * v) = ∂_i(u) * algebraMap R _ (aug v) + u * ∂_i(v)`. -/
theorem foxDeriv_mul (i : α) (u v : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R i (u * v) =
      foxDeriv R i u * algebraMap R (MonoidAlgebra R (FreeGroup α)) (aug R (FreeGroup α) v) +
        u * foxDeriv R i v := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    induction v using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul, foxDeriv_of_elem, GroupDerivation.map_mul, foxDeriv_of_elem,
        foxDeriv_of_elem, aug_of, map_one, mul_one]
      rfl
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂]
      abel
    | smul r v ih =>
      simp only [mul_smul_comm, map_smul, ih, smul_add]
      congr 1
      rw [Algebra.smul_def, smul_eq_mul, map_mul, ← mul_assoc, Algebra.commutes, mul_assoc]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂]
    abel
  | smul r u ih =>
    simp only [smul_mul_assoc, map_smul, ih, smul_add]

/-- Equivalent scalar-multiplication form of the Fox product rule:
`∂_i(u * v) = aug v • ∂_i u + u * ∂_i v`. -/
theorem foxDeriv_mul_smul (i : α) (u v : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R i (u * v) =
      aug R (FreeGroup α) v • foxDeriv R i u + u * foxDeriv R i v := by
  rw [foxDeriv_mul, Algebra.smul_def, Algebra.commutes]

theorem foxDeriv_mul_of_mem_augIdeal (i : α) (u : MonoidAlgebra R (FreeGroup α))
    {v : MonoidAlgebra R (FreeGroup α)} (hv : v ∈ augIdeal R (FreeGroup α)) :
    foxDeriv R i (u * v) = u * foxDeriv R i v := by
  rw [foxDeriv_mul_smul, (mem_augIdeal_iff R (FreeGroup α)).mp hv, zero_smul, zero_add]

theorem foxDeriv_algebraMap (i : α) (r : R) :
    foxDeriv R i (algebraMap R (MonoidAlgebra R (FreeGroup α)) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, foxDeriv_one, smul_zero]

/-- For each `g : FreeGroup α`, only finitely many Fox derivatives `∂_i g` are nonzero. -/
theorem foxDerivGroup_finite_support (g : FreeGroup α) :
    (Function.support fun i : α => foxDerivGroup R i g).Finite := by
  induction g using FreeGroup.induction_on with
  | one =>
    simp [Function.support]
  | of j =>
    refine (Set.finite_singleton j).subset fun i hi => ?_
    simp only [Function.mem_support, foxDerivGroup_of, ne_eq] at hi
    by_contra hne
    have hne' : i ≠ j := hne
    simp [hne'] at hi
  | inv_of j ih =>
    refine ih.subset fun i hi => ?_
    simp only [Function.mem_support, GroupDerivation.map_inv, ne_eq] at hi ⊢
    intro h0
    apply hi
    simp [h0]
  | mul x y ihx ihy =>
    refine (ihx.union ihy).subset fun i hi => ?_
    simp only [Function.mem_support, GroupDerivation.map_mul, ne_eq] at hi
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
    apply hi
    simp [hnot.1, hnot.2]

/-- For any `u : R[F_α]`, only finitely many Fox derivatives `∂_i u` are nonzero. -/
theorem foxDeriv_finite_support (u : MonoidAlgebra R (FreeGroup α)) :
    (Function.support fun i : α => foxDeriv R i u).Finite := by
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    simpa [foxDeriv_of_elem] using foxDerivGroup_finite_support R g
  | add u₁ u₂ ih₁ ih₂ =>
    refine (ih₁.union ih₂).subset fun i hi => ?_
    simp only [Function.mem_support, map_add, ne_eq] at hi
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
    apply hi
    simp [hnot.1, hnot.2]
  | smul r u ih =>
    refine ih.subset fun i hi => ?_
    simp only [Function.mem_support, map_smul, ne_eq] at hi ⊢
    intro h0
    apply hi
    simp [h0]

/-- The bundled Fox gradient `u ↦ (i ↦ ∂_i u)` as an `R`-linear map `R[F_α] →ₗ[R] (α →₀ R[F_α])`. -/
def foxDerivFinsupp :
    MonoidAlgebra R (FreeGroup α) →ₗ[R] (α →₀ MonoidAlgebra R (FreeGroup α)) where
  toFun u := Finsupp.ofSupportFinite (fun i => foxDeriv R i u) (foxDeriv_finite_support R u)
  map_add' u v := Finsupp.ext fun i => map_add (foxDeriv R i) u v
  map_smul' r u := Finsupp.ext fun i => map_smul (foxDeriv R i) r u

@[simp]
theorem foxDerivFinsupp_apply (u : MonoidAlgebra R (FreeGroup α)) (i : α) :
    foxDerivFinsupp R u i = foxDeriv R i u := rfl

/-- **Fundamental Formula of Fox Free Differential Calculus** (arbitrary generator set `α`):
for every `u ∈ R[F_α]`,
`u - algebraMap R _ (aug u) = ∑ i, ∂_i(u) * (x_i - 1)`. -/
theorem fox_fundamental_formula (u : MonoidAlgebra R (FreeGroup α)) :
    u - algebraMap R (MonoidAlgebra R (FreeGroup α)) (aug R (FreeGroup α) u) =
      (foxDerivFinsupp R u).sum fun i c =>
        c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
  have hgrp : ∀ g : FreeGroup α,
      MonoidAlgebra.of R (FreeGroup α) g - 1 =
        (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
          c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
    let D₁ : GroupDerivation R (FreeGroup α) (MonoidAlgebra R (FreeGroup α)) :=
      principalDerivation (1 : MonoidAlgebra R (FreeGroup α))
    let D₂ : GroupDerivation R (FreeGroup α) (MonoidAlgebra R (FreeGroup α)) :=
      { toFun := fun g =>
          (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
            c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)
        map_mul' := fun g h => by
          have hfg :
              foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (g * h)) =
                foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g) +
                  MonoidAlgebra.of R (FreeGroup α) g •
                    foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) h) := by
            refine Finsupp.ext fun i => ?_
            simp only [foxDerivFinsupp_apply, map_mul, foxDeriv_mul_smul, aug_of, one_smul,
              Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hfg]
          rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
          congr 1
          rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
          simp only [smul_eq_mul, mul_assoc]
          rw [← Finsupp.mul_sum] }
    have hD : D₁ = D₂ := by
      apply (groupDerivationEquiv R α (MonoidAlgebra R (FreeGroup α))).injective
      funext j
      simp only [groupDerivationEquiv_apply]
      have hsingle :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j)) =
            Finsupp.single j 1 := by
        refine Finsupp.ext fun i => ?_
        simp [Finsupp.single_apply, eq_comm]
      change (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j) - 1) • (1 : _) =
        (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j))).sum
          fun i c => c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)
      rw [hsingle, Finsupp.sum_single_index (zero_mul _), one_mul, smul_eq_mul, mul_one]
    intro g
    have hg := DFunLike.congr_fun hD g
    change (MonoidAlgebra.of R (FreeGroup α) g - 1) • (1 : _) =
      (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
        c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) at hg
    simpa using hg
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    simpa [aug_of, map_one] using hgrp g
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), ← ih₁, ← ih₂]
    abel
  | smul r u ih =>
    rw [map_smul (aug R (FreeGroup α)), smul_eq_mul, map_mul, ← Algebra.smul_def,
      map_smul (foxDerivFinsupp R), Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [smul_mul_assoc]
    rw [← Finsupp.smul_sum, ← ih, smul_sub]

/-- **Fundamental Formula of Fox Calculus** for a finite generator set `[Fintype α]`. -/
theorem fox_fundamental_formula_fintype [Fintype α] (u : MonoidAlgebra R (FreeGroup α)) :
    u - algebraMap R (MonoidAlgebra R (FreeGroup α)) (aug R (FreeGroup α) u) =
      ∑ i : α, foxDeriv R i u * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
  rw [fox_fundamental_formula, Finsupp.sum_fintype]
  · rfl
  · intro _
    exact zero_mul _

/-- **Fox Chain Rule**: for any group homomorphism `φ : FreeGroup α →* FreeGroup β`,
`∂_j(φ(u)) = ∑_i φ(∂_i(u)) * ∂_j(φ(x_i))`. -/
theorem foxDeriv_comp_chainRule {β : Type*} [DecidableEq β]
    (φ : FreeGroup α →* FreeGroup β) (j : β) (u : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R j (MonoidAlgebra.mapDomainAlgHom R R φ u) =
      (foxDerivFinsupp R u).sum fun i c =>
        MonoidAlgebra.mapDomainAlgHom R R φ c *
          foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ (FreeGroup.of i))) := by
  set φA : MonoidAlgebra R (FreeGroup α) →ₐ[R] MonoidAlgebra R (FreeGroup β) :=
    MonoidAlgebra.mapDomainAlgHom R R φ
  have hφ_of : ∀ g : FreeGroup α,
      φA (MonoidAlgebra.of R (FreeGroup α) g) = MonoidAlgebra.of R (FreeGroup β) (φ g) := by
    intro g
    simp [φA, MonoidAlgebra.of_apply]
  have hgrp : ∀ g : FreeGroup α,
      foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ g)) =
        (foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) g)).sum fun i c =>
          φA c * foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ (FreeGroup.of i))) := by
    intro g
    induction g using FreeGroup.induction_on with
    | one =>
      have h0 : foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (1 : FreeGroup α)) = 0 := by
        refine Finsupp.ext fun i => ?_
        simp
      rw [map_one, map_one, foxDeriv_one, h0, Finsupp.sum_zero_index]
    | of k =>
      have hsingle :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of k)) =
            Finsupp.single k 1 := by
        refine Finsupp.ext fun i => ?_
        simp [Finsupp.single_apply, eq_comm]
      rw [hsingle, Finsupp.sum_single_index (by simp), map_one, one_mul]
    | inv_of k ih =>
      have hinv :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of k)⁻¹) =
            Finsupp.single k (-(MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of k)⁻¹)) := by
        refine Finsupp.ext fun i => ?_
        simp [Finsupp.single_apply, eq_comm]
      rw [hinv, Finsupp.sum_single_index (by simp), map_neg, hφ_of, map_inv, neg_mul,
        foxDeriv_inv]
    | mul x y ihx ihy =>
      have hfg :
          foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) (x * y)) =
            foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) x) +
              MonoidAlgebra.of R (FreeGroup α) x •
                foxDerivFinsupp R (MonoidAlgebra.of R (FreeGroup α) y) := by
        refine Finsupp.ext fun i => ?_
        simp only [foxDerivFinsupp_apply, map_mul, foxDeriv_mul_smul, aug_of, one_smul,
          Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfg,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
        Finsupp.sum_smul_index' (fun _ => by simp)]
      simp only [smul_eq_mul, map_mul, hφ_of, mul_assoc]
      rw [← Finsupp.mul_sum, ← ihx, ← ihy, foxDeriv_mul_smul, aug_of, one_smul]
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    rw [hφ_of, hgrp g]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
      ih₁, ih₂]
  | smul r u ih =>
    rw [map_smul, map_smul, map_smul, Finsupp.sum_smul_index' (fun _ => by simp)]
    simp only [map_smul, smul_mul_assoc]
    rw [← Finsupp.smul_sum, ih]

/-- **Fox Chain Rule** for a finite generator set `[Fintype α]`. -/
theorem foxDeriv_comp_chainRule_fintype [Fintype α] {β : Type*} [DecidableEq β]
    (φ : FreeGroup α →* FreeGroup β) (j : β) (u : MonoidAlgebra R (FreeGroup α)) :
    foxDeriv R j (MonoidAlgebra.mapDomainAlgHom R R φ u) =
      ∑ i : α, MonoidAlgebra.mapDomainAlgHom R R φ (foxDeriv R i u) *
        foxDeriv R j (MonoidAlgebra.of R (FreeGroup β) (φ (FreeGroup.of i))) := by
  rw [foxDeriv_comp_chainRule, Finsupp.sum_fintype]
  · rfl
  · intro _
    simp

end FoxDeriv

/-! ### Part 2: Free Basis of the Augmentation Ideal and Lyndon–Fox Resolution -/

section LyndonFox

variable (R : Type*) [CommRing R] (α : Type*) [DecidableEq α]

/-- Explicit left `R[F_α]`-linear isomorphism `augIdeal R (FreeGroup α) ≃ₗ[R[F_α]] (α →₀ R[F_α])`
whose forward map is `u ↦ (i ↦ ∂_i u)` and whose inverse is `f ↦ ∑ i, f i * (x_i - 1)`. -/
def augIdealEquiv :
    augIdeal R (FreeGroup α) ≃ₗ[MonoidAlgebra R (FreeGroup α)]
      (α →₀ MonoidAlgebra R (FreeGroup α)) where
  toFun u := foxDerivFinsupp R u.val
  map_add' u v := map_add (foxDerivFinsupp R) u.val v.val
  map_smul' a u := by
    refine Finsupp.ext fun i => ?_
    simp only [foxDerivFinsupp_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply,
      Finsupp.coe_smul, Pi.smul_apply]
    exact foxDeriv_mul_of_mem_augIdeal R i a u.property
  invFun f :=
    ⟨f.sum fun i c => c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1), by
      rw [mem_augIdeal_iff]
      have hsum : ∀ s : Finset α,
          aug R (FreeGroup α)
            (∑ i ∈ s, f i * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)) = 0 := by
        intro s
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        simp
      exact hsum f.support⟩
  left_inv u := by
    apply Subtype.ext
    have h0 := fox_fundamental_formula R u.val
    rw [(mem_augIdeal_iff R (FreeGroup α)).mp u.property, map_zero, sub_zero] at h0
    exact h0.symm
  right_inv f := by
    refine Finsupp.ext fun j => ?_
    simp only [foxDerivFinsupp_apply]
    change foxDeriv R j
      (∑ i ∈ f.support, f i * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)) = f j
    rw [map_sum]
    have hterm : ∀ i : α,
        foxDeriv R j (f i * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1)) =
          if j = i then f i else 0 := by
      intro i
      rw [foxDeriv_mul_of_mem_augIdeal R j (f i) (of_sub_one_mem_augIdeal R _ _),
        map_sub, foxDeriv_of, foxDeriv_one, sub_zero]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hj : j ∈ f.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · intro hnot
        exact absurd hj hnot
    · rw [Finsupp.notMem_support_iff.mp hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [hji]

/-- The free left `R[F_α]`-module basis of `augIdeal R (FreeGroup α)` indexed by `α`, given by
`i ↦ x_i - 1`. -/
def augIdealBasis :
    Module.Basis α (MonoidAlgebra R (FreeGroup α)) (augIdeal R (FreeGroup α)) :=
  Module.Basis.ofRepr (augIdealEquiv R α)

/-- The `i`-th basis vector of `augIdealBasis R α` is `of (FreeGroup.of i) - 1`. -/
@[simp]
theorem augIdeal_free_basis (i : α) :
    ((augIdealBasis R α i : augIdeal R (FreeGroup α)) : MonoidAlgebra R (FreeGroup α)) =
      MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1 := by
  have hrepr : (augIdealEquiv R α) (augIdealBasis R α i) = Finsupp.single i 1 := by
    simp [augIdealBasis]
  have h1 : augIdealBasis R α i = (augIdealEquiv R α).symm (Finsupp.single i 1) := by
    rw [← hrepr, (augIdealEquiv R α).symm_apply_apply]
  rw [h1]
  change ((Finsupp.single i (1 : MonoidAlgebra R (FreeGroup α))).sum fun j c =>
    c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of j) - 1)) = _
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

end LyndonFox

section TrivialAugModuleDef

/-- The base ring `R` endowed with the trivial left `R[G]`-module structure via `aug R G`. -/
structure TrivialAugModule (R : Type*) (G : Type*) where
  /-- The underlying element of `R`. -/
  val : R

@[ext]
theorem TrivialAugModule.ext {R G : Type*} {x y : TrivialAugModule R G}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance (R G : Type*) [AddCommGroup R] : AddCommGroup (TrivialAugModule R G) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := TrivialAugModule.ext (add_assoc _ _ _)
  zero_add _ := TrivialAugModule.ext (zero_add _)
  add_zero _ := TrivialAugModule.ext (add_zero _)
  add_comm _ _ := TrivialAugModule.ext (add_comm _ _)
  neg_add_cancel _ := TrivialAugModule.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TrivialAugModule.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := TrivialAugModule.ext (zero_smul _ _)
  nsmul_succ _ _ := TrivialAugModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := TrivialAugModule.ext (zero_smul _ _)
  zsmul_succ' n x := TrivialAugModule.ext <| by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n x := TrivialAugModule.ext <| by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul]
    rfl

instance (R G : Type*) [CommRing R] [Monoid G] :
    Module (MonoidAlgebra R G) (TrivialAugModule R G) where
  smul a x := ⟨aug R G a * x.val⟩
  one_smul x := TrivialAugModule.ext (by change aug R G 1 * x.val = x.val; simp)
  mul_smul a b x := TrivialAugModule.ext <| by
    change aug R G (a * b) * x.val = aug R G a * (aug R G b * x.val)
    rw [map_mul, mul_assoc]
  smul_zero a := TrivialAugModule.ext (mul_zero _)
  smul_add a x y := TrivialAugModule.ext (mul_add _ _ _)
  add_smul a b x := TrivialAugModule.ext <| by
    change aug R G (a + b) * x.val = aug R G a * x.val + aug R G b * x.val
    rw [map_add, add_mul]
  zero_smul x := TrivialAugModule.ext (by change aug R G 0 * x.val = 0; simp)

end TrivialAugModuleDef

section LyndonFoxResolution

variable (R : Type*) [CommRing R] (α : Type*)

/-- The augmentation `ε : R[F_α] →ₗ[R[F_α]] TrivialAugModule R (FreeGroup α)`. -/
def lyndonFoxAug :
    MonoidAlgebra R (FreeGroup α) →ₗ[MonoidAlgebra R (FreeGroup α)]
      TrivialAugModule R (FreeGroup α) where
  toFun u := ⟨aug R (FreeGroup α) u⟩
  map_add' u v := TrivialAugModule.ext (map_add (aug R (FreeGroup α)) u v)
  map_smul' a u := TrivialAugModule.ext (map_mul (aug R (FreeGroup α)) a u)

theorem lyndonFoxAug_surjective : Function.Surjective (lyndonFoxAug R α) := by
  rintro ⟨r⟩
  refine ⟨algebraMap R (MonoidAlgebra R (FreeGroup α)) r, ?_⟩
  apply TrivialAugModule.ext
  change aug R (FreeGroup α) (algebraMap R (MonoidAlgebra R (FreeGroup α)) r) = r
  simp

section WithDecidableEq

variable [DecidableEq α]

/-- The differential `δ₁ : (α →₀ R[F_α]) →ₗ[R[F_α]] R[F_α]` of the Lyndon–Fox resolution,
sending `f ↦ ∑ i, f i * (x_i - 1)`. -/
def lyndonFoxD1 :
    (α →₀ MonoidAlgebra R (FreeGroup α)) →ₗ[MonoidAlgebra R (FreeGroup α)]
      MonoidAlgebra R (FreeGroup α) :=
  (augIdeal R (FreeGroup α)).subtype.comp (augIdealEquiv R α).symm.toLinearMap

@[simp]
theorem lyndonFoxD1_apply (f : α →₀ MonoidAlgebra R (FreeGroup α)) :
    lyndonFoxD1 R α f =
      f.sum fun i c => c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := rfl

theorem lyndonFoxD1_single (i : α) (c : MonoidAlgebra R (FreeGroup α)) :
    lyndonFoxD1 R α (Finsupp.single i c) =
      c * (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) := by
  rw [lyndonFoxD1_apply, Finsupp.sum_single_index (zero_mul _)]

theorem lyndonFoxD1_injective : Function.Injective (lyndonFoxD1 R α) :=
  Subtype.val_injective.comp (augIdealEquiv R α).symm.injective

theorem lyndonFox_exact :
    LinearMap.ker (lyndonFoxAug R α) = LinearMap.range (lyndonFoxD1 R α) := by
  ext u
  constructor
  · intro hu
    have hmem : u ∈ augIdeal R (FreeGroup α) := by
      rw [mem_augIdeal_iff]
      exact congrArg TrivialAugModule.val hu
    refine ⟨augIdealEquiv R α ⟨u, hmem⟩, ?_⟩
    exact congrArg Subtype.val ((augIdealEquiv R α).symm_apply_apply ⟨u, hmem⟩)
  · rintro ⟨f, rfl⟩
    apply TrivialAugModule.ext
    change aug R (FreeGroup α) ((augIdealEquiv R α).symm f).val = 0
    exact (mem_augIdeal_iff R (FreeGroup α)).mp ((augIdealEquiv R α).symm f).property

/-- **Lyndon–Fox 2-Term Free Resolution**: the sequence
`0 → (α →₀ R[F_α]) —(lyndonFoxD1)→ R[F_α] —(lyndonFoxAug)→ R → 0`
is exact at every term (`δ₁` is injective, `ker ε = range δ₁`, and `ε` is surjective). -/
theorem lyndonFoxResolution :
    Function.Injective (lyndonFoxD1 R α) ∧
      LinearMap.ker (lyndonFoxAug R α) = LinearMap.range (lyndonFoxD1 R α) ∧
      Function.Surjective (lyndonFoxAug R α) :=
  ⟨lyndonFoxD1_injective R α, lyndonFox_exact R α, lyndonFoxAug_surjective R α⟩

end WithDecidableEq

/-! #### Cohomology and Homology of `FreeGroup α` via the Lyndon–Fox Resolution -/

section CohomologyAndHomology

universe u v w

variable {R : Type u} [CommRing R] {α : Type v} {M : Type w}
variable [AddCommGroup M] [Module R M]
variable [Module (MonoidAlgebra R (FreeGroup α)) M]
variable [IsScalarTower R (MonoidAlgebra R (FreeGroup α)) M]

variable (R α M)

/-- The coboundary map `d⁰ : M →ₗ[R] (α → M)` induced by applying `Hom_{R[F_α]}(-, M)` to
`lyndonFoxD1`: `(d⁰ m) i = (x_i - 1) • m`. -/
def freeGroupCoboundary : M →ₗ[R] (α → M) where
  toFun m i := (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m
  map_add' m₁ m₂ := by
    funext i
    exact smul_add _ _ _
  map_smul' r m := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
      ← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r ((_ - 1) • m),
      smul_smul, smul_smul, Algebra.commutes]

/-- The submodule of `F_α`-invariants `M^{F_α} = {m : M | ∀ g, g • m = m}`. -/
def freeGroupInvariants : Submodule R M where
  carrier := {m : M | ∀ g : FreeGroup α, MonoidAlgebra.of R (FreeGroup α) g • m = m}
  add_mem' {m₁ m₂} h₁ h₂ g := by rw [smul_add, h₁ g, h₂ g]
  zero_mem' g := smul_zero _
  smul_mem' r {m} hm g := by
    rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
      smul_smul, ← Algebra.commutes, ← smul_smul, hm g, algebraMap_smul]

/-- The submodule of principal (inner) derivations `g ↦ (of g - 1) • m` inside
`GroupDerivation R (FreeGroup α) M`. -/
def principalDerivations : Submodule R (GroupDerivation R (FreeGroup α) M) where
  carrier := Set.range (principalDerivation (R := R) (G := FreeGroup α) (M := M))
  add_mem' := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    refine ⟨m₁ + m₂, ?_⟩
    ext g
    simp [smul_add]
  zero_mem' := ⟨0, by ext g; simp⟩
  smul_mem' := by
    rintro r _ ⟨m, rfl⟩
    refine ⟨r • m, ?_⟩
    ext g
    simp only [principalDerivation_apply, GroupDerivation.smul_apply]
    rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
      ← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r ((_ - 1) • m),
      smul_smul, smul_smul, Algebra.commutes]

/-- Degree-`k` group cohomology `H^k(F_α, M)` computed from the 2-term Lyndon–Fox free resolution
`0 → (α →₀ R[F_α]) → R[F_α] → R → 0`. -/
abbrev FreeGroupCohom : ℕ → Type (max v w)
  | 0 => ULift.{v} (LinearMap.ker (freeGroupCoboundary R α M))
  | 1 => (α → M) ⧸ LinearMap.range (freeGroupCoboundary R α M)
  | _ + 2 => PUnit.{max v w + 1}

/-- `H^0(F_α, M) ≃ₗ[R] M^{F_α}`: the kernel of `d⁰` coincides with the `F_α`-invariants. -/
theorem ker_freeGroupCoboundary_eq_invariants :
    LinearMap.ker (freeGroupCoboundary R α M) = freeGroupInvariants R α M := by
  ext m
  change freeGroupCoboundary R α M m = 0 ↔
    ∀ g : FreeGroup α, MonoidAlgebra.of R (FreeGroup α) g • m = m
  constructor
  · intro hm g
    have hgen : ∀ i : α, MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) • m = m := by
      intro i
      have hi : (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m = 0 :=
        congrFun hm i
      rw [sub_smul, one_smul, sub_eq_zero] at hi
      exact hi
    induction g using FreeGroup.induction_on with
    | one => rw [map_one, one_smul]
    | of i => exact hgen i
    | inv_of i ih =>
      calc MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)⁻¹ • m
          = MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)⁻¹ •
              (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) • m) := by rw [ih]
        _ = (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)⁻¹ *
              MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i)) • m := by rw [smul_smul]
        _ = m := by rw [← map_mul, inv_mul_cancel, map_one, one_smul]
    | mul x y ihx ihy =>
      rw [map_mul, mul_smul, ihy, ihx]
  · intro hm
    funext i
    change (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m = 0
    rw [sub_smul, one_smul, hm (FreeGroup.of i), sub_self]

/-- `H^0(F_α, M) ≃ₗ[R] M^{F_α}`. -/
def freeGroupCohomZeroEquiv :
    FreeGroupCohom R α M 0 ≃ₗ[R] freeGroupInvariants R α M :=
  (ULift.moduleEquiv (R := R) (M := LinearMap.ker (freeGroupCoboundary R α M))).trans
    (LinearEquiv.ofEq _ _ (ker_freeGroupCoboundary_eq_invariants R α M))

/-- `H^1(F_α, M) ≃ₗ[R] Der(F_α, M) ⧸ PrinDer(F_α, M)`. -/
def freeGroupCohomOneEquiv :
    (GroupDerivation R (FreeGroup α) M ⧸ principalDerivations R α M) ≃ₗ[R]
      FreeGroupCohom R α M 1 :=
  let e := groupDerivationLinearEquiv R α M
  let fwd : (GroupDerivation R (FreeGroup α) M ⧸ principalDerivations R α M) →ₗ[R]
      FreeGroupCohom R α M 1 :=
    Submodule.liftQ (principalDerivations R α M)
      ((Submodule.mkQ (LinearMap.range (freeGroupCoboundary R α M))).comp e.toLinearMap) <| by
      rintro D ⟨m, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨m, rfl⟩
  let bwd : FreeGroupCohom R α M 1 →ₗ[R]
      (GroupDerivation R (FreeGroup α) M ⧸ principalDerivations R α M) :=
    Submodule.liftQ (LinearMap.range (freeGroupCoboundary R α M))
      ((Submodule.mkQ (principalDerivations R α M)).comp e.symm.toLinearMap) <| by
      rintro f ⟨m, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨m, ?_⟩
      apply e.injective
      change e (principalDerivation m) = e (e.symm (freeGroupCoboundary R α M m))
      rw [e.apply_symm_apply]
      rfl
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply Submodule.linearMap_qext (LinearMap.range (freeGroupCoboundary R α M))
      ext f
      change Submodule.Quotient.mk (e (e.symm f)) = Submodule.Quotient.mk f
      rw [e.apply_symm_apply])
    (by
      apply Submodule.linearMap_qext (principalDerivations R α M)
      ext D
      change Submodule.Quotient.mk (e.symm (e D)) = Submodule.Quotient.mk D
      rw [e.symm_apply_apply])

/-- The boundary map `∂₁ : (α →₀ M) →ₗ[R] M` induced by the Lyndon–Fox resolution:
`Finsupp.single i m ↦ (x_i - 1) • m`. -/
def freeGroupBoundary : (α →₀ M) →ₗ[R] M :=
  Finsupp.lsum R fun i =>
    { toFun := fun m => (MonoidAlgebra.of R (FreeGroup α) (FreeGroup.of i) - 1) • m
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r m => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r m,
          ← algebraMap_smul (MonoidAlgebra R (FreeGroup α)) r ((_ - 1) • m),
          smul_smul, smul_smul, Algebra.commutes] }

/-- Degree-`k` group homology `H_k(F_α, M)` computed from the 2-term Lyndon–Fox free resolution. -/
abbrev FreeGroupHom : ℕ → Type (max v w)
  | 0 => ULift.{v} (M ⧸ LinearMap.range (freeGroupBoundary R α M))
  | 1 => LinearMap.ker (freeGroupBoundary R α M)
  | _ + 2 => PUnit.{max v w + 1}

/-- Cohomological and homological dimension of `FreeGroup α` is at most `1`:
for all `k ≥ 2`, both `H^k(F_α, M)` and `H_k(F_α, M)` vanish (`Subsingleton`). -/
theorem freeGroup_cohomDim_le_one (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (FreeGroupCohom R α M k) ∧ Subsingleton (FreeGroupHom R α M k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨inferInstanceAs (Subsingleton PUnit), inferInstanceAs (Subsingleton PUnit)⟩

end CohomologyAndHomology

end LyndonFoxResolution

/-! ### Part 3: Fox Jacobian and Concrete Alexander Polynomials -/

section AlexanderPolynomials

open LaurentPolynomial

/-- The `ℤ`-algebra homomorphism `ℤ[F_α] →ₐ[ℤ] ℤ[T;T⁻¹]` induced by an abelianization map
`ab : FreeGroup α →* Multiplicative ℤ`. -/
def evalLaurent {α : Type*} (ab : FreeGroup α →* Multiplicative ℤ) :
    MonoidAlgebra ℤ (FreeGroup α) →ₐ[ℤ] LaurentPolynomial ℤ :=
  MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) (FreeGroup α)
    { toFun := fun g => LaurentPolynomial.T (Multiplicative.toAdd (ab g))
      map_one' := by
        rw [map_one, toAdd_one, LaurentPolynomial.T_zero]
      map_mul' := fun g h => by
        rw [map_mul, toAdd_mul, LaurentPolynomial.T_add] }

theorem evalLaurent_of {α : Type*} (ab : FreeGroup α →* Multiplicative ℤ) (g : FreeGroup α) :
    evalLaurent ab (MonoidAlgebra.of ℤ (FreeGroup α) g) =
      LaurentPolynomial.T (Multiplicative.toAdd (ab g)) := by
  simp [evalLaurent]

/-- The Fox Jacobian matrix of a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩` evaluated
under `ab : FreeGroup (Fin n) →* Multiplicative ℤ` in `LaurentPolynomial ℤ`. -/
def foxJacobianMatrix {n m : ℕ} (rels : Fin m → FreeGroup (Fin n))
    (ab : FreeGroup (Fin n) →* Multiplicative ℤ) :
    Matrix (Fin m) (Fin n) (LaurentPolynomial ℤ) :=
  fun r c => evalLaurent ab (foxDeriv ℤ c (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rels r)))

/-- The Fox fundamental identity for the Fox Jacobian matrix:
`∑ c, J_{r, c} * (t_c - 1) = ab(rels r) - 1`. -/
theorem foxJacobianMatrix_row_identity {n m : ℕ} (rels : Fin m → FreeGroup (Fin n))
    (ab : FreeGroup (Fin n) →* Multiplicative ℤ) (r : Fin m) :
    ∑ c : Fin n,
        foxJacobianMatrix rels ab r c *
          (LaurentPolynomial.T (Multiplicative.toAdd (ab (FreeGroup.of c))) - 1) =
      LaurentPolynomial.T (Multiplicative.toAdd (ab (rels r))) - 1 := by
  have h := congrArg (evalLaurent ab)
    (fox_fundamental_formula_fintype ℤ (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (rels r)))
  rw [aug_of, map_one, map_sub, map_one, evalLaurent_of, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_sub, evalLaurent_of, map_one]
  rfl

/-- Standard knot-group abelianization `FreeGroup (Fin 2) →* Multiplicative ℤ` sending both
Wirtinger meridian generators `a, b` to `t = Multiplicative.ofAdd 1`. -/
def knotAb : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)

@[simp]
theorem knotAb_of (i : Fin 2) : knotAb (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [knotAb]

/-- The Wirtinger relator `r = a b a b⁻¹ a⁻¹ b⁻¹` for the trefoil knot `⟨a, b | a b a = b a b⟩`. -/
def trefoilRelator : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  a * b * a * b⁻¹ * a⁻¹ * b⁻¹

/-- **Alexander polynomial of the trefoil knot**:
evaluating `∂_a(a b a b⁻¹ a⁻¹ b⁻¹)` under `a, b ↦ T 1` yields `T 2 - T 1 + 1`
(i.e. `1 - t + t²`). -/
theorem alexanderPoly_trefoil :
    foxJacobianMatrix (fun _ : Fin 1 => trefoilRelator) knotAb 0 0 =
      LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp [foxJacobianMatrix, trefoilRelator]
  simp only [map_mul, foxDeriv_mul_smul, aug_of, one_smul, foxDeriv_of, foxDeriv_of_inv,
    h01, ↓reduceIte, mul_zero, add_zero, mul_one, map_add, map_neg, map_one,
    evalLaurent_of, map_inv, knotAb_of, toAdd_ofAdd]
  have h11 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T 2 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  have h1m1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  calc
    1 + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 +
        LaurentPolynomial.T 1 * LaurentPolynomial.T 1 * LaurentPolynomial.T 1 *
          LaurentPolynomial.T (-1) * -LaurentPolynomial.T (-1)
      = 1 + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 -
          LaurentPolynomial.T 1 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) *
            (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
    _ = 1 + LaurentPolynomial.T 2 - LaurentPolynomial.T 1 * 1 * 1 := by rw [h11, h1m1]
    _ = LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 := by ring

/-- The Wirtinger relator `r = w a w⁻¹ b⁻¹` (with `w = a b⁻¹ a⁻¹ b`) for the figure-eight knot
`⟨a, b | w a = b w⟩`. -/
def figureEightRelator : FreeGroup (Fin 2) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  let w := a * b⁻¹ * a⁻¹ * b
  w * a * w⁻¹ * b⁻¹

/-- Exact Fox derivative of the figure-eight knot relator evaluated at `a, b ↦ t`:
`∂_a(r)|_{ab} = -T (-1) + 3 - T 1`. -/
theorem foxDeriv_figureEight_eval :
    foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 =
      -LaurentPolynomial.T (-1) + 3 - LaurentPolynomial.T 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  set t : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  set ti : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
  have h1m1 : t * ti = 1 := by
    dsimp [t, ti]
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  set a := FreeGroup.of (0 : Fin 2)
  set b := FreeGroup.of (1 : Fin 2)
  set w := a * b⁻¹ * a⁻¹ * b
  have hrel : figureEightRelator = w * a * w⁻¹ * b⁻¹ := rfl
  have hw_ab : Multiplicative.toAdd (knotAb w) = 0 := by
    simp [w, a, b]
  have hdw :
      evalLaurent knotAb (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) w)) =
        1 - ti := by
    dsimp [w]
    simp only [map_mul, foxDeriv_mul_smul, aug_of, one_smul, foxDeriv_of, foxDeriv_of_inv,
      a, b, h01, ↓reduceIte, mul_zero, add_zero, map_add, map_neg, map_one,
      evalLaurent_of, map_inv, knotAb_of, toAdd_inv, toAdd_ofAdd]
    change 1 + t * ti * -ti = 1 - ti
    calc
      1 + t * ti * -ti = 1 - (t * ti) * ti := by ring
      _ = 1 - 1 * ti := by rw [h1m1]
      _ = 1 - ti := by ring
  have hstep :
      evalLaurent knotAb
        (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (w * a * w⁻¹ * b⁻¹))) =
      evalLaurent knotAb (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) w)) +
        1 -
        t * evalLaurent knotAb (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) w)) := by
    simp only [map_mul, foxDeriv_mul_smul, aug_of, one_smul, foxDeriv_inv, foxDeriv_of,
      a, b, h01, ↓reduceIte, mul_zero, add_zero, mul_one, map_add, map_neg,
      evalLaurent_of, map_inv, knotAb_of, toAdd_inv, toAdd_ofAdd, hw_ab,
      neg_zero, LaurentPolynomial.T_zero]
    change _ + 1 + 1 * t * -(1 * _) = _
    ring
  change evalLaurent knotAb
    (foxDeriv ℤ 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) figureEightRelator)) = -ti + 3 - t
  rw [hrel, hstep, hdw]
  calc
    1 - ti + 1 - t * (1 - ti) = 2 - ti - t + t * ti := by ring
    _ = 2 - ti - t + 1 := by rw [h1m1]
    _ = -ti + 3 - t := by ring

/-- **Alexander polynomial of the figure-eight knot**:
`∂_a(r)|_{ab}` is associated (up to the Laurent unit `-T 1`) to `T 2 - 3 * T 1 + 1`. -/
theorem alexanderPoly_figureEight :
    (-LaurentPolynomial.T 1) *
        foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 =
      LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1 ∧
      Associated
        (foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0)
        (LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1) := by
  have heq :
      (-LaurentPolynomial.T 1) *
          foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 =
        LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1 := by
    rw [foxDeriv_figureEight_eval]
    set t : LaurentPolynomial ℤ := LaurentPolynomial.T 1
    set ti : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
    set t2 : LaurentPolynomial ℤ := LaurentPolynomial.T 2
    have h1 : t * ti = 1 := by
      dsimp [t, ti]
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h2 : t * t = t2 := by
      dsimp [t, t2]
      rw [← LaurentPolynomial.T_add]
      rfl
    calc
      (-t) * (-ti + 3 - t) = t * ti - 3 * t + t * t := by ring
      _ = 1 - 3 * t + t2 := by rw [h1, h2]
      _ = t2 - 3 * t + 1 := by ring
  refine ⟨heq, ?_⟩
  let u : (LaurentPolynomial ℤ)ˣ :=
    { val := -LaurentPolynomial.T 1
      inv := -LaurentPolynomial.T (-1)
      val_inv := by
        rw [neg_mul_neg, ← LaurentPolynomial.T_add (R := ℤ), add_neg_cancel,
          LaurentPolynomial.T_zero]
      inv_val := by
        rw [neg_mul_neg, ← LaurentPolynomial.T_add (R := ℤ), neg_add_cancel,
          LaurentPolynomial.T_zero] }
  refine ⟨u, ?_⟩
  change foxJacobianMatrix (fun _ : Fin 1 => figureEightRelator) knotAb 0 0 *
      (-LaurentPolynomial.T 1) = _
  rw [mul_comm]
  exact heq

end AlexanderPolynomials

end FoxAndLyndon

/-! ### Part 4: Magnus Expansion and Residual Nilpotence of Free Groups -/

section TruncatedFreeAlg

/-- The truncated noncommutative polynomial algebra `R⟨⟨α⟩⟩ / (deg ≥ d)`, represented as
finitely supported functions `{w : List α // w.length < d} →₀ R` with concatenation multiplication
dropping words of length `≥ d`. -/
structure TruncatedFreeAlg (R : Type*) (α : Type*) (d : ℕ) [Semiring R] where
  /-- The underlying finitely supported function on words of length `< d`. -/
  toFinsupp : {w : List α // w.length < d} →₀ R

namespace TruncatedFreeAlg

variable {R : Type*} {α : Type*} {d : ℕ}

section RingStructure

variable [Ring R]

@[ext]
theorem ext {x y : TruncatedFreeAlg R α d} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x
  cases y
  congr

/-- Extract the coefficient of an arbitrary word `w : List α` (returning `0` if `w.length ≥ d`). -/
def coeff (x : TruncatedFreeAlg R α d) (w : List α) : R :=
  if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0

theorem coeff_eq_zero_of_le (x : TruncatedFreeAlg R α d) {w : List α} (hw : d ≤ w.length) :
    x.coeff w = 0 := by
  simp [coeff, Nat.not_lt.mpr hw]

theorem ext_coeff {x y : TruncatedFreeAlg R α d} (h : ∀ w : List α, x.coeff w = y.coeff w) :
    x = y := by
  apply ext
  ext ⟨w, hw⟩
  have := h w
  simpa [coeff, hw] using this

/-- Basis monomial `c · w` (returning `0` if `w.length ≥ d`). -/
def single (w : List α) (c : R) : TruncatedFreeAlg R α d :=
  ⟨if h : w.length < d then Finsupp.single ⟨w, h⟩ c else 0⟩

@[simp]
theorem coeff_single [DecidableEq α] (w u : List α) (c : R) :
    (single (d := d) w c).coeff u = if u = w ∧ w.length < d then c else 0 := by
  unfold single coeff
  by_cases hu : u.length < d
  · by_cases hw : w.length < d
    · simp only [hu, hw, ↓reduceDIte, Finsupp.single_apply, Subtype.mk.injEq, and_true]
      by_cases h : w = u
      · subst h; simp
      · have h' : u ≠ w := Ne.symm h
        simp [h, h']
    · simp [hu, hw]
  · have hnot : ¬ (u = w ∧ w.length < d) := by
      rintro ⟨rfl, hw⟩
      exact hu hw
    simp [hu, hnot]

instance : AddCommGroup (TruncatedFreeAlg R α d) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n x := ext <| by
    change ((n.succ : ℕ) : ℤ) • x.toFinsupp = (n : ℤ) • x.toFinsupp + x.toFinsupp
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n x := ext <| by
    change Int.negSucc n • x.toFinsupp = -(((n.succ : ℕ) : ℤ) • x.toFinsupp)
    rw [Int.negSucc_eq, neg_smul]
    rfl

@[simp]
theorem coeff_zero (w : List α) : (0 : TruncatedFreeAlg R α d).coeff w = 0 := by
  change (if h : w.length < d then (0 : {w : List α // w.length < d} →₀ R) ⟨w, h⟩ else 0) = 0
  simp

@[simp]
theorem coeff_add (x y : TruncatedFreeAlg R α d) (w : List α) :
    (x + y).coeff w = x.coeff w + y.coeff w := by
  change (if h : w.length < d then (x.toFinsupp + y.toFinsupp) ⟨w, h⟩ else 0) =
    (if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0) +
    (if h : w.length < d then y.toFinsupp ⟨w, h⟩ else 0)
  split_ifs <;> simp

@[simp]
theorem coeff_neg (x : TruncatedFreeAlg R α d) (w : List α) :
    (-x).coeff w = -x.coeff w := by
  change (if h : w.length < d then (-x.toFinsupp) ⟨w, h⟩ else 0) =
    -(if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0)
  split_ifs <;> simp

@[simp]
theorem coeff_sub (x y : TruncatedFreeAlg R α d) (w : List α) :
    (x - y).coeff w = x.coeff w - y.coeff w := by
  change (if h : w.length < d then (x.toFinsupp - y.toFinsupp) ⟨w, h⟩ else 0) =
    (if h : w.length < d then x.toFinsupp ⟨w, h⟩ else 0) -
    (if h : w.length < d then y.toFinsupp ⟨w, h⟩ else 0)
  split_ifs <;> simp

/-- Product of two single truncated monomials, dropping terms of length `≥ d`. -/
def mulTerm (w₁ w₂ : {w : List α // w.length < d}) (c₁ c₂ : R) :
    {w : List α // w.length < d} →₀ R :=
  if h : (w₁.val ++ w₂.val).length < d then
    Finsupp.single ⟨w₁.val ++ w₂.val, h⟩ (c₁ * c₂)
  else 0

/-- Multiplication by word concatenation, dropping terms of length `≥ d`. -/
def mul (x y : TruncatedFreeAlg R α d) : TruncatedFreeAlg R α d :=
  ⟨x.toFinsupp.sum fun w₁ c₁ => y.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂⟩

/-- Multiplicative unit `1 = single [] 1` (or `0` when `d = 0`). -/
def one : TruncatedFreeAlg R α d :=
  single [] 1

theorem mul_single_single (w₁ w₂ : List α) (c₁ c₂ : R) :
    mul (single (d := d) w₁ c₁) (single (d := d) w₂ c₂) =
      single (d := d) (w₁ ++ w₂) (c₁ * c₂) := by
  apply ext
  unfold mul single mulTerm
  by_cases h1 : w₁.length < d
  · by_cases h2 : w₂.length < d
    · simp only [h1, h2, ↓reduceDIte]
      rw [Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by split_ifs <;> simp)]
    · have h12 : ¬ (w₁ ++ w₂).length < d := by
        rw [List.length_append]
        omega
      simp only [h1, h2, h12, ↓reduceDIte]
      simp
  · have h12 : ¬ (w₁ ++ w₂).length < d := by
      rw [List.length_append]
      omega
    simp only [h1, h12, ↓reduceDIte]
    simp

theorem mul_zero_right (x : TruncatedFreeAlg R α d) : mul x 0 = 0 := by
  apply ext
  unfold mul
  change x.toFinsupp.sum (fun w₁ c₁ =>
      (0 : {w : List α // w.length < d} →₀ R).sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) = 0
  simp

theorem zero_mul_left (y : TruncatedFreeAlg R α d) : mul 0 y = 0 := by
  apply ext
  unfold mul
  change (0 : {w : List α // w.length < d} →₀ R).sum (fun w₁ c₁ =>
      y.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) = 0
  simp

theorem mul_add_right (x y z : TruncatedFreeAlg R α d) :
    mul x (y + z) = mul x y + mul x z := by
  apply ext
  unfold mul
  change x.toFinsupp.sum (fun w₁ c₁ =>
      (y.toFinsupp + z.toFinsupp).sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) =
    x.toFinsupp.sum (fun w₁ c₁ => y.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) +
    x.toFinsupp.sum (fun w₁ c₁ => z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₁ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by unfold mulTerm; split_ifs <;> simp)
    (fun _ _ _ => by unfold mulTerm; split_ifs <;> simp [mul_add, Finsupp.single_add])]

theorem add_mul_left (x y z : TruncatedFreeAlg R α d) :
    mul (x + y) z = mul x z + mul y z := by
  apply ext
  unfold mul
  change (x.toFinsupp + y.toFinsupp).sum (fun w₁ c₁ =>
      z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) =
    x.toFinsupp.sum (fun w₁ c₁ => z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂) +
    y.toFinsupp.sum (fun w₁ c₁ => z.toFinsupp.sum fun w₂ c₂ => mulTerm w₁ w₂ c₁ c₂)
  rw [Finsupp.sum_add_index']
  · intro _
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro _ _
    unfold mulTerm
    dsimp only
    split_ifs <;> simp
  · intro _ _ _
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ => ?_
    unfold mulTerm
    split_ifs <;> simp [add_mul, Finsupp.single_add]

private theorem induction_on {P : TruncatedFreeAlg R α d → Prop}
    (h0 : P 0)
    (hsingle : ∀ (w : List α) (c : R), P (single w c))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (x : TruncatedFreeAlg R α d) : P x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f₁ f₂ ih₁ ih₂ => exact hadd ⟨f₁⟩ ⟨f₂⟩ ih₁ ih₂
  | single w c =>
    have hEq : (⟨Finsupp.single w c⟩ : TruncatedFreeAlg R α d) = single w.val c := by
      apply ext
      simp [single, w.property]
    rw [hEq]
    exact hsingle w.val c

instance : Ring (TruncatedFreeAlg R α d) where
  mul := mul
  one := one
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    induction x using induction_on with
    | h0 => simp only [zero_mul_left]
    | hadd x₁ x₂ ih₁ ih₂ => simp only [add_mul_left, ih₁, ih₂]
    | hsingle w₁ c₁ =>
      induction y using induction_on with
      | h0 => simp only [mul_zero_right, zero_mul_left]
      | hadd y₁ y₂ ih₁ ih₂ => simp only [mul_add_right, add_mul_left, ih₁, ih₂]
      | hsingle w₂ c₂ =>
        induction z using induction_on with
        | h0 => simp only [mul_zero_right]
        | hadd z₁ z₂ ih₁ ih₂ => simp only [mul_add_right, ih₁, ih₂]
        | hsingle w₃ c₃ =>
          simp only [mul_single_single, List.append_assoc, mul_assoc]
  one_mul x := by
    change mul one x = x
    induction x using induction_on with
    | h0 => exact mul_zero_right _
    | hadd x₁ x₂ ih₁ ih₂ => simp only [mul_add_right, ih₁, ih₂]
    | hsingle w c =>
      change mul (single [] 1) (single w c) = single w c
      rw [mul_single_single, List.nil_append, one_mul]
  mul_one x := by
    change mul x one = x
    induction x using induction_on with
    | h0 => exact zero_mul_left _
    | hadd x₁ x₂ ih₁ ih₂ => simp only [add_mul_left, ih₁, ih₂]
    | hsingle w c =>
      change mul (single w c) (single [] 1) = single w c
      rw [mul_single_single, List.append_nil, mul_one]
  left_distrib := mul_add_right
  right_distrib := add_mul_left
  zero_mul := zero_mul_left
  mul_zero := mul_zero_right

@[simp]
theorem single_mul_single (w₁ w₂ : List α) (c₁ c₂ : R) :
    single (d := d) w₁ c₁ * single (d := d) w₂ c₂ = single (d := d) (w₁ ++ w₂) (c₁ * c₂) :=
  mul_single_single w₁ w₂ c₁ c₂

@[simp]
theorem coeff_one (w : List α) :
    (1 : TruncatedFreeAlg R α d).coeff w = if w = [] ∧ 0 < d then 1 else 0 := by
  classical
  change (single (d := d) [] (1 : R)).coeff w = _
  simp

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → TruncatedFreeAlg R α d) (w : List α) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Convolution formula for coefficients of a product** in `TruncatedFreeAlg R α d`:
for `w.length < d`,
`coeff (x * y) w = ∑ i ∈ Finset.range (w.length + 1), coeff x (w.take i) * coeff y (w.drop i)`. -/
theorem coeff_mul (x y : TruncatedFreeAlg R α d) {w : List α}
    (hw : w.length < d) :
    (x * y).coeff w =
      ∑ i ∈ Finset.range (w.length + 1), x.coeff (w.take i) * y.coeff (w.drop i) := by
  classical
  induction x using induction_on with
  | h0 => simp
  | hadd x₁ x₂ ih₁ ih₂ =>
    simp only [add_mul, coeff_add, ih₁, ih₂, Finset.sum_add_distrib]
  | hsingle u c₁ =>
    induction y using induction_on with
    | h0 => simp
    | hadd y₁ y₂ ih₁ ih₂ =>
      simp only [mul_add, coeff_add, ih₁, ih₂, Finset.sum_add_distrib]
    | hsingle v c₂ =>
      rw [single_mul_single, coeff_single]
      by_cases huv : w = u ++ v
      · subst huv
        have hu : u.length < d := by
          rw [List.length_append] at hw
          omega
        have hv : v.length < d := by
          rw [List.length_append] at hw
          omega
        simp only [hw, and_true, ↓reduceIte]
        have hu_mem : u.length ∈ Finset.range ((u ++ v).length + 1) := by
          rw [Finset.mem_range, List.length_append]
          omega
        rw [Finset.sum_eq_single u.length]
        · simp [hu, hv]
        · intro i hi hne
          rw [coeff_single]
          have htake_ne : (u ++ v).take i ≠ u := by
            intro hEq
            have hlen := congrArg List.length hEq
            rw [List.length_take] at hlen
            rw [Finset.mem_range] at hi
            omega
          simp [htake_ne]
        · intro hnot
          exact absurd hu_mem hnot
      · simp only [huv, false_and, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [coeff_single, coeff_single]
        by_cases h1 : w.take i = u ∧ u.length < d
        · by_cases h2 : w.drop i = v ∧ v.length < d
          · exfalso
            apply huv
            rw [← List.take_append_drop i w, h1.1, h2.1]
          · simp [h2]
        · simp [h1]

/-- Generator monomial `X_i = single [i] 1` in `TruncatedFreeAlg R α d`. -/
def gen (i : α) : TruncatedFreeAlg R α d :=
  single [i] 1

theorem gen_pow (i : α) (k : ℕ) :
    (gen (R := R) (d := d) i) ^ k = single (List.replicate k i) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, gen, single_mul_single, one_mul, List.replicate_succ']

theorem gen_pow_eq_zero (i : α) {k : ℕ} (hk : d ≤ k) :
    (gen (R := R) (d := d) i) ^ k = 0 := by
  classical
  apply ext_coeff
  intro w
  rw [gen_pow, coeff_zero, coeff_single]
  have hnot : ¬ k < d := Nat.not_lt.mpr hk
  simp [hnot]

private theorem geom_sum_telescope {A : Type*} [Ring A] (x : A) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k) - ∑ k ∈ Finset.range n, x ^ (k + 1) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm, ih]
    abel

/-- The Magnus unit `1 + X_i ∈ (TruncatedFreeAlg R α d)ˣ`, with exact geometric-series inverse
`∑_{k < d} (-X_i)^k`. -/
def magnusUnit (d : ℕ) (i : α) : (TruncatedFreeAlg R α d)ˣ where
  val := 1 + gen i
  inv := ∑ k ∈ Finset.range d, (-gen i) ^ k
  val_inv := by
    have hmul : (1 + gen (R := R) (d := d) i) * (∑ k ∈ Finset.range d, (-gen i) ^ k) =
        1 - (-gen i) ^ d := by
      have hcomm : 1 + gen (R := R) (d := d) i = 1 - (-gen i) := by rw [sub_neg_eq_add]
      rw [hcomm, sub_mul, one_mul, Finset.mul_sum]
      have hshift :
          ∑ x ∈ Finset.range d, (-gen (R := R) (d := d) i) * (-gen i) ^ x =
            ∑ x ∈ Finset.range d, (-gen i) ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => (pow_succ' _ _).symm
      rw [hshift]
      exact geom_sum_telescope (-gen i) d
    rw [hmul, neg_pow, gen_pow_eq_zero i le_rfl, mul_zero, sub_zero]
  inv_val := by
    have hmul : (∑ k ∈ Finset.range d, (-gen (R := R) (d := d) i) ^ k) * (1 + gen i) =
        1 - (-gen i) ^ d := by
      have hcomm : 1 + gen (R := R) (d := d) i = 1 - (-gen i) := by rw [sub_neg_eq_add]
      rw [hcomm, mul_sub, mul_one, Finset.sum_mul]
      have hshift :
          ∑ x ∈ Finset.range d, (-gen (R := R) (d := d) i) ^ x * (-gen i) =
            ∑ x ∈ Finset.range d, (-gen i) ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => (pow_succ _ _).symm
      rw [hshift]
      exact geom_sum_telescope (-gen i) d
    rw [hmul, neg_pow, gen_pow_eq_zero i le_rfl, mul_zero, sub_zero]

/-- Degree-`k` order filtration predicate: all coefficients of words of length `< k` vanish. -/
def HasOrderGe (x : TruncatedFreeAlg R α d) (k : ℕ) : Prop :=
  ∀ w : List α, w.length < k → x.coeff w = 0

theorem HasOrderGe.zero (k : ℕ) : HasOrderGe (0 : TruncatedFreeAlg R α d) k :=
  fun _ _ => coeff_zero _

theorem HasOrderGe.zero_order (x : TruncatedFreeAlg R α d) : HasOrderGe x 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem HasOrderGe.mono {x : TruncatedFreeAlg R α d} {k₁ k₂ : ℕ}
    (h : HasOrderGe x k₂) (hle : k₁ ≤ k₂) : HasOrderGe x k₁ :=
  fun w hw => h w (lt_of_lt_of_le hw hle)

theorem HasOrderGe.add {x y : TruncatedFreeAlg R α d} {k : ℕ}
    (hx : HasOrderGe x k) (hy : HasOrderGe y k) : HasOrderGe (x + y) k := by
  intro w hw
  rw [coeff_add, hx w hw, hy w hw, add_zero]

theorem HasOrderGe.neg {x : TruncatedFreeAlg R α d} {k : ℕ}
    (hx : HasOrderGe x k) : HasOrderGe (-x) k := by
  intro w hw
  rw [coeff_neg, hx w hw, neg_zero]

theorem HasOrderGe.sub {x y : TruncatedFreeAlg R α d} {k : ℕ}
    (hx : HasOrderGe x k) (hy : HasOrderGe y k) : HasOrderGe (x - y) k := by
  intro w hw
  rw [coeff_sub, hx w hw, hy w hw, sub_zero]

theorem HasOrderGe.mul {x y : TruncatedFreeAlg R α d} {p q : ℕ}
    (hx : HasOrderGe x p) (hy : HasOrderGe y q) : HasOrderGe (x * y) (p + q) := by
  intro w hw
  by_cases hwd : w.length < d
  · rw [coeff_mul x y hwd]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hlen : (w.take i).length + (w.drop i).length = w.length := by
      rw [← List.length_append, List.take_append_drop]
    by_cases hp : (w.take i).length < p
    · rw [hx _ hp, zero_mul]
    · have hq : (w.drop i).length < q := by omega
      rw [hy _ hq, mul_zero]
  · exact coeff_eq_zero_of_le _ (Nat.le_of_not_lt hwd)

theorem HasOrderGe.eq_zero_of_ge {x : TruncatedFreeAlg R α d} (hx : HasOrderGe x d) :
    x = 0 := by
  apply ext_coeff
  intro w
  rw [coeff_zero]
  by_cases hw : w.length < d
  · exact hx w hw
  · exact coeff_eq_zero_of_le x (Nat.le_of_not_lt hw)

/-- The `k`-th Magnus congruence subgroup `{u ∈ Aˣ | HasOrderGe (u - 1) k}`. -/
def magnusFiltration (R : Type*) (α : Type*) (d k : ℕ) [Ring R] :
    Subgroup (TruncatedFreeAlg R α d)ˣ where
  carrier := {u | HasOrderGe ((u : TruncatedFreeAlg R α d) - 1) k}
  one_mem' := by
    change HasOrderGe ((1 : TruncatedFreeAlg R α d) - 1) k
    rw [sub_self]
    exact HasOrderGe.zero k
  mul_mem' {u v} hu hv := by
    have hid : ((u * v : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1 =
        ((u : TruncatedFreeAlg R α d) - 1) * ((v : TruncatedFreeAlg R α d) - 1) +
        ((u : TruncatedFreeAlg R α d) - 1) +
        ((v : TruncatedFreeAlg R α d) - 1) := by
      simp only [Units.val_mul, sub_mul, mul_sub, one_mul, mul_one]
      abel
    change HasOrderGe (((u * v : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1) k
    rw [hid]
    exact (((hu.mul hv).mono (Nat.le_add_right k k)).add hu).add hv
  inv_mem' {u} hu := by
    have hid : ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1 =
        -(((u : TruncatedFreeAlg R α d) - 1) * ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _)) := by
      rw [sub_mul, one_mul, Units.mul_inv, neg_sub]
    change HasOrderGe (((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1) k
    rw [hid]
    exact (hu.mul (HasOrderGe.zero_order _)).neg

section CommutatorFiltration

open scoped commutatorElement

/-- Commutators strictly add filtration degrees:
`[F_p, F_q] ≤ F_{p + q}` in `(TruncatedFreeAlg R α d)ˣ`. -/
theorem commutator_magnusFiltration_le (p q : ℕ) :
    ⁅magnusFiltration R α d p, magnusFiltration R α d q⁆ ≤ magnusFiltration R α d (p + q) := by
  rw [Subgroup.commutator_le]
  intro u hu v hv
  change HasOrderGe ((⁅u, v⁆ : (TruncatedFreeAlg R α d)ˣ) - 1 : TruncatedFreeAlg R α d) (p + q)
  have hid :
      ((⁅u, v⁆ : (TruncatedFreeAlg R α d)ˣ) : TruncatedFreeAlg R α d) - 1 =
        (((u : _) - 1) * ((v : _) - 1) - ((v : _) - 1) * ((u : _) - 1)) *
          ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _) *
          ((v⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _) := by
    have hcomm :
        (((u : TruncatedFreeAlg R α d) - 1) * ((v : _) - 1) -
          ((v : _) - 1) * ((u : _) - 1)) =
        (u : _) * (v : _) - (v : _) * (u : _) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [hcomm, sub_mul, sub_mul, mul_assoc (v : TruncatedFreeAlg R α d) (u : _) _,
      Units.mul_inv, mul_one, Units.mul_inv, commutatorElement_def, Units.val_mul,
      Units.val_mul, Units.val_mul]
  rw [hid]
  have h1 : HasOrderGe (((u : TruncatedFreeAlg R α d) - 1) *
      ((v : TruncatedFreeAlg R α d) - 1)) (p + q) :=
    hu.mul hv
  have h2 : HasOrderGe (((v : TruncatedFreeAlg R α d) - 1) *
      ((u : TruncatedFreeAlg R α d) - 1)) (p + q) := by
    rw [add_comm]
    exact hv.mul hu
  have h3 := (h1.sub h2).mul (HasOrderGe.zero_order ((u⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _))
  simpa using h3.mul (HasOrderGe.zero_order ((v⁻¹ : (TruncatedFreeAlg R α d)ˣ) : _))

end CommutatorFiltration

end RingStructure

end TruncatedFreeAlg

end TruncatedFreeAlg

section MagnusExpansion

open TruncatedFreeAlg
open scoped commutatorElement

variable {α : Type*}

/-- The **Magnus homomorphism** `FreeGroup α →* (TruncatedFreeAlg ℤ α d)ˣ`, sending each
generator `FreeGroup.of i` to the unit `1 + X_i`. -/
def magnusHom (d : ℕ) : FreeGroup α →* (TruncatedFreeAlg ℤ α d)ˣ :=
  FreeGroup.lift (magnusUnit d)

@[simp]
theorem magnusHom_of (d : ℕ) (i : α) :
    ((magnusHom d (FreeGroup.of i) : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d) =
      1 + gen i := by
  simp [magnusHom, magnusUnit]

/-- Every element in the image of `magnusHom d` lies in the first congruence subgroup
`magnusFiltration ℤ α d 1` (i.e. has constant term `1`). -/
theorem magnusHom_mem_filtration_one (d : ℕ) (g : FreeGroup α) :
    magnusHom d g ∈ magnusFiltration ℤ α d 1 := by
  induction g using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact Subgroup.one_mem _
  | of i =>
    change HasOrderGe
      (((magnusHom d (FreeGroup.of i) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d) - 1) 1
    rw [magnusHom_of, add_sub_cancel_left]
    classical
    intro w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hw)
    subst hw0
    simp [gen]
  | inv_of i ih =>
    rw [map_inv]
    exact Subgroup.inv_mem _ ih
  | mul x y ihx ihy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ ihx ihy

theorem coeff_magnusHom_nil (d : ℕ) (hd : 0 < d) (g : FreeGroup α) :
    ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [] = 1 := by
  have hmem := magnusHom_mem_filtration_one d g
  have h0 := hmem [] (by simp)
  rw [coeff_sub, coeff_one] at h0
  simp only [true_and, hd, ↓reduceIte, sub_eq_zero] at h0
  exact h0

/-- The degree-`1` coefficient `g ↦ coeff (magnusHom d g) [i]` is additive on `FreeGroup α`. -/
theorem coeff_magnusHom_singleton_mul (d : ℕ) (hd : 1 < d)
    (g h : FreeGroup α) (i : α) :
    ((magnusHom d (g * h) : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i] =
      ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i] +
      ((magnusHom d h : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i] := by
  rw [map_mul, Units.val_mul, coeff_mul _ _ (by simpa using hd), List.length_singleton,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [coeff_magnusHom_nil d (by omega), add_comm]

theorem coeff_magnusHom_of_zpow_singleton (d : ℕ) (hd : 1 < d)
    (i : α) (n : ℤ) :
    ((magnusHom d (FreeGroup.of i ^ n) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff [i] = n := by
  classical
  let hhom : FreeGroup α →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd
        (((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff [i])
      map_one' := by
        simp [coeff_one]
      map_mul' := fun g h => by
        rw [coeff_magnusHom_singleton_mul d hd g h i, ofAdd_add] }
  have hz := map_zpow hhom (FreeGroup.of i) n
  have hi : hhom (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by
    change Multiplicative.ofAdd
      (((magnusHom d (FreeGroup.of i) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff [i]) = Multiplicative.ofAdd (1 : ℤ)
    rw [magnusHom_of, coeff_add, coeff_one]
    simp [gen, hd]
  rw [hi] at hz
  have hz' := congrArg Multiplicative.toAdd hz
  simpa [hhom] using hz'

/-- Every word in the support of `magnusHom d (FreeGroup.of a ^ n)` consists solely of the
letter `a`. -/
theorem coeff_magnusHom_of_zpow_eq_zero_of_mem_ne (d : ℕ) (a : α) (n : ℤ)
    {w : List α} (hw : ∃ b ∈ w, b ≠ a) :
    ((magnusHom d (FreeGroup.of a ^ n) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff w = 0 := by
  classical
  have hclosed : ∀ (x y : TruncatedFreeAlg ℤ α d),
      (∀ u : List α, (∃ b ∈ u, b ≠ a) → x.coeff u = 0) →
      (∀ u : List α, (∃ b ∈ u, b ≠ a) → y.coeff u = 0) →
      ∀ u : List α, (∃ b ∈ u, b ≠ a) → (x * y).coeff u = 0 := by
    intro x y hx hy u hu
    by_cases hud : u.length < d
    · rw [coeff_mul x y hud]
      apply Finset.sum_eq_zero
      intro k _
      rcases hu with ⟨b, hbu, hba⟩
      rw [← List.take_append_drop k u, List.mem_append] at hbu
      rcases hbu with hleft | hright
      · rw [hx _ ⟨b, hleft, hba⟩, zero_mul]
      · rw [hy _ ⟨b, hright, hba⟩, mul_zero]
    · exact coeff_eq_zero_of_le _ (Nat.le_of_not_lt hud)
  have h1 : ∀ u : List α, (∃ b ∈ u, b ≠ a) →
      (1 : TruncatedFreeAlg ℤ α d).coeff u = 0 := by
    intro u ⟨b, hbu, _⟩
    have hne : u ≠ [] := by rintro rfl; simp at hbu
    simp [coeff_one, hne]
  have hpos : ∀ u : List α, (∃ b ∈ u, b ≠ a) →
      ((magnusUnit d a : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff u = 0 := by
    intro u ⟨b, hbu, hba⟩
    change (1 + gen (R := ℤ) (d := d) a).coeff u = 0
    rw [coeff_add, h1 u ⟨b, hbu, hba⟩, zero_add]
    have hne : u ≠ [a] := by
      rintro rfl
      rw [List.mem_singleton] at hbu
      exact hba hbu
    simp [gen, hne]
  have hneg : ∀ u : List α, (∃ b ∈ u, b ≠ a) →
      (((magnusUnit d a)⁻¹ : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff u = 0 := by
    intro u hu
    change (∑ k ∈ Finset.range d, (-gen (R := ℤ) (d := d) a) ^ k).coeff u = 0
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [neg_pow, gen_pow]
    have hneg1 : (-1 : TruncatedFreeAlg ℤ α d) = single [] (-1) := by
      apply ext_coeff
      intro v
      rw [coeff_neg, coeff_one, coeff_single]
      by_cases hv : v = [] ∧ 0 < d <;> simp [hv]
    have hpow_neg1 : ∀ m : ℕ, (-1 : TruncatedFreeAlg ℤ α d) ^ m = single [] ((-1 : ℤ) ^ m) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ, ihm, hneg1, single_mul_single, List.nil_append, pow_succ]
    have hmul_c : ((-1 : TruncatedFreeAlg ℤ α d) ^ k * single (List.replicate k a) 1).coeff u =
        (-1 : ℤ) ^ k * (single (d := d) (List.replicate k a) (1 : ℤ)).coeff u := by
      rw [hpow_neg1 k, single_mul_single, List.nil_append, coeff_single, coeff_single]
      split_ifs <;> simp
    rw [hmul_c]
    rcases hu with ⟨b, hbu, hba⟩
    have hne : u ≠ List.replicate k a := by
      rintro rfl
      exact hba (List.eq_of_mem_replicate hbu)
    simp [hne]
  have hpow : ∀ (x : TruncatedFreeAlg ℤ α d),
      (∀ u : List α, (∃ b ∈ u, b ≠ a) → x.coeff u = 0) →
      ∀ (k : ℕ) (u : List α), (∃ b ∈ u, b ≠ a) → (x ^ k).coeff u = 0 := by
    intro x hx k
    induction k with
    | zero => exact h1
    | succ m ihm =>
      intro u hu
      rw [pow_succ]
      exact hclosed _ _ ihm hx u hu
  rw [map_zpow]
  have hunit : magnusHom d (FreeGroup.of a) = magnusUnit d a := by
    simp [magnusHom]
  rw [hunit]
  cases n with
  | ofNat k =>
    simpa using hpow _ hpos k w hw
  | negSucc k =>
    simpa [zpow_negSucc] using hpow _ hneg (k + 1) w hw

/-! #### Syllable decomposition of elements of `FreeGroup α` -/

/-- A list of syllables `(a, n) : α × ℤ` is in valid syllable form if every exponent `n` is
nonzero and adjacent syllables have distinct generators. -/
def IsSyllableForm (S : List (α × ℤ)) : Prop :=
  (∀ p ∈ S, p.2 ≠ 0) ∧ (S.map Prod.fst).IsChain (· ≠ ·)

/-- Evaluate a syllable list `[(a_1, n_1), …, (a_r, n_r)]` in `FreeGroup α` as
`of a_1 ^ n_1 * ⋯ * of a_r ^ n_r`. -/
def evalSyllables : List (α × ℤ) → FreeGroup α
  | [] => 1
  | (a, n) :: S => FreeGroup.of a ^ n * evalSyllables S

/-- Prepend a syllable `(a, n)` to a valid syllable list, merging or cancelling if the head has
the same generator `a`. -/
def consSyllable [DecidableEq α] (a : α) (n : ℤ) : List (α × ℤ) → List (α × ℤ)
  | S =>
    if n = 0 then S
    else
      match S with
      | [] => [(a, n)]
      | (b, m) :: rest =>
        if a = b then
          if n + m = 0 then rest else (a, n + m) :: rest
        else
          (a, n) :: (b, m) :: rest

theorem evalSyllables_consSyllable [DecidableEq α] (a : α) (n : ℤ) (S : List (α × ℤ)) :
    evalSyllables (consSyllable a n S) = FreeGroup.of a ^ n * evalSyllables S := by
  unfold consSyllable
  split_ifs with hn
  · subst hn; simp
  · cases S with
    | nil => simp [evalSyllables]
    | cons hd rest =>
      rcases hd with ⟨b, m⟩
      dsimp only
      split_ifs with hab hnm
      · subst hab
        simp only [evalSyllables, ← mul_assoc, ← zpow_add, hnm, zpow_zero, one_mul]
      · subst hab
        simp only [evalSyllables, ← mul_assoc, ← zpow_add]
      · simp [evalSyllables]

theorem isSyllableForm_consSyllable [DecidableEq α] (a : α) (n : ℤ) {S : List (α × ℤ)}
    (hS : IsSyllableForm S) : IsSyllableForm (consSyllable a n S) := by
  unfold consSyllable
  split_ifs with hn
  · exact hS
  · cases S with
    | nil =>
      refine ⟨fun p hp => ?_, by simp⟩
      simp only [List.mem_singleton] at hp
      subst hp
      exact hn
    | cons hd rest =>
      rcases hd with ⟨b, m⟩
      dsimp only
      split_ifs with hab hnm
      · refine ⟨fun p hp => hS.1 p (List.mem_cons_of_mem _ hp), ?_⟩
        exact hS.2.tail
      · subst hab
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hnm
          · exact hS.1 p (List.mem_cons_of_mem _ hp')
        · exact hS.2
      · refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hn
          · exact hS.1 p hp'
        · simpa [List.isChain_cons_cons] using And.intro hab hS.2

/-- Convert any word `L : List (α × Bool)` into a valid syllable list representing
`FreeGroup.mk L`. -/
def toSyllables [DecidableEq α] : List (α × Bool) → List (α × ℤ)
  | [] => []
  | (a, b) :: L => consSyllable a (if b then 1 else -1) (toSyllables L)

theorem evalSyllables_toSyllables [DecidableEq α] (L : List (α × Bool)) :
    evalSyllables (toSyllables L) = FreeGroup.mk L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [toSyllables, evalSyllables_consSyllable, ih]
    cases b with
    | true =>
      change FreeGroup.of a ^ (1 : ℤ) * FreeGroup.mk tl = FreeGroup.mk ((a, true) :: tl)
      rw [zpow_one]
      rfl
    | false =>
      change FreeGroup.of a ^ (-1 : ℤ) * FreeGroup.mk tl = FreeGroup.mk ((a, false) :: tl)
      rw [zpow_neg_one]
      rfl

theorem isSyllableForm_toSyllables [DecidableEq α] (L : List (α × Bool)) :
    IsSyllableForm (toSyllables L) := by
  induction L with
  | nil => simp [IsSyllableForm, toSyllables]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    exact isSyllableForm_consSyllable a _ ih

theorem length_toSyllables_le [DecidableEq α] (L : List (α × Bool)) :
    (toSyllables L).length ≤ L.length := by
  induction L with
  | nil => simp [toSyllables]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [toSyllables, List.length_cons]
    have hstep : ∀ (x : α) (n : ℤ) (S : List (α × ℤ)),
        (consSyllable x n S).length ≤ S.length + 1 := by
      intro x n S
      cases S with
      | nil =>
        unfold consSyllable
        dsimp only
        split_ifs <;> simp
      | cons hd' rest =>
        rcases hd' with ⟨y, m⟩
        unfold consSyllable
        dsimp only
        split_ifs
        · simp
        · simp; omega
        · simp
        · simp
    exact le_trans (hstep a _ _) (Nat.add_le_add_right ih 1)

private theorem isChain_take {u : List α} (hu : u.IsChain (· ≠ ·)) (i : ℕ) :
    (u.take i).IsChain (· ≠ ·) :=
  hu.prefix (List.take_prefix i u)

/-- A stutter-free word (`u.IsChain (· ≠ ·)`) of length `≥ 2` always contains a letter different
from any fixed `a : α`. -/
private theorem exists_mem_ne_of_isChain_of_two_le {u : List α} (hu : u.IsChain (· ≠ ·))
    (hlen : 2 ≤ u.length) (a : α) : ∃ b ∈ u, b ≠ a := by
  cases u with
  | nil => simp at hlen
  | cons x tl =>
    cases tl with
    | nil => simp at hlen
    | cons y rest =>
      have hxy : x ≠ y := (List.isChain_cons_cons.mp hu).1
      by_cases hx : x = a
      · refine ⟨y, by simp, ?_⟩
        intro hy
        exact hxy (hx.trans hy.symm)
      · exact ⟨x, by simp, hx⟩

/-- For any stutter-free word `u` that is NOT a sublist of `S.map Prod.fst`, the `u`-coefficient
of `magnusHom d (evalSyllables S)` vanishes. -/
theorem coeff_magnusHom_evalSyllables_eq_zero_of_not_sublist (d : ℕ)
    (S : List (α × ℤ)) {u : List α} (hu_chain : u.IsChain (· ≠ ·)) (hu_len : u.length < d)
    (hnot : ¬ List.Sublist u (S.map Prod.fst)) :
    ((magnusHom d (evalSyllables S) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff u = 0 := by
  induction S generalizing u with
  | nil =>
    have hne : u ≠ [] := by
      rintro rfl
      exact hnot List.Sublist.slnil
    simp [evalSyllables, coeff_one, hne]
  | cons hd tl ih =>
    rcases hd with ⟨a, n⟩
    simp only [evalSyllables, map_mul, Units.val_mul]
    rw [coeff_mul _ _ hu_len]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    match i with
    | 0 =>
      have hnot_tl : ¬ List.Sublist u (tl.map Prod.fst) := fun h => hnot (List.Sublist.cons a h)
      simp [ih hu_chain hu_len hnot_tl]
    | 1 =>
      cases u with
      | nil =>
        exfalso
        exact hnot (List.nil_sublist _)
      | cons x rest =>
        by_cases hxa : x = a
        · subst hxa
          have hnot_rest : ¬ List.Sublist rest (tl.map Prod.fst) :=
            fun h => hnot (List.Sublist.cons_cons x h)
          have hrest_chain : rest.IsChain (· ≠ ·) := hu_chain.tail
          have hrest_len : rest.length < d := by
            simp only [List.length_cons] at hu_len
            omega
          rw [List.drop_succ_cons, List.drop_zero,
            ih hrest_chain hrest_len hnot_rest, mul_zero]
        · have hzero :
              ((magnusHom d (FreeGroup.of a ^ n) : (TruncatedFreeAlg ℤ α d)ˣ) :
                TruncatedFreeAlg ℤ α d).coeff [x] = 0 :=
            coeff_magnusHom_of_zpow_eq_zero_of_mem_ne d a n ⟨x, by simp, hxa⟩
          rw [List.take_succ_cons, List.take_zero, hzero, zero_mul]
    | k + 2 =>
      have htake_len : 2 ≤ (u.take (k + 2)).length := by
        rw [List.length_take]
        omega
      have hex := exists_mem_ne_of_isChain_of_two_le (isChain_take hu_chain (k + 2)) htake_len a
      rw [coeff_magnusHom_of_zpow_eq_zero_of_mem_ne d a n hex, zero_mul]

/-- **Exact top-syllable Magnus coefficient**: for any syllable list `S` whose generator sequence
`S.map Prod.fst` is stutter-free and has length `< d`, the coefficient of `S.map Prod.fst` in
`magnusHom d (evalSyllables S)` is exactly the product of the syllable exponents
`(S.map Prod.snd).prod`. -/
theorem coeff_magnusHom_evalSyllables_self (d : ℕ) (S : List (α × ℤ))
    (hchain : (S.map Prod.fst).IsChain (· ≠ ·)) (hlen : S.length < d) :
    ((magnusHom d (evalSyllables S) : (TruncatedFreeAlg ℤ α d)ˣ) :
        TruncatedFreeAlg ℤ α d).coeff (S.map Prod.fst) = (S.map Prod.snd).prod := by
  induction S with
  | nil =>
    have hd : 0 < d := by simpa using hlen
    simp [evalSyllables, hd]
  | cons hd tl ih =>
    rcases hd with ⟨a, n⟩
    simp only [evalSyllables, map_mul, Units.val_mul, List.map_cons, List.prod_cons]
    have hchain' : (a :: tl.map Prod.fst).IsChain (· ≠ ·) := hchain
    have hu_len : (a :: tl.map Prod.fst).length < d := by
      simpa using hlen
    rw [coeff_mul _ _ hu_len]
    have h1_mem : 1 ∈ Finset.range ((a :: tl.map Prod.fst).length + 1) := by
      rw [Finset.mem_range]
      simp
    rw [Finset.sum_eq_single 1]
    · have hd1 : 1 < d := by
        simp only [List.length_cons] at hlen
        omega
      have htl_len : tl.length < d := by
        simp only [List.length_cons] at hlen
        omega
      rw [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        coeff_magnusHom_of_zpow_singleton d hd1 a n, ih hchain.tail htl_len]
    · intro i hi hne1
      rw [Finset.mem_range] at hi
      match i with
      | 0 =>
        have hnot : ¬ List.Sublist (a :: tl.map Prod.fst) (tl.map Prod.fst) := by
          intro hsub
          have hle := hsub.length_le
          simp at hle
        rw [List.drop_zero,
          coeff_magnusHom_evalSyllables_eq_zero_of_not_sublist d tl hchain' hu_len hnot, mul_zero]
      | 1 => exact absurd rfl hne1
      | k + 2 =>
        have htake_len : 2 ≤ ((a :: tl.map Prod.fst).take (k + 2)).length := by
          rw [List.length_take]
          omega
        have hex := exists_mem_ne_of_isChain_of_two_le (isChain_take hchain' (k + 2)) htake_len a
        rw [coeff_magnusHom_of_zpow_eq_zero_of_mem_ne d a n hex, zero_mul]
    · intro hnot
      exact absurd h1_mem hnot

private theorem int_list_prod_ne_zero : ∀ {L : List ℤ}, (∀ x ∈ L, x ≠ 0) → L.prod ≠ 0
  | [], _ => one_ne_zero
  | a :: tl, h =>
    mul_ne_zero (h a (by simp)) (int_list_prod_ne_zero fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Magnus detection of nontrivial words**: for any `g ≠ 1` in `FreeGroup α`, letting
`S = toSyllables (FreeGroup.toWord g)` (of length `r ≥ 1`), the Magnus homomorphism at truncation
degree `d > r` (in particular at `d = r + 1` or `d = (FreeGroup.toWord g).length + 1`) maps `g`
to a nontrivial unit whose `S.map Prod.fst` coefficient equals `(S.map Prod.snd).prod ≠ 0`. -/
theorem magnus_injective_on_words [DecidableEq α] {g : FreeGroup α} (hg : g ≠ 1) :
    let S := toSyllables (FreeGroup.toWord g)
    S ≠ [] ∧
      ∀ d : ℕ, S.length < d →
        ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff
            (S.map Prod.fst) = (S.map Prod.snd).prod ∧
        (S.map Prod.snd).prod ≠ 0 ∧
        magnusHom d g ≠ 1 := by
  intro S
  have hvalid : IsSyllableForm S := isSyllableForm_toSyllables _
  have heval : evalSyllables S = g := by
    rw [evalSyllables_toSyllables, FreeGroup.mk_toWord]
  have hne : S ≠ [] := by
    intro hnil
    apply hg
    rw [← heval, hnil]
    rfl
  refine ⟨hne, fun d hd => ?_⟩
  have hcoeff :
      ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff
          (S.map Prod.fst) = (S.map Prod.snd).prod := by
    rw [← heval]
    exact coeff_magnusHom_evalSyllables_self d S hvalid.2 hd
  have hprod_ne : (S.map Prod.snd).prod ≠ 0 := by
    apply int_list_prod_ne_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact hvalid.1 p hp
  have hmag_ne : magnusHom d g ≠ 1 := by
    intro h1
    have hc1 :
        ((magnusHom d g : (TruncatedFreeAlg ℤ α d)ˣ) : TruncatedFreeAlg ℤ α d).coeff
            (S.map Prod.fst) = 0 := by
      rw [h1, Units.val_one, coeff_one]
      have hmap_ne : S.map Prod.fst ≠ [] := by simpa using hne
      simp [hmap_ne]
    exact hprod_ne (hcoeff.symm.trans hc1)
  exact ⟨hcoeff, hprod_ne, hmag_ne⟩

/-! #### Lower Central Series and Magnus's Residual Nilpotence Theorem -/

/-- The `n`-th term of the lower central series of `FreeGroup α` maps into the `(n + 1)`-th
Magnus congruence subgroup. -/
theorem magnusHom_lowerCentralSeries_mem (d n : ℕ) {g : FreeGroup α}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) :
    magnusHom d g ∈ magnusFiltration ℤ α d (n + 1) := by
  induction n generalizing g with
  | zero => exact magnusHom_mem_filtration_one d g
  | succ n ih =>
    have hle :
        (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries (n + 1) ≤
          (magnusFiltration ℤ α d (n + 2)).comap (magnusHom d) := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro h hh k _
      change magnusHom d ⁅h, k⁆ ∈ magnusFiltration ℤ α d (n + 2)
      rw [map_commutatorElement]
      exact commutator_magnusFiltration_le (n + 1) 1
        (Subgroup.commutator_mem_commutator (ih hh) (magnusHom_mem_filtration_one d k))
    exact hle hg

/-- For `d ≥ 1`, the `(d - 1)`-th term of the lower central series of `FreeGroup α` is contained
in `ker (magnusHom d)`. -/
theorem lowerCentralSeries_le_ker_magnusHom (n : ℕ) :
    (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n ≤ (magnusHom (α := α) (n + 1)).ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  have hmem := magnusHom_lowerCentralSeries_mem (n + 1) n hg
  have hzero : ((magnusHom (n + 1) g : (TruncatedFreeAlg ℤ α (n + 1))ˣ) :
      TruncatedFreeAlg ℤ α (n + 1)) - 1 = 0 :=
    HasOrderGe.eq_zero_of_ge hmem
  exact Units.ext (sub_eq_zero.mp hzero)

/-- **Magnus's Residual Nilpotence Theorem**: the intersection of the lower central series of any
free group `FreeGroup α` is trivial (`⨅ n, lowerCentralSeries ⊤ n = ⊥`). -/
theorem freeGroup_residually_nilpotent :
    (⨅ n : ℕ, (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨_, hdet⟩ := magnus_injective_on_words hne
  set r := (toSyllables (FreeGroup.toWord g)).length
  have hmag_ne : magnusHom (r + 1) g ≠ 1 := (hdet (r + 1) (Nat.lt_succ_self r)).2.2
  have hg_r : g ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries r :=
    Subgroup.mem_iInf.mp hg r
  have hker : g ∈ (magnusHom (α := α) (r + 1)).ker :=
    lowerCentralSeries_le_ker_magnusHom r hg_r
  exact hmag_ne hker

/-- Every lower-central-series quotient `G ⧸ lowerCentralSeries ⊤ n` is nilpotent. -/
theorem quotient_lowerCentralSeries_isNilpotent (G : Type*) [Group G] (n : ℕ) :
    Group.IsNilpotent (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries n)
  have htop : (⊤ : Subgroup G).map π = ⊤ :=
    Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)
  rw [← htop, ← Subgroup.map_lowerCentralSeries]
  rw [eq_bot_iff]
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hg

/-- Residual nilpotence in quotient form: every nontrivial element `g ≠ 1` of `FreeGroup α`
survives nontrivially in a finite-step nilpotent quotient
`FreeGroup α ⧸ lowerCentralSeries ⊤ n`. -/
theorem exists_nilpotent_quotient_ne_one {g : FreeGroup α} (hg : g ≠ 1) :
    ∃ n : ℕ,
      Group.IsNilpotent (FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) ∧
      (QuotientGroup.mk g :
        FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) ≠ 1 := by
  have hnot : g ∉ ⨅ n : ℕ, (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n := by
    rw [freeGroup_residually_nilpotent, Subgroup.mem_bot]
    exact hg
  rw [Subgroup.mem_iInf] at hnot
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  refine ⟨n, quotient_lowerCentralSeries_isNilpotent (FreeGroup α) n, ?_⟩
  intro h1
  exact hn ((QuotientGroup.eq_one_iff g).mp h1)

end MagnusExpansion

end ExoticS4.FoxMagnusCalculus
