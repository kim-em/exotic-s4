/-
All-orders smooth jet polynomial isomorphism `jetRingLocEquivMvPolynomial`, freeness/flatness,
domain transfer, and the infinite arc ring `ArcRing F` (Paper X Lemma 10.1, l.3852, l.6090).
-/
module

public import ExoticS4.Lib.Algebra.SmoothJetBundles
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# All-Orders Jet Polynomial Isomorphism and Infinite Arc Rings

Continuing `ExoticS4.Lib.Algebra.SmoothJetBundles` (Paper X Lemma 10.1, l.3852, l.6090): proves
`jetRingLocEquivMvPolynomial`, `jetRingLoc_free`, `jetRingLoc_flat`,
`isDomain_jetRingLoc_of_isDomain`, and defines the infinite arc ring `ArcRing F`.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

section SmoothJetBundles

variable {R : Type*} [CommRing R]

/-! #### 4.3 Paper X Lemma 10.1: Full `N`-th Jet Bundle Polynomial Isomorphism & Corollaries -/

/-- Index equivalence `Fin d ⊕ (Fin d × Fin N) ≃ Fin d × Fin (N + 1)` mapping `Sum.inl l` to
`(l, Fin.last N)` and `Sum.inr (l, k)` to `(l, k.castSucc)`. -/
def finProdSuccEquiv (d N : ℕ) : Fin d ⊕ (Fin d × Fin N) ≃ Fin d × Fin (N + 1) where
  toFun
    | Sum.inl l => (l, Fin.last N)
    | Sum.inr (l, k) => (l, k.castSucc)
  invFun lk :=
    if h : (lk.2 : ℕ) < N then Sum.inr (lk.1, ⟨lk.2, h⟩) else Sum.inl lk.1
  left_inv
    | Sum.inl l => by simp
    | Sum.inr (l, k) => by simp [k.isLt]
  right_inv lk := by
    by_cases h : (lk.2 : ℕ) < N
    · simp [h]
    · have hlast : lk.2 = Fin.last N := by
        ext
        simp only [Fin.val_last]
        omega
      dsimp only
      rw [dite_eq_right h]
      exact Prod.ext rfl hlast.symm

/-- Helper for `jetRingLocEquivMvPolynomial_succ_transition`. -/
private theorem rename_finProdSuccEquiv_sumAlgEquiv_symm_C {A : Type*} [CommRing A]
    (d N : ℕ) (p : MvPolynomial (Fin d × Fin N) A) :
    MvPolynomial.renameEquiv A (finProdSuccEquiv d N)
        ((MvPolynomial.sumAlgEquiv A (Fin d) (Fin d × Fin N)).symm (MvPolynomial.C p)) =
      MvPolynomial.rename (Prod.map id Fin.castSucc) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.sumAlgEquiv_symm_C_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.rename_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p lk hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    rw [MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.rename_X]
    rfl

/-- **Paper X Lemma 10.1 (`jetRingLocEquivMvPolynomial`)**:
over the smooth Jacobian minor locus `JetRingLoc F e 0`, the localized `N`-th jet ring
`JetRingLoc F e N` is canonically `JetRingLoc F e 0`-algebra isomorphic to the polynomial ring
`MvPolynomial (Fin d × Fin N) (JetRingLoc F e 0)` in `d * N` variables. -/
def jetRingLocEquivMvPolynomial {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    (N : ℕ) →
      JetRingLoc F e N ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × Fin N) (JetRingLoc F e 0)
  | 0 => (MvPolynomial.isEmptyAlgEquiv (JetRingLoc F e 0) (Fin d × Fin 0)).symm
  | N + 1 =>
    (jetRingLocSuccEquivMvPolynomial F e N).trans <|
      (MvPolynomial.mapAlgEquiv (Fin d) (jetRingLocEquivMvPolynomial F e N)).trans <|
        ((MvPolynomial.sumAlgEquiv (JetRingLoc F e 0) (Fin d) (Fin d × Fin N)).symm).trans <|
          MvPolynomial.renameEquiv (JetRingLoc F e 0) (finProdSuccEquiv d N)

/-- Compatibility of `jetRingLocEquivMvPolynomial` with the one-step transition `N → N + 1`:
it intertwines `jetTransitionLoc (Nat.le_succ N)` with
`MvPolynomial.rename (Prod.map id Fin.castSucc)`. -/
theorem jetRingLocEquivMvPolynomial_succ_transition {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    jetRingLocEquivMvPolynomial F e (N + 1) (jetTransitionLoc F e (Nat.le_succ N) x) =
      MvPolynomial.rename (Prod.map id Fin.castSucc) (jetRingLocEquivMvPolynomial F e N x) := by
  simp only [jetRingLocEquivMvPolynomial, AlgEquiv.trans_apply,
    jetRingLocSuccEquivMvPolynomial_transition, MvPolynomial.mapAlgEquiv_apply,
    MvPolynomial.map_C]
  exact rename_finProdSuccEquiv_sumAlgEquiv_symm_C d N (jetRingLocEquivMvPolynomial F e N x)

/-- Explicit image of every positive-order free jet variable under `jetRingLocEquivMvPolynomial`:
`jetLocVar F e N (e (Sum.inr l)) k.succ` maps to `MvPolynomial.X (l, k)`. -/
theorem jetRingLocEquivMvPolynomial_freeVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) (k : Fin N) :
    jetRingLocEquivMvPolynomial F e N (jetLocVar F e N (e (Sum.inr l)) k.succ) =
      MvPolynomial.X (l, k) := by
  induction N with
  | zero =>
    exact Fin.elim0 k
  | succ N ih =>
    by_cases hk : (k : ℕ) < N
    · let k' : Fin N := ⟨k.val, hk⟩
      have hsucc_eq : k.succ = Fin.castLE (Nat.succ_le_succ (Nat.le_succ N)) k'.succ := rfl
      rw [hsucc_eq, ← jetTransitionLoc_var F e (Nat.le_succ N),
        jetRingLocEquivMvPolynomial_succ_transition, ih k', MvPolynomial.rename_X]
      rfl
    · have hlast : k = Fin.last N := by
        ext
        simp only [Fin.val_last]
        omega
      subst hlast
      have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := rfl
      rw [hsucc_last]
      simp only [jetRingLocEquivMvPolynomial, AlgEquiv.trans_apply,
        jetRingLocSuccEquivMvPolynomial_freeVar, MvPolynomial.mapAlgEquiv_apply,
        MvPolynomial.map_X, MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X]
      rfl

theorem jetRingLocEquivMvPolynomial_symm_X {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) (k : Fin N) :
    (jetRingLocEquivMvPolynomial F e N).symm (MvPolynomial.X (l, k)) =
      jetLocVar F e N (e (Sum.inr l)) k.succ := by
  rw [← jetRingLocEquivMvPolynomial_freeVar F e N l k, AlgEquiv.symm_apply_apply]

/-- Full transition compatibility of `jetRingLocEquivMvPolynomial`: for all `M ≤ N`,
`jetTransitionLoc F e hMN` corresponds under `jetRingLocEquivMvPolynomial` to
`MvPolynomial.rename (Prod.map id (Fin.castLE hMN))`. -/
theorem jetRingLocEquivMvPolynomial_transition {m n d M N : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N)
    (x : JetRingLoc F e M) :
    jetRingLocEquivMvPolynomial F e N (jetTransitionLoc F e hMN x) =
      MvPolynomial.rename (Prod.map id (Fin.castLE hMN))
        (jetRingLocEquivMvPolynomial F e M x) := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := Nat.eq_zero_of_le_zero hMN
    rw [jetTransitionLoc_refl, AlgHom.id_apply]
    have hfun : (Prod.map (id : Fin d → Fin d) (Fin.castLE (le_refl 0))) = id := by
      ext ⟨l, k⟩
      · rfl
      · exact Fin.elim0 k
    rw [hfun]
    exact (AlgHom.congr_fun MvPolynomial.rename_id _).symm
  | succ N ih =>
    by_cases h : M = N + 1
    · subst h
      rw [jetTransitionLoc_refl, AlgHom.id_apply]
      have hfun : (Prod.map (id : Fin d → Fin d) (Fin.castLE (le_refl (N + 1)))) = id := by
        ext ⟨l, k⟩ <;> rfl
      rw [hfun]
      exact (AlgHom.congr_fun MvPolynomial.rename_id _).symm
    · have hMN' : M ≤ N := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hMN h)
      have hcomp : jetTransitionLoc F e hMN x =
          jetTransitionLoc F e (Nat.le_succ N) (jetTransitionLoc F e hMN' x) := by
        rw [← AlgHom.comp_apply, jetTransitionLoc_comp]
      rw [hcomp, jetRingLocEquivMvPolynomial_succ_transition, ih hMN',
        MvPolynomial.rename_rename]
      rfl

/-- **Paper X Lemma 10.1 (leading `m × m` minor specialization, `jetRingEquivMvPolynomial`)**:
when `m ≤ n`, over the localization away from the leading `m × m` Jacobian minor, the `N`-th jet
ring is canonically isomorphic to `MvPolynomial (Fin (n - m) × Fin N) (JetRingLoc F _ 0)`. -/
def jetRingEquivMvPolynomial {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hmn : m ≤ n) (N : ℕ) :
    JetRingLoc F (leadingSplit hmn) N ≃ₐ[JetRingLoc F (leadingSplit hmn) 0]
      MvPolynomial (Fin (n - m) × Fin N) (JetRingLoc F (leadingSplit hmn) 0) :=
  jetRingLocEquivMvPolynomial F (leadingSplit hmn) N

/-- **Freeness corollary (`jetRingLoc_free`)**: `JetRingLoc F e N` is a free module over
`JetRingLoc F e 0` for every `N : ℕ`. -/
theorem jetRingLoc_free {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Module.Free (JetRingLoc F e 0) (JetRingLoc F e N) :=
  Module.Free.of_equiv (jetRingLocEquivMvPolynomial F e N).symm.toLinearEquiv

/-- **Flatness corollary (`jetRingLoc_flat`)**: `JetRingLoc F e N` is a flat module over
`JetRingLoc F e 0` for every `N : ℕ`. -/
theorem jetRingLoc_flat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Module.Flat (JetRingLoc F e 0) (JetRingLoc F e N) := by
  have := jetRingLoc_free F e N
  exact Module.Flat.of_free

/-- **One-step freeness**: `JetRingLoc F e (N + 1)` is a free module over `JetRingLoc F e N`. -/
theorem jetRingLoc_succ_free {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    letI : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
    Module.Free (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := by
  let _ : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
  exact Module.Free.of_equiv (jetRingLocSuccEquivMvPolynomialOver F e N).symm.toLinearEquiv

/-- **Injectivity of all smooth jet transition maps (`jetTrunc_injective`)**:
for every `M ≤ N`, `jetTransitionLoc F e hMN : JetRingLoc F e M →ₐ[R] JetRingLoc F e N` is
injective. -/
theorem jetTrunc_injective {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    Function.Injective (jetTransitionLoc F e hMN) := by
  intro x y hxy
  have h1 := congrArg (jetRingLocEquivMvPolynomial F e N) hxy
  rw [jetRingLocEquivMvPolynomial_transition, jetRingLocEquivMvPolynomial_transition] at h1
  have hinj : Function.Injective (Prod.map (id : Fin d → Fin d) (Fin.castLE hMN)) :=
    Function.Injective.prodMap Function.injective_id (Fin.castLE_injective hMN)
  exact (jetRingLocEquivMvPolynomial F e M).injective (MvPolynomial.rename_injective _ hinj h1)

/-- **Domain transfer to all jet orders (`isDomain_jetRingLoc_of_isDomain`)**:
if the smooth base ring `JetRingLoc F e 0` is an integral domain, then `JetRingLoc F e N` is an
integral domain for ALL `N : ℕ`. -/
theorem isDomain_jetRingLoc_of_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRingLoc F e 0)] (N : ℕ) :
    IsDomain (JetRingLoc F e N) :=
  (jetRingLocEquivMvPolynomial F e N).toRingEquiv.isDomain_iff.2 inferInstance

/-- If the base coordinate ring `JetRing F 0` is an integral domain and `jetMinor₀ F e ≠ 0`,
then `JetRingLoc F e N` is an integral domain for ALL `N : ℕ`. -/
theorem isDomain_jetRingLoc_of_base_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRing F 0)] (hΔ : jetMinor₀ F e ≠ 0) (N : ℕ) :
    IsDomain (JetRingLoc F e N) := by
  have hΔ' : jetMinor F e 0 ≠ 0 := by
    simpa [jetMinor, jetTransition_refl] using hΔ
  have : IsDomain (JetRingLoc F e 0) :=
    IsLocalization.Away.isDomain (S := JetRingLoc F e 0) hΔ'
  exact isDomain_jetRingLoc_of_isDomain F e N

/-- **Reducedness transfer to all jet orders (`isReduced_jetRingLoc_of_isReduced`)**:
if `JetRingLoc F e 0` is reduced, then `JetRingLoc F e N` is reduced for ALL `N : ℕ`. -/
theorem isReduced_jetRingLoc_of_isReduced {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsReduced (JetRingLoc F e 0)] (N : ℕ) :
    IsReduced (JetRingLoc F e N) := by
  rw [isReduced_iff]
  intro x ⟨k, hk⟩
  have hmap : ((jetRingLocEquivMvPolynomial F e N) x) ^ k = 0 := by
    rw [← map_pow, hk, map_zero]
  have hzero : (jetRingLocEquivMvPolynomial F e N) x = 0 :=
    (isReduced_iff _).1 inferInstance _ ⟨k, hmap⟩
  exact (jetRingLocEquivMvPolynomial F e N).injective (by rwa [map_zero])

end SmoothJetBundles

/-! ### Section 5: Infinite Arc Rings `ArcRing F`, Smooth Localization, and Domain Transfer -/

section ArcRings

variable {R : Type*} [CommRing R]

/-- The infinite-order arc polynomial ring `R[X_{j, k} | j < n, k ∈ ℕ]`. -/
abbrev ArcPoly (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  MvPolynomial (Fin n × ℕ) R

/-- The universal formal power series substitution `j ↦ ∑_{k=0}^∞ X_{j,k} T^k`. -/
def arcSubst (R : Type*) [CommRing R] (n : ℕ) : Fin n → PowerSeries (ArcPoly R n) :=
  fun j => PowerSeries.mk fun k => MvPolynomial.X (j, k)

/-- The `k`-th arc equation `arcEq p k` of a polynomial `p : MvPolynomial (Fin n) R`, defined as
the coefficient of `T^k` in `p(arcSubst)`. -/
def arcEq {n : ℕ} (p : MvPolynomial (Fin n) R) (k : ℕ) : ArcPoly R n :=
  PowerSeries.coeff k (MvPolynomial.aeval (arcSubst R n) p)

/-- Canonical inclusion `JetPoly R n N →ₐ[R] ArcPoly R n` sending `X (j, k)` to `X (j, k.val)`. -/
def jetToArcPoly {n : ℕ} (N : ℕ) : JetPoly R n N →ₐ[R] ArcPoly R n :=
  MvPolynomial.rename fun jk => (jk.1, (jk.2 : ℕ))

@[simp]
theorem jetToArcPoly_X {n : ℕ} (N : ℕ) (j : Fin n) (k : Fin (N + 1)) :
    jetToArcPoly (R := R) N (MvPolynomial.X (j, k)) = MvPolynomial.X (j, (k : ℕ)) :=
  MvPolynomial.rename_X _ (j, k)

theorem jetToArcPoly_comp_embed {n M N : ℕ} (hMN : M ≤ N) :
    (jetToArcPoly (R := R) (n := n) N).comp (jetEmbedPoly hMN) = jetToArcPoly M := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, k⟩
  simp

/-- Helper: `PowerSeries.coeff k (aeval f p)` depends only on `PowerSeries.coeff r (f j)` for
`r ≤ k`. -/
theorem powerSeries_coeff_aeval_eq_of_coeff_le {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (k : ℕ) (f g : Fin n → PowerSeries S)
    (hfg : ∀ j, ∀ r ≤ k, PowerSeries.coeff r (f j) = PowerSeries.coeff r (g j)) :
    PowerSeries.coeff k (MvPolynomial.aeval f p) =
      PowerSeries.coeff k (MvPolynomial.aeval g p) := by
  let I : Ideal (PowerSeries S) := Ideal.span {(PowerSeries.X : PowerSeries S) ^ (k + 1)}
  have hmem : ∀ j, f j - g j ∈ I := by
    intro j
    rw [Ideal.mem_span_singleton]
    refine ⟨PowerSeries.mk fun r => PowerSeries.coeff (k + 1 + r) (f j - g j), ?_⟩
    exact powerSeries_eq_X_pow_mul_of_coeff_lt (k + 1) (f j - g j) fun r hr => by
      simp [map_sub, hfg j r (Nat.le_of_lt_succ hr)]
  have hsub := aeval_sub_mem_of_sub_mem I p hmem
  have hzero := powerSeries_coeff_eq_zero_of_mem_span_X_pow (Nat.lt_succ_self k) hsub
  rw [map_sub] at hzero
  exact sub_eq_zero.1 hzero

/-- Helper: applying a coefficient homomorphism `φ : A →ₐ[R] B` commutes with evaluating an
`R`-polynomial at `f : Fin n → PowerSeries A` and extracting the `k`-th coefficient. -/
theorem map_coeff_aeval_powerSeries {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (f : Fin n → PowerSeries A)
    (p : MvPolynomial (Fin n) R) (k : ℕ) :
    φ (PowerSeries.coeff k (MvPolynomial.aeval f p)) =
      PowerSeries.coeff k (MvPolynomial.aeval (fun j => PowerSeries.map φ.toRingHom (f j)) p) := by
  let ψ : PowerSeries A →ₐ[R] PowerSeries B :=
    { toRingHom := PowerSeries.map φ.toRingHom
      commutes' := fun r => by
        change PowerSeries.map φ.toRingHom (algebraMap R (PowerSeries A) r) =
          algebraMap R (PowerSeries B) r
        rw [IsScalarTower.algebraMap_apply R A (PowerSeries A),
          IsScalarTower.algebraMap_apply R B (PowerSeries B), PowerSeries.algebraMap_eq,
          PowerSeries.algebraMap_eq, PowerSeries.map_C]
        exact congrArg PowerSeries.C (φ.commutes r) }
  have hcomp := MvPolynomial.comp_aeval_apply f ψ p
  have hcoeff : ∀ q : PowerSeries A, φ (PowerSeries.coeff k q) = PowerSeries.coeff k (ψ q) :=
    fun q => (PowerSeries.coeff_map φ.toRingHom k q).symm
  rw [hcoeff, hcomp]
  rfl

/-- Helper: evaluating an `R`-polynomial at polynomials coerced to `PowerSeries` matches its
evaluation in `Polynomial`. -/
theorem powerSeries_coeff_aeval_coe_poly {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (f : Fin n → Polynomial S) (k : ℕ) :
    PowerSeries.coeff k (MvPolynomial.aeval (fun j => (f j : PowerSeries S)) p) =
      (MvPolynomial.aeval f p).coeff k := by
  let ι : Polynomial S →ₐ[R] PowerSeries S :=
    { toRingHom := Polynomial.coeToPowerSeries.ringHom
      commutes' := fun r => by
        change ((algebraMap R (Polynomial S) r : Polynomial S) : PowerSeries S) =
          algebraMap R (PowerSeries S) r
        rw [IsScalarTower.algebraMap_apply R S (Polynomial S),
          IsScalarTower.algebraMap_apply R S (PowerSeries S)]
        simp [Polynomial.coe_C, PowerSeries.algebraMap_eq] }
  have hcomp := MvPolynomial.comp_aeval_apply f ι p
  change PowerSeries.coeff k (MvPolynomial.aeval (fun j => ι (f j)) p) = _
  rw [← hcomp]
  exact Polynomial.coeff_coe (MvPolynomial.aeval f p) k

/-- `jetToArcPoly N` sends the `k`-th jet equation `jetEq p k` to the `k`-th arc equation
`arcEq p k.val`. -/
theorem jetToArcPoly_jetEq {n : ℕ} (N : ℕ) (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetToArcPoly (R := R) N (jetEq p k) = arcEq p (k : ℕ) := by
  unfold jetEq arcEq
  rw [map_coeff_aeval_poly, ← powerSeries_coeff_aeval_coe_poly]
  apply powerSeries_coeff_aeval_eq_of_coeff_le p (k : ℕ)
  intro j r hr
  have hrN : r < N + 1 := Nat.lt_of_le_of_lt hr k.isLt
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_jetSubst, dite_eq_left hrN,
    arcSubst, PowerSeries.coeff_mk]
  exact jetToArcPoly_X N j ⟨r, hrN⟩

/-- The infinite-order arc ideal of `F : Fin m → MvPolynomial (Fin n) R` in `ArcPoly R n`,
generated by all arc equations `arcEq (F i) k` for `i : Fin m` and `k : ℕ`. -/
def arcIdeal {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) : Ideal (ArcPoly R n) :=
  Ideal.span { p : ArcPoly R n | ∃ (i : Fin m) (k : ℕ), p = arcEq (F i) k }

/-- The infinite-order algebraic arc ring `ArcRing F := ArcPoly R n ⧸ arcIdeal F`. -/
abbrev ArcRing {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) : Type _ :=
  ArcPoly R n ⧸ arcIdeal F

/-- Canonical quotient `R`-algebra map `ArcPoly R n →ₐ[R] ArcRing F`. -/
def arcRingMk {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) : ArcPoly R n →ₐ[R] ArcRing F :=
  Ideal.Quotient.mkₐ R (arcIdeal F)

/-- The image of the arc variable `X_{j, k}` in `ArcRing F`. -/
def arcRingVar {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (j : Fin n) (k : ℕ) : ArcRing F :=
  arcRingMk F (MvPolynomial.X (j, k))

@[simp]
theorem arcRingMk_arcEq {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (i : Fin m) (k : ℕ) :
    arcRingMk F (arcEq (F i) k) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span ⟨i, k, rfl⟩)

/-- Universal lift of an `R`-algebra homomorphism out of `ArcRing F`. -/
def arcRingLift {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ArcPoly R n →ₐ[R] S)
    (hφ : ∀ i k, φ (arcEq (F i) k) = 0) : ArcRing F →ₐ[R] S :=
  Ideal.Quotient.liftₐ (arcIdeal F) φ fun p hp => by
    have hle : arcIdeal F ≤ RingHom.ker φ.toRingHom := by
      rw [arcIdeal, Ideal.span_le]
      rintro _ ⟨i, k, rfl⟩
      exact hφ i k
    exact hle hp

@[simp]
theorem arcRingLift_mk {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ArcPoly R n →ₐ[R] S)
    (hφ : ∀ i k, φ (arcEq (F i) k) = 0) (p : ArcPoly R n) :
    arcRingLift F φ hφ (arcRingMk F p) = φ p :=
  rfl

theorem arcRing_algHom_ext {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) {φ ψ : ArcRing F →ₐ[R] S}
    (h : ∀ j k, φ (arcRingVar F j k) = ψ (arcRingVar F j k)) :
    φ = ψ := by
  have hcomp : φ.comp (arcRingMk F) = ψ.comp (arcRingMk F) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    exact h j k
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hcomp p

/-- Canonical map `jetToArc F N : JetRing F N →ₐ[R] ArcRing F` from the `N`-th jet ring into
the infinite-order arc ring. -/
def jetToArc {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) :
    JetRing F N →ₐ[R] ArcRing F :=
  jetRingLift F N ((arcRingMk F).comp (jetToArcPoly N)) fun i k => by
    simp only [AlgHom.comp_apply, jetToArcPoly_jetEq, arcRingMk_arcEq]

@[simp]
theorem jetToArc_mk {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) (p : JetPoly R n N) :
    jetToArc F N (jetRingMk F N p) = arcRingMk F (jetToArcPoly N p) :=
  rfl

@[simp]
theorem jetToArc_var {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (j : Fin n) (k : Fin (N + 1)) :
    jetToArc F N (jetRingVar F N j k) = arcRingVar F j (k : ℕ) := by
  simp [jetRingVar, arcRingVar]

theorem jetToArc_comp_transition {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hMN : M ≤ N) :
    (jetToArc F N).comp (jetTransition F hMN) = jetToArc F M := by
  apply jetRing_algHom_ext
  intro j k
  simp

/-- Every element of `ArcPoly R n` lifts to `JetPoly R n N` for some finite jet order `N`. -/
theorem arcPoly_exists_jet_lift {n : ℕ} (p : ArcPoly R n) :
    ∃ (N : ℕ) (q : JetPoly R n N), jetToArcPoly N q = p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨0, MvPolynomial.C r, by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨N₁, q₁, rfl⟩ := h₁
    obtain ⟨N₂, q₂, rfl⟩ := h₂
    let N := max N₁ N₂
    refine ⟨N, jetEmbedPoly (le_max_left N₁ N₂) q₁ + jetEmbedPoly (le_max_right N₁ N₂) q₂, ?_⟩
    rw [map_add, ← AlgHom.comp_apply, jetToArcPoly_comp_embed, ← AlgHom.comp_apply,
      jetToArcPoly_comp_embed]
  | mul_X p jk hp =>
    obtain ⟨N₁, q₁, rfl⟩ := hp
    let N := max N₁ jk.2
    have hlt : jk.2 < N + 1 := Nat.lt_succ_of_le (le_max_right N₁ jk.2)
    refine ⟨N, jetEmbedPoly (le_max_left N₁ jk.2) q₁ * MvPolynomial.X (jk.1, ⟨jk.2, hlt⟩), ?_⟩
    rw [map_mul, ← AlgHom.comp_apply, jetToArcPoly_comp_embed, jetToArcPoly_X]

/-- Every element of `ArcRing F` lies in the image of `jetToArc F N` for some finite `N`. -/
theorem arcRing_exists_jet_lift {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (x : ArcRing F) :
    ∃ (N : ℕ) (y : JetRing F N), jetToArc F N y = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨N, q, rfl⟩ := arcPoly_exists_jet_lift p
  exact ⟨N, jetRingMk F N q, rfl⟩

/-- **Colimit universal property of `ArcRing F`**: any compatible family of `R`-algebra
homomorphisms `φ N : JetRing F N →ₐ[R] S` factors through `ArcRing F →ₐ[R] S`. -/
def arcRingColimitLift {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ∀ N : ℕ, JetRing F N →ₐ[R] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransition F hMN) = φ M) :
    ArcRing F →ₐ[R] S :=
  arcRingLift F
    (MvPolynomial.aeval fun jk : Fin n × ℕ => φ jk.2 (jetRingVar F jk.2 jk.1 (Fin.last jk.2)))
    fun i k => by
      let ψ : ArcPoly R n →ₐ[R] S :=
        MvPolynomial.aeval fun jk : Fin n × ℕ => φ jk.2 (jetRingVar F jk.2 jk.1 (Fin.last jk.2))
      have hcomp : ψ.comp (jetToArcPoly k) = (φ k).comp (jetRingMk F k) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨j, r⟩
        simp only [AlgHom.comp_apply, jetToArcPoly_X, ψ, MvPolynomial.aeval_X]
        have hle : (r : ℕ) ≤ k := Nat.le_of_lt_succ r.isLt
        have htr := AlgHom.congr_fun (hφ (r : ℕ) k hle) (jetRingVar F (r : ℕ) j (Fin.last (r : ℕ)))
        rw [AlgHom.comp_apply, jetTransition_var] at htr
        rw [← htr]
        congr 1
      have heq := AlgHom.congr_fun hcomp (jetEq (F i) (Fin.last k))
      simp only [AlgHom.comp_apply, jetToArcPoly_jetEq, Fin.val_last, jetRingMk_jetEq,
        map_zero] at heq
      exact heq

theorem arcRingColimitLift_comp {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ∀ N : ℕ, JetRing F N →ₐ[R] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransition F hMN) = φ M) (N : ℕ) :
    (arcRingColimitLift F φ hφ).comp (jetToArc F N) = φ N := by
  apply jetRing_algHom_ext
  intro j k
  simp only [AlgHom.comp_apply, jetToArc_var, arcRingVar, arcRingColimitLift, arcRingLift_mk,
    MvPolynomial.aeval_X]
  have hle : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have htr := AlgHom.congr_fun (hφ (k : ℕ) N hle) (jetRingVar F (k : ℕ) j (Fin.last (k : ℕ)))
  rw [AlgHom.comp_apply, jetTransition_var] at htr
  rw [← htr]
  congr 1

theorem arcRingColimitLift_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) {Φ₁ Φ₂ : ArcRing F →ₐ[R] S}
    (h : ∀ N : ℕ, Φ₁.comp (jetToArc F N) = Φ₂.comp (jetToArc F N)) :
    Φ₁ = Φ₂ := by
  apply arcRing_algHom_ext
  intro j k
  have hk := AlgHom.congr_fun (h k) (jetRingVar F k j (Fin.last k))
  simpa [jetToArc_var] using hk

/-- An `S[[T]]`-valued formal arc on `V(F)`. -/
abbrev ArcPoint {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (S : Type*) [CommRing S] [Algebra R S] : Type _ :=
  { a : Fin n → PowerSeries S // ∀ i : Fin m, MvPolynomial.aeval a (F i) = 0 }

/-- **Universal property of the infinite arc ring (`arcRingHomEquiv`)**:
`R`-algebra homomorphisms `ArcRing F →ₐ[R] S` correspond bijectively to `S[[T]]`-valued formal
arcs on `V(F)`. -/
def arcRingHomEquiv {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (S : Type*) [CommRing S] [Algebra R S] :
    (ArcRing F →ₐ[R] S) ≃ ArcPoint F S where
  toFun φ :=
    ⟨fun j => PowerSeries.mk fun k => φ (arcRingVar F j k),
      fun i => by
        ext k
        rw [map_zero]
        have hf : ∀ j,
            PowerSeries.map (φ.comp (arcRingMk F)).toRingHom (arcSubst R n j) =
              PowerSeries.mk fun r => φ (arcRingVar F j r) := by
          intro j
          ext r
          rw [PowerSeries.coeff_map, arcSubst, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
          rfl
        have hval := map_coeff_aeval_powerSeries (φ.comp (arcRingMk F)) (arcSubst R n) (F i) k
        simp_rw [hf] at hval
        rw [← hval, AlgHom.comp_apply]
        change φ (arcRingMk F (arcEq (F i) k)) = 0
        rw [arcRingMk_arcEq, map_zero]⟩
  invFun a :=
    arcRingLift F
      (MvPolynomial.aeval fun jk : Fin n × ℕ => PowerSeries.coeff jk.2 (a.val jk.1))
      fun i k => by
        let ψ : ArcPoly R n →ₐ[R] S :=
          MvPolynomial.aeval fun jk : Fin n × ℕ => PowerSeries.coeff jk.2 (a.val jk.1)
        change ψ (arcEq (F i) k) = 0
        unfold arcEq
        rw [map_coeff_aeval_powerSeries]
        have ha : ∀ j, PowerSeries.map ψ.toRingHom (arcSubst R n j) = a.val j := by
          intro j
          ext r
          rw [PowerSeries.coeff_map, arcSubst, PowerSeries.coeff_mk]
          simp [ψ]
        simp_rw [ha]
        rw [a.property i, map_zero]
  left_inv φ := by
    apply arcRing_algHom_ext
    intro j k
    simp [arcRingVar]
  right_inv a := by
    apply Subtype.ext
    ext j k
    simp [arcRingVar]


end ArcRings

end ExoticS4.SmoothJetBundleHensel
