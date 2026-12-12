/-
Algebraic jet rings `JetRing F N`, top-order linearity `jetEq_linear_top`, and the universal
`(S[T]/(T^{N+1}))`-point property `jetRingHomEquiv`.
-/
module

public import ExoticS4.Lib.Algebra.PowerSeriesHensel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Algebraic Jet Rings `JetRing F N`

Continuing `ExoticS4.Lib.Algebra.PowerSeriesHensel`: defines `JetPoly`, `jetEq`, proves
`jetEq_linear_top`, defines `JetRing F N`, `jetTransition`, `jetAugment`, and `jetRingHomEquiv`.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

/-! ### Section 3: Algebraic Jet Rings `JetRing F N`, `jetEq_linear_top`, and Universal Property -/

section JetRings

variable {R : Type*} [CommRing R]

/-- The `N`-th jet polynomial ring `R[X_{j, k} | j < n, 0 ≤ k ≤ N]`. -/
abbrev JetPoly (R : Type*) [CommRing R] (n N : ℕ) : Type _ :=
  MvPolynomial (Fin n × Fin (N + 1)) R

/-- The universal `N`-jet substitution `j ↦ ∑_{k=0}^N X_{j,k} T^k ∈ (JetPoly R n N)[T]`. -/
def jetSubst (R : Type*) [CommRing R] (n N : ℕ) : Fin n → Polynomial (JetPoly R n N) :=
  fun j => ∑ k : Fin (N + 1), Polynomial.C (MvPolynomial.X (j, k)) * Polynomial.X ^ (k : ℕ)

/-- Exact coefficient formula for `jetSubst`. -/
theorem coeff_jetSubst {n N : ℕ} (j : Fin n) (r : ℕ) :
    (jetSubst R n N j).coeff r =
      if hr : r < N + 1 then MvPolynomial.X (j, ⟨r, hr⟩) else 0 := by
  unfold jetSubst
  change (Polynomial.lcoeff (JetPoly R n N) r) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hr : r < N + 1
  · rw [dite_eq_left hr]
    have hsum :
        (∑ k : Fin (N + 1), if r = (k : ℕ) then (MvPolynomial.X (j, k) : JetPoly R n N) else 0) =
          ∑ k : Fin (N + 1),
            if k = ⟨r, hr⟩ then (MvPolynomial.X (j, k) : JetPoly R n N) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = ⟨r, hr⟩
      · subst hk
        simp
      · have hne : r ≠ (k : ℕ) := fun heq => hk (Fin.ext heq.symm)
        simp [hk, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · rw [dite_eq_right hr]
    apply Finset.sum_eq_zero
    intro k _
    have hne : r ≠ (k : ℕ) := fun heq => hr (heq ▸ k.isLt)
    simp [hne]

@[simp]
theorem coeff_jetSubst_fin {n N : ℕ} (j : Fin n) (k : Fin (N + 1)) :
    (jetSubst R n N j).coeff (k : ℕ) = MvPolynomial.X (j, k) := by
  rw [coeff_jetSubst, dite_eq_left k.isLt]

@[simp]
theorem coeff_zero_jetSubst {n N : ℕ} (j : Fin n) :
    (jetSubst R n N j).coeff 0 = MvPolynomial.X (j, 0) :=
  coeff_jetSubst_fin j 0

/-- The `k`-th jet equation `jetEq p k` of a polynomial `p : MvPolynomial (Fin n) R`,
defined as the coefficient of `T^k` in `p(jetSubst)`. -/
def jetEq {n N : ℕ} (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) : JetPoly R n N :=
  (MvPolynomial.aeval (jetSubst R n N) p).coeff (k : ℕ)

/-- Embedding `R[X_0, ..., X_{n-1}] →ₐ[R] JetPoly R n N` into the order-`0` variables `X_{j, 0}`. -/
def lowerEval {n N : ℕ} : MvPolynomial (Fin n) R →ₐ[R] JetPoly R n N :=
  MvPolynomial.rename fun j => (j, (0 : Fin (N + 1)))

@[simp]
theorem lowerEval_X {n N : ℕ} (j : Fin n) :
    lowerEval (R := R) (N := N) (MvPolynomial.X j) = MvPolynomial.X (j, 0) :=
  MvPolynomial.rename_X _ j

@[simp]
theorem jetEq_zero {n N : ℕ} (k : Fin (N + 1)) :
    jetEq (R := R) (n := n) (N := N) 0 k = 0 := by
  simp [jetEq]

theorem jetEq_add {n N : ℕ} (p q : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (p + q) k = jetEq p k + jetEq q k := by
  simp [jetEq]

theorem jetEq_neg {n N : ℕ} (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (-p) k = -jetEq p k := by
  simp [jetEq]

theorem jetEq_sub {n N : ℕ} (p q : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (p - q) k = jetEq p k - jetEq q k := by
  simp [jetEq]

theorem jetEq_smul {n N : ℕ} (r : R) (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (r • p) k = r • jetEq p k := by
  simp [jetEq]

@[simp]
theorem jetEq_X {n N : ℕ} (j : Fin n) (k : Fin (N + 1)) :
    jetEq (R := R) (n := n) (N := N) (MvPolynomial.X j) k = MvPolynomial.X (j, k) := by
  simp [jetEq]

theorem jetEq_C {n N : ℕ} (r : R) (k : Fin (N + 1)) :
    jetEq (R := R) (n := n) (N := N) (MvPolynomial.C r) k =
      if (k : ℕ) = 0 then MvPolynomial.C r else 0 := by
  simp only [jetEq, MvPolynomial.aeval_C]
  rw [IsScalarTower.algebraMap_apply R (JetPoly R n N) (Polynomial (JetPoly R n N))]
  simp [Polynomial.coeff_C]

/-- Order-`0` jet equation `jetEq p 0` coincides with `lowerEval p`. -/
theorem jetEq_zero_order {n N : ℕ} (p : MvPolynomial (Fin n) R) :
    jetEq (R := R) (n := n) (N := N) p 0 = lowerEval p := by
  rw [jetEq, Fin.val_zero, poly_coeff_zero_aeval]
  simp only [coeff_zero_jetSubst]
  induction p using MvPolynomial.induction_on with
  | C r => simp [lowerEval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp, lowerEval]

/-- Auxiliary lemma: `(aeval f p).coeff k` depends only on `(f j).coeff r` for `r ≤ k`. -/
theorem poly_coeff_aeval_eq_of_coeff_le {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (k : ℕ) (f g : Fin n → Polynomial S)
    (hfg : ∀ j, ∀ r ≤ k, (f j).coeff r = (g j).coeff r) :
    (MvPolynomial.aeval f p).coeff k = (MvPolynomial.aeval g p).coeff k := by
  let I : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ (k + 1)}
  have hmem : ∀ j, f j - g j ∈ I := fun j =>
    poly_mem_span_X_pow_of_coeff_lt (k + 1) (f j - g j) fun r hr => by
      simp [hfg j r (Nat.le_of_lt_succ hr)]
  have hsub := aeval_sub_mem_of_sub_mem I p hmem
  have hzero := poly_coeff_eq_zero_of_mem_span_X_pow (Nat.lt_succ_self k) hsub
  rw [Polynomial.coeff_sub] at hzero
  exact sub_eq_zero.1 hzero

/-- Canonical inclusion of jet polynomial rings `JetPoly R n M →ₐ[R] JetPoly R n N` for `M ≤ N`,
sending `X (j, k)` to `X (j, Fin.castLE _ k)`. -/
def jetEmbedPoly {n M N : ℕ} (hMN : M ≤ N) : JetPoly R n M →ₐ[R] JetPoly R n N :=
  MvPolynomial.rename fun jk => (jk.1, Fin.castLE (Nat.succ_le_succ hMN) jk.2)

@[simp]
theorem jetEmbedPoly_X {n M N : ℕ} (hMN : M ≤ N) (j : Fin n) (k : Fin (M + 1)) :
    jetEmbedPoly (R := R) hMN (MvPolynomial.X (j, k)) =
      MvPolynomial.X (j, Fin.castLE (Nat.succ_le_succ hMN) k) :=
  MvPolynomial.rename_X _ (j, k)

theorem jetEmbedPoly_refl {n N : ℕ} :
    jetEmbedPoly (R := R) (n := n) (le_refl N) = AlgHom.id R (JetPoly R n N) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, k⟩
  simp

theorem jetEmbedPoly_comp {n L M N : ℕ} (hLM : L ≤ M) (hMN : M ≤ N) :
    (jetEmbedPoly (R := R) (n := n) hMN).comp (jetEmbedPoly hLM) =
      jetEmbedPoly (le_trans hLM hMN) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, k⟩
  simp

/-- Helper: applying a coefficient homomorphism `φ : A →ₐ[R] B` commutes with polynomial
evaluation and taking the `k`-th coefficient. -/
theorem map_coeff_aeval_poly {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (f : Fin n → Polynomial A)
    (p : MvPolynomial (Fin n) R) (k : ℕ) :
    φ ((MvPolynomial.aeval f p).coeff k) =
      (MvPolynomial.aeval (fun j => (f j).map φ.toRingHom) p).coeff k := by
  let ψ : Polynomial A →ₐ[R] Polynomial B := Polynomial.mapAlgHom φ
  have hcomp := MvPolynomial.comp_aeval_apply f ψ p
  have hcoeff : ∀ q : Polynomial A, φ (q.coeff k) = (ψ q).coeff k := fun q => by
    simp [ψ, Polynomial.coeff_map]
  rw [hcoeff, hcomp]
  rfl

/-- `jetEmbedPoly` sends `jetEq p k` at level `M` to `jetEq p (castLE k)` at level `N`. -/
theorem jetEmbedPoly_jetEq {n M N : ℕ} (hMN : M ≤ N) (p : MvPolynomial (Fin n) R)
    (k : Fin (M + 1)) :
    jetEmbedPoly hMN (jetEq p k) = jetEq p (Fin.castLE (Nat.succ_le_succ hMN) k) := by
  unfold jetEq
  rw [map_coeff_aeval_poly]
  apply poly_coeff_aeval_eq_of_coeff_le p (k : ℕ)
  intro j r hr
  have hrM : r < M + 1 := Nat.lt_of_le_of_lt hr k.isLt
  have hrN : r < N + 1 := Nat.lt_of_lt_of_le hrM (Nat.succ_le_succ hMN)
  rw [Polynomial.coeff_map, coeff_jetSubst, dite_eq_left hrM, coeff_jetSubst, dite_eq_left hrN]
  exact jetEmbedPoly_X hMN j ⟨r, hrM⟩

/-! #### 3.1 Fundamental Top-Order Linearity Theorem (`jetEq_linear_top`) -/

/-- Truncated universal jet substitution retaining only variables of order strictly less than
`k`. -/
def jetLowerSubst (R : Type*) [CommRing R] (n N k : ℕ) : Fin n → Polynomial (JetPoly R n N) :=
  fun j =>
    ∑ r : Fin (N + 1),
      if (r : ℕ) < k then Polynomial.C (MvPolynomial.X (j, r)) * Polynomial.X ^ (r : ℕ) else 0

theorem coeff_jetLowerSubst {n N k : ℕ} (j : Fin n) (m : ℕ) :
    (jetLowerSubst R n N k j).coeff m =
      if hm : m < N + 1 then if m < k then MvPolynomial.X (j, ⟨m, hm⟩) else 0 else 0 := by
  unfold jetLowerSubst
  change (Polynomial.lcoeff (JetPoly R n N) m) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hm : m < N + 1
  · rw [dite_eq_left hm]
    have hsum :
        (∑ r : Fin (N + 1),
            (if (r : ℕ) < k then
              Polynomial.C (MvPolynomial.X (j, r)) * Polynomial.X ^ (r : ℕ)
            else (0 : Polynomial (JetPoly R n N))).coeff m) =
          ∑ r : Fin (N + 1),
            if r = ⟨m, hm⟩ then (if m < k then MvPolynomial.X (j, r) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrm : r = ⟨m, hm⟩
      · subst hrm
        by_cases hmk : m < k <;> simp [hmk]
      · have hne : m ≠ (r : ℕ) := fun heq => hrm (Fin.ext heq.symm)
        by_cases hrk : (r : ℕ) < k <;> simp [hrm, hrk, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · rw [dite_eq_right hm]
    apply Finset.sum_eq_zero
    intro r _
    have hne : m ≠ (r : ℕ) := fun heq => hm (heq ▸ r.isLt)
    by_cases hrk : (r : ℕ) < k <;> simp [hrk, hne]

/-- The lower-order (nonlinear) part of the `k`-th jet equation `jetEq p k`, depending only on
variables `X_{j, r}` with `r < k`. -/
def jetLowerTerm {n N : ℕ} (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) : JetPoly R n N :=
  (MvPolynomial.aeval (jetLowerSubst R n N (k : ℕ)) p).coeff (k : ℕ)

/-- **Fundamental Top-Order Linearity Theorem (`jetEq_linear_top`)**: for every `k ≥ 1`,
`jetEq p k = ∑ j, lowerEval (pderiv j p) * X (j, k) + jetLowerTerm p k`,
where `jetLowerTerm p k` involves only variables of order `< k`. -/
theorem jetEq_linear_top {n N : ℕ} (p : MvPolynomial (Fin n) R)
    (k : Fin (N + 1)) (hk : 0 < (k : ℕ)) :
    jetEq p k =
      (∑ j : Fin n, lowerEval (MvPolynomial.pderiv j p) * MvPolynomial.X (j, k)) +
        jetLowerTerm p k := by
  have hfg : ∀ j, ∀ r < (k : ℕ),
      (jetSubst R n N j).coeff r = (jetLowerSubst R n N (k : ℕ) j).coeff r := by
    intro j r hr
    have hrN : r < N + 1 := Nat.lt_trans hr k.isLt
    rw [coeff_jetSubst, dite_eq_left hrN, coeff_jetLowerSubst, dite_eq_left hrN, ite_eq_left hr]
  have htaylor := poly_coeff_aeval_add_X_pow p hk (jetSubst R n N) (jetLowerSubst R n N (k : ℕ)) hfg
  have hlow0 : (fun l => (jetLowerSubst R n N (k : ℕ) l).coeff 0) =
      fun l => (MvPolynomial.X (l, (0 : Fin (N + 1))) : JetPoly R n N) := by
    ext l
    rw [coeff_jetLowerSubst, dite_eq_left (Nat.succ_pos N), ite_eq_left hk]
    rfl
  have hdiff : ∀ j,
      (jetSubst R n N j).coeff (k : ℕ) - (jetLowerSubst R n N (k : ℕ) j).coeff (k : ℕ) =
        MvPolynomial.X (j, k) := by
    intro j
    rw [coeff_jetSubst_fin, coeff_jetLowerSubst, dite_eq_left k.isLt, ite_eq_right (lt_irrefl _),
      sub_zero]
  have hlowEval : ∀ q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun l => (MvPolynomial.X (l, (0 : Fin (N + 1))) : JetPoly R n N)) q =
        lowerEval q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [lowerEval]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ j h₁ => simp [map_mul, h₁, lowerEval]
  unfold jetEq jetLowerTerm
  rw [htaylor, hlow0]
  simp_rw [hdiff, hlowEval]
  rw [add_comm]

/-- `jetLowerTerm p k` lies in the `R`-subalgebra of `JetPoly R n N` generated by variables of
order strictly less than `k`. -/
theorem jetLowerTerm_mem_lowerSubalgebra {n N : ℕ} (p : MvPolynomial (Fin n) R)
    (k : Fin (N + 1)) :
    jetLowerTerm p k ∈
      Algebra.adjoin R
        { x : JetPoly R n N | ∃ (j : Fin n) (r : Fin (N + 1)), (r : ℕ) < (k : ℕ) ∧
            x = MvPolynomial.X (j, r) } := by
  set A : Subalgebra R (JetPoly R n N) :=
    Algebra.adjoin R
      { x : JetPoly R n N | ∃ (j : Fin n) (r : Fin (N + 1)), (r : ℕ) < (k : ℕ) ∧
          x = MvPolynomial.X (j, r) }
  let g : Fin n → Polynomial A := fun j =>
    ∑ r : Fin (N + 1),
      if hr : (r : ℕ) < (k : ℕ) then
        Polynomial.C ⟨MvPolynomial.X (j, r), Algebra.subset_adjoin ⟨j, r, hr, rfl⟩⟩ *
          Polynomial.X ^ (r : ℕ)
      else 0
  have hmap : ∀ j, (g j).map A.val.toRingHom = jetLowerSubst R n N (k : ℕ) j := by
    intro j
    dsimp only [g, jetLowerSubst]
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : (r : ℕ) < (k : ℕ)
    · rw [dite_eq_left hr, ite_eq_left hr]
      simp
    · rw [dite_eq_right hr, ite_eq_right hr]
      simp
  have hval := map_coeff_aeval_poly A.val g p (k : ℕ)
  simp_rw [hmap] at hval
  change ((MvPolynomial.aeval (jetLowerSubst R n N (k : ℕ)) p).coeff (k : ℕ)) ∈ A
  rw [← hval]
  exact ((MvPolynomial.aeval g p).coeff (k : ℕ)).property

/-- Lower-order term at order `N + 1` computed directly inside the level-`N` polynomial ring
`JetPoly R n N`. -/
def jetLowerTermPrev {n : ℕ} (p : MvPolynomial (Fin n) R) (N : ℕ) : JetPoly R n N :=
  (MvPolynomial.aeval (jetSubst R n N) p).coeff (N + 1)

/-- **Top-order linearity at `Fin.last (N + 1)`**: inside `JetPoly R n (N + 1)`, the top jet
equation `jetEq p (Fin.last (N + 1))` equals
`∑ j, lowerEval (pderiv j p) * X (j, last) + jetEmbedPoly (le_succ N) (jetLowerTermPrev p N)`. -/
theorem jetEq_linear_top_last {n : ℕ} (p : MvPolynomial (Fin n) R) (N : ℕ) :
    jetEq (R := R) (n := n) (N := N + 1) p (Fin.last (N + 1)) =
      (∑ j : Fin n,
          lowerEval (MvPolynomial.pderiv j p) * MvPolynomial.X (j, Fin.last (N + 1))) +
        jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev p N) := by
  have htop := jetEq_linear_top (N := N + 1) p (Fin.last (N + 1)) (Nat.succ_pos N)
  rw [htop]
  congr 1
  unfold jetLowerTerm jetLowerTermPrev
  rw [map_coeff_aeval_poly]
  apply poly_coeff_aeval_eq_of_coeff_le p (N + 1)
  intro j r hr
  rw [Polynomial.coeff_map, coeff_jetLowerSubst, coeff_jetSubst]
  have hrN2 : r < N + 2 := Nat.lt_succ_of_le hr
  rw [dite_eq_left hrN2, Fin.val_last]
  by_cases hrN1 : r < N + 1
  · rw [ite_eq_left hrN1, dite_eq_left hrN1]
    exact (jetEmbedPoly_X (Nat.le_succ N) j ⟨r, hrN1⟩).symm
  · rw [ite_eq_right hrN1, dite_eq_right hrN1, map_zero]

/-! #### 3.2 Algebraic Jet Rings `JetRing F N`, Transitions, Augmentation, and Universal Property -/

/-- The `N`-th jet ideal of `F : Fin m → MvPolynomial (Fin n) R` in `JetPoly R n N`, generated by
all jet equations `jetEq (F i) k` for `i : Fin m` and `k : Fin (N + 1)`. -/
def jetIdeal {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) : Ideal (JetPoly R n N) :=
  Ideal.span { p : JetPoly R n N | ∃ (i : Fin m) (k : Fin (N + 1)), p = jetEq (F i) k }

/-- The `N`-th algebraic jet ring `JetRing F N := JetPoly R n N ⧸ jetIdeal F N`. -/
abbrev JetRing {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) : Type _ :=
  JetPoly R n N ⧸ jetIdeal F N

/-- Canonical quotient `R`-algebra homomorphism `JetPoly R n N →ₐ[R] JetRing F N`. -/
def jetRingMk {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) :
    JetPoly R n N →ₐ[R] JetRing F N :=
  Ideal.Quotient.mkₐ R (jetIdeal F N)

/-- The image of the jet variable `X_{j, k}` in `JetRing F N`. -/
def jetRingVar {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (j : Fin n) (k : Fin (N + 1)) : JetRing F N :=
  jetRingMk F N (MvPolynomial.X (j, k))

theorem jetEq_mem_jetIdeal {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (i : Fin m) (k : Fin (N + 1)) :
    jetEq (F i) k ∈ jetIdeal F N :=
  Ideal.subset_span ⟨i, k, rfl⟩

@[simp]
theorem jetRingMk_jetEq {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (i : Fin m) (k : Fin (N + 1)) :
    jetRingMk F N (jetEq (F i) k) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 (jetEq_mem_jetIdeal F N i k)

theorem jetRingMk_surjective {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) :
    Function.Surjective (jetRingMk F N) :=
  Ideal.Quotient.mk_surjective

/-- Universal lift of an `R`-algebra homomorphism out of `JetRing F N`. -/
def jetRingLift {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) (φ : JetPoly R n N →ₐ[R] S)
    (hφ : ∀ i k, φ (jetEq (F i) k) = 0) : JetRing F N →ₐ[R] S :=
  Ideal.Quotient.liftₐ (jetIdeal F N) φ fun p hp => by
    have hle : jetIdeal F N ≤ RingHom.ker φ.toRingHom := by
      rw [jetIdeal, Ideal.span_le]
      rintro _ ⟨i, k, rfl⟩
      exact hφ i k
    exact hle hp

@[simp]
theorem jetRingLift_mk {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) (φ : JetPoly R n N →ₐ[R] S)
    (hφ : ∀ i k, φ (jetEq (F i) k) = 0) (p : JetPoly R n N) :
    jetRingLift F N φ hφ (jetRingMk F N p) = φ p :=
  rfl

theorem jetRing_algHom_ext {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) {φ ψ : JetRing F N →ₐ[R] S}
    (h : ∀ j k, φ (jetRingVar F N j k) = ψ (jetRingVar F N j k)) :
    φ = ψ := by
  have hcomp : φ.comp (jetRingMk F N) = ψ.comp (jetRingMk F N) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    exact h j k
  ext x
  obtain ⟨p, rfl⟩ := jetRingMk_surjective F N x
  exact AlgHom.congr_fun hcomp p

/-- Canonical transition homomorphism `JetRing F M →ₐ[R] JetRing F N` for `M ≤ N` (pullback of
geometric jet truncation `J_N(V) → J_M(V)`). -/
def jetTransition {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N) :
    JetRing F M →ₐ[R] JetRing F N :=
  jetRingLift F M ((jetRingMk F N).comp (jetEmbedPoly hMN)) fun i k => by
    simp only [AlgHom.comp_apply, jetEmbedPoly_jetEq, jetRingMk_jetEq]

@[simp]
theorem jetTransition_mk {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N)
    (p : JetPoly R n M) :
    jetTransition F hMN (jetRingMk F M p) = jetRingMk F N (jetEmbedPoly hMN p) :=
  rfl

@[simp]
theorem jetTransition_var {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N)
    (j : Fin n) (k : Fin (M + 1)) :
    jetTransition F hMN (jetRingVar F M j k) =
      jetRingVar F N j (Fin.castLE (Nat.succ_le_succ hMN) k) := by
  simp [jetRingVar]

theorem jetTransition_refl {m n N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    jetTransition F (le_refl N) = AlgHom.id R (JetRing F N) := by
  apply jetRing_algHom_ext
  intro j k
  simp

theorem jetTransition_comp {m n L M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    (jetTransition F hMN).comp (jetTransition F hLM) = jetTransition F (le_trans hLM hMN) := by
  apply jetRing_algHom_ext
  intro j k
  simp

/-- Constant-arc augmentation `JetRing F N →ₐ[R] JetRing F 0` sending all higher-order jet
variables `X_{j, k}` (`k ≥ 1`) to `0` and `X_{j, 0}` to `X_{j, 0}`. -/
def jetAugment {m n N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    JetRing F N →ₐ[R] JetRing F 0 :=
  jetRingLift F N
    (MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
      if (jk.2 : ℕ) = 0 then jetRingVar F 0 jk.1 0 else 0)
    fun i k => by
      let ψ : JetPoly R n N →ₐ[R] JetRing F 0 :=
        MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
          if (jk.2 : ℕ) = 0 then jetRingVar F 0 jk.1 0 else 0
      change ψ (jetEq (F i) k) = 0
      unfold jetEq
      rw [map_coeff_aeval_poly]
      have hconst : ∀ j : Fin n,
          (jetSubst R n N j).map ψ.toRingHom = Polynomial.C (jetRingVar F 0 j 0) := by
        intro j
        ext r
        rw [Polynomial.coeff_map, coeff_jetSubst, Polynomial.coeff_C]
        by_cases hr0 : r = 0
        · subst hr0
          rw [dite_eq_left (Nat.succ_pos N), ite_eq_left rfl]
          simp [ψ]
        · rw [ite_eq_right hr0]
          by_cases hrN : r < N + 1
          · rw [dite_eq_left hrN]
            simp [ψ, hr0]
          · rw [dite_eq_right hrN, map_zero]
      simp_rw [hconst]
      have haevalC :
          MvPolynomial.aeval (fun j : Fin n => Polynomial.C (jetRingVar F 0 j 0)) (F i) =
            Polynomial.C (MvPolynomial.aeval (fun j : Fin n => jetRingVar F 0 j 0) (F i)) := by
        exact (MvPolynomial.comp_aeval_apply (fun j : Fin n => jetRingVar F 0 j 0)
          (Polynomial.CAlgHom (R := R) (A := JetRing F 0)) (F i)).symm
      rw [haevalC, Polynomial.coeff_C]
      by_cases hk0 : (k : ℕ) = 0
      · rw [ite_eq_left hk0]
        have h0 : MvPolynomial.aeval (fun j : Fin n => jetRingVar F 0 j 0) (F i) =
            jetRingMk F 0 (jetEq (F i) 0) := by
          rw [jetEq_zero_order]
          exact (MvPolynomial.comp_aeval_apply (fun j => (MvPolynomial.X (j, 0) : JetPoly R n 0))
            (jetRingMk F 0) (F i)).symm.trans (by
            congr 1
            induction (F i) using MvPolynomial.induction_on with
            | C r => simp [lowerEval]
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p j hp => simp [map_mul, hp, lowerEval])
        rw [h0, jetRingMk_jetEq]
      · rw [ite_eq_right hk0]

theorem jetAugment_comp_transition {m n N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    (jetAugment (N := N) F).comp (jetTransition F (Nat.zero_le N)) =
      AlgHom.id R (JetRing F 0) := by
  apply jetRing_algHom_ext
  intro j k
  obtain rfl : k = 0 := Fin.eq_zero k
  simp [jetAugment, jetRingVar]

/-- The `0`-th jet ring `JetRing F 0` is canonically `R`-algebra isomorphic to the coordinate ring
`MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F)`. -/
def jetRingZeroEquiv {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    JetRing F 0 ≃ₐ[R] MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) :=
  let toCoord : JetRing F 0 →ₐ[R] MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) :=
    jetRingLift F 0
      ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range F))).comp (MvPolynomial.rename Prod.fst))
      fun i k => by
        obtain rfl : k = 0 := Fin.eq_zero k
        rw [AlgHom.comp_apply, jetEq_zero_order]
        have hren : MvPolynomial.rename Prod.fst (lowerEval (R := R) (N := 0) (F i)) = F i := by
          change MvPolynomial.rename Prod.fst
            (MvPolynomial.rename (fun j => (j, (0 : Fin 1))) (F i)) = F i
          rw [MvPolynomial.rename_rename]
          exact AlgHom.congr_fun MvPolynomial.rename_id (F i)
        rw [hren]
        exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span ⟨i, rfl⟩)
  let fromCoord : MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) →ₐ[R] JetRing F 0 :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range F))
      ((jetRingMk F 0).comp (lowerEval (R := R) (N := 0))) fun p hp => by
        have hle : Ideal.span (Set.range F) ≤
            RingHom.ker ((jetRingMk F 0).comp (lowerEval (R := R) (N := 0))).toRingHom := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          change jetRingMk F 0 (lowerEval (F i)) = 0
          rw [← jetEq_zero_order]
          exact jetRingMk_jetEq F 0 i 0
        exact hle hp
  AlgEquiv.ofAlgHom toCoord fromCoord
    (by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change toCoord (fromCoord (Ideal.Quotient.mk (Ideal.span (Set.range F)) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range F)) p
      have hf : fromCoord (Ideal.Quotient.mk (Ideal.span (Set.range F)) p) =
          jetRingMk F 0 (lowerEval p) := rfl
      rw [hf]
      have ht : toCoord (jetRingMk F 0 (lowerEval p)) =
          Ideal.Quotient.mk (Ideal.span (Set.range F))
            (MvPolynomial.rename Prod.fst (lowerEval p)) := rfl
      rw [ht]
      congr 1
      change MvPolynomial.rename Prod.fst (MvPolynomial.rename (fun j => (j, (0 : Fin 1))) p) = p
      rw [MvPolynomial.rename_rename]
      exact AlgHom.congr_fun MvPolynomial.rename_id p)
    (by
      apply jetRing_algHom_ext
      intro j k
      obtain rfl : k = 0 := Fin.eq_zero k
      change fromCoord (toCoord (jetRingVar F 0 j 0)) = jetRingVar F 0 j 0
      have ht : toCoord (jetRingVar F 0 j 0) =
          Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X j) := by
        change Ideal.Quotient.mk (Ideal.span (Set.range F))
          (MvPolynomial.rename Prod.fst (MvPolynomial.X (j, (0 : Fin 1)))) = _
        rw [MvPolynomial.rename_X]
      rw [ht]
      change jetRingMk F 0 (lowerEval (MvPolynomial.X j)) = jetRingVar F 0 j 0
      rw [lowerEval_X]
      rfl)

/-! #### 3.3 Truncated Polynomial Rings `TruncPoly S N` and Universal Property `jetRingHomEquiv` -/

/-- The truncated polynomial ring `S[T] / (T^{N+1})`. -/
abbrev TruncPoly (S : Type*) [CommRing S] (N : ℕ) : Type _ :=
  Polynomial S ⧸ Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)}

/-- Canonical quotient `R`-algebra map `Polynomial S →ₐ[R] TruncPoly S N`. -/
def truncPolyMk {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) :
    Polynomial S →ₐ[R] TruncPoly S N :=
  Ideal.Quotient.mkₐ R (Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)})

/-- Coefficient extraction `TruncPoly S N →ₗ[R] S` at order `k : Fin (N + 1)`, well-defined since
multiples of `T^{N+1}` have zero coefficients in degrees `≤ N`. -/
def truncPolyCoeff {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) (k : Fin (N + 1)) :
    TruncPoly S N →ₗ[R] S :=
  Submodule.liftQ (Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)} |>.restrictScalars R)
    ((Polynomial.lcoeff S (k : ℕ)).restrictScalars R)
    fun _ hf => poly_coeff_eq_zero_of_mem_span_X_pow k.isLt hf

@[simp]
theorem truncPolyCoeff_mk {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) (k : Fin (N + 1))
    (f : Polynomial S) :
    truncPolyCoeff (R := R) N k (truncPolyMk (R := R) N f) = f.coeff (k : ℕ) :=
  rfl

/-- Extensionality in `TruncPoly S N`: two truncated polynomials are equal iff all their
coefficients of order `0 ≤ k ≤ N` agree. -/
theorem truncPoly_ext {S : Type*} [CommRing S] [Algebra R S] {N : ℕ}
    {x y : TruncPoly S N} (h : ∀ k : Fin (N + 1), truncPolyCoeff (R := R) N k x =
      truncPolyCoeff (R := R) N k y) :
    x = y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.2
  apply poly_mem_span_X_pow_of_coeff_lt (N + 1)
  intro r hr
  rw [Polynomial.coeff_sub]
  exact sub_eq_zero.2 (h ⟨r, hr⟩)

/-- Helper: extracting the `k`-th coefficient of a finite polynomial `∑ r, C (c r) * X ^ r`. -/
theorem coeff_sum_C_mul_X_pow {S : Type*} [CommRing S] {N : ℕ} (c : Fin (N + 1) → S)
    (k : Fin (N + 1)) :
    (∑ r : Fin (N + 1), Polynomial.C (c r) * Polynomial.X ^ (r : ℕ)).coeff (k : ℕ) = c k := by
  change (Polynomial.lcoeff S (k : ℕ)) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  have hsum :
      (∑ r : Fin (N + 1), if (k : ℕ) = (r : ℕ) then c r else 0) =
        ∑ r : Fin (N + 1), if r = k then c r else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : r = k
    · subst h; simp
    · have hne : (k : ℕ) ≠ (r : ℕ) := fun heq => h (Fin.ext heq.symm)
      simp [h, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Canonical `R`-linear isomorphism `TruncPoly S N ≃ₗ[R] (Fin (N + 1) → S)`. -/
def truncPolyEquivPi {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) :
    TruncPoly S N ≃ₗ[R] (Fin (N + 1) → S) where
  toFun x k := truncPolyCoeff (R := R) N k x
  invFun c :=
    truncPolyMk (R := R) N
      (∑ k : Fin (N + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp
  left_inv x := by
    apply truncPoly_ext (R := R)
    intro k
    rw [truncPolyCoeff_mk, coeff_sum_C_mul_X_pow]
  right_inv c := by
    ext k
    dsimp only
    rw [truncPolyCoeff_mk, coeff_sum_C_mul_X_pow]

/-- Truncation `R`-algebra homomorphism `TruncPoly S N →ₐ[R] TruncPoly S M` for `M ≤ N`. -/
def truncPolyTrunc {S : Type*} [CommRing S] [Algebra R S] {M N : ℕ} (hMN : M ≤ N) :
    TruncPoly S N →ₐ[R] TruncPoly S M :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)})
    (truncPolyMk (R := R) M)
    fun f hf => by
      have hle : Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)} ≤
          Ideal.span {(Polynomial.X : Polynomial S) ^ (M + 1)} := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow Polynomial.X (Nat.succ_le_succ hMN)
      exact (Ideal.Quotient.eq_zero_iff_mem).2 (hle hf)

@[simp]
theorem truncPolyCoeff_truncPolyTrunc {S : Type*} [CommRing S] [Algebra R S] {M N : ℕ}
    (hMN : M ≤ N) (x : TruncPoly S N) (k : Fin (M + 1)) :
    truncPolyCoeff (R := R) M k (truncPolyTrunc (R := R) hMN x) =
      truncPolyCoeff (R := R) N (Fin.castLE (Nat.succ_le_succ hMN) k) x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- An `(S[T]/(T^{N+1}))`-valued point of `V(F)`. -/
abbrev JetPoint {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (S : Type*) [CommRing S] [Algebra R S] : Type _ :=
  { a : Fin n → TruncPoly S N // ∀ i : Fin m, MvPolynomial.aeval a (F i) = 0 }

/-- **Universal property of the `N`-th jet ring (`jetRingHomEquiv`)**:
`R`-algebra homomorphisms `JetRing F N →ₐ[R] S` correspond bijectively to
`(S[T]/(T^{N+1}))`-valued points of `V(F)`. -/
def jetRingHomEquiv {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (S : Type*) [CommRing S] [Algebra R S] :
    (JetRing F N →ₐ[R] S) ≃ JetPoint F N S where
  toFun φ :=
    ⟨fun j =>
        truncPolyMk (R := R) N
          (∑ k : Fin (N + 1), Polynomial.C (φ (jetRingVar F N j k)) * Polynomial.X ^ (k : ℕ)),
      fun i => by
        let f : Fin n → Polynomial S := fun j =>
          ∑ k : Fin (N + 1), Polynomial.C (φ (jetRingVar F N j k)) * Polynomial.X ^ (k : ℕ)
        have hcomp :
            MvPolynomial.aeval (fun j => truncPolyMk (R := R) N (f j)) (F i) =
              truncPolyMk (R := R) N (MvPolynomial.aeval f (F i)) :=
          (MvPolynomial.comp_aeval_apply f (truncPolyMk (R := R) N) (F i)).symm
        rw [hcomp]
        apply truncPoly_ext (R := R)
        intro k
        rw [truncPolyCoeff_mk, map_zero]
        have hf : ∀ j, (jetSubst R n N j).map (φ.comp (jetRingMk F N)).toRingHom = f j := by
          intro j
          dsimp only [jetSubst, f]
          rw [Polynomial.map_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp [jetRingVar]
        have hval := map_coeff_aeval_poly (φ.comp (jetRingMk F N)) (jetSubst R n N) (F i) (k : ℕ)
        simp_rw [hf] at hval
        rw [← hval, AlgHom.comp_apply]
        change φ (jetRingMk F N (jetEq (F i) k)) = 0
        rw [jetRingMk_jetEq, map_zero]⟩
  invFun a :=
    jetRingLift F N
      (MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
        truncPolyCoeff (R := R) N jk.2 (a.val jk.1))
      fun i k => by
        let ψ : JetPoly R n N →ₐ[R] S :=
          MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
            truncPolyCoeff (R := R) N jk.2 (a.val jk.1)
        change ψ (jetEq (F i) k) = 0
        unfold jetEq
        rw [map_coeff_aeval_poly]
        let f : Fin n → Polynomial S := fun j => (jetSubst R n N j).map ψ.toRingHom
        have ha : ∀ j, truncPolyMk (R := R) N (f j) = a.val j := by
          intro j
          apply truncPoly_ext (R := R)
          intro r
          rw [truncPolyCoeff_mk]
          simp [f, Polynomial.coeff_map, ψ]
        have hcomp :
            truncPolyMk (R := R) N (MvPolynomial.aeval f (F i)) =
              MvPolynomial.aeval a.val (F i) := by
          rw [MvPolynomial.comp_aeval_apply]
          simp_rw [ha]
        have hzero :
            truncPolyCoeff (R := R) N k (truncPolyMk (R := R) N (MvPolynomial.aeval f (F i))) =
              0 := by
          rw [hcomp, a.property i, map_zero]
        exact hzero
  left_inv φ := by
    apply jetRing_algHom_ext
    intro j k
    simp only [jetRingVar, jetRingLift_mk, MvPolynomial.aeval_X, truncPolyCoeff_mk,
      coeff_sum_C_mul_X_pow]
  right_inv a := by
    apply Subtype.ext
    ext j
    apply truncPoly_ext (R := R)
    intro k
    simp only [truncPolyCoeff_mk, jetRingVar, jetRingLift_mk, MvPolynomial.aeval_X,
      coeff_sum_C_mul_X_pow]

/-- Compatibility of `jetRingHomEquiv` with transitions: precomposing `φ : JetRing F N →ₐ[R] S`
with `jetTransition F hMN` truncates the corresponding `TruncPoly S N`-point to `TruncPoly S M`. -/
theorem jetRingHomEquiv_transition {m n M N : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N) (φ : JetRing F N →ₐ[R] S) (j : Fin n) :
    (jetRingHomEquiv F M S (φ.comp (jetTransition F hMN))).val j =
      truncPolyTrunc (R := R) hMN ((jetRingHomEquiv F N S φ).val j) := by
  apply truncPoly_ext (R := R)
  intro k
  rw [truncPolyCoeff_truncPolyTrunc]
  have h1 : truncPolyCoeff (R := R) M k
      ((jetRingHomEquiv F M S (φ.comp (jetTransition F hMN))).val j) =
      (φ.comp (jetTransition F hMN)) (jetRingVar F M j k) := by
    have hinv := AlgHom.congr_fun ((jetRingHomEquiv F M S).left_inv (φ.comp (jetTransition F hMN)))
      (jetRingVar F M j k)
    simpa [jetRingHomEquiv, jetRingVar] using hinv
  have h2 : truncPolyCoeff (R := R) N (Fin.castLE (Nat.succ_le_succ hMN) k)
      ((jetRingHomEquiv F N S φ).val j) =
      φ (jetRingVar F N j (Fin.castLE (Nat.succ_le_succ hMN) k)) := by
    have hinv := AlgHom.congr_fun ((jetRingHomEquiv F N S).left_inv φ)
      (jetRingVar F N j (Fin.castLE (Nat.succ_le_succ hMN) k))
    simpa [jetRingHomEquiv, jetRingVar] using hinv
  rw [h1, h2, AlgHom.comp_apply, jetTransition_var]

end JetRings

end ExoticS4.SmoothJetBundleHensel
