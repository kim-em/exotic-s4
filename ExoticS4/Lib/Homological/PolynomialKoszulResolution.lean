/-
Integral Koszul resolution `K_•(R)` of the polynomial ring `R = k[x₁, ..., x_n]` over any
commutative ring `k`, with explicit highest-variable contracting homotopy and exactness
(supporting Paper X Thm. 8.5(1), l.5454, l.6158–6159).
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Integral Koszul Resolution of Polynomial Algebras

Defines `FinSubset n p`, `KoszulTerm k n p`, `koszulDiff`, `koszulAug`, and the integral
highest-variable contracting homotopy `koszulHomotopy`, proving exactness over any `[CommRing k]`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

section Combinatorics

variable {n : ℕ}

/-- A `p`-element subset of `Fin n`, indexing the standard basis of `Λ^p(k^n)`. -/
abbrev FinSubset (n p : ℕ) := {s : Finset (Fin n) // s.card = p}

/-- The unique `0`-element subset of `Fin n`. -/
def emptySub (n : ℕ) : FinSubset n 0 := ⟨∅, Finset.card_empty⟩

theorem FinSubset.eq_emptySub (s : FinSubset n 0) : s = emptySub n :=
  Subtype.ext (Finset.card_eq_zero.mp s.property)

/-- Insert an element not already present into a `p`-subset to obtain a `(p + 1)`-subset. -/
def insertSub {p : ℕ} (s : FinSubset n p) {i : Fin n} (hi : i ∉ s.val) : FinSubset n (p + 1) :=
  ⟨insert i s.val, by rw [Finset.card_insert_of_notMem hi, s.property]⟩

/-- Erase an element from a `(p + 1)`-subset to obtain a `p`-subset. -/
def eraseSub {p : ℕ} (s : FinSubset n (p + 1)) {i : Fin n} (hi : i ∈ s.val) : FinSubset n p :=
  ⟨s.val.erase i, by have h := Finset.card_erase_of_mem hi; rw [s.property] at h; omega⟩

/-- The cardinality of `FinSubset n p` is `n.choose p`. -/
theorem card_finSubset (n p : ℕ) : Fintype.card (FinSubset n p) = n.choose p := by
  classical
  have h : Fintype.card (FinSubset n p) =
      ((Finset.univ : Finset (Fin n)).powersetCard p).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
        invFun := fun s => ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `FinSubset n p` is empty when `p > n`. -/
theorem isEmpty_finSubset_of_gt {p : ℕ} (hp : n < p) : IsEmpty (FinSubset n p) :=
  ⟨fun s => by
    have h1 : s.val.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ s.val
    have h2 : s.val.card = p := s.property
    omega⟩

/-- The number of elements of `s` strictly less than `i`, giving the Koszul sign exponent. -/
def posIn (i : Fin n) (s : Finset (Fin n)) : ℕ :=
  (s.filter (· < i)).card

@[simp]
theorem posIn_empty (i : Fin n) : posIn i ∅ = 0 := by
  simp [posIn]

theorem posIn_insert_self (i : Fin n) (s : Finset (Fin n)) :
    posIn i (insert i s) = posIn i s := by
  simp [posIn, Finset.filter_insert]

theorem posIn_erase_self (i : Fin n) (s : Finset (Fin n)) :
    posIn i (s.erase i) = posIn i s := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

theorem posIn_insert_of_lt {i j : Fin n} {s : Finset (Fin n)} (h : j < i) (hj : j ∉ s) :
    posIn i (insert j s) = posIn i s + 1 := by
  unfold posIn
  rw [Finset.filter_insert]
  simp only [h, ↓reduceIte]
  rw [Finset.card_insert_of_notMem]
  simp [hj]

theorem posIn_insert_of_le {i j : Fin n} {s : Finset (Fin n)} (h : i ≤ j) :
    posIn i (insert j s) = posIn i s := by
  unfold posIn
  rw [Finset.filter_insert]
  simp [not_lt.mpr h]

theorem posIn_eq_card_of_forall_lt {i : Fin n} {s : Finset (Fin n)} (h : ∀ j ∈ s, j < i) :
    posIn i s = s.card := by
  unfold posIn
  rw [Finset.filter_eq_self.mpr h]

theorem posIn_eq_card_erase_of_forall_le {i : Fin n} {s : Finset (Fin n)}
    (hi : i ∈ s) (h : ∀ j ∈ s, j ≤ i) :
    posIn i s = s.card - 1 := by
  rw [← posIn_erase_self i s, posIn_eq_card_of_forall_lt]
  · exact Finset.card_erase_of_mem hi
  · intro j hj
    rw [Finset.mem_erase] at hj
    exact lt_of_le_of_ne (h j hj.2) hj.1

/-- Sign commutation for double insertion into a finset. -/
theorem neg_one_pow_posIn_swap {i j : Fin n} {s : Finset (Fin n)}
    (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    (-1 : ℤ) ^ (posIn i s + posIn j (insert i s)) +
      (-1 : ℤ) ^ (posIn j s + posIn i (insert j s)) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [posIn_insert_of_lt hlt hi, posIn_insert_of_le (le_of_lt hlt)]
    rw [show posIn i s + (posIn j s + 1) = (posIn j s + posIn i s) + 1 by omega]
    rw [pow_succ, mul_neg_one, neg_add_cancel]
  · rw [posIn_insert_of_lt hgt hj, posIn_insert_of_le (le_of_lt hgt)]
    rw [show posIn j s + (posIn i s + 1) = (posIn i s + posIn j s) + 1 by omega]
    rw [pow_succ, mul_neg_one, add_neg_cancel]

/-- Integral cancellation of an antisymmetric double sum over `Fin n × Fin n` (works in any
characteristic, including characteristic 2). -/
theorem sum_antisym_eq_zero {M : Type*} [AddCommGroup M] (f : Fin n → Fin n → M)
    (hdiag : ∀ i, f i i = 0) (hanti : ∀ i j, i < j → f i j + f j i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
  have hprod : ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ p : Fin n × Fin n, f p.fst p.snd := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  let A : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.fst < p.snd)
  let B : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.snd < p.fst)
  let C : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.fst = p.snd)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hp hpC
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hpC
    rcases hp with h | h <;> omega
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = (A ∪ B) ∪ C := by
    ext p
    simp only [A, B, C, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.fst p.snd with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hB_img : B = A.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    exact ⟨fun h => ⟨b, a, h, rfl⟩, fun ⟨x, y, h, hxy⟩ => by cases hxy; exact h⟩
  have hsumC : ∑ p ∈ C, f p.fst p.snd = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, hdiag]
  have hsumB : ∑ p ∈ B, f p.fst p.snd = ∑ p ∈ A, f p.snd p.fst := by
    rw [hB_img, Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    rfl
  rw [huniv, Finset.sum_union hABC, Finset.sum_union hAB, hsumC, add_zero, hsumB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hanti p.fst p.snd hp

private theorem finset_max'_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.max' hs = t.max' ht := by
  subst h
  rfl

end Combinatorics

/-! ### Section 1: The Koszul Complex `K_•(R)` -/

section KoszulComplex

variable {k : Type*} [CommRing k] {n : ℕ}

/-- `k` viewed as a module over `R = MvPolynomial (Fin n) k` via the augmentation `eval 0`,
avoiding any typeclass diamond with `Module k k`. -/
def AugModule (k : Type*) (_n : ℕ) := k

namespace AugModule

instance : AddCommGroup (AugModule k n) := inferInstanceAs (AddCommGroup k)

instance : Module k (AugModule k n) := inferInstanceAs (Module k k)

/-- Convert an element of `k` to `AugModule k n`. -/
def of (a : k) : AugModule k n := a

/-- Convert an element of `AugModule k n` back to `k`. -/
def val (a : AugModule k n) : k := a

omit [CommRing k] in
@[simp] theorem val_of (a : k) : (of (n := n) a).val = a := rfl
omit [CommRing k] in
@[simp] theorem of_val (a : AugModule k n) : of a.val = a := rfl
@[simp] theorem val_zero : (0 : AugModule k n).val = 0 := rfl
@[simp] theorem val_add (a b : AugModule k n) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : AugModule k n) : (-a).val = -a.val := rfl
@[simp] theorem val_smul (c : k) (a : AugModule k n) : (c • a).val = c * a.val := rfl

omit [CommRing k] in
@[ext]
theorem ext {a b : AugModule k n} (h : a.val = b.val) : a = b := h

instance : Module (MvPolynomial (Fin n) k) (AugModule k n) where
  smul r a := of (MvPolynomial.eval (0 : Fin n → k) r * a.val)
  one_smul a := by
    apply ext
    change MvPolynomial.eval 0 (1 : MvPolynomial (Fin n) k) * a.val = a.val
    simp
  mul_smul r s a := by
    apply ext
    change MvPolynomial.eval 0 (r * s) * a.val =
      MvPolynomial.eval 0 r * (MvPolynomial.eval 0 s * a.val)
    simp [mul_assoc]
  smul_zero r := by
    apply ext
    change MvPolynomial.eval 0 r * 0 = 0
    simp
  smul_add r a b := by
    apply ext
    change MvPolynomial.eval 0 r * (a.val + b.val) =
      MvPolynomial.eval 0 r * a.val + MvPolynomial.eval 0 r * b.val
    ring
  add_smul r s a := by
    apply ext
    change MvPolynomial.eval 0 (r + s) * a.val =
      MvPolynomial.eval 0 r * a.val + MvPolynomial.eval 0 s * a.val
    simp [add_mul]
  zero_smul a := by
    apply ext
    change MvPolynomial.eval 0 (0 : MvPolynomial (Fin n) k) * a.val = 0
    simp

@[simp]
theorem val_poly_smul (r : MvPolynomial (Fin n) k) (a : AugModule k n) :
    (r • a).val = MvPolynomial.eval (0 : Fin n → k) r * a.val := rfl

@[simp]
theorem X_smul (i : Fin n) (a : AugModule k n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • a = 0 := by
  apply ext
  simp

instance : IsScalarTower k (MvPolynomial (Fin n) k) (AugModule k n) where
  smul_assoc c r a := by
    apply ext
    simp [mul_assoc]

instance : SMulCommClass k (MvPolynomial (Fin n) k) (AugModule k n) where
  smul_comm c r a := by
    apply ext
    simp only [val_smul, val_poly_smul]
    ring

instance : SMulCommClass (MvPolynomial (Fin n) k) k (AugModule k n) :=
  SMulCommClass.symm k (MvPolynomial (Fin n) k) (AugModule k n)

/-- The canonical `k`-linear equivalence `AugModule k n ≃ₗ[k] k`. -/
def toBaseEquiv (k : Type*) [CommRing k] (n : ℕ) : AugModule k n ≃ₗ[k] k where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AugModule

/-- The degree-`p` term of the Koszul complex `K_p(k[x₁, ..., x_n])`, a free
`MvPolynomial (Fin n) k`-module with basis `FinSubset n p`. -/
abbrev KoszulTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  FinSubset n p → MvPolynomial (Fin n) k

/-- The degree-`p` term of the exterior algebra `Λ^p(k^n)` with basis `FinSubset n p`. -/
abbrev ExtTerm (k : Type*) (n p : ℕ) :=
  FinSubset n p → k

/-- A single coordinate basis element `f · e_s` in `KoszulTerm k n p`. -/
def koszulSingle {p : ℕ} (s : FinSubset n p) (f : MvPolynomial (Fin n) k) :
    KoszulTerm k n p :=
  Pi.single s f

/-- A single coordinate basis element `a · e_s` in `ExtTerm k n p`. -/
def extSingle {p : ℕ} (s : FinSubset n p) (a : k) : ExtTerm k n p :=
  Pi.single s a

@[simp]
theorem koszulSingle_eq_same {p : ℕ} (s : FinSubset n p) (f : MvPolynomial (Fin n) k) :
    koszulSingle s f s = f :=
  Pi.single_eq_same (M := fun _ => MvPolynomial (Fin n) k) s f

theorem koszulSingle_eq_of_ne {p : ℕ} {s t : FinSubset n p} (h : t ≠ s)
    (f : MvPolynomial (Fin n) k) :
    koszulSingle s f t = 0 :=
  Pi.single_eq_of_ne (M := fun _ => MvPolynomial (Fin n) k) h f

@[simp]
theorem extSingle_eq_same {p : ℕ} (s : FinSubset n p) (a : k) :
    extSingle s a s = a :=
  Pi.single_eq_same (M := fun _ => k) s a

theorem extSingle_eq_of_ne {p : ℕ} {s t : FinSubset n p} (h : t ≠ s) (a : k) :
    extSingle s a t = 0 :=
  Pi.single_eq_of_ne (M := fun _ => k) h a

/-- The standard `R`-basis of `KoszulTerm k n p` indexed by `FinSubset n p`. -/
def koszulBasis (k : Type*) [CommRing k] (n p : ℕ) :
    Module.Basis (FinSubset n p) (MvPolynomial (Fin n) k) (KoszulTerm k n p) :=
  Pi.basisFun (MvPolynomial (Fin n) k) (FinSubset n p)

/-- The standard `k`-basis of `ExtTerm k n p` indexed by `FinSubset n p`. -/
def extTermBasis (k : Type*) [CommRing k] (n p : ℕ) :
    Module.Basis (FinSubset n p) k (ExtTerm k n p) :=
  Pi.basisFun k (FinSubset n p)

/-- `KoszulTerm k n p` vanishes (`Subsingleton`) for `p > n`. -/
theorem koszulTerm_subsingleton_of_gt {p : ℕ} (hp : n < p) :
    Subsingleton (KoszulTerm k n p) := by
  have := isEmpty_finSubset_of_gt hp
  infer_instance

/-- The Koszul differential `∂_p : K_{p+1}(R) →ₗ[R] K_p(R)`, given on coordinates by
`(∂ c) s = ∑_{i ∉ s} (-1)^{pos(i, s)} x_i c(s ∪ {i})`. -/
def koszulDiff (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTerm k n (p + 1) →ₗ[MvPolynomial (Fin n) k] KoszulTerm k n p where
  toFun c s := ∑ i : Fin n, if hi : i ∉ s.val then
    ((-1 : ℤ) ^ posIn i s.val) • (MvPolynomial.X i * c (insertSub s hi))
  else 0
  map_add' c₁ c₂ := by
    funext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, mul_add, smul_add]
    · simp only [hi, ↓reduceDIte, add_zero]
  map_smul' r c := by
    funext s
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte]
      rw [mul_smul_comm]
      congr 1
      ring
    · simp only [hi, ↓reduceDIte, mul_zero]

/-- Coordinate formula for `koszulDiff` on a single basis element `koszulSingle t f`. -/
theorem koszulDiff_single {p : ℕ} (t : FinSubset n (p + 1)) (f : MvPolynomial (Fin n) k) :
    koszulDiff k n p (koszulSingle t f) =
      ∑ i : Fin n, if hi : i ∈ t.val then
        ((-1 : ℤ) ^ posIn i t.val) •
          koszulSingle (eraseSub t hi) (MvPolynomial.X i * f)
      else 0 := by
  funext s
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ s.val
  · simp only [hi, not_false_eq_true, ↓reduceDIte]
    by_cases hts : insertSub s hi = t
    · have hit : i ∈ t.val := by rw [← hts]; exact Finset.mem_insert_self i s.val
      have hes : eraseSub t hit = s := by
        apply Subtype.ext
        change t.val.erase i = s.val
        rw [← hts]
        exact Finset.erase_insert hi
      have hpos : posIn i t.val = posIn i s.val := by
        rw [← hts]; exact posIn_insert_self i s.val
      simp only [hit, ↓reduceDIte, hts, koszulSingle_eq_same, Pi.smul_apply, hes, hpos]
    · rw [koszulSingle_eq_of_ne hts, mul_zero, smul_zero]
      by_cases hit : i ∈ t.val
      · simp only [hit, ↓reduceDIte, Pi.smul_apply]
        have hne : s ≠ eraseSub t hit := by
          intro h
          apply hts
          apply Subtype.ext
          change insert i s.val = t.val
          rw [h]
          exact Finset.insert_erase hit
        rw [koszulSingle_eq_of_ne hne, smul_zero]
      · simp only [hit, ↓reduceDIte, Pi.zero_apply]
  · simp only [hi, ↓reduceDIte]
    push Not at hi
    by_cases hit : i ∈ t.val
    · simp only [hit, ↓reduceDIte, Pi.smul_apply]
      have hne : s ≠ eraseSub t hit := by
        intro h
        have : i ∈ (eraseSub t hit).val := h ▸ hi
        exact Finset.notMem_erase i t.val this
      rw [koszulSingle_eq_of_ne hne, smul_zero]
    · simp only [hit, ↓reduceDIte, Pi.zero_apply]

/-- The Koszul differential squares to zero: `∂_p ∘ ∂_{p+1} = 0`. -/
theorem koszulDiff_sq (k : Type*) [CommRing k] (n p : ℕ) :
    (koszulDiff k n p).comp (koszulDiff k n (p + 1)) = 0 := by
  refine LinearMap.ext fun c => funext fun s => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  change ∑ i : Fin n, (if hi : i ∉ s.val then
    ((-1 : ℤ) ^ posIn i s.val) • (MvPolynomial.X i *
      ∑ j : Fin n, if hj : j ∉ (insertSub s hi).val then
        ((-1 : ℤ) ^ posIn j (insertSub s hi).val) •
          (MvPolynomial.X j * c (insertSub (insertSub s hi) hj))
      else 0)
    else 0) = 0
  have hrew : ∀ i : Fin n,
      (if hi : i ∉ s.val then
        ((-1 : ℤ) ^ posIn i s.val) • (MvPolynomial.X i *
          ∑ j : Fin n, if hj : j ∉ (insertSub s hi).val then
            ((-1 : ℤ) ^ posIn j (insertSub s hi).val) •
              (MvPolynomial.X j * c (insertSub (insertSub s hi) hj))
          else 0)
      else 0) =
      ∑ j : Fin n, if hi : i ∉ s.val then
        if hj : j ∉ (insertSub s hi).val then
          ((-1 : ℤ) ^ (posIn i s.val + posIn j (insertSub s hi).val)) •
            (MvPolynomial.X i * MvPolynomial.X j * c (insertSub (insertSub s hi) hj))
        else 0
      else 0 := by
    intro i
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ (insertSub s hi).val
      · simp only [hj, not_false_eq_true, ↓reduceDIte, mul_smul_comm, smul_smul, ← pow_add,
          mul_assoc]
      · simp only [hj, ↓reduceDIte, mul_zero, smul_zero]
    · simp only [hi, ↓reduceDIte, Finset.sum_const_zero]
  simp_rw [hrew]
  refine sum_antisym_eq_zero _ (fun i => ?_) (fun i j hij => ?_)
  · by_cases hi : i ∉ s.val
    · have hi' : i ∈ (insertSub s hi).val := Finset.mem_insert_self i s.val
      simp [hi, hi']
    · simp [hi]
  · by_cases hi : i ∉ s.val
    · by_cases hj : j ∉ s.val
      · have hj' : j ∉ (insertSub s hi).val := by
          simp [insertSub, hj, ne_of_gt hij]
        have hi' : i ∉ (insertSub s hj).val := by
          simp [insertSub, hi, ne_of_lt hij]
        simp only [hi, hj, hj', hi', not_false_eq_true, ↓reduceDIte]
        have hsub : insertSub (insertSub s hi) hj' = insertSub (insertSub s hj) hi' := by
          apply Subtype.ext
          exact Finset.insert_comm j i s.val
        have hmul : MvPolynomial.X i * MvPolynomial.X j * c (insertSub (insertSub s hi) hj') =
            MvPolynomial.X j * MvPolynomial.X i * c (insertSub (insertSub s hj) hi') := by
          rw [hsub, mul_comm (MvPolynomial.X i) (MvPolynomial.X j)]
        rw [hmul, ← add_smul]
        have hsign := neg_one_pow_posIn_swap hi hj (ne_of_lt hij)
        change ((-1 : ℤ) ^ (posIn i s.val + posIn j (insert i s.val)) +
          (-1 : ℤ) ^ (posIn j s.val + posIn i (insert j s.val))) • _ = 0
        rw [hsign, zero_smul]
      · have hj' : j ∈ (insertSub s hi).val := Finset.mem_insert_of_mem (not_not.mp hj)
        simp [hi, hj, hj']
    · by_cases hj : j ∉ s.val
      · have hi' : i ∈ (insertSub s hj).val := Finset.mem_insert_of_mem (not_not.mp hi)
        simp [hi, hj, hi']
      · simp [hi, hj]

/-- The `R`-linear augmentation `ε : K_0(R) →ₗ[R] AugModule k n`, evaluating at `0`. -/
def koszulAug (k : Type*) [CommRing k] (n : ℕ) :
    KoszulTerm k n 0 →ₗ[MvPolynomial (Fin n) k] AugModule k n where
  toFun c := AugModule.of (MvPolynomial.eval (0 : Fin n → k) (c (emptySub n)))
  map_add' c₁ c₂ := by
    apply AugModule.ext
    simp
  map_smul' r c := by
    apply AugModule.ext
    simp

/-- The `k`-linear inclusion `AugModule k n →ₗ[k] K_0(R)` sending `a` to the constant
polynomial `C a`. -/
def koszulIncl (k : Type*) [CommRing k] (n : ℕ) :
    AugModule k n →ₗ[k] KoszulTerm k n 0 where
  toFun a := koszulSingle (emptySub n) (MvPolynomial.C a.val)
  map_add' a b := by
    funext s
    rw [FinSubset.eq_emptySub s]
    simp
  map_smul' r a := by
    funext s
    rw [FinSubset.eq_emptySub s]
    simp only [AugModule.val_smul, map_mul, koszulSingle_eq_same, Pi.smul_apply, RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul]

/-- `koszulIncl` is a `k`-linear section of `koszulAug`. -/
theorem koszulAug_comp_koszulIncl (k : Type*) [CommRing k] (n : ℕ) :
    ((koszulAug k n).restrictScalars k).comp (koszulIncl k n) = LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  apply AugModule.ext
  change MvPolynomial.eval (0 : Fin n → k)
    (koszulSingle (emptySub n) (MvPolynomial.C a.val) (emptySub n)) = a.val
  rw [koszulSingle_eq_same, MvPolynomial.eval_C]

/-- The augmentation `koszulAug` is surjective. -/
theorem koszulAug_surjective (k : Type*) [CommRing k] (n : ℕ) :
    Function.Surjective (koszulAug k n) := fun a =>
  ⟨koszulIncl k n a, by
    simpa using LinearMap.congr_fun (koszulAug_comp_koszulIncl k n) a⟩

/-- The augmentation annihilates `∂_0`: `ε ∘ ∂_0 = 0`. -/
theorem koszulAug_comp_koszulDiff (k : Type*) [CommRing k] (n : ℕ) :
    (koszulAug k n).comp (koszulDiff k n 0) = 0 := by
  refine LinearMap.ext fun c => ?_
  apply AugModule.ext
  change MvPolynomial.eval (0 : Fin n → k)
    (∑ i : Fin n, if hi : i ∉ (emptySub n).val then
      ((-1 : ℤ) ^ posIn i (emptySub n).val) •
        (MvPolynomial.X i * c (insertSub (emptySub n) hi))
    else 0) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : i ∉ (emptySub n).val := by simp [emptySub]
  simp only [hi, not_false_eq_true, ↓reduceDIte, zsmul_eq_mul, map_mul, MvPolynomial.eval_X,
    Pi.zero_apply, zero_mul, mul_zero]

end KoszulComplex

/-! ### Section 2: Explicit Integral Contracting Homotopy & Exactness -/

section KoszulHomotopy

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Lift a function on monomial exponents `Fin n →₀ ℕ` to a `k`-linear map out of
`MvPolynomial (Fin n) k`. -/
def mvPolyLift {W : Type*} [AddCommGroup W] [Module k W] (g : (Fin n →₀ ℕ) → W) :
    MvPolynomial (Fin n) k →ₗ[k] W where
  toFun f := ∑ α ∈ f.support, f.coeff α • g α
  map_add' f₁ f₂ := by
    have h1 : ∑ α ∈ (f₁ + f₂).support, (f₁ + f₂).coeff α • g α =
        ∑ α ∈ f₁.support ∪ f₂.support, (f₁ + f₂).coeff α • g α := by
      refine Finset.sum_subset Finsupp.support_add fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    have h2 : ∑ α ∈ f₁.support, f₁.coeff α • g α =
        ∑ α ∈ f₁.support ∪ f₂.support, f₁.coeff α • g α := by
      refine Finset.sum_subset Finset.subset_union_left fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    have h3 : ∑ α ∈ f₂.support, f₂.coeff α • g α =
        ∑ α ∈ f₁.support ∪ f₂.support, f₂.coeff α • g α := by
      refine Finset.sum_subset Finset.subset_union_right fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' r f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have h1 : ∑ α ∈ (r • f).support, (r • f).coeff α • g α =
        ∑ α ∈ f.support, (r • f).coeff α • g α := by
      refine Finset.sum_subset Finsupp.support_smul fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]

@[simp]
theorem mvPolyLift_monomial {W : Type*} [AddCommGroup W] [Module k W]
    (g : (Fin n →₀ ℕ) → W) (α : Fin n →₀ ℕ) (a : k) :
    mvPolyLift g (MvPolynomial.monomial α a) = a • g α := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α a).support,
    (MvPolynomial.monomial α a).coeff β • g β = a • g α
  by_cases ha : a = 0
  · subst ha; simp
  · rw [MvPolynomial.support_monomial]
    simp [ha]

/-- Two `k`-linear maps out of `KoszulTerm k n p` are equal if they agree on all monomial basis
elements `koszulSingle s (MvPolynomial.monomial α 1)`. -/
theorem koszulTerm_linearMap_ext {p : ℕ} {W : Type*} [AddCommGroup W] [Module k W]
    {F G : KoszulTerm k n p →ₗ[k] W}
    (h : ∀ (s : FinSubset n p) (α : Fin n →₀ ℕ),
      F (koszulSingle s (MvPolynomial.monomial α (1 : k))) =
        G (koszulSingle s (MvPolynomial.monomial α (1 : k)))) :
    F = G := by
  refine LinearMap.ext fun c => ?_
  have hc : c = ∑ s : FinSubset n p, koszulSingle s (c s) := by
    funext t
    simp [koszulSingle, Finset.sum_apply, Pi.single_apply]
  rw [hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsingle : ∀ (f : MvPolynomial (Fin n) k),
      koszulSingle s f =
        ∑ α ∈ f.support, f.coeff α • koszulSingle s (MvPolynomial.monomial α (1 : k)) := by
    intro f
    funext t
    by_cases ht : t = s
    · subst ht
      simp only [koszulSingle_eq_same, Finset.sum_apply, Pi.smul_apply]
      conv_lhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · simp [koszulSingle_eq_of_ne ht, Finset.sum_apply]
  rw [hsingle (c s), map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, h s α]

/-- Action of the integral Koszul contracting homotopy on a monomial basis element `x^α e_s`.
If `m = max(α.support ∪ s)` lies outside `s`, it equals `(-1)^p x^{α - e_m} e_{insert m s}`;
otherwise it vanishes. -/
def homotopyMonomial (k : Type*) [CommRing k] {n : ℕ} (p : ℕ)
    (s : FinSubset n p) (α : Fin n →₀ ℕ) : KoszulTerm k n (p + 1) :=
  if h : (α.support ∪ s.val).Nonempty then
    let m := (α.support ∪ s.val).max' h
    if hm : m ∈ s.val then 0
    else ((-1 : ℤ) ^ p) •
      koszulSingle (insertSub s hm) (MvPolynomial.monomial (α - Finsupp.single m 1) (1 : k))
  else 0

/-- The explicit integral `k`-linear Koszul contracting homotopy
`h_p : K_p(R) →ₗ[k] K_{p+1}(R)`, valid over any commutative ring `k`. -/
def koszulHomotopy (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTerm k n p →ₗ[k] KoszulTerm k n (p + 1) where
  toFun c := ∑ s : FinSubset n p, mvPolyLift (homotopyMonomial k p s) (c s)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
theorem koszulHomotopy_single_monomial {p : ℕ} (s : FinSubset n p) (α : Fin n →₀ ℕ) (a : k) :
    koszulHomotopy k n p (koszulSingle s (MvPolynomial.monomial α a)) =
      a • homotopyMonomial k p s α := by
  unfold koszulHomotopy
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [koszulSingle_eq_of_ne hts, map_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private theorem support_add_single_union_erase (α : Fin n →₀ ℕ) (s : Finset (Fin n))
    {j : Fin n} (hj : j ∈ s) :
    (α + Finsupp.single j 1).support ∪ (s.erase j) = α.support ∪ s := by
  ext x
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.single_apply, Finset.mem_erase]
  by_cases hxj : j = x
  · subst hxj
    simp [hj]
  · simp [hxj, Ne.symm hxj]

private theorem add_single_sub_single_comm (α : Fin n →₀ ℕ) {j m : Fin n}
    (hjm : j ≠ m) (hm : m ∈ α.support) :
    α + Finsupp.single j 1 - Finsupp.single m 1 =
      (α - Finsupp.single m 1) + Finsupp.single j 1 := by
  ext x
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hm_pos : 1 ≤ α m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
  by_cases hxj : j = x
  · subst hxj
    simp [Ne.symm hjm]
  · by_cases hxm : m = x
    · subst hxm
      simp [hxj]
    · simp [hxj, hxm]

private theorem sub_single_add_single (α : Fin n →₀ ℕ) {m : Fin n} (hm : m ∈ α.support) :
    (α - Finsupp.single m 1) + Finsupp.single m 1 = α := by
  ext x
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  have hm_pos : 1 ≤ α m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
  by_cases hxm : m = x
  · subst hxm
    simp [Nat.sub_add_cancel hm_pos]
  · simp [hxm]

private theorem add_single_sub_single_self (α : Fin n →₀ ℕ) (m : Fin n) :
    (α + Finsupp.single m 1) - Finsupp.single m 1 = α := by
  ext x
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hxm : m = x
  · subst hxm; simp
  · simp [hxm]

private theorem X_mul_monomial_one (i : Fin n) (α : Fin n →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) * MvPolynomial.monomial α 1 =
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

/-- Degree-`0` contracting homotopy identity: `∂_0 ∘ h_0 + ι ∘ ε = id`. -/
theorem koszul_homotopy_eq_zero (k : Type*) [CommRing k] (n : ℕ) :
    ((koszulDiff k n 0).restrictScalars k).comp (koszulHomotopy k n 0) +
      (koszulIncl k n).comp ((koszulAug k n).restrictScalars k) = LinearMap.id := by
  refine koszulTerm_linearMap_ext fun s α => ?_
  have hs : s = emptySub n := FinSubset.eq_emptySub s
  subst hs
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.id_apply, koszulHomotopy_single_monomial, one_smul]
  by_cases hα : α = 0
  · subst hα
    have hhom : homotopyMonomial k 0 (emptySub n) 0 = 0 := by
      simp [homotopyMonomial, emptySub]
    rw [hhom, map_zero, zero_add]
    simp [koszulAug, koszulIncl]
  · have hsup : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    have hun : (α.support ∪ (emptySub n).val).Nonempty := by simpa [emptySub] using hsup
    set m := (α.support ∪ (emptySub n).val).max' hun with hm_def
    have hm_not : m ∉ (emptySub n).val := by simp [emptySub]
    have hm_sup : m ∈ α.support := by
      have hmem := Finset.max'_mem (α.support ∪ (emptySub n).val) hun
      rw [← hm_def] at hmem
      simpa [emptySub] using hmem
    have hhom : homotopyMonomial k 0 (emptySub n) α =
        koszulSingle (insertSub (emptySub n) hm_not)
          (MvPolynomial.monomial (α - Finsupp.single m 1) (1 : k)) := by
      unfold homotopyMonomial
      simp only [hun, ↓reduceDIte, ← hm_def, hm_not, pow_zero, one_smul]
    have haug :
        koszulAug k n (koszulSingle (emptySub n) (MvPolynomial.monomial α (1 : k))) = 0 := by
      apply AugModule.ext
      simp only [koszulAug, LinearMap.coe_mk, AddHom.coe_mk, koszulSingle_eq_same,
        AugModule.val_of, AugModule.val_zero]
      rw [MvPolynomial.eval_monomial]
      obtain ⟨j, hj⟩ := hsup
      have hj0 : α j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hprod : (α.prod fun i e => (0 : Fin n → k) i ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hj (by simp [zero_pow hj0])
      rw [hprod, mul_zero]
    rw [hhom, haug, map_zero, add_zero, koszulDiff_single]
    rw [Finset.sum_eq_single m]
    · have hm_in : m ∈ (insertSub (emptySub n) hm_not).val := Finset.mem_insert_self m _
      simp only [hm_in, ↓reduceDIte]
      have hpos : posIn m (insertSub (emptySub n) hm_not).val = 0 := by
        simp [insertSub, emptySub, posIn]
      have herase : eraseSub (insertSub (emptySub n) hm_not) hm_in = emptySub n := by
        apply Subtype.ext
        simp [eraseSub, insertSub, emptySub]
      rw [hpos, pow_zero, one_smul, herase, X_mul_monomial_one, sub_single_add_single α hm_sup]
    · intro j _ hjm
      have hj_not : j ∉ (insertSub (emptySub n) hm_not).val := by
        simp [insertSub, emptySub, hjm]
      simp only [hj_not, ↓reduceDIte]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ

/-- Positive-degree contracting homotopy identity: `∂_{p+1} ∘ h_{p+1} + h_p ∘ ∂_p = id`. -/
theorem koszul_homotopy_eq_pos (k : Type*) [CommRing k] (n p : ℕ) :
    ((koszulDiff k n (p + 1)).restrictScalars k).comp (koszulHomotopy k n (p + 1)) +
      (koszulHomotopy k n p).comp ((koszulDiff k n p).restrictScalars k) = LinearMap.id := by
  refine koszulTerm_linearMap_ext fun s α => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.id_apply, koszulHomotopy_single_monomial, one_smul]
  have hs_ne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
  have hun : (α.support ∪ s.val).Nonempty := hs_ne.mono Finset.subset_union_right
  set m := (α.support ∪ s.val).max' hun with hm_def
  have hm_mem : m ∈ α.support ∪ s.val := Finset.max'_mem _ hun
  have hm_ge : ∀ x ∈ α.support ∪ s.val, x ≤ m := fun x hx => Finset.le_max' _ x hx
  have hdiff_s : koszulDiff k n p (koszulSingle s (MvPolynomial.monomial α (1 : k))) =
      ∑ j : Fin n, if hj : j ∈ s.val then
        ((-1 : ℤ) ^ posIn j s.val) •
          koszulSingle (eraseSub s hj) (MvPolynomial.monomial (α + Finsupp.single j 1) (1 : k))
      else 0 := by
    rw [koszulDiff_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s.val
    · simp only [hj, ↓reduceDIte, X_mul_monomial_one]
    · simp only [hj, ↓reduceDIte]
  rw [hdiff_s, map_sum]
  by_cases hm_s : m ∈ s.val
  · have hhom_zero : homotopyMonomial k (p + 1) s α = 0 := by
      unfold homotopyMonomial
      simp only [hun, ↓reduceDIte, ← hm_def, hm_s]
    rw [hhom_zero, map_zero, zero_add]
    rw [Finset.sum_eq_single m]
    · simp only [hm_s, ↓reduceDIte, map_zsmul, koszulHomotopy_single_monomial, one_smul]
      have hun_m : ((α + Finsupp.single m 1).support ∪ (eraseSub s hm_s).val) =
          α.support ∪ s.val :=
        support_add_single_union_erase α s.val hm_s
      have hun' : ((α + Finsupp.single m 1).support ∪ (eraseSub s hm_s).val).Nonempty := by
        rw [hun_m]; exact hun
      have hmax' : ((α + Finsupp.single m 1).support ∪ (eraseSub s hm_s).val).max' hun' = m :=
        (finset_max'_eq_of_eq hun_m hun' hun).trans hm_def.symm
      have hm_not : m ∉ (eraseSub s hm_s).val := Finset.notMem_erase m s.val
      have hhom_m : homotopyMonomial k p (eraseSub s hm_s) (α + Finsupp.single m 1) =
          ((-1 : ℤ) ^ p) • koszulSingle s (MvPolynomial.monomial α (1 : k)) := by
        unfold homotopyMonomial
        simp only [hun', ↓reduceDIte, hmax', hm_not, add_single_sub_single_self]
        congr 2
        apply Subtype.ext
        exact Finset.insert_erase hm_s
      rw [hhom_m, smul_smul]
      have hpos_m : posIn m s.val = p := by
        have := posIn_eq_card_erase_of_forall_le hm_s
          (fun j hj => hm_ge j (Finset.mem_union_right _ hj))
        rw [s.property] at this
        omega
      rw [hpos_m, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow,
        one_smul]
    · intro j _ hjm
      by_cases hj : j ∈ s.val
      · simp only [hj, ↓reduceDIte, map_zsmul, koszulHomotopy_single_monomial, one_smul]
        have hun_j : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val) =
            α.support ∪ s.val :=
          support_add_single_union_erase α s.val hj
        have hun' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).Nonempty := by
          rw [hun_j]; exact hun
        have hmax' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).max' hun' = m :=
          (finset_max'_eq_of_eq hun_j hun' hun).trans hm_def.symm
        have hm_in_erase : m ∈ (eraseSub s hj).val := Finset.mem_erase.mpr ⟨Ne.symm hjm, hm_s⟩
        have hhom_j : homotopyMonomial k p (eraseSub s hj) (α + Finsupp.single j 1) = 0 := by
          unfold homotopyMonomial
          simp only [hun', ↓reduceDIte, hmax', hm_in_erase]
        rw [hhom_j, smul_zero]
      · simp only [hj, ↓reduceDIte, map_zero]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ
  · have hm_sup : m ∈ α.support := by
      rcases Finset.mem_union.mp hm_mem with h | h
      · exact h
      · exact absurd h hm_s
    have hlt_m : ∀ j ∈ s.val, j < m := fun j hj =>
      lt_of_le_of_ne (hm_ge j (Finset.mem_union_right _ hj)) (fun h => hm_s (h ▸ hj))
    have hhom_s : homotopyMonomial k (p + 1) s α =
        ((-1 : ℤ) ^ (p + 1)) • koszulSingle (insertSub s hm_s)
          (MvPolynomial.monomial (α - Finsupp.single m 1) (1 : k)) := by
      unfold homotopyMonomial
      simp only [hun, ↓reduceDIte, ← hm_def, hm_s]
    rw [hhom_s, map_zsmul, koszulDiff_single, Finset.smul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single m]
    · have hm_in : m ∈ (insertSub s hm_s).val := Finset.mem_insert_self m s.val
      simp only [hm_in, hm_s, ↓reduceDIte, map_zero, add_zero, smul_smul]
      have hpos_m : posIn m (insertSub s hm_s).val = p + 1 := by
        rw [insertSub, posIn_insert_self, posIn_eq_card_of_forall_lt hlt_m, s.property]
      have herase : eraseSub (insertSub s hm_s) hm_in = s := by
        apply Subtype.ext
        exact Finset.erase_insert hm_s
      rw [hpos_m, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow,
        one_smul, herase, X_mul_monomial_one, sub_single_add_single α hm_sup]
    · intro j _ hjm
      by_cases hj : j ∈ s.val
      · have hj_in : j ∈ (insertSub s hm_s).val := Finset.mem_insert_of_mem hj
        simp only [hj_in, hj, ↓reduceDIte, map_zsmul, koszulHomotopy_single_monomial, one_smul]
        have hun_j : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val) =
            α.support ∪ s.val :=
          support_add_single_union_erase α s.val hj
        have hun' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).Nonempty := by
          rw [hun_j]; exact hun
        have hmax' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).max' hun' = m :=
          (finset_max'_eq_of_eq hun_j hun' hun).trans hm_def.symm
        have hm_not_erase : m ∉ (eraseSub s hj).val := fun h => hm_s (Finset.mem_of_mem_erase h)
        have hhom_j : homotopyMonomial k p (eraseSub s hj) (α + Finsupp.single j 1) =
            ((-1 : ℤ) ^ p) • koszulSingle (insertSub (eraseSub s hj) hm_not_erase)
              (MvPolynomial.monomial ((α - Finsupp.single m 1) + Finsupp.single j 1) (1 : k)) := by
          unfold homotopyMonomial
          simp only [hun', ↓reduceDIte, hmax', hm_not_erase]
          rw [add_single_sub_single_comm α hjm hm_sup]
        rw [hhom_j, X_mul_monomial_one, smul_smul, smul_smul]
        have hsub : eraseSub (insertSub s hm_s) hj_in =
            insertSub (eraseSub s hj) hm_not_erase := by
          apply Subtype.ext
          change (insert m s.val).erase j = insert m (s.val.erase j)
          rw [Finset.erase_insert_of_ne (Ne.symm hjm)]
        have hpos_j : posIn j (insertSub s hm_s).val = posIn j s.val :=
          posIn_insert_of_le (le_of_lt (hlt_m j hj))
        rw [hsub, hpos_j, ← add_smul]
        have hsign : (-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ posIn j s.val +
            (-1 : ℤ) ^ posIn j s.val * (-1 : ℤ) ^ p = 0 := by
          rw [pow_succ, mul_neg_one]
          ring
        rw [hsign, zero_smul]
      · have hj_not : j ∉ (insertSub s hm_s).val := by
          simp [insertSub, hjm, hj]
        simp only [hj_not, hj, ↓reduceDIte, smul_zero, map_zero, add_zero]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ

/-- Exactness of the Koszul complex at degree `0`: `ker(ε) = im(∂_0)`. -/
theorem koszul_exact_zero (k : Type*) [CommRing k] (n : ℕ) :
    LinearMap.ker (koszulAug k n) = LinearMap.range (koszulDiff k n 0) := by
  apply le_antisymm
  · intro c hc
    have h := LinearMap.congr_fun (koszul_homotopy_eq_zero k n) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply, LinearMap.mem_ker.mp hc, map_zero, add_zero] at h
    exact ⟨koszulHomotopy k n 0 c, h⟩
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (koszulAug_comp_koszulDiff k n) c

/-- Exactness of the Koszul complex at every positive degree `p + 1`: `ker(∂_p) = im(∂_{p+1})`. -/
theorem koszul_exact_pos (k : Type*) [CommRing k] (n p : ℕ) :
    LinearMap.ker (koszulDiff k n p) = LinearMap.range (koszulDiff k n (p + 1)) := by
  apply le_antisymm
  · intro c hc
    have h := LinearMap.congr_fun (koszul_homotopy_eq_pos k n p) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply, LinearMap.mem_ker.mp hc, map_zero, add_zero] at h
    exact ⟨koszulHomotopy k n (p + 1) c, h⟩
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (koszulDiff_sq k n p) c

/-- Bundled exactness statement: `K_•(R) → k → 0` is an exact free resolution of `k` over
`R = MvPolynomial (Fin n) k` over any commutative ring `k`. -/
theorem koszul_exact_resolution (k : Type*) [CommRing k] (n : ℕ) :
    Function.Surjective (koszulAug k n) ∧
    LinearMap.ker (koszulAug k n) = LinearMap.range (koszulDiff k n 0) ∧
    ∀ p : ℕ, LinearMap.ker (koszulDiff k n p) = LinearMap.range (koszulDiff k n (p + 1)) :=
  ⟨koszulAug_surjective k n, koszul_exact_zero k n, koszul_exact_pos k n⟩

end KoszulHomotopy

end ExoticS4.PolynomialKoszulExterior
