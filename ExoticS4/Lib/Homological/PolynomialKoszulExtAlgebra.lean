/-
Graded-commutative wedge product on `ExtTerm k n p` and explicit `k`-algebra isomorphism
`KoszulExtAlg k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`.
-/
module

public import ExoticS4.Lib.Homological.PolynomialKoszulTorExt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Exterior Algebra Structure on Koszul `Ext`

Continuing `ExoticS4.Lib.Homological.PolynomialKoszulTorExt`: constructs the graded wedge product
`wedgeProd` and the `k`-algebra isomorphisms `extDirectSumAlgEquiv` and `koszulExtAlgEquiv`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

/-! ### Section 3b: Graded Wedge Product and `k`-Algebra Isomorphism to `ExteriorAlgebra` -/

section ExteriorAlgebraIso

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The number of inversions between two finsets `s` and `t`, i.e., pairs `(i, j) ∈ s × t`
with `j < i`. -/
def invCount (s t : Finset (Fin n)) : ℕ :=
  ((s ×ˢ t).filter fun p => p.snd < p.fst).card

@[simp]
theorem invCount_empty_left (t : Finset (Fin n)) : invCount ∅ t = 0 := by
  simp [invCount]

@[simp]
theorem invCount_empty_right (s : Finset (Fin n)) : invCount s ∅ = 0 := by
  simp [invCount]

theorem invCount_singleton_left (i : Fin n) (t : Finset (Fin n)) :
    invCount {i} t = posIn i t := by
  unfold invCount posIn
  refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨(i, j), by simp [hj.1, hj.2], rfl⟩

theorem invCount_add_swap {s t : Finset (Fin n)} (h : Disjoint s t) :
    invCount s t + invCount t s = s.card * t.card := by
  unfold invCount
  have hswap : ((t ×ˢ s).filter fun p => p.snd < p.fst).card =
      ((s ×ˢ t).filter fun p => p.fst < p.snd).card := by
    refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro _ _ _ _ heq
      exact Prod.swap_injective heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨Prod.swap p, by simp [hp.1.1, hp.1.2, hp.2], Prod.swap_swap p⟩
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hun : ((s ×ˢ t).filter fun p => p.snd < p.fst) ∪
        ((s ×ˢ t).filter fun p => p.fst < p.snd) = s ×ˢ t := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro ⟨hp1, hp2⟩
        have hne : p.fst ≠ p.snd := fun heq =>
          Finset.disjoint_left.mp h hp1 (heq ▸ hp2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨hp1, hp2⟩, hlt⟩
        · exact Or.inl ⟨⟨hp1, hp2⟩, hgt⟩
    rw [hun, Finset.card_product]
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)

theorem invCount_union_left {s₁ s₂ t : Finset (Fin n)} (h : Disjoint s₁ s₂) :
    invCount (s₁ ∪ s₂) t = invCount s₁ t + invCount s₂ t := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1.1 hp2.1.1

theorem invCount_union_right {s t₁ t₂ : Finset (Fin n)} (h : Disjoint t₁ t₂) :
    invCount s (t₁ ∪ t₂) = invCount s t₁ + invCount s t₂ := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1.2 hp2.1.2

theorem invCount_assoc {s t u : Finset (Fin n)} (hst : Disjoint s t) (htu : Disjoint t u) :
    invCount s t + invCount (s ∪ t) u = invCount s (t ∪ u) + invCount t u := by
  rw [invCount_union_left hst, invCount_union_right htu]
  omega

/-- The graded wedge product `∧ : ExtTerm k n p →ₗ[k] ExtTerm k n q →ₗ[k] ExtTerm k n (p + q)`. -/
def wedgeProd (k : Type*) [CommRing k] (n p q : ℕ) :
    ExtTerm k n p →ₗ[k] ExtTerm k n q →ₗ[k] ExtTerm k n (p + q) where
  toFun a :=
    { toFun := fun b u =>
        ∑ s : FinSubset n p, ∑ t : FinSubset n q,
          if Disjoint s.val t.val ∧ s.val ∪ t.val = u.val then
            ((-1 : ℤ) ^ invCount s.val t.val) • (a s * b t)
          else 0
      map_add' := fun b₁ b₂ => by
        funext u
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
        · simp [h, mul_add, smul_add]
        · simp [h]
      map_smul' := fun r b => by
        funext u
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
        · simp only [h, and_self, ↓reduceIte]
          rw [mul_smul_comm]
          congr 1
          ring
        · simp [h] }
  map_add' a₁ a₂ := by
    refine LinearMap.ext fun b => funext fun u => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
    · simp [h, add_mul, smul_add]
    · simp [h]
  map_smul' r a := by
    refine LinearMap.ext fun b => funext fun u => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
    · simp only [h, and_self, ↓reduceIte]
      rw [mul_smul_comm]
      congr 1
      ring
    · simp [h]

/-- Wedge product on standard basis elements `e_s ∧ e_t`. -/
theorem wedgeProd_single_single {p q : ℕ} (s : FinSubset n p) (t : FinSubset n q) (a b : k) :
    wedgeProd k n p q (extSingle s a) (extSingle t b) =
      if h : Disjoint s.val t.val then
        ((-1 : ℤ) ^ invCount s.val t.val) •
          extSingle ⟨s.val ∪ t.val, by rw [Finset.card_union_of_disjoint h, s.property, t.property]⟩
            (a * b)
      else 0 := by
  funext u
  change (∑ s' : FinSubset n p, ∑ t' : FinSubset n q,
    if Disjoint s'.val t'.val ∧ s'.val ∪ t'.val = u.val then
      ((-1 : ℤ) ^ invCount s'.val t'.val) • (extSingle s a s' * extSingle t b t')
    else 0) = _
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp only [extSingle_eq_same]
      by_cases h : Disjoint s.val t.val
      · simp only [h, ↓reduceDIte, true_and, Pi.smul_apply]
        by_cases hu : s.val ∪ t.val = u.val
        · have hueq : u = ⟨s.val ∪ t.val,
              by rw [Finset.card_union_of_disjoint h, s.property, t.property]⟩ :=
            Subtype.ext hu.symm
          simp only [hu, ↓reduceIte]
          congr 1
          exact (extSingle_eq_same u (a * b)).symm
        · have hne : u ≠ ⟨s.val ∪ t.val,
              by rw [Finset.card_union_of_disjoint h, s.property, t.property]⟩ :=
            fun heq => hu (congrArg Subtype.val heq).symm
          simp only [hu, ↓reduceIte, extSingle_eq_of_ne hne, smul_zero]
      · simp only [h, ↓reduceDIte, false_and, ↓reduceIte, Pi.zero_apply]
    · intro t' _ ht'
      rw [extSingle_eq_of_ne ht', mul_zero, smul_zero, ite_self]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [extSingle_eq_of_ne hs', zero_mul, smul_zero, ite_self]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Alternating property in degree 1: `a ∧ a = 0` for all `a : ExtTerm k n 1` (valid in any
characteristic, including characteristic 2). -/
theorem wedgeProd_self_deg1 (a : ExtTerm k n 1) :
    wedgeProd k n 1 1 a a = 0 := by
  funext u
  change (∑ s : FinSubset n 1, ∑ t : FinSubset n 1,
    if Disjoint s.val t.val ∧ s.val ∪ t.val = u.val then
      ((-1 : ℤ) ^ invCount s.val t.val) • (a s * a t)
    else 0) = 0
  let e : Fin n ≃ FinSubset n 1 :=
    { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      invFun := fun s => (Finset.card_eq_one.mp s.property).choose
      left_inv := fun i => by
        have h := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact (Finset.singleton_injective h).symm
      right_inv := fun s => by
        apply Subtype.ext
        exact (Finset.card_eq_one.mp s.property).choose_spec.symm }
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  refine sum_antisym_eq_zero _ (fun i => ?_) (fun i j hij => ?_)
  · simp [e]
  · have hdisj : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr (ne_of_lt hij)
    have hdisj' : Disjoint ({j} : Finset (Fin n)) {i} := hdisj.symm
    have hun_comm : ({i} : Finset (Fin n)) ∪ {j} = {j} ∪ {i} := Finset.union_comm _ _
    simp only [e, Equiv.coe_fn_mk, hdisj, hdisj', true_and, hun_comm]
    by_cases hu : ({j} : Finset (Fin n)) ∪ {i} = u.val
    · simp only [hu, ↓reduceIte]
      have h1 : invCount ({i} : Finset (Fin n)) {j} = 0 := by
        rw [invCount_singleton_left, posIn, Finset.filter_singleton]
        simp [not_lt.mpr (le_of_lt hij)]
      have h2 : invCount ({j} : Finset (Fin n)) {i} = 1 := by
        rw [invCount_singleton_left, posIn, Finset.filter_singleton]
        simp [hij]
      rw [h1, h2, pow_zero, pow_one, one_smul, neg_one_smul, mul_comm (a ⟨{j}, _⟩) (a ⟨{i}, _⟩),
        add_neg_cancel]
    · simp only [hu, ↓reduceIte, add_zero]

/-- The graded exterior algebra `⨁_p ExtTerm k n p` packaged as a `k`-algebra. -/
structure ExtDirectSum (k : Type*) [CommRing k] (n : ℕ) where
  /-- Underlying direct sum element. -/
  toDS : ⨁ p : ℕ, ExtTerm k n p

namespace ExtDirectSum

@[ext]
theorem ext {x y : ExtDirectSum k n} (h : x.toDS = y.toDS) : x = y := by
  cases x; cases y; cases h; rfl

instance : AddCommGroup (ExtDirectSum k n) where
  add x y := ⟨x.toDS + y.toDS⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toDS⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul m x := ⟨m • x.toDS⟩
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul m x := ⟨m • x.toDS⟩
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' m x := ext (by
    change ((m.succ : ℤ) • x.toDS) = (m : ℤ) • x.toDS + x.toDS
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' m x := ext (by
    change (Int.negSucc m • x.toDS) = -((m.succ : ℤ) • x.toDS)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module k (ExtDirectSum k n) where
  smul r x := ⟨r • x.toDS⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Linear equivalence between `ExtDirectSum k n` and `⨁ p : ℕ, ExtTerm k n p`. -/
def dsEquiv (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n ≃ₗ[k] (⨁ p : ℕ, ExtTerm k n p) where
  toFun := toDS
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical inclusion of degree-`p` forms into `ExtDirectSum k n`. -/
def of (p : ℕ) : ExtTerm k n p →ₗ[k] ExtDirectSum k n :=
  (dsEquiv k n).symm.toLinearMap.comp (DirectSum.lof k ℕ (fun p => ExtTerm k n p) p)

/-- Universal property of `ExtDirectSum k n` as a direct sum of `ExtTerm k n p`. -/
def lift {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ p : ℕ, ExtTerm k n p →ₗ[k] W) : ExtDirectSum k n →ₗ[k] W :=
  (DirectSum.toModule k ℕ W φ).comp (dsEquiv k n).toLinearMap

@[simp]
theorem lift_of {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ p : ℕ, ExtTerm k n p →ₗ[k] W) (p : ℕ) (v : ExtTerm k n p) :
    lift φ (of p v) = φ p v := by
  simp [lift, of, dsEquiv]

/-- Extensionality for `k`-linear maps out of `ExtDirectSum k n` on homogeneous components. -/
theorem linearMap_ext_of {W : Type*} [AddCommGroup W] [Module k W]
    {F G : ExtDirectSum k n →ₗ[k] W}
    (h : ∀ p (v : ExtTerm k n p), F (of p v) = G (of p v)) : F = G := by
  have hds : F.comp (dsEquiv k n).symm.toLinearMap = G.comp (dsEquiv k n).symm.toLinearMap :=
    DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => h p v
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun hds x.toDS
  simpa [dsEquiv] using hx

/-- The basis element `e_s ∈ ExtDirectSum k n` for any subset `s : Finset (Fin n)`. -/
def basisElem (k : Type*) [CommRing k] {n : ℕ} (s : Finset (Fin n)) : ExtDirectSum k n :=
  of s.card (extSingle ⟨s, rfl⟩ (1 : k))

theorem of_extSingle_eq_basisElem {p : ℕ} (s : FinSubset n p) (a : k) :
    of p (extSingle s a) = a • basisElem k s.val := by
  rcases s with ⟨s, rfl⟩
  rw [basisElem, ← map_smul]
  congr 1
  funext t
  by_cases ht : t = ⟨s, rfl⟩
  · subst ht; simp
  · simp [extSingle_eq_of_ne ht]

/-- Extensionality for `k`-linear maps out of `ExtDirectSum k n` on `basisElem k s`. -/
theorem linearMap_ext {W : Type*} [AddCommGroup W] [Module k W]
    {F G : ExtDirectSum k n →ₗ[k] W}
    (h : ∀ s : Finset (Fin n), F (basisElem k s) = G (basisElem k s)) :
    F = G := by
  refine linearMap_ext_of fun p v => ?_
  have hv : v = ∑ s : FinSubset n p, v s • extSingle s (1 : k) := by
    funext t
    simp [extSingle, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul, map_smul, of_extSingle_eq_basisElem, one_smul, h s.val]

/-- Bilinear multiplication on `ExtDirectSum k n` induced by `wedgeProd`. -/
def mulBilin (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n →ₗ[k] ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
  lift fun p =>
    { toFun := fun a => lift fun q => (of (p + q)).comp (wedgeProd k n p q a)
      map_add' := fun a₁ a₂ => by
        refine linearMap_ext_of fun q b => ?_
        simp
      map_smul' := fun r a => by
        refine linearMap_ext_of fun q b => ?_
        simp }

theorem mulBilin_of (p q : ℕ) (a : ExtTerm k n p) (b : ExtTerm k n q) :
    mulBilin k n (of p a) (of q b) = of (p + q) (wedgeProd k n p q a b) := by
  simp [mulBilin]

theorem mulBilin_basisElem (s t : Finset (Fin n)) :
    mulBilin k n (basisElem k s) (basisElem k t) =
      if Disjoint s t then
        ((-1 : ℤ) ^ invCount s t) • basisElem k (s ∪ t)
      else 0 := by
  rw [basisElem, basisElem, mulBilin_of, wedgeProd_single_single]
  by_cases h : Disjoint s t
  · simp only [h, ↓reduceDIte, ↓reduceIte, map_zsmul, mul_one]
    rw [of_extSingle_eq_basisElem, one_smul]
  · simp only [h, ↓reduceDIte, ↓reduceIte, map_zero]

theorem mulBilin_assoc (x y z : ExtDirectSum k n) :
    mulBilin k n (mulBilin k n x y) z = mulBilin k n x (mulBilin k n y z) := by
  have step : ∀ s t u : Finset (Fin n),
      mulBilin k n (mulBilin k n (basisElem k s) (basisElem k t)) (basisElem k u) =
        mulBilin k n (basisElem k s) (mulBilin k n (basisElem k t) (basisElem k u)) := by
    intro s t u
    rw [mulBilin_basisElem s t, mulBilin_basisElem t u]
    by_cases hst : Disjoint s t
    · simp only [hst, ↓reduceIte, map_zsmul, LinearMap.smul_apply, mulBilin_basisElem (s ∪ t) u]
      by_cases htu : Disjoint t u
      · simp only [htu, ↓reduceIte, map_zsmul, mulBilin_basisElem s (t ∪ u)]
        by_cases hsu : Disjoint s u
        · have h1 : Disjoint (s ∪ t) u := Finset.disjoint_union_left.mpr ⟨hsu, htu⟩
          have h2 : Disjoint s (t ∪ u) := Finset.disjoint_union_right.mpr ⟨hst, hsu⟩
          simp only [h1, h2, ↓reduceIte, smul_smul, ← pow_add, Finset.union_assoc]
          rw [invCount_assoc hst htu, add_comm (invCount t u)]
        · have h1 : ¬ Disjoint (s ∪ t) u := fun h => hsu (Finset.disjoint_union_left.mp h).1
          have h2 : ¬ Disjoint s (t ∪ u) := fun h => hsu (Finset.disjoint_union_right.mp h).2
          simp only [h1, h2, ↓reduceIte, smul_zero]
      · have h1 : ¬ Disjoint (s ∪ t) u := fun h => htu (Finset.disjoint_union_left.mp h).2
        simp only [htu, h1, ↓reduceIte, smul_zero, map_zero]
    · simp only [hst, ↓reduceIte, map_zero, LinearMap.zero_apply]
      by_cases htu : Disjoint t u
      · have h2 : ¬ Disjoint s (t ∪ u) := fun h => hst (Finset.disjoint_union_right.mp h).1
        simp only [htu, ↓reduceIte, map_zsmul, mulBilin_basisElem s (t ∪ u), h2, smul_zero]
      · simp only [htu, ↓reduceIte, map_zero]
  have h1 : ∀ s t : Finset (Fin n),
      (mulBilin k n (mulBilin k n (basisElem k s) (basisElem k t))) =
        (mulBilin k n (basisElem k s)).comp (mulBilin k n (basisElem k t)) := fun s t =>
    linearMap_ext fun u => step s t u
  let L : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    ((mulBilin k n).flip z).comp ((mulBilin k n).flip y)
  let R : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    (mulBilin k n).flip (mulBilin k n y z)
  suffices hLR : L = R from LinearMap.congr_fun hLR x
  refine linearMap_ext fun s => ?_
  change mulBilin k n (mulBilin k n (basisElem k s) y) z =
    mulBilin k n (basisElem k s) (mulBilin k n y z)
  let Ly : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    ((mulBilin k n).flip z).comp (mulBilin k n (basisElem k s))
  let Ry : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    (mulBilin k n (basisElem k s)).comp ((mulBilin k n).flip z)
  suffices hLRy : Ly = Ry from LinearMap.congr_fun hLRy y
  refine linearMap_ext fun t => ?_
  exact LinearMap.congr_fun (h1 s t) z

theorem mulBilin_one_left (x : ExtDirectSum k n) :
    mulBilin k n (basisElem k ∅) x = x := by
  suffices h : mulBilin k n (basisElem k ∅) = LinearMap.id from LinearMap.congr_fun h x
  refine linearMap_ext fun s => ?_
  simp [mulBilin_basisElem]

theorem mulBilin_one_right (x : ExtDirectSum k n) :
    mulBilin k n x (basisElem k ∅) = x := by
  suffices h : (mulBilin k n).flip (basisElem k ∅) = LinearMap.id from LinearMap.congr_fun h x
  refine linearMap_ext fun s => ?_
  simp [mulBilin_basisElem]

instance : Ring (ExtDirectSum k n) :=
  { (inferInstance : AddCommGroup (ExtDirectSum k n)) with
    mul := fun x y => mulBilin k n x y
    one := basisElem k ∅
    left_distrib := fun x y z => map_add (mulBilin k n x) y z
    right_distrib := fun x y z => by
      change mulBilin k n (x + y) z = mulBilin k n x z + mulBilin k n y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x => by
      change mulBilin k n 0 x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x => map_zero (mulBilin k n x)
    mul_assoc := mulBilin_assoc
    one_mul := mulBilin_one_left
    mul_one := mulBilin_one_right }

@[simp]
theorem mul_def (x y : ExtDirectSum k n) : x * y = mulBilin k n x y := rfl

@[simp]
theorem one_def : (1 : ExtDirectSum k n) = basisElem k ∅ := rfl

instance : Algebra k (ExtDirectSum k n) :=
  Algebra.ofModule
    (fun r x y => by
      change mulBilin k n (r • x) y = r • mulBilin k n x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y => by
      change mulBilin k n x (r • y) = r • mulBilin k n x y
      rw [map_smul])

theorem basisElem_mul (s t : Finset (Fin n)) :
    basisElem k s * basisElem k t =
      if Disjoint s t then ((-1 : ℤ) ^ invCount s t) • basisElem k (s ∪ t) else 0 :=
  mulBilin_basisElem s t

/-- Graded commutativity of the exterior algebra on basis elements:
`e_s * e_t = (-1)^{|s|·|t|} e_t * e_s`. -/
theorem basisElem_mul_comm (s t : Finset (Fin n)) :
    basisElem k s * basisElem k t =
      ((-1 : ℤ) ^ (s.card * t.card)) • (basisElem k t * basisElem k s) := by
  rw [basisElem_mul s t, basisElem_mul t s]
  by_cases h : Disjoint s t
  · have h' : Disjoint t s := h.symm
    simp only [h, h', ↓reduceIte, smul_smul, ← pow_add, Finset.union_comm t s]
    have hinv := invCount_add_swap h
    have hpow : (-1 : ℤ) ^ (s.card * t.card + invCount t s) = (-1 : ℤ) ^ invCount s t := by
      have : s.card * t.card + invCount t s = invCount s t + 2 * invCount t s := by omega
      rw [this, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]
    rw [hpow]
  · have h' : ¬ Disjoint t s := fun ht => h ht.symm
    simp only [h, h', ↓reduceIte, smul_zero]

/-- Graded commutativity on homogeneous elements of degrees `p` and `q`:
`of p a * of q b = (-1)^{pq} • (of q b * of p a)`. -/
theorem of_mul_comm (p q : ℕ) (a : ExtTerm k n p) (b : ExtTerm k n q) :
    of p a * of q b = ((-1 : ℤ) ^ (p * q)) • (of q b * of p a) := by
  have ha : a = ∑ s : FinSubset n p, a s • extSingle s (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ t : FinSubset n q, b t • extSingle t (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  rw [ha, hb, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_smul, of_extSingle_eq_basisElem, one_smul, smul_mul_assoc, mul_smul_comm]
  rw [basisElem_mul_comm s.val t.val, s.property, t.property,
    smul_comm (a s) ((-1 : ℤ) ^ (p * q)), smul_comm (b t) ((-1 : ℤ) ^ (p * q)),
    smul_comm (a s) (b t)]

/-- Product of `ExteriorAlgebra.ι k (Pi.single i 1)` over a list of indices. -/
def ιListProd (k : Type*) [CommRing k] {n : ℕ} (l : List (Fin n)) :
    ExteriorAlgebra k (Fin n → k) :=
  (l.map fun i => ExteriorAlgebra.ι k (Pi.single i (1 : k))).prod

/-- Product of `ExteriorAlgebra.ι k (Pi.single i 1)` over a finset `s` in increasing order. -/
def ιFinsetProd (k : Type*) [CommRing k] {n : ℕ} (s : Finset (Fin n)) :
    ExteriorAlgebra k (Fin n → k) :=
  ιListProd k (s.sort (· ≤ ·))

theorem ι_single_mul_ιFinsetProd (i : Fin n) (s : Finset (Fin n)) :
    ExteriorAlgebra.ι k (Pi.single i (1 : k)) * ιFinsetProd k s =
      if i ∈ s then 0
      else ((-1 : ℤ) ^ posIn i s) • ιFinsetProd k (insert i s) := by
  induction hs : s.card generalizing s with
  | zero =>
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    simp [ιFinsetProd, ιListProd]
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let j := s.min' hne
    have hj_mem : j ∈ s := Finset.min'_mem s hne
    set s' := s.erase j
    have hj_not : j ∉ s' := Finset.notMem_erase j s
    have hs'_card : s'.card = m := by
      have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hj_mem
      omega
    have hj_lt : ∀ x ∈ s', j < x := fun x hx => by
      rw [Finset.mem_erase] at hx
      exact lt_of_le_of_ne (Finset.min'_le s x hx.2) (Ne.symm hx.1)
    have hsort_s : s.sort (· ≤ ·) = j :: s'.sort (· ≤ ·) := by
      have h := Finset.sort_insert (r := (· ≤ ·)) (s := s') (a := j)
        (fun x hx => le_of_lt (hj_lt x hx)) hj_not
      rwa [Finset.insert_erase hj_mem] at h
    have hprod_s : ιFinsetProd k s =
        ExteriorAlgebra.ι k (Pi.single j (1 : k)) * ιFinsetProd k s' := by
      simp [ιFinsetProd, hsort_s, ιListProd]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_not_s : i ∉ s := fun hi => not_lt.mpr (Finset.min'_le s i hi) hij
      have hpos : posIn i s = 0 := by
        rw [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        exact not_lt.mpr (le_trans (le_of_lt hij) (Finset.min'_le s x hx))
      have hsort_ins : (insert i s).sort (· ≤ ·) = i :: s.sort (· ≤ ·) :=
        Finset.sort_insert (r := (· ≤ ·)) (s := s) (a := i)
          (fun x hx => le_trans (le_of_lt hij) (Finset.min'_le s x hx)) hi_not_s
      simp only [hi_not_s, ↓reduceIte, hpos, pow_zero, one_smul, ιFinsetProd, hsort_ins, ιListProd,
        List.map_cons, List.prod_cons]
    · simp only [hj_mem, ↓reduceIte, hprod_s, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · let ei : Fin n → k := Pi.single i (1 : k)
      let ej : Fin n → k := Pi.single j (1 : k)
      have hswap : ExteriorAlgebra.ι k ei * ExteriorAlgebra.ι k ej =
          -(ExteriorAlgebra.ι k ej * ExteriorAlgebra.ι k ei) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ei ej)
      change ExteriorAlgebra.ι k ei * ιFinsetProd k s = _
      rw [hprod_s]
      change ExteriorAlgebra.ι k ei * (ExteriorAlgebra.ι k ej * ιFinsetProd k s') = _
      rw [← mul_assoc, hswap, neg_mul, mul_assoc]
      change -(ExteriorAlgebra.ι k ej * (ExteriorAlgebra.ι k (Pi.single i (1 : k)) *
        ιFinsetProd k s')) = _
      rw [ih s' hs'_card]
      by_cases hi_s' : i ∈ s'
      · have hi_s : i ∈ s := Finset.mem_of_mem_erase hi_s'
        simp only [hi_s', hi_s, ↓reduceIte, mul_zero, neg_zero]
      · have hi_s : i ∉ s := fun hi => hi_s' (Finset.mem_erase.mpr ⟨ne_of_gt hji, hi⟩)
        simp only [hi_s', hi_s, ↓reduceIte]
        rw [mul_smul_comm ((-1 : ℤ) ^ posIn i s'), ← neg_smul, ← neg_one_mul, ← pow_succ']
        have hpos : posIn i s = posIn i s' + 1 := by
          have hs_ins : s = insert j s' := (Finset.insert_erase hj_mem).symm
          rw [hs_ins, posIn_insert_of_lt hji hj_not]
        rw [hpos]
        congr 1
        have hsort_ins : (insert i s).sort (· ≤ ·) = j :: (insert i s').sort (· ≤ ·) := by
          have hj_not_ins : j ∉ insert i s' := by
            simp [ne_of_lt hji, hj_not]
          have h := Finset.sort_insert (r := (· ≤ ·)) (s := insert i s') (a := j)
            (fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact le_of_lt hji
              · exact le_of_lt (hj_lt x hx'))
            hj_not_ins
          have heq : insert j (insert i s') = insert i s := by
            rw [Finset.insert_comm, Finset.insert_erase hj_mem]
          rwa [heq] at h
        simp [ιFinsetProd, hsort_ins, ιListProd, ej]

/-- The forward `k`-linear map `ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k)` sending
`e_s` to the ordered product `ι(e_{i_1}) * ... * ι(e_{i_p})`. -/
def toExteriorLinear (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
  lift fun p =>
    { toFun := fun v => ∑ s : FinSubset n p, v s • ιFinsetProd k s.val
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

@[simp]
theorem toExteriorLinear_basisElem (s : Finset (Fin n)) :
    toExteriorLinear k n (basisElem k s) = ιFinsetProd k s := by
  unfold toExteriorLinear basisElem
  rw [lift_of]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨s, rfl⟩]
  · simp
  · intro t _ hts
    rw [extSingle_eq_of_ne hts, zero_smul]
  · intro hs
    exact absurd (Finset.mem_univ _) hs

theorem toExteriorLinear_mul_singleton (i : Fin n) (t : Finset (Fin n)) :
    toExteriorLinear k n (basisElem k {i} * basisElem k t) =
      ExteriorAlgebra.ι k (Pi.single i (1 : k)) * ιFinsetProd k t := by
  rw [basisElem_mul, ι_single_mul_ιFinsetProd, invCount_singleton_left]
  by_cases hi : i ∈ t
  · have hnd : ¬ Disjoint ({i} : Finset (Fin n)) t := by simp [hi]
    simp only [hi, hnd, ↓reduceIte, map_zero]
  · have hd : Disjoint ({i} : Finset (Fin n)) t := Finset.disjoint_singleton_left.mpr hi
    simp only [hi, hd, ↓reduceIte, map_zsmul, toExteriorLinear_basisElem, Finset.singleton_union]

theorem toExteriorLinear_mul_basisElem (s t : Finset (Fin n)) :
    toExteriorLinear k n (basisElem k s * basisElem k t) =
      toExteriorLinear k n (basisElem k s) * toExteriorLinear k n (basisElem k t) := by
  induction hs : s.card generalizing s with
  | zero =>
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    rw [toExteriorLinear_basisElem ∅, toExteriorLinear_basisElem t]
    rw [← one_def, one_mul, toExteriorLinear_basisElem t]
    simp [ιFinsetProd, ιListProd]
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hne
    have hi_mem : i ∈ s := Finset.min'_mem s hne
    set s' := s.erase i
    have hi_not : i ∉ s' := Finset.notMem_erase i s
    have hs'_card : s'.card = m := by
      have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hi_mem
      omega
    have hlt_s' : ∀ j ∈ s', i < j := fun j hj => by
      rw [Finset.mem_erase] at hj
      exact lt_of_le_of_ne (Finset.min'_le s j hj.2) (Ne.symm hj.1)
    have hpos_i : posIn i s' = 0 := by
      rw [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      exact not_lt.mpr (le_of_lt (hlt_s' j hj))
    have hdisj_i : Disjoint ({i} : Finset (Fin n)) s' := Finset.disjoint_singleton_left.mpr hi_not
    have hs_eq : basisElem k s = basisElem k {i} * basisElem k s' := by
      rw [basisElem_mul]
      simp only [hdisj_i, ↓reduceIte, invCount_singleton_left, hpos_i, pow_zero, one_smul,
        Finset.singleton_union]
      rw [Finset.insert_erase hi_mem]
    have h_step : ∀ u : Finset (Fin n),
        toExteriorLinear k n (basisElem k {i} * basisElem k u) =
          ExteriorAlgebra.ι k (Pi.single i (1 : k)) * toExteriorLinear k n (basisElem k u) := by
      intro u
      rw [toExteriorLinear_basisElem]
      exact toExteriorLinear_mul_singleton i u
    have h_left : ∀ x : ExtDirectSum k n,
        toExteriorLinear k n (basisElem k {i} * x) =
          ExteriorAlgebra.ι k (Pi.single i (1 : k)) * toExteriorLinear k n x := by
      intro x
      let L : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (toExteriorLinear k n).comp (mulBilin k n (basisElem k {i}))
      let R : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (LinearMap.mulLeft k (ExteriorAlgebra.ι k (Pi.single i (1 : k)))).comp
          (toExteriorLinear k n)
      suffices hLR : L = R from LinearMap.congr_fun hLR x
      exact linearMap_ext h_step
    rw [hs_eq, mul_assoc, h_left (basisElem k s' * basisElem k t), ih s' hs'_card, ← mul_assoc,
      ← h_left (basisElem k s')]

/-- The forward `k`-algebra homomorphism `ExtDirectSum k n →ₐ[k] ExteriorAlgebra k (Fin n → k)`. -/
def toExteriorAlgHom (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n →ₐ[k] ExteriorAlgebra k (Fin n → k) :=
  AlgHom.ofLinearMap (toExteriorLinear k n)
    (by
      rw [one_def, toExteriorLinear_basisElem]
      simp [ιFinsetProd, ιListProd])
    (fun x y => by
      let L : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (toExteriorLinear k n).comp ((mulBilin k n).flip y)
      let R : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (LinearMap.mulRight k (toExteriorLinear k n y)).comp (toExteriorLinear k n)
      suffices hLR : L = R from LinearMap.congr_fun hLR x
      refine linearMap_ext fun s => ?_
      let Ly : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (toExteriorLinear k n).comp (mulBilin k n (basisElem k s))
      let Ry : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (LinearMap.mulLeft k (toExteriorLinear k n (basisElem k s))).comp (toExteriorLinear k n)
      suffices hLRy : Ly = Ry from LinearMap.congr_fun hLRy y
      exact linearMap_ext fun t => toExteriorLinear_mul_basisElem s t)

/-- The generator map `(Fin n → k) →ₗ[k] ExtDirectSum k n`, sending `v ↦ ∑ i, v i • e_{i}`. -/
def fromVecLinear (k : Type*) [CommRing k] (n : ℕ) :
    (Fin n → k) →ₗ[k] ExtDirectSum k n where
  toFun v := ∑ i : Fin n, v i • basisElem k {i}
  map_add' v₁ v₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

/-- The square of any degree-1 element vanishes in `ExtDirectSum k n` (valid in any
characteristic, including characteristic 2). -/
theorem fromVecLinear_sq_zero (v : Fin n → k) :
    fromVecLinear k n v * fromVecLinear k n v = 0 := by
  change (∑ i : Fin n, v i • basisElem k {i}) * (∑ j : Fin n, v j • basisElem k {j}) = 0
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine sum_antisym_eq_zero
    (fun i j : Fin n => v i • v j • (basisElem k {i} * basisElem k {j}))
    (fun i => ?_) (fun i j _ => ?_)
  · rw [basisElem_mul]
    simp
  · rw [basisElem_mul_comm ({i} : Finset (Fin n)) {j}, Finset.card_singleton,
      Finset.card_singleton, mul_one, pow_one, neg_one_smul, smul_neg, smul_neg,
      smul_comm (v i) (v j), neg_add_cancel]

/-- The backward `k`-algebra homomorphism `ExteriorAlgebra k (Fin n → k) →ₐ[k] ExtDirectSum k n`
from the universal property of `ExteriorAlgebra`. -/
def fromExteriorAlgHom (k : Type*) [CommRing k] (n : ℕ) :
    ExteriorAlgebra k (Fin n → k) →ₐ[k] ExtDirectSum k n :=
  ExteriorAlgebra.lift k ⟨fromVecLinear k n, fromVecLinear_sq_zero⟩

theorem fromExteriorAlgHom_ι_single (i : Fin n) :
    fromExteriorAlgHom k n (ExteriorAlgebra.ι k (Pi.single i (1 : k))) = basisElem k {i} := by
  simp only [fromExteriorAlgHom, ExteriorAlgebra.lift_ι_apply, fromVecLinear, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The explicit `k`-algebra isomorphism `ExtDirectSum k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`. -/
def extDirectSumAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k) :=
  AlgEquiv.ofAlgHom (toExteriorAlgHom k n) (fromExteriorAlgHom k n)
    (by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      simp only [AlgHom.comp_apply, AlgHom.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, fromExteriorAlgHom, ExteriorAlgebra.lift_ι_apply,
        fromVecLinear, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      have hsingle : ∀ i : Fin n,
          toExteriorAlgHom k n (basisElem k {i}) = ExteriorAlgebra.ι k (Pi.single i (1 : k)) := by
        intro i
        change toExteriorLinear k n (basisElem k {i}) = _
        rw [toExteriorLinear_basisElem]
        simp [ιFinsetProd, ιListProd]
      simp_rw [hsingle, ← map_smul, ← map_sum]
      congr 1
      funext j
      simp [Finset.sum_apply, Pi.single_apply])
    (by
      refine AlgHom.toLinearMap_injective (linearMap_ext fun s => ?_)
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply]
      have hto : toExteriorAlgHom k n (basisElem k s) = ιFinsetProd k s :=
        toExteriorLinear_basisElem s
      rw [hto]
      clear hto
      induction hs : s.card generalizing s with
      | zero =>
        have hse : s = ∅ := Finset.card_eq_zero.mp hs
        subst hse
        simp [ιFinsetProd, ιListProd]
      | succ m ih =>
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let i := s.min' hne
        have hi_mem : i ∈ s := Finset.min'_mem s hne
        set s' := s.erase i
        have hi_not : i ∉ s' := Finset.notMem_erase i s
        have hs'_card : s'.card = m := by
          have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hi_mem
          omega
        have hi_lt : ∀ j ∈ s', i < j := fun j hj => by
          rw [Finset.mem_erase] at hj
          exact lt_of_le_of_ne (Finset.min'_le s j hj.2) (Ne.symm hj.1)
        have hsort_s : s.sort (· ≤ ·) = i :: s'.sort (· ≤ ·) := by
          have h := Finset.sort_insert (r := (· ≤ ·)) (s := s') (a := i)
            (fun j hj => le_of_lt (hi_lt j hj)) hi_not
          rwa [Finset.insert_erase hi_mem] at h
        have hprod_s : ιFinsetProd k s =
            ExteriorAlgebra.ι k (Pi.single i (1 : k)) * ιFinsetProd k s' := by
          simp [ιFinsetProd, hsort_s, ιListProd]
        rw [hprod_s, map_mul, fromExteriorAlgHom_ι_single, ih s' hs'_card, basisElem_mul]
        have hdisj : Disjoint ({i} : Finset (Fin n)) s' := Finset.disjoint_singleton_left.mpr hi_not
        have hpos : posIn i s' = 0 := by
          rw [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          exact not_lt.mpr (le_of_lt (hi_lt j hj))
        simp only [hdisj, ↓reduceIte, invCount_singleton_left, hpos, pow_zero, one_smul,
          Finset.singleton_union]
        rw [Finset.insert_erase hi_mem])

end ExtDirectSum

/-- The total graded `Ext` algebra `⨁_p KoszulExt k n p`, carrying the Yoneda/cup-product
exterior algebra structure transferred along `koszulExtEquiv`. -/
structure KoszulExtAlg (k : Type*) [CommRing k] (n : ℕ) where
  /-- Underlying direct sum element. -/
  toDS : ⨁ p : ℕ, KoszulExt k n p

namespace KoszulExtAlg

@[ext]
theorem ext {x y : KoszulExtAlg k n} (h : x.toDS = y.toDS) : x = y := by
  cases x; cases y; cases h; rfl

instance : AddCommGroup (KoszulExtAlg k n) where
  add x y := ⟨x.toDS + y.toDS⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toDS⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul m x := ⟨m • x.toDS⟩
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul m x := ⟨m • x.toDS⟩
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' m x := ext (by
    change ((m.succ : ℤ) • x.toDS) = (m : ℤ) • x.toDS + x.toDS
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' m x := ext (by
    change (Int.negSucc m • x.toDS) = -((m.succ : ℤ) • x.toDS)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module k (KoszulExtAlg k n) where
  smul r x := ⟨r • x.toDS⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Linear equivalence between `KoszulExtAlg k n` and `⨁ p : ℕ, KoszulExt k n p`. -/
def dsEquiv (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₗ[k] (⨁ p : ℕ, KoszulExt k n p) where
  toFun := toDS
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The degreewise `k`-linear equivalence `KoszulExtAlg k n ≃ₗ[k] ExtDirectSum k n`. -/
def toExtDirectSum (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₗ[k] ExtDirectSum k n :=
  let f : (⨁ p : ℕ, KoszulExt k n p) →ₗ[k] (⨁ p : ℕ, ExtTerm k n p) :=
    DirectSum.toModule k ℕ (⨁ p : ℕ, ExtTerm k n p) fun p =>
      (DirectSum.lof k ℕ (fun q => ExtTerm k n q) p).comp (koszulExtEquiv k n p).toLinearMap
  let g : (⨁ p : ℕ, ExtTerm k n p) →ₗ[k] (⨁ p : ℕ, KoszulExt k n p) :=
    DirectSum.toModule k ℕ (⨁ p : ℕ, KoszulExt k n p) fun p =>
      (DirectSum.lof k ℕ (fun q => KoszulExt k n q) p).comp
        (koszulExtEquiv k n p).symm.toLinearMap
  { toFun := fun x => ⟨f x.toDS⟩
    invFun := fun y => ⟨g y.toDS⟩
    map_add' := fun x y => ExtDirectSum.ext (map_add f x.toDS y.toDS)
    map_smul' := fun r x => ExtDirectSum.ext (map_smul f r x.toDS)
    left_inv := fun x => by
      apply KoszulExtAlg.ext
      have hgf : g.comp f = LinearMap.id :=
        DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => by simp [f, g]
      exact LinearMap.congr_fun hgf x.toDS
    right_inv := fun y => by
      apply ExtDirectSum.ext
      have hfg : f.comp g = LinearMap.id :=
        DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => by simp [f, g]
      exact LinearMap.congr_fun hfg y.toDS }

instance : Ring (KoszulExtAlg k n) :=
  { (inferInstance : AddCommGroup (KoszulExtAlg k n)) with
    mul := fun x y => (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y)
    one := (toExtDirectSum k n).symm 1
    left_distrib := fun x y z => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n (y + z)) =
        (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y) +
        (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n z)
      rw [map_add, mul_add, map_add]
    right_distrib := fun x y z => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n (x + y) * toExtDirectSum k n z) =
        (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n z) +
        (toExtDirectSum k n).symm (toExtDirectSum k n y * toExtDirectSum k n z)
      rw [map_add, add_mul, map_add]
    zero_mul := fun x => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n 0 * toExtDirectSum k n x) = 0
      rw [map_zero, zero_mul, map_zero]
    mul_zero := fun x => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n 0) = 0
      rw [map_zero, mul_zero, map_zero]
    mul_assoc := fun x y z => by
      change (toExtDirectSum k n).symm
          (toExtDirectSum k n ((toExtDirectSum k n).symm
            (toExtDirectSum k n x * toExtDirectSum k n y)) * toExtDirectSum k n z) =
        (toExtDirectSum k n).symm
          (toExtDirectSum k n x * toExtDirectSum k n ((toExtDirectSum k n).symm
            (toExtDirectSum k n y * toExtDirectSum k n z)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_assoc]
    one_mul := fun x => by
      change (toExtDirectSum k n).symm
        (toExtDirectSum k n ((toExtDirectSum k n).symm 1) * toExtDirectSum k n x) = x
      rw [LinearEquiv.apply_symm_apply, one_mul, LinearEquiv.symm_apply_apply]
    mul_one := fun x => by
      change (toExtDirectSum k n).symm
        (toExtDirectSum k n x * toExtDirectSum k n ((toExtDirectSum k n).symm 1)) = x
      rw [LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.symm_apply_apply] }

instance : Algebra k (KoszulExtAlg k n) :=
  Algebra.ofModule
    (fun r x y => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n (r • x) * toExtDirectSum k n y) =
        r • (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y)
      rw [map_smul, smul_mul_assoc, map_smul])
    (fun r x y => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n (r • y)) =
        r • (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y)
      rw [map_smul, mul_smul_comm, map_smul])

/-- The `k`-algebra equivalence `KoszulExtAlg k n ≃ₐ[k] ExtDirectSum k n`. -/
def toExtDirectSumAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₐ[k] ExtDirectSum k n :=
  AlgEquiv.ofLinearEquiv (toExtDirectSum k n) fun x y => by
    change toExtDirectSum k n ((toExtDirectSum k n).symm
      (toExtDirectSum k n x * toExtDirectSum k n y)) =
      toExtDirectSum k n x * toExtDirectSum k n y
    exact LinearEquiv.apply_symm_apply _ _

/-- The universal `k`-algebra isomorphism
`Ext^*_{k[x₁, ..., x_n]}(k, k) ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`. -/
def koszulExtAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k) :=
  (toExtDirectSumAlgEquiv k n).trans (ExtDirectSum.extDirectSumAlgEquiv k n)

end KoszulExtAlg

/-- The Koszul Euler characteristic vanishes for `n ≥ 1`:
`∑_{p=0}^n (-1)^p C(n, p) = 0`. -/
theorem koszul_euler_char {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.range (n + 1), ((-1 : ℤ) ^ p) * (n.choose p : ℤ) = 0 := by
  have h := add_pow (-1 : ℤ) (1 : ℤ) n
  have h0 : ((-1 : ℤ) + 1) ^ n = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  rw [h0] at h
  simpa [one_pow, mul_one] using h.symm

/-- The Koszul Poincaré polynomial equals `(1 + X)^n`:
`∑_{p=0}^n C(n, p) X^p = (1 + X)^n`. -/
theorem koszul_poincare_poly (k : Type*) [CommRing k] (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), Polynomial.monomial p (n.choose p : k) =
      (1 + Polynomial.X : Polynomial k) ^ n := by
  rw [add_comm (1 : Polynomial k) Polynomial.X, add_pow]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

end ExteriorAlgebraIso

end ExoticS4.PolynomialKoszulExterior
