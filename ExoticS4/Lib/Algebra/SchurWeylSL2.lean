/-
Fundamental theorem of `sl₂`-invariant theory, noncrossing matching basis, `sl₂`-equivariant
bending isomorphism, Temperley–Lieb Schur–Weyl duality, and Kauffman loop-counting inner product
(Paper X §4, §7.2).
-/
module

public import ExoticS4.Lib.Algebra.ClebschGordanSL2
public import ExoticS4.Lib.Algebra.TemperleyLiebAction
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Logic.Relation

/-!
# Fundamental Theorem of `sl₂`-Invariant Theory and Temperley–Lieb Schur–Weyl Duality

This pure-Mathlib module develops the classical First Fundamental Theorem of `sl₂`-invariant
theory on tensor powers `V^{⊗ n}` of the standard 2-dimensional representation `V = k²`, together
with Temperley–Lieb Schur–Weyl duality and the Kauffman loop-counting inner product
(Paper X §4, §7.2).

## Main definitions and results

1. **Noncrossing matchings & Catalan enumeration (`NoncrossingMatching`,
   `card_noncrossingMatching`)**:
   * `NoncrossingMatching m`: fixed-point-free noncrossing involutions on `Fin (2 * m)`, with
     canonical opposite-parity property `NoncrossingMatching.partner_parity` and Catalan
     decomposition `NoncrossingMatching.succEquiv`, yielding
     `Fintype.card (NoncrossingMatching m) = catalan m`.
   * `leadingWord M`: canonical Dyck word (`false` at opening endpoints, `true` at closing
     endpoints), proved injective (`leadingWord_injective`) and strictly weight-maximizing on the
     support of `matchingTensor k M`.

2. **First Fundamental Theorem for `sl₂` (`matchingTensor`,
   `matchingTensor_leadingWord_linearIndependent`, `sl2InvBasisNoncrossingMatching`)**:
   * `matchingTensor k M : TensorPower k (2 * m)`: product of `sl₂`-invariant symplectic tensors
     `e_false ⊗ e_true - e_true ⊗ e_false` along the even-to-odd oriented arcs of `M`.
   * `mem_invariants_matchingTensor`: every `matchingTensor k M` lies in `sl2Invariants k (2 * m)`.
   * `matchingTensor_leadingWord_linearIndependent`: over ANY commutative ring `k`, the family
     `matchingTensor k` is `LinearIndependent k`.
   * `sl2InvBasisNoncrossingMatching`: over a characteristic-zero field `K`, the noncrossing
     matching tensors form an explicit `Basis (NoncrossingMatching m) K (sl2Invariants K (2 * m))`.

3. **Bending equivalence and planar tangle diagrams (`bendEquiv`, `sl2EndSubalgebra`,
   `tangleDiagramOp`, `sl2EndBasisTangleDiagramOp`)**:
   * `bendEquiv k n : Module.End k (TensorPower k n) ≃ₗ[k] TensorPower k (2 * n)` intertwines the
     commutator `sl₂`-action `[X, -]` with the tensor-power `sl₂`-action on `V^{⊗ 2n}`, inducing
     `sl2EndEquivInvariants : sl2EndSubalgebra k n ≃ₗ[k] sl2Invariants k (2 * n)`.
   * `tangleDiagramOp k M := (bendEquiv k n).symm (matchingTensor k M)` forms a `Basis` of
     `sl2EndSubalgebra K n`, whose dimension is `catalan n`.

4. **Temperley–Lieb Schur–Weyl duality (`tangleDiagramOp_mem_tlSubalgebra`,
   `tlSubalgebra_eq_sl2EndSubalgebra`)**:
   * Over any commutative ring `k`, every `tangleDiagramOp k M` lies in `tlSubalgebra k n` via an
     explicit factorization `± (permOp σ * E_r * permOp τ)`.
   * Over any characteristic-zero field `K`, `tlSubalgebra K n = sl2EndSubalgebra K n`.

5. **Loop-counting inner product (`sympPairing`, `numLoops`, `matchingPairing_eq_two_pow_loops`)**:
   * `sympPairing k m` is the `sl₂`-invariant tensor-power symplectic pairing on `TensorPower k m`.
   * For any `M₁ M₂ : NoncrossingMatching m`,
     `sympPairing k (2 * m) (matchingTensor k M₁) (matchingTensor k M₂) = (2 : k) ^ numLoops M₁ M₂`.
-/

@[expose] public noncomputable section

open Finset ExoticS4.ClebschGordanSL2 ExoticS4.TemperleyLiebAction

namespace ExoticS4.SchurWeylSL2

/-! ### Section 1: Compatibility of `sl₂`-Operators, Invariants, and Commutant Subalgebra -/

section Compatibility

variable (k : Type*) [CommRing k]

/-- `ClebschGordanSL2.opE` agrees identically with `TemperleyLiebAction.sl2EOp`. -/
theorem opE_eq_sl2EOp (n : ℕ) : opE k n = sl2EOp k n := by
  apply end_ext
  intro f u
  rw [opE_apply]
  simp only [sl2EOp, lieMatOp, LinearMap.sum_apply, Finset.sum_apply, factorMatOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hu : u i <;> simp

/-- `ClebschGordanSL2.opF` agrees identically with `TemperleyLiebAction.sl2FOp`. -/
theorem opF_eq_sl2FOp (n : ℕ) : opF k n = sl2FOp k n := by
  apply end_ext
  intro f u
  rw [opF_apply]
  simp only [sl2FOp, lieMatOp, LinearMap.sum_apply, Finset.sum_apply, factorMatOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hu : u i <;> simp

/-- `ClebschGordanSL2.opH` agrees identically with `TemperleyLiebAction.sl2HOp`. -/
theorem opH_eq_sl2HOp (n : ℕ) : opH k n = sl2HOp k n := by
  apply end_ext
  intro f u
  simp only [opH, sl2HOp, lieMatOp, LinearMap.sum_apply, Finset.sum_apply, siteH,
    LinearMap.coe_mk, AddHom.coe_mk, factorMatOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases hu : u i
  · have hupd : Function.update u i false = u := Function.update_eq_self_iff.mpr hu.symm
    simp [hupd]
  · have hupd : Function.update u i true = u := Function.update_eq_self_iff.mpr hu.symm
    simp [hupd]

/-- The `sl₂`-invariant subspace `ker opE ⊓ ker opF ⊓ ker opH` inside `TensorPower k n`. -/
def sl2Invariants (n : ℕ) : Submodule k (TensorPower k n) :=
  LinearMap.ker (opE k n) ⊓ LinearMap.ker (opF k n) ⊓ LinearMap.ker (opH k n)

theorem mem_sl2Invariants {n : ℕ} {f : TensorPower k n} :
    f ∈ sl2Invariants k n ↔ opE k n f = 0 ∧ opF k n f = 0 ∧ opH k n f = 0 := by
  simp only [sl2Invariants, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- The `sl₂`-commutant subalgebra of `End_k(V^{⊗ n})`, consisting of endomorphisms commuting
with `opE`, `opF`, and `opH`. -/
def sl2EndSubalgebra (n : ℕ) : Subalgebra k (Module.End k (TensorPower k n)) where
  carrier := {T | T * opE k n = opE k n * T ∧
                  T * opF k n = opF k n * T ∧
                  T * opH k n = opH k n * T}
  mul_mem' {S T} hS hT := by
    rcases hS with ⟨hSE, hSF, hSH⟩
    rcases hT with ⟨hTE, hTF, hTH⟩
    exact ⟨by rw [mul_assoc, hTE, ← mul_assoc, hSE, mul_assoc],
           by rw [mul_assoc, hTF, ← mul_assoc, hSF, mul_assoc],
           by rw [mul_assoc, hTH, ← mul_assoc, hSH, mul_assoc]⟩
  one_mem' := by simp
  add_mem' {S T} hS hT := by
    rcases hS with ⟨hSE, hSF, hSH⟩
    rcases hT with ⟨hTE, hTF, hTH⟩
    exact ⟨by rw [add_mul, mul_add, hSE, hTE],
           by rw [add_mul, mul_add, hSF, hTF],
           by rw [add_mul, mul_add, hSH, hTH]⟩
  zero_mem' := by simp
  algebraMap_mem' r := by
    simp [Algebra.algebraMap_eq_smul_one]

theorem mem_sl2EndSubalgebra {n : ℕ} {T : Module.End k (TensorPower k n)} :
    T ∈ sl2EndSubalgebra k n ↔
      T * opE k n = opE k n * T ∧ T * opF k n = opF k n * T ∧ T * opH k n = opH k n * T :=
  Iff.rfl

/-- Every Temperley–Lieb operator commutes with the `sl₂`-action:
`tlSubalgebra k n ≤ sl2EndSubalgebra k n`. -/
theorem tlSubalgebra_le_sl2EndSubalgebra (n : ℕ) :
    tlSubalgebra k n ≤ sl2EndSubalgebra k n := by
  rw [tlSubalgebra, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  change cupCapOp k n i ∈ sl2EndSubalgebra k n
  rw [mem_sl2EndSubalgebra, opE_eq_sl2EOp, opF_eq_sl2FOp, opH_eq_sl2HOp]
  exact ⟨cupCapOp_comm_sl2E k n i, cupCapOp_comm_sl2F k n i, cupCapOp_comm_sl2H k n i⟩

end Compatibility

/-! ### Section 2: Noncrossing Matchings, Parity, Leading Words, and Catalan Enumeration -/

section NoncrossingMatchings

/-- A noncrossing perfect matching on `Fin (2 * m)`, represented as a fixed-point-free involution
`partner` with no crossing arcs `a < b < partner a < partner b` or
`partner b < a < b < partner a`. -/
@[ext]
structure NoncrossingMatching (m : ℕ) where
  /-- The partner involution sending each vertex to its matched partner. -/
  partner : Fin (2 * m) → Fin (2 * m)
  /-- `partner` is an involution. -/
  involutive : Function.Involutive partner
  /-- `partner` has no fixed points. -/
  no_fixed : ∀ i, partner i ≠ i
  /-- Noncrossing condition: any vertex strictly inside an arc `(a, partner a)` has its partner
  strictly inside `(a, partner a)`. -/
  noncrossing : ∀ a b, a < b → b < partner a → a < partner b ∧ partner b < partner a

namespace NoncrossingMatching

@[simp]
theorem partner_partner {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    M.partner (M.partner i) = i :=
  M.involutive i

theorem partner_injective {m : ℕ} (M : NoncrossingMatching m) :
    Function.Injective M.partner :=
  M.involutive.injective

/-- The canonical bijection `Equiv.Perm (Fin (2 * m))` associated to `M.partner`. -/
def partnerEquiv {m : ℕ} (M : NoncrossingMatching m) : Equiv.Perm (Fin (2 * m)) :=
  M.involutive.toPerm

@[simp]
theorem partnerEquiv_apply {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    M.partnerEquiv i = M.partner i := rfl

@[simp]
theorem partnerEquiv_symm {m : ℕ} (M : NoncrossingMatching m) :
    M.partnerEquiv.symm = M.partnerEquiv := rfl

instance instDecidableEq (m : ℕ) : DecidableEq (NoncrossingMatching m) := fun M₁ M₂ =>
  decidable_of_iff (M₁.partner = M₂.partner)
    ⟨fun h => NoncrossingMatching.ext h, fun h => congrArg NoncrossingMatching.partner h⟩

/-- Embedding of `NoncrossingMatching m` into functions `Fin (2 * m) → Fin (2 * m)`. -/
def toSubtype (m : ℕ) :
    NoncrossingMatching m ≃
      {f : Fin (2 * m) → Fin (2 * m) //
        Function.Involutive f ∧ (∀ i, f i ≠ i) ∧
        (∀ a b, a < b → b < f a → a < f b ∧ f b < f a)} where
  toFun M := ⟨M.partner, M.involutive, M.no_fixed, M.noncrossing⟩
  invFun f := ⟨f.val, f.property.1, f.property.2.1, f.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (m : ℕ) : Fintype (NoncrossingMatching m) := by
  classical
  exact Fintype.ofEquiv _ (toSubtype m).symm

/-- The canonical nested ("rainbow" / identity tangle) matching pairing `i` with `2 * m - 1 - i`. -/
def idMatching (m : ℕ) : NoncrossingMatching m where
  partner i := ⟨2 * m - 1 - i.val, by omega⟩
  involutive i := by ext; dsimp; omega
  no_fixed i h := by have := congrArg Fin.val h; dsimp at this; omega
  noncrossing a b hab hba := by
    have h1 : a.val < b.val := hab
    have h2 : b.val < 2 * m - 1 - a.val := hba
    exact ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩

instance instNonempty (m : ℕ) : Nonempty (NoncrossingMatching m) := ⟨idMatching m⟩

instance instUniqueZero : Unique (NoncrossingMatching 0) where
  default := idMatching 0
  uniq M := by ext i; exact Fin.elim0 i

/-- Any finset of `Fin N` admitting a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_invol {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hnf : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  let Slo := S.filter fun x => x < f x
  let Shi := S.filter fun x => f x < x
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact lt_asymm h1 h2
  have hunion : Slo ∪ Shi = S := by
    ext x
    simp only [Slo, Shi, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_trichotomy x (f x) with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd heq.symm (hnf x hx)
      · exact Or.inr ⟨hx, hgt⟩
  have hcard_eq : Slo.card = Shi.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [Slo, Shi, mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hinv x hx.1]; exact hx.2⟩
    · intro x hx y hy hxy
      have hxS : x ∈ S := (mem_filter.mp hx).1
      have hyS : y ∈ S := (mem_filter.mp hy).1
      rw [← hinv x hxS, ← hinv y hyS, hxy]
    · intro y hy
      simp only [Slo, Shi, mem_filter] at hy ⊢
      exact ⟨f y, ⟨hmem y hy.1, by rw [hinv y hy.1]; exact hy.2⟩, hinv y hy.1⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨Shi.card, rfl⟩

/-- Every arc of a noncrossing matching connects an even index to an odd index. -/
theorem partner_parity {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    (M.partner i).val % 2 ≠ i.val % 2 := by
  suffices hlt : ∀ a : Fin (2 * m), a < M.partner a → (M.partner a).val % 2 ≠ a.val % 2 by
    rcases lt_trichotomy i (M.partner i) with h1 | h2 | h3
    · exact hlt i h1
    · exact absurd h2.symm (M.no_fixed i)
    · have h := hlt (M.partner i) (by rwa [M.partner_partner])
      rw [M.partner_partner] at h
      exact h.symm
  intro a ha
  let S : Finset (Fin (2 * m)) := univ.filter fun x => a < x ∧ x < M.partner a
  have heven : Even S.card := by
    refine even_card_of_invol S M.partner ?_ (fun x _ => M.partner_partner x)
      (fun x _ => M.no_fixed x)
    intro x hx
    simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
    exact M.noncrossing a x hx.1 hx.2
  have hcard : S.card = (M.partner a).val - a.val - 1 := by
    have hbij : S.card = (Finset.Ioo a.val (M.partner a).val).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        simp only [S, mem_filter, mem_univ, true_and] at hx
        exact Finset.mem_Ioo.mpr ⟨hx.1, hx.2⟩
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨hk.1, hk.2⟩
    rw [hbij, Nat.card_Ioo]
  rw [hcard] at heven
  rcases heven with ⟨r, hr⟩
  have hlt_val : a.val < (M.partner a).val := ha
  omega

/-- The `i`-th even vertex `2 * i` in `Fin (2 * m)`. -/
def evenIdx {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by omega⟩

@[simp]
theorem evenIdx_val {m : ℕ} (i : Fin m) : (evenIdx i).val = 2 * i.val := rfl

theorem evenIdx_injective (m : ℕ) : Function.Injective (evenIdx (m := m)) := by
  intro i j hij
  have := congrArg Fin.val hij
  exact Fin.ext (by simp at this; omega)

theorem partner_evenIdx_mod_two {m : ℕ} (M : NoncrossingMatching m) (i : Fin m) :
    (M.partner (evenIdx i)).val % 2 = 1 := by
  have h := M.partner_parity (evenIdx i)
  have he : (evenIdx i).val % 2 = 0 := by simp [evenIdx]
  omega

theorem evenIdx_ne_partner_evenIdx {m : ℕ} (M : NoncrossingMatching m) (i j : Fin m) :
    evenIdx i ≠ M.partner (evenIdx j) := by
  intro h
  have h1 := M.partner_evenIdx_mod_two j
  have h2 : (evenIdx i).val % 2 = 0 := by simp [evenIdx]
  rw [← h] at h1
  omega

/-- Bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` pairing `Sum.inl i ↦ 2 * i` and
`Sum.inr i ↦ M.partner (2 * i)`. -/
def arcSplitEquiv {m : ℕ} (M : NoncrossingMatching m) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun s := match s with
    | Sum.inl i => evenIdx i
    | Sum.inr i => M.partner (evenIdx i)
  invFun j :=
    if h : j.val % 2 = 0 then
      Sum.inl ⟨j.val / 2, by omega⟩
    else
      Sum.inr ⟨(M.partner j).val / 2, by omega⟩
  left_inv s := by
    cases s with
    | inl i =>
      simp [evenIdx]
    | inr i =>
      have ho : (M.partner (evenIdx i)).val % 2 ≠ 0 := by
        have := M.partner_evenIdx_mod_two i; omega
      simp only [ho, ↓reduceDIte, M.partner_partner, evenIdx_val]
      congr 1; ext; dsimp; omega
  right_inv j := by
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by simp [evenIdx]; omega)
    · simp only [h, ↓reduceDIte]
      have hp : (M.partner j).val % 2 = 0 := by
        have := M.partner_parity j; omega
      have heq : evenIdx (⟨(M.partner j).val / 2, by omega⟩ : Fin m) = M.partner j :=
        Fin.ext (by simp [evenIdx]; omega)
      rw [heq, M.partner_partner]

/-! #### Catalan Decomposition of `NoncrossingMatching (m + 1)` -/

/-- Index `i : Fin (m + 1)` determined by `M.partner 0 = 2 * i + 1`. -/
def zeroPartnerHalf {m : ℕ} (M : NoncrossingMatching (m + 1)) : Fin (m + 1) :=
  ⟨(M.partner 0).val / 2, by omega⟩

theorem partner_zero_val {m : ℕ} (M : NoncrossingMatching (m + 1)) :
    (M.partner 0).val = 2 * (M.zeroPartnerHalf).val + 1 := by
  have h := M.partner_parity 0
  have h0 : (0 : Fin (2 * (m + 1))).val % 2 = 0 := by simp
  dsimp [zeroPartnerHalf]
  omega

/-- Left sub-matching inside `(0, M.partner 0)`. -/
def leftSub {m : ℕ} (M : NoncrossingMatching (m + 1)) :
    NoncrossingMatching (M.zeroPartnerHalf).val where
  partner x :=
    have hp := M.partner_zero_val
    have hx1 : (0 : Fin (2 * (m + 1))) < ⟨x.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by simp)
    have hx2 : (⟨x.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hnc := M.noncrossing 0 ⟨x.val + 1, by omega⟩ hx1 hx2
    ⟨(M.partner ⟨x.val + 1, by omega⟩).val - 1, by
      have hlt : (M.partner ⟨x.val + 1, by omega⟩).val < (M.partner 0).val := hnc.2
      omega⟩
  involutive x := by
    have hp := M.partner_zero_val
    have hx1 : (0 : Fin (2 * (m + 1))) < ⟨x.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by simp)
    have hx2 : (⟨x.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hnc := M.noncrossing 0 ⟨x.val + 1, by omega⟩ hx1 hx2
    have hpos : 0 < (M.partner ⟨x.val + 1, by omega⟩).val := hnc.1
    have heq : (⟨(M.partner ⟨x.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin (2 * (m + 1))) =
        M.partner ⟨x.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    ext
    dsimp only
    rw [heq, M.partner_partner]
    rfl
  no_fixed x h := by
    have hp := M.partner_zero_val
    have hx1 : (0 : Fin (2 * (m + 1))) < ⟨x.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by simp)
    have hx2 : (⟨x.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpos : 0 < (M.partner ⟨x.val + 1, by omega⟩).val :=
      (M.noncrossing 0 ⟨x.val + 1, by omega⟩ hx1 hx2).1
    have hv : (M.partner ⟨x.val + 1, by omega⟩).val - 1 = x.val := congrArg Fin.val h
    exact M.no_fixed ⟨x.val + 1, by omega⟩ (Fin.ext (by dsimp; omega))
  noncrossing a b hab hba := by
    have hp := M.partner_zero_val
    have ha1 : (0 : Fin (2 * (m + 1))) < ⟨a.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by simp)
    have ha2 : (⟨a.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpa_pos : 0 < (M.partner ⟨a.val + 1, by omega⟩).val :=
      (M.noncrossing 0 ⟨a.val + 1, by omega⟩ ha1 ha2).1
    have hb1 : (0 : Fin (2 * (m + 1))) < ⟨b.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by simp)
    have hb2 : (⟨b.val + 1, by omega⟩ : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpb_pos : 0 < (M.partner ⟨b.val + 1, by omega⟩).val :=
      (M.noncrossing 0 ⟨b.val + 1, by omega⟩ hb1 hb2).1
    have hba' : b.val < (M.partner ⟨a.val + 1, by omega⟩).val - 1 := hba
    have hnc := M.noncrossing ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    have h1 : a.val + 1 < (M.partner ⟨b.val + 1, by omega⟩).val := hnc.1
    have h2 : (M.partner ⟨b.val + 1, by omega⟩).val < (M.partner ⟨a.val + 1, by omega⟩).val := hnc.2
    exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩

/-- Helper: vertices strictly above `M.partner 0` have partners strictly above `M.partner 0`. -/
theorem partner_gt_partner_zero {m : ℕ} (M : NoncrossingMatching (m + 1))
    {y : Fin (2 * (m + 1))} (hy : M.partner 0 < y) : M.partner 0 < M.partner y := by
  rcases lt_trichotomy (M.partner y) (M.partner 0) with hlt | heq | hgt
  · by_cases h0 : M.partner y = 0
    · have : y = M.partner 0 := by rw [← M.partner_partner y, h0]
      exact absurd this (ne_of_gt hy)
    · have h0lt : (0 : Fin (2 * (m + 1))) < M.partner y :=
        Fin.pos_of_ne_zero h0
      have hnc := M.noncrossing 0 (M.partner y) h0lt hlt
      rw [M.partner_partner] at hnc
      exact absurd hnc.2 (not_lt.mpr (le_of_lt hy))
  · have : y = 0 := by rw [← M.partner_partner y, heq, M.partner_partner]
    have hpos : (0 : Fin (2 * (m + 1))) < M.partner 0 :=
      Fin.pos_of_ne_zero (M.no_fixed 0)
    exact absurd (this ▸ hy) (lt_asymm hpos)
  · exact hgt

/-- Right sub-matching above `M.partner 0`. -/
def rightSub {m : ℕ} (M : NoncrossingMatching (m + 1)) :
    NoncrossingMatching (m - (M.zeroPartnerHalf).val) where
  partner y :=
    have hp := M.partner_zero_val
    have hy : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpy : (M.partner 0).val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val :=
      M.partner_gt_partner_zero hy
    ⟨(M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val -
      (2 * (M.zeroPartnerHalf).val + 2), by omega⟩
  involutive y := by
    have hp := M.partner_zero_val
    have hy : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpy : (M.partner 0).val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val :=
      M.partner_gt_partner_zero hy
    have heq : (⟨2 * (M.zeroPartnerHalf).val + 2 +
        ((M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val -
          (2 * (M.zeroPartnerHalf).val + 2)), by omega⟩ : Fin (2 * (m + 1))) =
        M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    ext
    dsimp only
    rw [heq, M.partner_partner]
    dsimp
    omega
  no_fixed y h := by
    have hp := M.partner_zero_val
    have hy : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpy : (M.partner 0).val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val :=
      M.partner_gt_partner_zero hy
    have hv : (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩).val -
        (2 * (M.zeroPartnerHalf).val + 2) = y.val := congrArg Fin.val h
    exact M.no_fixed ⟨2 * (M.zeroPartnerHalf).val + 2 + y.val, by omega⟩
      (Fin.ext (by dsimp; omega))
  noncrossing a b hab hba := by
    have hp := M.partner_zero_val
    have ha : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hb : M.partner 0 < ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hpa : (M.partner 0).val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩).val :=
      M.partner_gt_partner_zero ha
    have hpb : (M.partner 0).val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩).val :=
      M.partner_gt_partner_zero hb
    have hba' : b.val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩).val -
          (2 * (M.zeroPartnerHalf).val + 2) := hba
    have hnc := M.noncrossing
      ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩
      ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))
    have h1 : 2 * (M.zeroPartnerHalf).val + 2 + a.val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩).val := hnc.1
    have h2 : (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + b.val, by omega⟩).val <
        (M.partner ⟨2 * (M.zeroPartnerHalf).val + 2 + a.val, by omega⟩).val := hnc.2
    exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩

/-- Assemble a `NoncrossingMatching (m + 1)` from `i : Fin (m + 1)`, a matching on `i` pairs
nested under `(0, 2i + 1)`, and a matching on `m - i` pairs to the right of `2i + 1`. -/
def glue {m : ℕ} (i : Fin (m + 1)) (M₁ : NoncrossingMatching i.val)
    (M₂ : NoncrossingMatching (m - i.val)) : NoncrossingMatching (m + 1) where
  partner x :=
    if h0 : x.val = 0 then ⟨2 * i.val + 1, by omega⟩
    else if h1 : x.val < 2 * i.val + 1 then
      ⟨(M₁.partner ⟨x.val - 1, by omega⟩).val + 1, by omega⟩
    else if h2 : x.val = 2 * i.val + 1 then 0
    else
      ⟨2 * i.val + 2 + (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val, by omega⟩
  involutive x := by
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]
      have hne0 : 2 * i.val + 1 ≠ 0 := by omega
      have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
      simp only [hne0, hnlt, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases h1 : x.val < 2 * i.val + 1
      · simp only [h0, h1, ↓reduceDIte]
        have hp_lt := (M₁.partner ⟨x.val - 1, by omega⟩).isLt
        have hne0 : (M₁.partner ⟨x.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
        have hlt1 : (M₁.partner ⟨x.val - 1, by omega⟩).val + 1 < 2 * i.val + 1 := by omega
        simp only [hne0, hlt1, ↓reduceDIte]
        have heq : (⟨(M₁.partner ⟨x.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin (2 * i.val)) =
            M₁.partner ⟨x.val - 1, by omega⟩ := Fin.ext (by dsimp)
        ext; dsimp only; rw [heq, M₁.partner_partner]; dsimp; omega
      · by_cases h2 : x.val = 2 * i.val + 1
        · simp only [h2, ↓reduceDIte]
          have hne0 : 2 * i.val + 1 ≠ 0 := by omega
          have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
          simp only [hne0, hnlt, ↓reduceDIte]
          ext; simp [h2]
        · simp only [h0, h1, h2, ↓reduceDIte]
          have hne0 : 2 * i.val + 2 +
              (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val ≠ 0 := by omega
          have hnlt : ¬ (2 * i.val + 2 +
              (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val < 2 * i.val + 1) := by omega
          have hne2 : 2 * i.val + 2 +
              (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val ≠ 2 * i.val + 1 := by omega
          simp only [hne0, hnlt, hne2, ↓reduceDIte]
          have heq : (⟨2 * i.val + 2 +
              (M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩).val - (2 * i.val + 2), by omega⟩ :
              Fin (2 * (m - i.val))) = M₂.partner ⟨x.val - (2 * i.val + 2), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          ext; dsimp only; rw [heq, M₂.partner_partner]; dsimp; omega
  no_fixed x h := by
    have hv := congrArg Fin.val h
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte] at hv; omega
    · by_cases h1 : x.val < 2 * i.val + 1
      · simp only [h0, h1, ↓reduceDIte] at hv
        exact M₁.no_fixed ⟨x.val - 1, by omega⟩ (Fin.ext (by dsimp; omega))
      · by_cases h2 : x.val = 2 * i.val + 1
        · simp only [h2, ↓reduceDIte] at hv
          have hne0 : 2 * i.val + 1 ≠ 0 := by omega
          have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
          simp only [hne0, hnlt, ↓reduceDIte, Fin.val_zero] at hv
          omega
        · simp only [h0, h1, h2, ↓reduceDIte] at hv
          exact M₂.no_fixed ⟨x.val - (2 * i.val + 2), by omega⟩ (Fin.ext (by dsimp; omega))
  noncrossing a b hab hba := by
    have hab' : a.val < b.val := hab
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceDIte] at hba ⊢
      have hba' : b.val < 2 * i.val + 1 := hba
      have hb0 : b.val ≠ 0 := by omega
      simp only [hb0, hba', ↓reduceDIte]
      have hplt := (M₁.partner ⟨b.val - 1, by omega⟩).isLt
      exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    · by_cases ha1 : a.val < 2 * i.val + 1
      · simp only [ha0, ha1, ↓reduceDIte] at hba ⊢
        have hpa_lt := (M₁.partner ⟨a.val - 1, by omega⟩).isLt
        have hba' : b.val < (M₁.partner ⟨a.val - 1, by omega⟩).val + 1 := hba
        have hb0 : b.val ≠ 0 := by omega
        have hb1 : b.val < 2 * i.val + 1 := by omega
        simp only [hb0, hb1, ↓reduceDIte]
        have hnc := M₁.noncrossing ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        have h1 : a.val - 1 < (M₁.partner ⟨b.val - 1, by omega⟩).val := hnc.1
        have h2 : (M₁.partner ⟨b.val - 1, by omega⟩).val <
            (M₁.partner ⟨a.val - 1, by omega⟩).val := hnc.2
        exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
      · by_cases ha2 : a.val = 2 * i.val + 1
        · simp only [ha2, ↓reduceDIte] at hba
          have hne0 : 2 * i.val + 1 ≠ 0 := by omega
          have hnlt : ¬ (2 * i.val + 1 < 2 * i.val + 1) := by omega
          simp only [hne0, hnlt, ↓reduceDIte] at hba
          simp at hba
        · simp only [ha0, ha1, ha2, ↓reduceDIte] at hba ⊢
          have hba' : b.val < 2 * i.val + 2 +
              (M₂.partner ⟨a.val - (2 * i.val + 2), by omega⟩).val := hba
          have hb0 : b.val ≠ 0 := by omega
          have hb1 : ¬ (b.val < 2 * i.val + 1) := by omega
          have hb2 : b.val ≠ 2 * i.val + 1 := by omega
          simp only [hb0, hb1, hb2, ↓reduceDIte]
          have hnc := M₂.noncrossing
            ⟨a.val - (2 * i.val + 2), by omega⟩
            ⟨b.val - (2 * i.val + 2), by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          have h1 : a.val - (2 * i.val + 2) <
              (M₂.partner ⟨b.val - (2 * i.val + 2), by omega⟩).val := hnc.1
          have h2 : (M₂.partner ⟨b.val - (2 * i.val + 2), by omega⟩).val <
              (M₂.partner ⟨a.val - (2 * i.val + 2), by omega⟩).val := hnc.2
          exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩

/-- Catalan recursion bijection:
`NoncrossingMatching (m + 1) ≃
  Σ i : Fin (m + 1), NoncrossingMatching i × NoncrossingMatching (m - i)`. -/
def succEquiv (m : ℕ) :
    NoncrossingMatching (m + 1) ≃
      Σ i : Fin (m + 1), NoncrossingMatching i.val × NoncrossingMatching (m - i.val) where
  toFun M := ⟨M.zeroPartnerHalf, M.leftSub, M.rightSub⟩
  invFun p := glue p.1 p.2.1 p.2.2
  left_inv M := by
    ext x
    have hp := M.partner_zero_val
    dsimp only [glue, leftSub, rightSub]
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]
      have hx : x = 0 := Fin.ext h0
      rw [hx]; omega
    · by_cases h1 : x.val < 2 * (M.zeroPartnerHalf).val + 1
      · simp only [h0, h1, ↓reduceDIte]
        have hx1 : (0 : Fin (2 * (m + 1))) < x := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
        have hx2 : x < M.partner 0 := Fin.lt_def.mpr (by omega)
        have hpos : 0 < (M.partner x).val := (M.noncrossing 0 x hx1 hx2).1
        have heq : (⟨x.val - 1 + 1, by omega⟩ : Fin (2 * (m + 1))) = x := Fin.ext (by dsimp; omega)
        rw [heq]; omega
      · by_cases h2 : x.val = 2 * (M.zeroPartnerHalf).val + 1
        · simp only [h2, ↓reduceDIte]
          have hne0 : 2 * (M.zeroPartnerHalf).val + 1 ≠ 0 := by omega
          have hnlt : ¬ (2 * (M.zeroPartnerHalf).val + 1 < 2 * (M.zeroPartnerHalf).val + 1) := by
            omega
          simp only [hne0, hnlt, ↓reduceDIte]
          have hx : x = M.partner 0 := Fin.ext (by omega)
          rw [hx, M.partner_partner]
        · simp only [h0, h1, h2, ↓reduceDIte]
          have hx : M.partner 0 < x := Fin.lt_def.mpr (by omega)
          have hpx : (M.partner 0).val < (M.partner x).val := M.partner_gt_partner_zero hx
          have heq : (⟨2 * (M.zeroPartnerHalf).val + 2 +
              (x.val - (2 * (M.zeroPartnerHalf).val + 2)), by omega⟩ : Fin (2 * (m + 1))) = x :=
            Fin.ext (by dsimp; omega)
          rw [heq]; omega
  right_inv p := by
    rcases p with ⟨i, M₁, M₂⟩
    have hi : (glue i M₁ M₂).zeroPartnerHalf = i := by
      ext; dsimp [zeroPartnerHalf, glue]; omega
    refine Sigma.ext hi ?_
    change HEq ((glue i M₁ M₂).leftSub, (glue i M₁ M₂).rightSub) (M₁, M₂)
    have hheq : ∀ (j : Fin (m + 1)) (h : j = i)
        (A : NoncrossingMatching j.val × NoncrossingMatching (m - j.val)),
        (∀ x : Fin (2 * j.val),
          (A.1.partner x).val = (M₁.partner ⟨x.val, by rw [← h]; exact x.isLt⟩).val) →
        (∀ y : Fin (2 * (m - j.val)),
          (A.2.partner y).val = (M₂.partner ⟨y.val, by rw [← h]; exact y.isLt⟩).val) →
        HEq A (M₁, M₂) := by
      rintro j rfl ⟨A₁, A₂⟩ h1 h2
      rw [heq_iff_eq]
      exact Prod.ext (NoncrossingMatching.ext (funext fun x => Fin.ext (h1 x)))
        (NoncrossingMatching.ext (funext fun y => Fin.ext (h2 y)))
    refine hheq _ hi _ (fun x => ?_) (fun y => ?_)
    · have hi_val : (glue i M₁ M₂).zeroPartnerHalf.val = i.val := congrArg Fin.val hi
      have hx_lt : x.val < 2 * i.val := by have := x.isLt; omega
      dsimp only [leftSub, glue]
      have hne0 : x.val + 1 ≠ 0 := by omega
      have hlt1 : x.val + 1 < 2 * i.val + 1 := by omega
      simp only [hne0, hlt1, ↓reduceDIte]
      have heq : (⟨x.val + 1 - 1, by omega⟩ : Fin (2 * i.val)) =
          ⟨x.val, hx_lt⟩ := Fin.ext rfl
      rw [heq]; omega
    · have hi_val : (glue i M₁ M₂).zeroPartnerHalf.val = i.val := congrArg Fin.val hi
      have hy_lt : y.val < 2 * (m - i.val) := by have := y.isLt; omega
      change ((glue i M₁ M₂).partner
          ⟨2 * (glue i M₁ M₂).zeroPartnerHalf.val + 2 + y.val, by omega⟩).val -
        (2 * (glue i M₁ M₂).zeroPartnerHalf.val + 2) = (M₂.partner ⟨y.val, hy_lt⟩).val
      have hy_eq : (⟨2 * (glue i M₁ M₂).zeroPartnerHalf.val + 2 + y.val, by omega⟩ :
          Fin (2 * (m + 1))) = ⟨2 * i.val + 2 + y.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp_val : ((glue i M₁ M₂).partner ⟨2 * i.val + 2 + y.val, by omega⟩).val =
          2 * i.val + 2 + (M₂.partner ⟨y.val, hy_lt⟩).val := by
        dsimp only [glue]
        have hne0 : 2 * i.val + 2 + y.val ≠ 0 := by omega
        have hnlt : ¬ (2 * i.val + 2 + y.val < 2 * i.val + 1) := by omega
        have hne2 : 2 * i.val + 2 + y.val ≠ 2 * i.val + 1 := by omega
        simp only [hne0, hnlt, hne2, ↓reduceDIte]
        have heq : (⟨2 * i.val + 2 + y.val - (2 * i.val + 2), by omega⟩ :
            Fin (2 * (m - i.val))) = ⟨y.val, hy_lt⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
      rw [hy_eq, hp_val]; omega

/-- The number of noncrossing perfect matchings on `Fin (2 * m)` is the `m`-th Catalan number. -/
theorem card_noncrossingMatching (m : ℕ) :
    Fintype.card (NoncrossingMatching m) = catalan m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [Fintype.card_unique, catalan_zero]
    | succ n =>
      rw [Fintype.card_congr (succEquiv n), Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.card_prod, ih i.val (by omega), ih (n - i.val) (by omega)]

end NoncrossingMatching

open NoncrossingMatching

/-! #### Canonical Leading Dyck Word and Weight Triangularity -/

/-- The canonical leading Dyck word of a noncrossing matching `M`: `false` (`v₊`, opening bracket)
at left endpoints `i < M.partner i` and `true` (`v₋`, closing bracket) at right endpoints
`M.partner i < i`. -/
def leadingWord {m : ℕ} (M : NoncrossingMatching m) : Fin (2 * m) → Bool :=
  fun i => decide (M.partner i < i)

theorem leadingWord_eq_false_iff {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    leadingWord M i = false ↔ i < M.partner i := by
  unfold leadingWord
  simp only [decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (M.no_fixed i).symm, fun h => le_of_lt h⟩

theorem leadingWord_eq_true_iff {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    leadingWord M i = true ↔ M.partner i < i := by
  simp [leadingWord]

theorem leadingWord_partner {m : ℕ} (M : NoncrossingMatching m) (i : Fin (2 * m)) :
    leadingWord M (M.partner i) = !(leadingWord M i) := by
  cases h : leadingWord M i
  · rw [leadingWord_eq_false_iff] at h
    rw [Bool.not_false, leadingWord_eq_true_iff, M.partner_partner]
    exact h
  · rw [leadingWord_eq_true_iff] at h
    rw [Bool.not_true, leadingWord_eq_false_iff, M.partner_partner]
    exact h

/-- A noncrossing matching is uniquely determined by its leading Dyck word. -/
theorem leadingWord_injective (m : ℕ) : Function.Injective (leadingWord (m := m)) := by
  intro M₁ M₂ h
  have hopen : ∀ a : Fin (2 * m), leadingWord M₁ a = false → M₁.partner a = M₂.partner a := by
    intro a ha
    have hlt_imp : ∀ (A B : NoncrossingMatching m),
        leadingWord A = leadingWord B → leadingWord A a = false → ¬ A.partner a < B.partner a := by
      intro A B hAB haA hlt
      let r := A.partner a
      have har : a < r := (leadingWord_eq_false_iff A a).mp haA
      let I := univ.filter fun x : Fin (2 * m) => a ≤ x ∧ x ≤ r
      let Ifalse := I.filter fun x => leadingWord A x = false
      let Itrue := I.filter fun x => leadingWord A x = true
      have heq_card : Ifalse.card = Itrue.card := by
        refine Finset.card_bij (fun x _ => A.partner x) ?_ ?_ ?_
        · intro x hx
          simp only [Ifalse, Itrue, I, mem_filter, mem_univ, true_and] at hx ⊢
          refine ⟨?_, by rw [leadingWord_partner, hx.2]; rfl⟩
          by_cases hxa : x = a
          · subst hxa; exact ⟨le_of_lt har, le_rfl⟩
          · by_cases hxr : x = r
            · subst hxr; rw [A.partner_partner]; exact ⟨le_rfl, le_of_lt har⟩
            · have hnc := A.noncrossing a x (lt_of_le_of_ne hx.1.1 (Ne.symm hxa))
                (lt_of_le_of_ne hx.1.2 hxr)
              exact ⟨le_of_lt hnc.1, le_of_lt hnc.2⟩
        · intro x _ y _ hxy; exact A.partner_injective hxy
        · intro y hy
          simp only [Ifalse, Itrue, I, mem_filter, mem_univ, true_and] at hy ⊢
          refine ⟨A.partner y, ⟨?_, by rw [leadingWord_partner, hy.2]; rfl⟩, A.partner_partner y⟩
          by_cases hya : y = a
          · subst hya; exact ⟨le_of_lt har, le_rfl⟩
          · by_cases hyr : y = r
            · subst hyr; rw [A.partner_partner]; exact ⟨le_rfl, le_of_lt har⟩
            · have hnc := A.noncrossing a y (lt_of_le_of_ne hy.1.1 (Ne.symm hya))
                (lt_of_le_of_ne hy.1.2 hyr)
              exact ⟨le_of_lt hnc.1, le_of_lt hnc.2⟩
      have hstrict : Itrue.card < Ifalse.card := by
        have ha_mem : a ∈ Ifalse := by
          simp only [Ifalse, I, mem_filter, mem_univ, true_and]
          exact ⟨⟨le_rfl, le_of_lt har⟩, haA⟩
        have hle : Itrue.card ≤ (Ifalse.erase a).card := by
          refine Finset.card_le_card_of_injOn B.partner ?_ ?_
          · intro y hy
            simp only [Finset.mem_coe, Itrue, Ifalse, I, mem_filter, mem_univ, true_and,
              mem_erase] at hy ⊢
            have hyB : leadingWord B y = true := hAB ▸ hy.2
            have hpy_lt_y : B.partner y < y := (leadingWord_eq_true_iff B y).mp hyB
            have hya : a < y := by
              rcases lt_or_eq_of_le hy.1.1 with h1 | h2
              · exact h1
              · rw [← h2, haA] at hy; exact absurd hy.2 Bool.false_ne_true
            have hyBa : y < B.partner a := lt_of_le_of_lt hy.1.2 hlt
            have hnc := B.noncrossing a y hya hyBa
            refine ⟨ne_of_gt hnc.1, ⟨le_of_lt hnc.1, le_trans (le_of_lt hpy_lt_y) hy.1.2⟩, ?_⟩
            rw [hAB, leadingWord_partner, hyB]; rfl
          · intro x _ y _ hxy; exact B.partner_injective hxy
        have herase : (Ifalse.erase a).card < Ifalse.card :=
          Finset.card_erase_lt_of_mem ha_mem
        omega
      omega
    rcases lt_trichotomy (M₁.partner a) (M₂.partner a) with hlt | heq | hgt
    · exact absurd hlt (hlt_imp M₁ M₂ h ha)
    · exact heq
    · exact absurd hgt (hlt_imp M₂ M₁ h.symm (h ▸ ha))
  refine NoncrossingMatching.ext (funext fun i => ?_)
  cases hi : leadingWord M₁ i
  · exact hopen i hi
  · have hpi : leadingWord M₁ (M₁.partner i) = false := by
      rw [leadingWord_partner, hi]; rfl
    have heq := hopen (M₁.partner i) hpi
    rw [M₁.partner_partner] at heq
    exact (M₂.partner_partner (M₁.partner i) ▸ congrArg M₂.partner heq).symm

/-- Sum of indices where a binary word takes the value `true`. -/
def wordWeight {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if w i = true then i.val else 0

/-- Any word compatible with `M` has weight at most `wordWeight (leadingWord M)`, with equality
if and only if `w = leadingWord M`. -/
theorem wordWeight_le_leadingWord {m : ℕ} (M : NoncrossingMatching m) {w : Fin (2 * m) → Bool}
    (hw : ∀ i, w (M.partner i) = !(w i)) :
    wordWeight w ≤ wordWeight (leadingWord M) ∧
      (wordWeight w = wordWeight (leadingWord M) ↔ w = leadingWord M) := by
  have hsum : ∀ f : Fin (2 * m) → Bool,
      wordWeight f = ∑ i : Fin m,
        ((if f (evenIdx i) = true then (evenIdx i).val else 0) +
          (if f (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0)) := by
    intro f
    unfold wordWeight
    rw [← Equiv.sum_comp M.arcSplitEquiv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  have hterm : ∀ i : Fin m,
      (if w (evenIdx i) = true then (evenIdx i).val else 0) +
        (if w (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0) ≤
      (if leadingWord M (evenIdx i) = true then (evenIdx i).val else 0) +
        (if leadingWord M (M.partner (evenIdx i)) = true then
          (M.partner (evenIdx i)).val else 0) := by
    intro i
    have hwi := hw (evenIdx i)
    have hli := leadingWord_partner M (evenIdx i)
    cases h1 : w (evenIdx i) <;> cases h2 : leadingWord M (evenIdx i)
    · simp [h1, h2, hwi, hli]
    · have hlt : (M.partner (evenIdx i)).val < 2 * i.val :=
        (leadingWord_eq_true_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli]; omega
    · have hlt : 2 * i.val < (M.partner (evenIdx i)).val :=
        (leadingWord_eq_false_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli]; omega
    · simp [h1, h2, hwi, hli]
  have hle : wordWeight w ≤ wordWeight (leadingWord M) := by
    rw [hsum w, hsum (leadingWord M)]
    exact Finset.sum_le_sum fun i _ => hterm i
  refine ⟨hle, ⟨fun heq => ?_, fun heq => heq ▸ rfl⟩⟩
  rw [hsum w, hsum (leadingWord M)] at heq
  have hterm_eq : ∀ i ∈ (univ : Finset (Fin m)),
      (if w (evenIdx i) = true then (evenIdx i).val else 0) +
        (if w (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0) =
      (if leadingWord M (evenIdx i) = true then (evenIdx i).val else 0) +
        (if leadingWord M (M.partner (evenIdx i)) = true then (M.partner (evenIdx i)).val else 0) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ => hterm i).mp heq
  have heven_eq : ∀ i : Fin m, w (evenIdx i) = leadingWord M (evenIdx i) := by
    intro i
    have hi := hterm_eq i (mem_univ i)
    have hwi := hw (evenIdx i)
    have hli := leadingWord_partner M (evenIdx i)
    cases h1 : w (evenIdx i) <;> cases h2 : leadingWord M (evenIdx i)
    · rfl
    · have hlt : (M.partner (evenIdx i)).val < 2 * i.val :=
        (leadingWord_eq_true_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli] at hi; omega
    · have hlt : 2 * i.val < (M.partner (evenIdx i)).val :=
        (leadingWord_eq_false_iff M (evenIdx i)).mp h2
      simp [h1, h2, hwi, hli] at hi; omega
    · rfl
  funext j
  obtain ⟨s, rfl⟩ := M.arcSplitEquiv.surjective j
  cases s with
  | inl i => exact heven_eq i
  | inr i =>
    change w (M.partner (evenIdx i)) = leadingWord M (M.partner (evenIdx i))
    rw [hw, leadingWord_partner, heven_eq i]

end NoncrossingMatchings

/-! ### Section 3: Matching Tensors, `sl₂`-Invariance, Integral Linear Independence, and Basis -/

section MatchingTensors

open NoncrossingMatching

variable (k : Type*) [CommRing k]

/-- The `sl₂`-invariant symplectic form `ω` on `V = k²` (`false ↦ v₊`, `true ↦ v₋`):
`ω(v₊, v₋) = 1`, `ω(v₋, v₊) = -1`, `ω(v₊, v₊) = ω(v₋, v₋) = 0`. -/
def arcCoeff (x y : Bool) : k :=
  if x = false ∧ y = true then 1
  else if x = true ∧ y = false then -1
  else 0

/-- The parity sign `flipSign false = 1`, `flipSign true = -1`. -/
def flipSign (x : Bool) : k :=
  if x then -1 else 1

@[simp] theorem arcCoeff_false_true : arcCoeff k false true = 1 := rfl
@[simp] theorem arcCoeff_true_false : arcCoeff k true false = -1 := rfl
@[simp] theorem arcCoeff_self (x : Bool) : arcCoeff k x x = 0 := by cases x <;> simp [arcCoeff]

theorem arcCoeff_swap (x y : Bool) : arcCoeff k y x = -arcCoeff k x y := by
  cases x <;> cases y <;> simp [arcCoeff]

theorem arcCoeff_not_right (x : Bool) : arcCoeff k x (!x) = flipSign k x := by
  cases x <;> simp [arcCoeff, flipSign]

@[simp] theorem flipSign_false : flipSign k false = 1 := rfl
@[simp] theorem flipSign_true : flipSign k true = -1 := rfl

@[simp]
theorem flipSign_mul_self (x : Bool) : flipSign k x * flipSign k x = 1 := by
  cases x <;> simp [flipSign]

theorem flipSign_not (x : Bool) : flipSign k (!x) = -flipSign k x := by
  cases x <;> simp [flipSign]

/-- The `sl₂`-invariant tensor associated to a noncrossing matching `M : NoncrossingMatching m`:
the product of `e_false ⊗ e_true - e_true ⊗ e_false` along all even-to-odd oriented arcs
`(2 * i, M.partner (2 * i))`. -/
def matchingTensor {m : ℕ} (M : NoncrossingMatching m) : TensorPower k (2 * m) :=
  fun w => ∏ i : Fin m, arcCoeff k (w (evenIdx i)) (w (M.partner (evenIdx i)))

theorem matchingTensor_eq_zero_of_eq {m : ℕ} (M : NoncrossingMatching m) {w : Fin (2 * m) → Bool}
    {j : Fin (2 * m)} (hj : w j = w (M.partner j)) :
    matchingTensor k M w = 0 := by
  obtain ⟨s, rfl⟩ := M.arcSplitEquiv.surjective j
  cases s with
  | inl i =>
    refine Finset.prod_eq_zero (mem_univ i) ?_
    change w (evenIdx i) = w (M.partner (evenIdx i)) at hj
    rw [← hj, arcCoeff_self]
  | inr i =>
    refine Finset.prod_eq_zero (mem_univ i) ?_
    change w (M.partner (evenIdx i)) = w (M.partner (M.partner (evenIdx i))) at hj
    rw [M.partner_partner] at hj
    rw [hj, arcCoeff_self]

theorem matchingTensor_ne_zero_compat {m : ℕ} (M : NoncrossingMatching m) {w : Fin (2 * m) → Bool}
    (hw : matchingTensor k M w ≠ 0) (j : Fin (2 * m)) :
    w (M.partner j) = !(w j) := by
  cases h1 : w j <;> cases h2 : w (M.partner j)
  · exact absurd (matchingTensor_eq_zero_of_eq k M (h1.trans h2.symm)) hw
  · rfl
  · rfl
  · exact absurd (matchingTensor_eq_zero_of_eq k M (h1.trans h2.symm)) hw

theorem matchingTensor_compat_eq_prod_flipSign {m : ℕ} (M : NoncrossingMatching m)
    {w : Fin (2 * m) → Bool} (hw : ∀ j, w (M.partner j) = !(w j)) :
    matchingTensor k M w = ∏ i : Fin m, flipSign k (w (evenIdx i)) := by
  unfold matchingTensor
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw (evenIdx i), arcCoeff_not_right]

theorem matchingTensor_leadingWord_mul_self {m : ℕ} (M : NoncrossingMatching m) :
    matchingTensor k M (leadingWord M) * matchingTensor k M (leadingWord M) = 1 := by
  rw [matchingTensor_compat_eq_prod_flipSign k M (leadingWord_partner M),
    ← Finset.prod_mul_distrib]
  simp [flipSign_mul_self]

/-- Every `matchingTensor k M` lies in the weight-`0` subspace `weightSpace k (2 * m) m`. -/
theorem matchingTensor_mem_weightSpace {m : ℕ} (M : NoncrossingMatching m) :
    matchingTensor k M ∈ weightSpace k (2 * m) m := by
  intro w hw
  by_contra hne
  have hcompat := matchingTensor_ne_zero_compat k M hne
  have hneg : negCount w = m := by
    unfold negCount
    have hcard : (univ.filter fun j : Fin (2 * m) => w j = true).card =
        (univ.filter fun s : Fin m ⊕ Fin m => w (M.arcSplitEquiv s) = true).card := by
      refine Finset.card_bij (fun j _ => M.arcSplitEquiv.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        simpa using hj
      · intro x _ y _ hxy; exact M.arcSplitEquiv.symm.injective hxy
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        exact ⟨M.arcSplitEquiv s, hs, M.arcSplitEquiv.symm_apply_apply s⟩
    rw [hcard]
    have hbij : (univ.filter fun s : Fin m ⊕ Fin m => w (M.arcSplitEquiv s) = true).card =
        (univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun s _ => Sum.elim id id s) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ => congr 1
          | inr i₂ =>
            dsimp at heq; subst heq
            change w (evenIdx i₁) = true at hs₁
            change w (M.partner (evenIdx i₁)) = true at hs₂
            rw [hcompat, hs₁] at hs₂; exact absurd hs₂ Bool.false_ne_true
        | inr i₁ =>
          cases s₂ with
          | inl i₂ =>
            dsimp at heq; subst heq
            change w (M.partner (evenIdx i₁)) = true at hs₁
            change w (evenIdx i₁) = true at hs₂
            rw [hcompat, hs₂] at hs₁; exact absurd hs₁ Bool.false_ne_true
          | inr i₂ => congr 1
      · intro i _
        cases hi : w (evenIdx i)
        · refine ⟨Sum.inr i, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          change w (M.partner (evenIdx i)) = true
          rw [hcompat, hi]; rfl
        · refine ⟨Sum.inl i, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          exact hi
    rw [hbij, card_univ, Fintype.card_fin]
  exact hw hneg

/-- Every `matchingTensor k M` is annihilated by the raising operator `opE`. -/
theorem opE_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    opE k (2 * m) (matchingTensor k M) = 0 := by
  ext u
  rw [opE_apply, Pi.zero_apply, ← Equiv.sum_comp M.arcSplitEquiv, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (if u (evenIdx i) = false then matchingTensor k M (Function.update u (evenIdx i) true)
      else 0) +
    (if u (M.partner (evenIdx i)) = false then
      matchingTensor k M (Function.update u (M.partner (evenIdx i)) true) else 0) = 0
  have hother : ∀ (a : Fin (2 * m)) (ha : a = evenIdx i ∨ a = M.partner (evenIdx i)),
      matchingTensor k M (Function.update u a true) =
        arcCoeff k (Function.update u a true (evenIdx i))
          (Function.update u a true (M.partner (evenIdx i))) *
        ∏ j ∈ univ.erase i, arcCoeff k (u (evenIdx j)) (u (M.partner (evenIdx j))) := by
    intro a ha
    unfold matchingTensor
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne1 : evenIdx j ≠ a := by
      rcases ha with rfl | rfl
      · exact fun h => hji (evenIdx_injective m h)
      · exact evenIdx_ne_partner_evenIdx M j i
    have hne2 : M.partner (evenIdx j) ≠ a := by
      rcases ha with rfl | rfl
      · exact (evenIdx_ne_partner_evenIdx M i j).symm
      · exact fun h => hji (evenIdx_injective m (M.partner_injective h))
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hne_pair : evenIdx i ≠ M.partner (evenIdx i) := (M.no_fixed (evenIdx i)).symm
  cases h1 : u (evenIdx i) <;> cases h2 : u (M.partner (evenIdx i))
  · simp only [↓reduceIte]
    rw [hother _ (Or.inl rfl), hother _ (Or.inr rfl),
      Function.update_self, Function.update_of_ne hne_pair.symm,
      Function.update_of_ne hne_pair, Function.update_self, h1, h2]
    simp
  · simp only [↓reduceIte, Bool.true_eq_false, add_zero]
    rw [hother _ (Or.inl rfl), Function.update_self, Function.update_of_ne hne_pair.symm, h2]
    simp
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
    rw [hother _ (Or.inr rfl), Function.update_of_ne hne_pair, Function.update_self, h1]
    simp
  · simp

/-- Every `matchingTensor k M` is annihilated by the lowering operator `opF`. -/
theorem opF_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    opF k (2 * m) (matchingTensor k M) = 0 := by
  ext u
  rw [opF_apply, Pi.zero_apply, ← Equiv.sum_comp M.arcSplitEquiv, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (if u (evenIdx i) = true then matchingTensor k M (Function.update u (evenIdx i) false)
      else 0) +
    (if u (M.partner (evenIdx i)) = true then
      matchingTensor k M (Function.update u (M.partner (evenIdx i)) false) else 0) = 0
  have hother : ∀ (a : Fin (2 * m)) (ha : a = evenIdx i ∨ a = M.partner (evenIdx i)),
      matchingTensor k M (Function.update u a false) =
        arcCoeff k (Function.update u a false (evenIdx i))
          (Function.update u a false (M.partner (evenIdx i))) *
        ∏ j ∈ univ.erase i, arcCoeff k (u (evenIdx j)) (u (M.partner (evenIdx j))) := by
    intro a ha
    unfold matchingTensor
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne1 : evenIdx j ≠ a := by
      rcases ha with rfl | rfl
      · exact fun h => hji (evenIdx_injective m h)
      · exact evenIdx_ne_partner_evenIdx M j i
    have hne2 : M.partner (evenIdx j) ≠ a := by
      rcases ha with rfl | rfl
      · exact (evenIdx_ne_partner_evenIdx M i j).symm
      · exact fun h => hji (evenIdx_injective m (M.partner_injective h))
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hne_pair : evenIdx i ≠ M.partner (evenIdx i) := (M.no_fixed (evenIdx i)).symm
  cases h1 : u (evenIdx i) <;> cases h2 : u (M.partner (evenIdx i))
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [hother _ (Or.inr rfl), Function.update_of_ne hne_pair, Function.update_self, h1]
    simp
  · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    rw [hother _ (Or.inl rfl), Function.update_self, Function.update_of_ne hne_pair.symm, h2]
    simp
  · simp only [↓reduceIte]
    rw [hother _ (Or.inl rfl), hother _ (Or.inr rfl),
      Function.update_self, Function.update_of_ne hne_pair.symm,
      Function.update_of_ne hne_pair, Function.update_self, h1, h2]
    simp

/-- Every `matchingTensor k M` is annihilated by the Cartan operator `opH`. -/
theorem opH_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    opH k (2 * m) (matchingTensor k M) = 0 := by
  rw [opH_apply_of_mem_weightSpace k (matchingTensor_mem_weightSpace k M)]
  have h0 : ((2 * m : ℕ) : ℤ) - 2 * (m : ℤ) = 0 := by omega
  rw [h0, Int.cast_zero, zero_smul]

/-- Every noncrossing matching tensor is an `sl₂`-invariant over any commutative ring `k`. -/
theorem mem_invariants_matchingTensor {m : ℕ} (M : NoncrossingMatching m) :
    matchingTensor k M ∈ sl2Invariants k (2 * m) :=
  (mem_sl2Invariants k).mpr
    ⟨opE_matchingTensor k M, opF_matchingTensor k M, opH_matchingTensor k M⟩

/-- **Integral Linear Independence of Noncrossing Matching Tensors**: over ANY commutative ring
`k`, the family `matchingTensor k : NoncrossingMatching m → TensorPower k (2 * m)` is linearly
independent, proved via `wordWeight` triangularity on leading Dyck words. -/
theorem matchingTensor_leadingWord_linearIndependent (m : ℕ) :
    LinearIndependent k (fun M : NoncrossingMatching m => matchingTensor k M) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hS_ne : (univ.filter fun M : NoncrossingMatching m => c M ≠ 0).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hne
    intro M
    by_contra hM
    have : M ∈ univ.filter fun M : NoncrossingMatching m => c M ≠ 0 := by simp [hM]
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ :=
    Finset.exists_max_image (univ.filter fun M : NoncrossingMatching m => c M ≠ 0)
      (fun M => wordWeight (leadingWord M)) hS_ne
  have hM₀_ne : c M₀ ≠ 0 := (mem_filter.mp hM₀_mem).2
  have heval := congr_fun hc (leadingWord M₀)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single M₀] at heval
  · have hmul := congrArg (· * matchingTensor k M₀ (leadingWord M₀)) heval
    rw [mul_assoc, matchingTensor_leadingWord_mul_self k M₀, mul_one, zero_mul] at hmul
    exact hM₀_ne hmul
  · intro M _ hMM₀
    by_cases hcM : c M = 0
    · rw [hcM, zero_mul]
    · have hM_mem : M ∈ univ.filter fun M : NoncrossingMatching m => c M ≠ 0 := by simp [hcM]
      have hle_max : wordWeight (leadingWord M) ≤ wordWeight (leadingWord M₀) := hM₀_max M hM_mem
      have hzero : matchingTensor k M (leadingWord M₀) = 0 := by
        by_contra hnz
        have hcompat := matchingTensor_ne_zero_compat k M hnz
        have ⟨hle_w, heq_iff⟩ := wordWeight_le_leadingWord M hcompat
        have hweq : wordWeight (leadingWord M₀) = wordWeight (leadingWord M) :=
          le_antisymm hle_w hle_max
        have hlweq : leadingWord M₀ = leadingWord M := heq_iff.mp hweq
        exact hMM₀ (leadingWord_injective m hlweq).symm
      rw [hzero, mul_zero]
  · intro hnot; exact absurd (mem_univ M₀) hnot

/-- `matchingTensor k M` bundled as an element of `sl2Invariants k (2 * m)`. -/
def matchingTensorInv {m : ℕ} (M : NoncrossingMatching m) : sl2Invariants k (2 * m) :=
  ⟨matchingTensor k M, mem_invariants_matchingTensor k M⟩

theorem matchingTensorInv_linearIndependent (m : ℕ) :
    LinearIndependent k (fun M : NoncrossingMatching m => matchingTensorInv k M) := by
  refine LinearIndependent.of_comp (sl2Invariants k (2 * m)).subtype ?_
  exact matchingTensor_leadingWord_linearIndependent k m

/-- **First Fundamental Theorem of `sl₂`-Invariant Theory**: over any characteristic-zero field
`K`, the noncrossing matching tensors form an explicit basis of `sl2Invariants K (2 * m)`. -/
def sl2InvBasisNoncrossingMatching {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    Module.Basis (NoncrossingMatching m) K (sl2Invariants K (2 * m)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (matchingTensorInv_linearIndependent K m)
    (by
      rw [NoncrossingMatching.card_noncrossingMatching, sl2Invariants,
        finrank_sl2Invariants_eq_catalan m])

@[simp]
theorem sl2InvBasisNoncrossingMatching_apply {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (M : NoncrossingMatching m) :
    (sl2InvBasisNoncrossingMatching (K := K) m M : TensorPower K (2 * m)) =
      matchingTensor K M := by
  simp [sl2InvBasisNoncrossingMatching, matchingTensorInv]

end MatchingTensors

/-! ### Section 4: `sl₂`-Equivariant Bending Isomorphism & Planar Tangle Diagrams -/

section Bending

open NoncrossingMatching

/-- Bottom boundary index `i ↦ i` in `Fin (2 * n)` (`0 ≤ i < n`). -/
def botIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

/-- Top boundary index `i ↦ 2 * n - 1 - i` in `Fin (2 * n)` (reversed for planarity). -/
def topIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * n - 1 - i.val, by omega⟩

@[simp] theorem botIdx_val {n : ℕ} (i : Fin n) : (botIdx i).val = i.val := rfl
@[simp] theorem topIdx_val {n : ℕ} (i : Fin n) : (topIdx i).val = 2 * n - 1 - i.val := rfl

theorem botIdx_injective (n : ℕ) : Function.Injective (botIdx (n := n)) := fun _ _ h =>
  Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) h)

theorem topIdx_injective (n : ℕ) : Function.Injective (topIdx (n := n)) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem botIdx_ne_topIdx {n : ℕ} (i j : Fin n) : botIdx i ≠ topIdx j := fun h => by
  have := congrArg Fin.val h; simp at this; omega

/-- Splitting `Fin (2 * n)` into bottom (`0, ..., n - 1`) and top (`2n - 1, ..., n`). -/
def bendSplitEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun s := match s with
    | Sum.inl i => botIdx i
    | Sum.inr i => topIdx i
  invFun j :=
    if h : j.val < n then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨2 * n - 1 - j.val, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [botIdx, i.isLt]
    | inr i =>
      have h : ¬ (2 * n - 1 - i.val < n) := by omega
      simp only [topIdx_val, h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv j := by
    by_cases h : j.val < n
    · simp [h, botIdx]
    · simp only [h, ↓reduceDIte]
      ext; dsimp [topIdx]; omega

/-- Bottom (input) word extracted from `w : Fin (2 * n) → Bool` via the symplectic dual flip. -/
def botWord {n : ℕ} (w : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => !(w (botIdx i))

/-- Top (output) word extracted from `w : Fin (2 * n) → Bool` in reversed planar order. -/
def topWord {n : ℕ} (w : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => w (topIdx i)

/-- Reassemble a boundary word `Fin (2 * n) → Bool` from bottom input `b` and top output `a`. -/
def unbendWord {n : ℕ} (b a : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j => if h : j.val < n then !(b ⟨j.val, h⟩) else a ⟨2 * n - 1 - j.val, by omega⟩

@[simp]
theorem unbendWord_botIdx {n : ℕ} (b a : Fin n → Bool) (i : Fin n) :
    unbendWord b a (botIdx i) = !(b i) := by
  simp [unbendWord, botIdx, i.isLt]

@[simp]
theorem unbendWord_topIdx {n : ℕ} (b a : Fin n → Bool) (i : Fin n) :
    unbendWord b a (topIdx i) = a i := by
  have h : ¬ (2 * n - 1 - i.val < n) := by omega
  simp only [unbendWord, topIdx_val, h, ↓reduceDIte]
  congr 1; ext; dsimp; omega

@[simp]
theorem botWord_unbendWord {n : ℕ} (b a : Fin n → Bool) :
    botWord (unbendWord b a) = b := by
  ext i; simp [botWord]

@[simp]
theorem topWord_unbendWord {n : ℕ} (b a : Fin n → Bool) :
    topWord (unbendWord b a) = a := by
  ext i; simp [topWord]

@[simp]
theorem unbendWord_botWord_topWord {n : ℕ} (w : Fin (2 * n) → Bool) :
    unbendWord (botWord w) (topWord w) = w := by
  ext j
  by_cases h : j.val < n
  · simp [unbendWord, botWord, botIdx, h]
  · simp only [unbendWord, topWord, topIdx, h, ↓reduceDIte]
    congr 1; ext; dsimp; omega

variable (k : Type*) [CommRing k]

/-- The `sl₂`-equivariant bending isomorphism
`End_k(V^{⊗ n}) ≃ₗ[k] V^{⊗ 2n}` induced by the symplectic form `ω : V* ≃ V`. -/
def bendEquiv (n : ℕ) : Module.End k (TensorPower k n) ≃ₗ[k] TensorPower k (2 * n) where
  toFun T w :=
    (∏ i : Fin n, flipSign k (w (botIdx i))) * T (Pi.single (botWord w) 1) (topWord w)
  invFun v :=
    { toFun := fun f a =>
        ∑ b : Fin n → Bool, (∏ i : Fin n, flipSign k (!b i)) * v (unbendWord b a) * f b
      map_add' := fun f g => funext fun a => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => funext fun a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; ring }
  map_add' S T := funext fun w => by
    simp only [LinearMap.add_apply, Pi.add_apply, mul_add]
  map_smul' r T := funext fun w => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv T := by
    apply end_ext
    intro f a
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hf : f = ∑ b : Fin n → Bool, f b • Pi.single b (1 : k) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hf]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [unbendWord_botIdx, botWord_unbendWord, topWord_unbendWord]
    have hprod : (∏ i : Fin n, flipSign k (!b i)) * (∏ i : Fin n, flipSign k (!b i)) = 1 := by
      rw [← Finset.prod_mul_distrib]; simp [flipSign_mul_self]
    calc
      (∏ i : Fin n, flipSign k (!b i)) *
          ((∏ i : Fin n, flipSign k (!b i)) * T (Pi.single b 1) a) * f b
          = ((∏ i : Fin n, flipSign k (!b i)) * (∏ i : Fin n, flipSign k (!b i))) *
              (f b * T (Pi.single b 1) a) := by ring
      _ = f b * T (Pi.single b 1) a := by rw [hprod, one_mul]
  right_inv v := by
    funext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (botWord w)]
    · rw [Pi.single_eq_same, mul_one, unbendWord_botWord_topWord]
      have hsign : (∏ i : Fin n, flipSign k (w (botIdx i))) *
          (∏ i : Fin n, flipSign k (!(botWord w i))) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [botWord, flipSign_mul_self]
      rw [← mul_assoc, hsign, one_mul]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (mem_univ _) h

theorem bendEquiv_apply {n : ℕ} (T : Module.End k (TensorPower k n)) (w : Fin (2 * n) → Bool) :
    bendEquiv k n T w =
      (∏ i : Fin n, flipSign k (w (botIdx i))) * T (Pi.single (botWord w) 1) (topWord w) :=
  rfl

private theorem opE_single {n : ℕ} (b : Fin n → Bool) :
    opE k n (Pi.single b (1 : k)) =
      ∑ i : Fin n, if b i = true then Pi.single (Function.update b i false) (1 : k) else 0 := by
  ext u
  rw [opE_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite (fun f : TensorPower k n => f u), Pi.zero_apply]
  by_cases h1 : u i = false <;> by_cases h2 : b i = true
  · simp only [h1, h2, ↓reduceIte, Pi.single_apply]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · have hj := congrFun h j; simpa [hji] using hj
    · subst h
      ext j
      by_cases hji : j = i
      · subst hji; simp [h2]
      · simp [hji]
  · simp only [h1, h2, ↓reduceIte]
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h2 hi.symm
  · simp only [h1, h2, ↓reduceIte]
    symm
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h1 hi
  · simp [h1, h2]

private theorem opF_single {n : ℕ} (b : Fin n → Bool) :
    opF k n (Pi.single b (1 : k)) =
      ∑ i : Fin n, if b i = false then Pi.single (Function.update b i true) (1 : k) else 0 := by
  ext u
  rw [opF_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite (fun f : TensorPower k n => f u), Pi.zero_apply]
  by_cases h1 : u i = true <;> by_cases h2 : b i = false
  · simp only [h1, h2, ↓reduceIte, Pi.single_apply]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · have hj := congrFun h j; simpa [hji] using hj
    · subst h
      ext j
      by_cases hji : j = i
      · subst hji; simp [h2]
      · simp [hji]
  · simp only [h1, h2, ↓reduceIte]
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h2 hi.symm
  · simp only [h1, h2, ↓reduceIte]
    symm
    apply Pi.single_eq_of_ne
    intro h
    have hi := congrFun h i
    rw [Function.update_self] at hi
    exact h1 hi
  · simp [h1, h2]

private theorem opH_single {n : ℕ} (b : Fin n → Bool) :
    opH k n (Pi.single b (1 : k)) =
      (((n : ℤ) - 2 * (negCount b : ℤ) : ℤ) : k) • Pi.single b (1 : k) := by
  ext u
  rw [opH_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private theorem prod_flipSign_update_botIdx {n : ℕ} (w : Fin (2 * n) → Bool) (i : Fin n)
    (c : Bool) (hc : c = !(w (botIdx i))) :
    (∏ j : Fin n, flipSign k (Function.update w (botIdx i) c (botIdx j))) =
      -(∏ j : Fin n, flipSign k (w (botIdx j))) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
    Function.update_self, hc, flipSign_not, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : botIdx j ≠ botIdx i := fun h => (Finset.mem_erase.mp hj).1 (botIdx_injective n h)
  rw [Function.update_of_ne hne]

/-- `bendEquiv` intertwines `opE` with the commutator `[opE, -]`. -/
theorem opE_bendEquiv {n : ℕ} (T : Module.End k (TensorPower k n)) :
    opE k (2 * n) (bendEquiv k n T) = bendEquiv k n (opE k n * T - T * opE k n) := by
  ext w
  rw [opE_apply, ← Equiv.sum_comp (bendSplitEquiv n), Fintype.sum_sum_type, bendEquiv_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, mul_sub]
  have htop : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inr i)) = false then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inr i)) true) else 0) =
      (∏ i : Fin n, flipSign k (w (botIdx i))) * opE k n (T (Pi.single (botWord w) 1))
        (topWord w) := by
    rw [opE_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (topIdx i) = false then
        bendEquiv k n T (Function.update w (topIdx i) true) else 0) =
      (∏ j : Fin n, flipSign k (w (botIdx j))) *
        (if topWord w i = false then
          T (Pi.single (botWord w) 1) (Function.update (topWord w) i true) else 0)
    by_cases hi : w (topIdx i) = false
    · have hi' : topWord w i = false := hi
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      have hbot_upd : ∀ j : Fin n, Function.update w (topIdx i) true (botIdx j) = w (botIdx j) :=
        fun j => Function.update_of_ne (botIdx_ne_topIdx j i) true w
      have hbw : botWord (Function.update w (topIdx i) true) = botWord w := by
        ext j; simp [botWord, hbot_upd]
      have htw : topWord (Function.update w (topIdx i) true) =
          Function.update (topWord w) i true := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [topWord]
        · have hne : topIdx j ≠ topIdx i := fun h => hji (topIdx_injective n h)
          simp [topWord, hji, hne]
      simp only [hbot_upd, hbw, htw]
    · have hi' : ¬ topWord w i = false := hi
      simp [hi, hi']
  have hbot : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inl i)) = false then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inl i)) true) else 0) =
      -((∏ i : Fin n, flipSign k (w (botIdx i))) *
        T (opE k n (Pi.single (botWord w) 1)) (topWord w)) := by
    rw [opE_single, map_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (botIdx i) = false then
        bendEquiv k n T (Function.update w (botIdx i) true) else 0) =
      -((∏ j : Fin n, flipSign k (w (botIdx j))) *
        (T (if botWord w i = true then Pi.single (Function.update (botWord w) i false) 1 else 0)
          (topWord w)))
    by_cases hi : w (botIdx i) = false
    · have hi' : botWord w i = true := by simp [botWord, hi]
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      rw [prod_flipSign_update_botIdx k w i true (by simp [hi])]
      have hbw : botWord (Function.update w (botIdx i) true) =
          Function.update (botWord w) i false := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [botWord]
        · have hne : botIdx j ≠ botIdx i := fun h => hji (botIdx_injective n h)
          simp [botWord, hji, hne]
      have htw : topWord (Function.update w (botIdx i) true) = topWord w := by
        ext j; simp [topWord, Function.update_of_ne (botIdx_ne_topIdx i j).symm]
      rw [hbw, htw, neg_mul]
    · have hi' : ¬ botWord w i = true := by simp [botWord, hi]
      simp [hi, hi']
  rw [htop, hbot, add_comm, sub_eq_add_neg]

/-- `bendEquiv` intertwines `opF` with the commutator `[opF, -]`. -/
theorem opF_bendEquiv {n : ℕ} (T : Module.End k (TensorPower k n)) :
    opF k (2 * n) (bendEquiv k n T) = bendEquiv k n (opF k n * T - T * opF k n) := by
  ext w
  rw [opF_apply, ← Equiv.sum_comp (bendSplitEquiv n), Fintype.sum_sum_type, bendEquiv_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, mul_sub]
  have htop : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inr i)) = true then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inr i)) false) else 0) =
      (∏ i : Fin n, flipSign k (w (botIdx i))) * opF k n (T (Pi.single (botWord w) 1))
        (topWord w) := by
    rw [opF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (topIdx i) = true then
        bendEquiv k n T (Function.update w (topIdx i) false) else 0) =
      (∏ j : Fin n, flipSign k (w (botIdx j))) *
        (if topWord w i = true then
          T (Pi.single (botWord w) 1) (Function.update (topWord w) i false) else 0)
    by_cases hi : w (topIdx i) = true
    · have hi' : topWord w i = true := hi
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      have hbot_upd : ∀ j : Fin n, Function.update w (topIdx i) false (botIdx j) = w (botIdx j) :=
        fun j => Function.update_of_ne (botIdx_ne_topIdx j i) false w
      have hbw : botWord (Function.update w (topIdx i) false) = botWord w := by
        ext j; simp [botWord, hbot_upd]
      have htw : topWord (Function.update w (topIdx i) false) =
          Function.update (topWord w) i false := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [topWord]
        · have hne : topIdx j ≠ topIdx i := fun h => hji (topIdx_injective n h)
          simp [topWord, hji, hne]
      simp only [hbot_upd, hbw, htw]
    · have hi' : ¬ topWord w i = true := hi
      simp [hi, hi']
  have hbot : (∑ i : Fin n,
      if w (bendSplitEquiv n (Sum.inl i)) = true then
        bendEquiv k n T (Function.update w (bendSplitEquiv n (Sum.inl i)) false) else 0) =
      -((∏ i : Fin n, flipSign k (w (botIdx i))) *
        T (opF k n (Pi.single (botWord w) 1)) (topWord w)) := by
    rw [opF_single, map_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if w (botIdx i) = true then
        bendEquiv k n T (Function.update w (botIdx i) false) else 0) =
      -((∏ j : Fin n, flipSign k (w (botIdx j))) *
        (T (if botWord w i = false then Pi.single (Function.update (botWord w) i true) 1 else 0)
          (topWord w)))
    by_cases hi : w (botIdx i) = true
    · have hi' : botWord w i = false := by simp [botWord, hi]
      simp only [hi, hi', ↓reduceIte, bendEquiv_apply]
      rw [prod_flipSign_update_botIdx k w i false (by simp [hi])]
      have hbw : botWord (Function.update w (botIdx i) false) =
          Function.update (botWord w) i true := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [botWord]
        · have hne : botIdx j ≠ botIdx i := fun h => hji (botIdx_injective n h)
          simp [botWord, hji, hne]
      have htw : topWord (Function.update w (botIdx i) false) = topWord w := by
        ext j; simp [topWord, Function.update_of_ne (botIdx_ne_topIdx i j).symm]
      rw [hbw, htw, neg_mul]
    · have hi' : ¬ botWord w i = false := by simp [botWord, hi]
      simp [hi, hi']
  rw [htop, hbot, add_comm, sub_eq_add_neg]

/-- `bendEquiv` intertwines `opH` with the commutator `[opH, -]`. -/
theorem opH_bendEquiv {n : ℕ} (T : Module.End k (TensorPower k n)) :
    opH k (2 * n) (bendEquiv k n T) = bendEquiv k n (opH k n * T - T * opH k n) := by
  ext w
  rw [opH_apply, bendEquiv_apply, bendEquiv_apply]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, opH_apply, opH_single,
    map_smul, Pi.smul_apply, smul_eq_mul]
  have hcnt : negCount w + negCount (botWord w) = n + negCount (topWord w) := by
    unfold negCount
    have hsplit : (univ.filter fun j : Fin (2 * n) => w j = true).card =
        (univ.filter fun i : Fin n => w (botIdx i) = true).card +
          (univ.filter fun i : Fin n => w (topIdx i) = true).card := by
      have hbij : (univ.filter fun j : Fin (2 * n) => w j = true).card =
          (univ.filter fun s : Fin n ⊕ Fin n => w (bendSplitEquiv n s) = true).card := by
        refine Finset.card_bij (fun j _ => (bendSplitEquiv n).symm j) ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; simpa using hj
        · intro _ _ _ _ h; exact (bendSplitEquiv n).symm.injective h
        · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
          exact ⟨bendSplitEquiv n s, hs, (bendSplitEquiv n).symm_apply_apply s⟩
      rw [hbij]
      let sL : Finset (Fin n ⊕ Fin n) := (univ.filter fun i : Fin n => w (botIdx i) = true).map
        ⟨Sum.inl, Sum.inl_injective⟩
      let sR : Finset (Fin n ⊕ Fin n) := (univ.filter fun i : Fin n => w (topIdx i) = true).map
        ⟨Sum.inr, Sum.inr_injective⟩
      have hdisj : Disjoint sL sR := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        simp only [sL, sR, mem_map, Function.Embedding.coeFn_mk] at hxL hxR
        rcases hxL with ⟨_, _, rfl⟩
        rcases hxR with ⟨_, _, h⟩
        simp at h
      have hunion : (univ.filter fun s : Fin n ⊕ Fin n => w (bendSplitEquiv n s) = true) =
          sL ∪ sR := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_union, sL, sR, mem_map,
          Function.Embedding.coeFn_mk]
        cases s with
        | inl i => simp [bendSplitEquiv]
        | inr i => simp [bendSplitEquiv]
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hcompl : (univ.filter fun i : Fin n => w (botIdx i) = true).card +
        (univ.filter fun i : Fin n => botWord w i = true).card = n := by
      have hdisj : Disjoint (univ.filter fun i : Fin n => w (botIdx i) = true)
          (univ.filter fun i : Fin n => botWord w i = true) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; simp [botWord, h1] at h2
      have hunion : (univ.filter fun i : Fin n => w (botIdx i) = true) ∪
          (univ.filter fun i : Fin n => botWord w i = true) = univ := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, botWord]
        cases h : w (botIdx i) <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have htop_eq : (univ.filter fun i : Fin n => w (topIdx i) = true).card =
        (univ.filter fun i : Fin n => topWord w i = true).card := rfl
    omega
  have hscalar : (((2 * n : ℕ) : ℤ) - 2 * (negCount w : ℤ) : ℤ) =
      ((n : ℤ) - 2 * (negCount (topWord w) : ℤ)) - ((n : ℤ) - 2 * (negCount (botWord w) : ℤ)) := by
    omega
  rw [hscalar, Int.cast_sub]
  ring

/-- `T` lies in `sl2EndSubalgebra k n` if and only if `bendEquiv k n T` is an `sl₂`-invariant. -/
theorem mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants {n : ℕ}
    (T : Module.End k (TensorPower k n)) :
    T ∈ sl2EndSubalgebra k n ↔ bendEquiv k n T ∈ sl2Invariants k (2 * n) := by
  rw [mem_sl2EndSubalgebra, mem_sl2Invariants, opE_bendEquiv, opF_bendEquiv, opH_bendEquiv]
  have hiff : ∀ X : Module.End k (TensorPower k n),
      T * X = X * T ↔ bendEquiv k n (X * T - T * X) = 0 := fun X => by
    rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero, eq_comm]
  rw [hiff, hiff, hiff]

/-- Linear equivalence between the `sl₂`-commutant `sl2EndSubalgebra k n` and the invariant space
`sl2Invariants k (2 * n)`. -/
def sl2EndEquivInvariants (n : ℕ) :
    sl2EndSubalgebra k n ≃ₗ[k] sl2Invariants k (2 * n) where
  toFun T := ⟨bendEquiv k n T.val,
    (mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants k T.val).mp T.property⟩
  invFun v := ⟨(bendEquiv k n).symm v.val,
    (mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants k _).mpr (by simp [v.property])⟩
  map_add' _ _ := by apply Subtype.ext; exact map_add (bendEquiv k n) _ _
  map_smul' _ _ := by apply Subtype.ext; exact map_smul (bendEquiv k n) _ _
  left_inv T := by apply Subtype.ext; exact (bendEquiv k n).symm_apply_apply T.val
  right_inv v := by apply Subtype.ext; exact (bendEquiv k n).apply_symm_apply v.val

/-- Over any characteristic-zero field `K`, `dim_K End_{sl₂}(V^{⊗ n}) = catalan n`. -/
theorem finrank_sl2EndSubalgebra {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (sl2EndSubalgebra K n) = catalan n := by
  rw [(sl2EndEquivInvariants K n).finrank_eq, sl2Invariants, finrank_sl2Invariants_eq_catalan n]

/-- The planar tangle diagram operator `End_k(V^{⊗ n})` corresponding to a noncrossing matching
`M : NoncrossingMatching n` via the inverse bending equivalence. -/
def tangleDiagramOp {n : ℕ} (M : NoncrossingMatching n) : Module.End k (TensorPower k n) :=
  (bendEquiv k n).symm (matchingTensor k M)

@[simp]
theorem bendEquiv_tangleDiagramOp {n : ℕ} (M : NoncrossingMatching n) :
    bendEquiv k n (tangleDiagramOp k M) = matchingTensor k M :=
  (bendEquiv k n).apply_symm_apply _

theorem tangleDiagramOp_mem_sl2EndSubalgebra {n : ℕ} (M : NoncrossingMatching n) :
    tangleDiagramOp k M ∈ sl2EndSubalgebra k n := by
  rw [mem_sl2EndSubalgebra_iff_bendEquiv_mem_invariants, bendEquiv_tangleDiagramOp]
  exact mem_invariants_matchingTensor k M

/-- `tangleDiagramOp k M` bundled as an element of `sl2EndSubalgebra k n`. -/
def tangleDiagramOpSub {n : ℕ} (M : NoncrossingMatching n) : sl2EndSubalgebra k n :=
  ⟨tangleDiagramOp k M, tangleDiagramOp_mem_sl2EndSubalgebra k M⟩

/-- Over any commutative ring `k`, the planar tangle diagram operators are linearly independent. -/
theorem tangleDiagramOp_linearIndependent (n : ℕ) :
    LinearIndependent k (fun M : NoncrossingMatching n => tangleDiagramOp k M) :=
  (matchingTensor_leadingWord_linearIndependent k n).map' (bendEquiv k n).symm.toLinearMap
    (bendEquiv k n).symm.ker

/-- Over any characteristic-zero field `K`, the planar tangle diagram operators form an explicit
basis of `sl2EndSubalgebra K n`. -/
def sl2EndBasisTangleDiagramOp {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Module.Basis (NoncrossingMatching n) K (sl2EndSubalgebra K n) :=
  (sl2InvBasisNoncrossingMatching (K := K) n).map (sl2EndEquivInvariants K n).symm

@[simp]
theorem sl2EndBasisTangleDiagramOp_apply {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (M : NoncrossingMatching n) :
    ((sl2EndBasisTangleDiagramOp (K := K) n M : sl2EndSubalgebra K n) :
        Module.End K (TensorPower K n)) = tangleDiagramOp K M := by
  simp [sl2EndBasisTangleDiagramOp, sl2EndEquivInvariants, tangleDiagramOp]

end Bending

/-! ### Section 5: Temperley–Lieb Factorization and Schur–Weyl Duality -/

section SchurWeylDuality

open NoncrossingMatching

variable (k : Type*) [CommRing k]

/-- Product of `r` disjoint adjacent Temperley–Lieb cup-cap generators
`e_0 * e_2 * ⋯ * e_{2r - 2}` on `V^{⊗ n}` (`2 * r ≤ n`). -/
def disjointCupCapProd (n : ℕ) : (r : ℕ) → 2 * r ≤ n → Module.End k (TensorPower k n)
  | 0, _ => 1
  | r + 1, hr => cupCapOp k n ⟨2 * r, by omega⟩ * disjointCupCapProd n r (by omega)

theorem disjointCupCapProd_mem_tlSubalgebra (n : ℕ) :
    ∀ (r : ℕ) (hr : 2 * r ≤ n), disjointCupCapProd k n r hr ∈ tlSubalgebra k n
  | 0, _ => one_mem _
  | r + 1, hr =>
    mul_mem (cupCapOp_mem_tlSubalgebra k n ⟨2 * r, by omega⟩)
      (disjointCupCapProd_mem_tlSubalgebra n r (by omega))

/-- Matrix entry of `disjointCupCapProd k n r hr` on standard basis words `(c, d)`. -/
theorem disjointCupCapProd_single (n : ℕ) :
    ∀ (r : ℕ) (hr : 2 * r ≤ n) (c d : Fin n → Bool),
      disjointCupCapProd k n r hr (Pi.single c 1) d =
        (∏ t : Fin r,
          if d ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then (0 : k)
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then 1
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val, by omega⟩ then -1
          else 0) *
        (if ∀ j : Fin n, 2 * r ≤ j.val → c j = d j then 1 else 0)
  | 0, _, c, d => by
    rw [disjointCupCapProd, one_apply_eq_self, Pi.single_apply,
      Finset.prod_eq_one (fun t _ => Fin.elim0 t), one_mul]
    congr 1
    exact propext ⟨fun h j _ => h ▸ rfl, fun h => funext fun j => (h j (Nat.zero_le _)).symm⟩
  | r + 1, hr, c, d => by
    rw [disjointCupCapProd, mul_apply_eq_comp, cupCapOp_apply,
      disjointCupCapProd_single n r (by omega) c d,
      disjointCupCapProd_single n r (by omega) c (d ∘ adjSwap n ⟨2 * r, by omega⟩)]
    set sw := adjSwap n ⟨2 * r, by omega⟩
    have hsw_lt : ∀ j : Fin n, j.val < 2 * r → sw j = j := fun j hj => by
      have h0 : j ≠ adjIdx₀ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have h1 : j ≠ adjIdx₁ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      exact Equiv.swap_apply_of_ne_of_ne h0 h1
    have hsw_ge : ∀ j : Fin n, 2 * (r + 1) ≤ j.val → sw j = j := fun j hj => by
      have h0 : j ≠ adjIdx₀ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have h1 : j ≠ adjIdx₁ (n := n) ⟨2 * r, by omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      exact Equiv.swap_apply_of_ne_of_ne h0 h1
    have hsw0 : sw ⟨2 * r, by omega⟩ = ⟨2 * r + 1, by omega⟩ :=
      Equiv.swap_apply_left (adjIdx₀ (n := n) ⟨2 * r, by omega⟩) (adjIdx₁ ⟨2 * r, by omega⟩)
    have hsw1 : sw ⟨2 * r + 1, by omega⟩ = ⟨2 * r, by omega⟩ :=
      Equiv.swap_apply_right (adjIdx₀ (n := n) ⟨2 * r, by omega⟩) (adjIdx₁ ⟨2 * r, by omega⟩)
    have hprod_eq :
        (∏ t : Fin r,
          if (d ∘ sw) ⟨2 * t.val, by omega⟩ = (d ∘ sw) ⟨2 * t.val + 1, by omega⟩ then (0 : k)
          else if c ⟨2 * t.val, by omega⟩ = (d ∘ sw) ⟨2 * t.val, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = (d ∘ sw) ⟨2 * t.val + 1, by omega⟩ then 1
          else if c ⟨2 * t.val, by omega⟩ = (d ∘ sw) ⟨2 * t.val + 1, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = (d ∘ sw) ⟨2 * t.val, by omega⟩ then -1
          else 0) =
        (∏ t : Fin r,
          if d ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then (0 : k)
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ then 1
          else if c ⟨2 * t.val, by omega⟩ = d ⟨2 * t.val + 1, by omega⟩ ∧
                  c ⟨2 * t.val + 1, by omega⟩ = d ⟨2 * t.val, by omega⟩ then -1
          else 0) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [Function.comp_apply, hsw_lt ⟨2 * t.val, by omega⟩ (by dsimp; omega),
        hsw_lt ⟨2 * t.val + 1, by omega⟩ (by dsimp; omega)]
    rw [hprod_eq, ← mul_sub, Fin.prod_univ_castSucc, mul_assoc]
    congr 1
    have hsplit1 : (∀ j : Fin n, 2 * r ≤ j.val → c j = d j) ↔
        (c ⟨2 * r, by omega⟩ = d ⟨2 * r, by omega⟩ ∧
          c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r + 1, by omega⟩) ∧
        (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) := by
      constructor
      · intro h; exact ⟨⟨h _ (by dsimp; omega), h _ (by dsimp; omega)⟩,
          fun j hj => h j (by omega)⟩
      · rintro ⟨⟨h0, h1⟩, htail⟩ j hj
        by_cases hj0 : j.val = 2 * r
        · have : j = ⟨2 * r, by omega⟩ := Fin.ext hj0; rwa [this]
        · by_cases hj1 : j.val = 2 * r + 1
          · have : j = ⟨2 * r + 1, by omega⟩ := Fin.ext hj1; rwa [this]
          · exact htail j (by omega)
    have hsplit2 : (∀ j : Fin n, 2 * r ≤ j.val → c j = (d ∘ sw) j) ↔
        (c ⟨2 * r, by omega⟩ = d ⟨2 * r + 1, by omega⟩ ∧
          c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r, by omega⟩) ∧
        (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) := by
      constructor
      · intro h
        refine ⟨⟨by simpa [Function.comp_apply, hsw0] using h ⟨2 * r, by omega⟩ (by dsimp; omega),
          by simpa [Function.comp_apply, hsw1] using h ⟨2 * r + 1, by omega⟩ (by dsimp; omega)⟩,
          fun j hj => by simpa [Function.comp_apply, hsw_ge j hj] using h j (by omega)⟩
      · rintro ⟨⟨h0, h1⟩, htail⟩ j hj
        by_cases hj0 : j.val = 2 * r
        · have : j = ⟨2 * r, by omega⟩ := Fin.ext hj0
          rw [this, Function.comp_apply, hsw0]; exact h0
        · by_cases hj1 : j.val = 2 * r + 1
          · have : j = ⟨2 * r + 1, by omega⟩ := Fin.ext hj1
            rw [this, Function.comp_apply, hsw1]; exact h1
          · rw [Function.comp_apply, hsw_ge j (by omega)]; exact htail j (by omega)
    have hlast0 : (⟨2 * (Fin.last r).val, by omega⟩ : Fin n) = ⟨2 * r, by omega⟩ := Fin.ext rfl
    have hlast1 : (⟨2 * (Fin.last r).val + 1, by omega⟩ : Fin n) = ⟨2 * r + 1, by omega⟩ :=
      Fin.ext rfl
    have hif1 : (if ∀ j : Fin n, 2 * r ≤ j.val → c j = d j then (1 : k) else 0) =
        if (c ⟨2 * r, by omega⟩ = d ⟨2 * r, by omega⟩ ∧
            c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r + 1, by omega⟩) ∧
          (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) then 1 else 0 :=
      if_congr hsplit1 rfl rfl
    have hif2 : (if ∀ j : Fin n, 2 * r ≤ j.val → c j = (d ∘ sw) j then (1 : k) else 0) =
        if (c ⟨2 * r, by omega⟩ = d ⟨2 * r + 1, by omega⟩ ∧
            c ⟨2 * r + 1, by omega⟩ = d ⟨2 * r, by omega⟩) ∧
          (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) then 1 else 0 :=
      if_congr hsplit2 rfl rfl
    rw [hlast0, hlast1, hif1, hif2]
    by_cases htail : ∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j
    · have hT : (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) ↔ True := iff_true_intro htail
      simp only [hT, and_true, ↓reduceIte, mul_one]
      cases c ⟨2 * r, by omega⟩ <;> cases c ⟨2 * r + 1, by omega⟩ <;>
        cases d ⟨2 * r, by omega⟩ <;> cases d ⟨2 * r + 1, by omega⟩ <;> simp
    · have hF : (∀ j : Fin n, 2 * (r + 1) ≤ j.val → c j = d j) ↔ False := iff_false_intro htail
      simp only [hF, and_false, ↓reduceIte, mul_zero, sub_self]

/-- Orientation sign `1` on even vertices and `-1` on odd vertices in `Fin (2 * m)`. -/
def orientSign {m : ℕ} (x : Fin (2 * m)) : k :=
  if x.val % 2 = 0 then 1 else -1

@[simp]
theorem orientSign_mul_self {m : ℕ} (x : Fin (2 * m)) :
    orientSign k x * orientSign k x = 1 := by
  unfold orientSign; split_ifs <;> simp

/-- The even representative index `Fin m` of the arc `{x, M.partner x}`. -/
def arcEvenIdx {m : ℕ} (M : NoncrossingMatching m) (x : Fin (2 * m)) : Fin m :=
  if x.val % 2 = 0 then ⟨x.val / 2, by omega⟩ else ⟨(M.partner x).val / 2, by omega⟩

theorem arcCoeff_eq_orientSign_mul {m : ℕ} (M : NoncrossingMatching m) (x : Fin (2 * m))
    (w : Fin (2 * m) → Bool) :
    arcCoeff k (w x) (w (M.partner x)) =
      orientSign k x * arcCoeff k (w (evenIdx (arcEvenIdx M x)))
        (w (M.partner (evenIdx (arcEvenIdx M x)))) := by
  unfold orientSign arcEvenIdx
  by_cases h : x.val % 2 = 0
  · simp only [h, ↓reduceIte, one_mul]
    have hx : evenIdx (⟨x.val / 2, by omega⟩ : Fin m) = x := Fin.ext (by simp [evenIdx]; omega)
    rw [hx]
  · simp only [h, ↓reduceIte]
    have hp : (M.partner x).val % 2 = 0 := by have := M.partner_parity x; omega
    have hpx : evenIdx (⟨(M.partner x).val / 2, by omega⟩ : Fin m) = M.partner x :=
      Fin.ext (by simp [evenIdx]; omega)
    rw [hpx, M.partner_partner, arcCoeff_swap, neg_one_mul]

/-- Helper for matching a single cup-cap pair in the `permOp * E_r * permOp` factorization. -/
private theorem cupCap_four_bool (x₀ x₁ y₀ y₁ : Bool) :
    flipSign k x₀ * flipSign k x₁ *
      (if y₀ = y₁ then (0 : k)
        else if (!x₀) = y₀ ∧ (!x₁) = y₁ then 1
        else if (!x₀) = y₁ ∧ (!x₁) = y₀ then -1
        else 0) =
      arcCoeff k x₀ x₁ * arcCoeff k y₀ y₁ := by
  cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;> simp [arcCoeff, flipSign]

/-- Helper for matching a single through-strand in the `permOp * E_r * permOp` factorization. -/
private theorem thru_two_bool (x y : Bool) :
    flipSign k x * (if (!x) = y then (1 : k) else 0) = arcCoeff k x y := by
  cases x <;> cases y <;> simp [arcCoeff, flipSign]

private def botCapLo {n : ℕ} (M : NoncrossingMatching n) : Finset (Fin n) :=
  univ.filter fun i => botIdx i < M.partner (botIdx i) ∧ (M.partner (botIdx i)).val < n

private def botThru {n : ℕ} (M : NoncrossingMatching n) : Finset (Fin n) :=
  univ.filter fun i => n ≤ (M.partner (botIdx i)).val

private def topCupLo {n : ℕ} (M : NoncrossingMatching n) : Finset (Fin n) :=
  univ.filter fun j => topIdx j < M.partner (topIdx j)

private theorem matching_cap_cup_cards {n : ℕ} (M : NoncrossingMatching n) :
    2 * (botCapLo M).card ≤ n ∧ (botThru M).card = n - 2 * (botCapLo M).card ∧
      (topCupLo M).card = (botCapLo M).card := by
  let botCapHi : Finset (Fin n) := univ.filter fun i => M.partner (botIdx i) < botIdx i
  let topCupHi : Finset (Fin n) :=
    univ.filter fun j => M.partner (topIdx j) < topIdx j ∧ n ≤ (M.partner (topIdx j)).val
  let topThru : Finset (Fin n) := univ.filter fun j => (M.partner (topIdx j)).val < n
  have hBL_eq_BH : (botCapLo M).card = botCapHi.card := by
    refine Finset.card_bij (fun i _ => ⟨(M.partner (botIdx i)).val, by
        have := (mem_filter.mp (by assumption : i ∈ botCapLo M)).2.2; exact this⟩) ?_ ?_ ?_
    · intro i hi
      simp only [botCapLo, botCapHi, mem_filter, mem_univ, true_and] at hi ⊢
      have heq : botIdx (⟨(M.partner (botIdx i)).val, hi.2⟩ : Fin n) = M.partner (botIdx i) :=
        Fin.ext rfl
      rw [heq, M.partner_partner]; exact hi.1
    · intro a ha b hb hab
      have h1 : (M.partner (botIdx a)).val = (M.partner (botIdx b)).val :=
        congrArg (Fin.val : Fin n → ℕ) hab
      exact botIdx_injective n (M.partner_injective (Fin.ext h1))
    · intro j hj
      simp only [botCapLo, botCapHi, mem_filter, mem_univ, true_and] at hj ⊢
      have hlt : (M.partner (botIdx j)).val < n := lt_trans hj j.isLt
      refine ⟨⟨(M.partner (botIdx j)).val, hlt⟩, ?_, ?_⟩
      · have heq : botIdx (⟨(M.partner (botIdx j)).val, hlt⟩ : Fin n) = M.partner (botIdx j) :=
          Fin.ext rfl
        rw [heq, M.partner_partner]; exact ⟨hj, j.isLt⟩
      · have heq : botIdx (⟨(M.partner (botIdx j)).val, hlt⟩ : Fin n) = M.partner (botIdx j) :=
          Fin.ext rfl
        ext; dsimp; rw [heq, M.partner_partner]; rfl
  have hBT_eq_TT : (botThru M).card = topThru.card := by
    refine Finset.card_bij (fun i _ => ⟨2 * n - 1 - (M.partner (botIdx i)).val, by
        have := (mem_filter.mp (by assumption : i ∈ botThru M)).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [botThru, topThru, mem_filter, mem_univ, true_and] at hi ⊢
      have heq : topIdx (⟨2 * n - 1 - (M.partner (botIdx i)).val, by omega⟩ : Fin n) =
          M.partner (botIdx i) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact i.isLt
    · intro a ha b hb hab
      have h1 : 2 * n - 1 - (M.partner (botIdx a)).val =
          2 * n - 1 - (M.partner (botIdx b)).val := congrArg Fin.val hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      exact botIdx_injective n (M.partner_injective (Fin.ext (by omega)))
    · intro j hj
      simp only [botThru, topThru, mem_filter, mem_univ, true_and] at hj ⊢
      refine ⟨⟨(M.partner (topIdx j)).val, hj⟩, ?_, ?_⟩
      · have heq : botIdx (⟨(M.partner (topIdx j)).val, hj⟩ : Fin n) = M.partner (topIdx j) :=
          Fin.ext rfl
        rw [heq, M.partner_partner]; simp [topIdx]; omega
      · have heq : botIdx (⟨(M.partner (topIdx j)).val, hj⟩ : Fin n) = M.partner (topIdx j) :=
          Fin.ext rfl
        ext; dsimp; rw [heq, M.partner_partner]; simp [topIdx]; omega
  have hTL_eq_TH : (topCupLo M).card = topCupHi.card := by
    refine Finset.card_bij (fun j _ => ⟨2 * n - 1 - (M.partner (topIdx j)).val, by
        have := (mem_filter.mp (by assumption : j ∈ topCupLo M)).2
        have hlt : (topIdx j).val < (M.partner (topIdx j)).val := this
        simp only [topIdx_val] at hlt; omega⟩) ?_ ?_ ?_
    · intro j hj
      simp only [topCupLo, topCupHi, mem_filter, mem_univ, true_and] at hj ⊢
      have hge : n ≤ (M.partner (topIdx j)).val := by
        have hlt : (topIdx j).val < (M.partner (topIdx j)).val := hj
        simp only [topIdx_val] at hlt; omega
      have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩ : Fin n) =
          M.partner (topIdx j) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact ⟨hj, by simp only [topIdx_val]; omega⟩
    · intro a ha b hb hab
      have h1 : 2 * n - 1 - (M.partner (topIdx a)).val =
          2 * n - 1 - (M.partner (topIdx b)).val := congrArg Fin.val hab
      have ha' := (M.partner (topIdx a)).isLt
      have hb' := (M.partner (topIdx b)).isLt
      exact topIdx_injective n (M.partner_injective (Fin.ext (by omega)))
    · intro j hj
      simp only [topCupLo, topCupHi, mem_filter, mem_univ, true_and] at hj ⊢
      refine ⟨⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩, ?_, ?_⟩
      · have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩ : Fin n) =
            M.partner (topIdx j) := Fin.ext (by dsimp [topIdx]; omega)
        rw [heq, M.partner_partner]; exact hj.1
      · have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx j)).val, by omega⟩ : Fin n) =
            M.partner (topIdx j) := Fin.ext (by dsimp [topIdx]; omega)
        ext; dsimp; rw [heq, M.partner_partner]; simp [topIdx]; omega
  have hbot_sum : (botCapLo M).card + botCapHi.card + (botThru M).card = n := by
    have hd1 : Disjoint (botCapLo M) botCapHi := by
      unfold botCapLo; rw [Finset.disjoint_filter]; intro i _ h1 h2; exact lt_asymm h1.1 h2
    have hd2 : Disjoint (botCapLo M ∪ botCapHi) (botThru M) := by
      rw [Finset.disjoint_left]
      intro i hi hT
      simp only [botCapLo, botCapHi, botThru, mem_union, mem_filter, mem_univ, true_and] at hi hT
      rcases hi with ⟨_, hlt⟩ | hlt
      · omega
      · have : (M.partner (botIdx i)).val < i.val := hlt; omega
    have hu : (botCapLo M ∪ botCapHi) ∪ botThru M = univ := by
      ext i
      simp only [botCapLo, botCapHi, botThru, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : n ≤ (M.partner (botIdx i)).val
      · exact Or.inr h
      · left
        rcases lt_trichotomy (botIdx i) (M.partner (botIdx i)) with hlt | heq | hgt
        · exact Or.inl ⟨hlt, by omega⟩
        · exact absurd heq.symm (M.no_fixed (botIdx i))
        · exact Or.inr hgt
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
      card_univ, Fintype.card_fin]
  have htop_sum : (topCupLo M).card + topCupHi.card + topThru.card = n := by
    have hd1 : Disjoint (topCupLo M) topCupHi := by
      unfold topCupLo; rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2.1
    have hd2 : Disjoint (topCupLo M ∪ topCupHi) topThru := by
      rw [Finset.disjoint_left]
      intro j hj hT
      simp only [topCupLo, topCupHi, topThru, mem_union, mem_filter, mem_univ, true_and] at hj hT
      rcases hj with hlt | ⟨_, hge⟩
      · have hlt' : (topIdx j).val < (M.partner (topIdx j)).val := hlt
        simp only [topIdx_val] at hlt'; omega
      · omega
    have hu : (topCupLo M ∪ topCupHi) ∪ topThru = univ := by
      ext j
      simp only [topCupLo, topCupHi, topThru, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : (M.partner (topIdx j)).val < n
      · exact Or.inr h
      · left
        rcases lt_trichotomy (topIdx j) (M.partner (topIdx j)) with hlt | heq | hgt
        · exact Or.inl hlt
        · exact absurd heq.symm (M.no_fixed (topIdx j))
        · exact Or.inr ⟨hgt, by omega⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
      card_univ, Fintype.card_fin]
  exact ⟨by omega, by omega, by omega⟩

private theorem exists_bot_perm {n : ℕ} (M : NoncrossingMatching n) :
    ∃ (hr : 2 * (botCapLo M).card ≤ n) (eBT : Fin (n - 2 * (botCapLo M).card) ≃ botThru M)
      (τInv : Equiv.Perm (Fin n)),
      (∀ t : Fin (botCapLo M).card, M.partner (botIdx (τInv ⟨2 * t.val, by omega⟩)) =
        botIdx (τInv ⟨2 * t.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 2 * (botCapLo M).card),
        τInv ⟨2 * (botCapLo M).card + s.val, by omega⟩ = (eBT s).val) := by
  let botCapHi : Finset (Fin n) := univ.filter fun i => M.partner (botIdx i) < botIdx i
  obtain ⟨hr, hBT_card, _⟩ := matching_cap_cup_cards M
  set r := (botCapLo M).card
  let eBL : Fin r ≃ botCapLo M := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eBT : Fin (n - 2 * r) ≃ botThru M := (Fintype.equivFinOfCardEq (by simp [hBT_card])).symm
  have hBL_partner_lt : ∀ t : Fin r, (M.partner (botIdx (eBL t).val)).val < n := fun t =>
    (mem_filter.mp (eBL t).property).2.2
  let τInvFun : Fin n → Fin n := fun j =>
    if hj : j.val < 2 * r then
      if j.val % 2 = 0 then (eBL ⟨j.val / 2, by omega⟩).val
      else ⟨(M.partner (botIdx (eBL ⟨j.val / 2, by omega⟩).val)).val,
        hBL_partner_lt ⟨j.val / 2, by omega⟩⟩
    else (eBT ⟨j.val - 2 * r, by omega⟩).val
  have hτInv_inj : Function.Injective τInvFun := by
    have hmem_even : ∀ (t : Fin r), (eBL t).val ∈ botCapLo M := fun t => (eBL t).property
    have hmem_odd : ∀ (t : Fin r),
        (⟨(M.partner (botIdx (eBL t).val)).val, hBL_partner_lt t⟩ : Fin n) ∈ botCapHi := fun t => by
      have hprop := (mem_filter.mp (eBL t).property).2
      simp only [botCapHi, mem_filter, mem_univ, true_and]
      have heq : botIdx (⟨(M.partner (botIdx (eBL t).val)).val, hBL_partner_lt t⟩ : Fin n) =
          M.partner (botIdx (eBL t).val) := Fin.ext rfl
      rw [heq, M.partner_partner]; exact hprop.1
    have hmem_thru : ∀ (s : Fin (n - 2 * r)), (eBT s).val ∈ botThru M := fun s => (eBT s).property
    intro a b hab
    dsimp only [τInvFun] at hab
    by_cases ha : a.val < 2 * r <;> by_cases hb : b.val < 2 * r
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha2 : a.val % 2 = 0 <;> by_cases hb2 : b.val % 2 = 0
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have := eBL.injective (Subtype.ext hab)
        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2.1
        have h2 := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2
        have h2 := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2.1
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 : (M.partner (botIdx (eBL ⟨a.val / 2, by omega⟩).val)).val =
            (M.partner (botIdx (eBL ⟨b.val / 2, by omega⟩).val)).val :=
          congrArg (Fin.val : Fin n → ℕ) hab
        have h2 := eBL.injective
          (Subtype.ext (botIdx_injective n (M.partner_injective (Fin.ext h1))))
        have hv := congrArg Fin.val h2; dsimp at hv; exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hB := (mem_filter.mp (hmem_thru ⟨b.val - 2 * r, by omega⟩)).2
      by_cases ha2 : a.val % 2 = 0
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2.2
        rw [hab] at hA; omega
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2
        rw [hab] at hA
        have hlt : (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val <
            (eBT ⟨b.val - 2 * r, by omega⟩).val := hA
        omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hA := (mem_filter.mp (hmem_thru ⟨a.val - 2 * r, by omega⟩)).2
      by_cases hb2 : b.val % 2 = 0
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2.2
        rw [← hab] at hB; omega
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2
        rw [← hab] at hB
        have hlt : (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val <
            (eBT ⟨a.val - 2 * r, by omega⟩).val := hB
        omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := eBT.injective (Subtype.ext hab)
      have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
  let τInv : Equiv.Perm (Fin n) :=
    Equiv.ofBijective τInvFun (Finite.injective_iff_bijective.mp hτInv_inj)
  refine ⟨hr, eBT, τInv, ?_, ?_⟩
  · intro t
    have h0 : 2 * t.val < 2 * r := by omega
    have h1 : 2 * t.val + 1 < 2 * r := by omega
    have he0 : (2 * t.val) % 2 = 0 := by omega
    have ho1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨2 * t.val / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    ext
    change (M.partner (botIdx (τInvFun ⟨2 * t.val, by omega⟩))).val =
      (botIdx (τInvFun ⟨2 * t.val + 1, by omega⟩)).val
    simp only [τInvFun, h0, h1, he0, ho1, ↓reduceDIte, ↓reduceIte, hd0, hd1, botIdx_val]
  · intro s
    have hge : ¬ (2 * r + s.val < 2 * r) := by omega
    have hsub : (⟨2 * r + s.val - 2 * r, by omega⟩ : Fin (n - 2 * r)) = s :=
      Fin.ext (by dsimp; omega)
    change τInvFun ⟨2 * r + s.val, by omega⟩ = (eBT s).val
    simp only [τInvFun, hge, ↓reduceDIte, hsub]

private theorem exists_top_perm {n : ℕ} (M : NoncrossingMatching n)
    (eBT : Fin (n - 2 * (botCapLo M).card) ≃ botThru M) :
    ∃ (hr : 2 * (botCapLo M).card ≤ n) (σ : Equiv.Perm (Fin n)),
      (∀ t : Fin (botCapLo M).card, M.partner (topIdx (σ ⟨2 * t.val, by omega⟩)) =
        topIdx (σ ⟨2 * t.val + 1, by omega⟩)) ∧
      (∀ s : Fin (n - 2 * (botCapLo M).card), M.partner (botIdx (eBT s).val) =
        topIdx (σ ⟨2 * (botCapLo M).card + s.val, by omega⟩)) := by
  let topCupHi : Finset (Fin n) :=
    univ.filter fun j => M.partner (topIdx j) < topIdx j ∧ n ≤ (M.partner (topIdx j)).val
  let topThru : Finset (Fin n) := univ.filter fun j => (M.partner (topIdx j)).val < n
  obtain ⟨hr, _, hTL_card⟩ := matching_cap_cup_cards M
  let r := (botCapLo M).card
  let eTL : Fin r ≃ topCupLo M := (Fintype.equivFinOfCardEq (by simp [r, hTL_card])).symm
  have hTL_partner_ge : ∀ t : Fin r, n ≤ (M.partner (topIdx (eTL t).val)).val := fun t => by
    have hlt : (topIdx (eTL t).val).val < (M.partner (topIdx (eTL t).val)).val :=
      (mem_filter.mp (eTL t).property).2
    simp only [topIdx_val] at hlt; omega
  have hBT_partner_ge : ∀ s : Fin (n - 2 * r), n ≤ (M.partner (botIdx (eBT s).val)).val := fun s =>
    (mem_filter.mp (eBT s).property).2
  let σFun : Fin n → Fin n := fun j =>
    if hj : j.val < 2 * r then
      if j.val % 2 = 0 then (eTL ⟨j.val / 2, by omega⟩).val
      else ⟨2 * n - 1 - (M.partner (topIdx (eTL ⟨j.val / 2, by omega⟩).val)).val,
        by have := hTL_partner_ge ⟨j.val / 2, by omega⟩; omega⟩
    else ⟨2 * n - 1 - (M.partner (botIdx (eBT ⟨j.val - 2 * r, by omega⟩).val)).val,
      by have := hBT_partner_ge ⟨j.val - 2 * r, by omega⟩; omega⟩
  have hσ_inj : Function.Injective σFun := by
    have hmem_even : ∀ (t : Fin r), (eTL t).val ∈ topCupLo M := fun t => (eTL t).property
    have hmem_odd : ∀ (t : Fin r),
        (⟨2 * n - 1 - (M.partner (topIdx (eTL t).val)).val,
          by have := hTL_partner_ge t; omega⟩ : Fin n) ∈ topCupHi := fun t => by
      have hprop := (mem_filter.mp (eTL t).property).2
      have hge := hTL_partner_ge t
      simp only [topCupHi, mem_filter, mem_univ, true_and]
      have heq : topIdx (⟨2 * n - 1 - (M.partner (topIdx (eTL t).val)).val, by omega⟩ : Fin n) =
          M.partner (topIdx (eTL t).val) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact ⟨hprop, by simp [topIdx]; omega⟩
    have hmem_thru : ∀ (s : Fin (n - 2 * r)),
        (⟨2 * n - 1 - (M.partner (botIdx (eBT s).val)).val,
          by have := hBT_partner_ge s; omega⟩ : Fin n) ∈ topThru := fun s => by
      have hge := hBT_partner_ge s
      simp only [topThru, mem_filter, mem_univ, true_and]
      have heq : topIdx (⟨2 * n - 1 - (M.partner (botIdx (eBT s).val)).val, by omega⟩ : Fin n) =
          M.partner (botIdx (eBT s).val) := Fin.ext (by dsimp [topIdx]; omega)
      rw [heq, M.partner_partner]; exact (eBT s).val.isLt
    intro a b hab
    dsimp only [σFun] at hab
    by_cases ha : a.val < 2 * r <;> by_cases hb : b.val < 2 * r
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha2 : a.val % 2 = 0 <;> by_cases hb2 : b.val % 2 = 0
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have := eTL.injective (Subtype.ext hab)
        have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2
        have h2 := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2.1
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2.1
        have h2 := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2
        rw [hab] at h1; exact absurd h1 (lt_asymm h2)
      · simp only [ha2, hb2, ↓reduceIte] at hab
        have h1 : 2 * n - 1 - (M.partner (topIdx (eTL ⟨a.val / 2, by omega⟩).val)).val =
            2 * n - 1 - (M.partner (topIdx (eTL ⟨b.val / 2, by omega⟩).val)).val :=
          congrArg (Fin.val : Fin n → ℕ) hab
        have hpa := (M.partner (topIdx (eTL ⟨a.val / 2, by omega⟩).val)).isLt
        have hpb := (M.partner (topIdx (eTL ⟨b.val / 2, by omega⟩).val)).isLt
        have hsub : (M.partner (topIdx (eTL ⟨a.val / 2, by omega⟩).val)).val =
            (M.partner (topIdx (eTL ⟨b.val / 2, by omega⟩).val)).val := by omega
        have h2 := eTL.injective
          (Subtype.ext (topIdx_injective n (M.partner_injective (Fin.ext hsub))))
        have hv : a.val / 2 = b.val / 2 := congrArg Fin.val h2
        exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hB := (mem_filter.mp (hmem_thru ⟨b.val - 2 * r, by omega⟩)).2
      by_cases ha2 : a.val % 2 = 0
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_even ⟨a.val / 2, by omega⟩)).2
        rw [hab] at hA
        have hlt : (topIdx _).val < (M.partner (topIdx _)).val := hA
        have hge : n ≤ (topIdx
            (⟨2 * n - 1 - (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val,
              by have := hBT_partner_ge ⟨b.val - 2 * r, by omega⟩; omega⟩ : Fin n)).val := by
          have hltp := (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).isLt
          have hgep := hBT_partner_ge ⟨b.val - 2 * r, by omega⟩
          simp only [topIdx_val]; omega
        omega
      · simp only [ha2, ↓reduceIte] at hab
        have hA := (mem_filter.mp (hmem_odd ⟨a.val / 2, by omega⟩)).2.2
        rw [hab] at hA; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hA := (mem_filter.mp (hmem_thru ⟨a.val - 2 * r, by omega⟩)).2
      by_cases hb2 : b.val % 2 = 0
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_even ⟨b.val / 2, by omega⟩)).2
        rw [← hab] at hB
        have hlt : (topIdx _).val < (M.partner (topIdx _)).val := hB
        have hge : n ≤ (topIdx
            (⟨2 * n - 1 - (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val,
              by have := hBT_partner_ge ⟨a.val - 2 * r, by omega⟩; omega⟩ : Fin n)).val := by
          have hltp := (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).isLt
          have hgep := hBT_partner_ge ⟨a.val - 2 * r, by omega⟩
          simp only [topIdx_val]; omega
        omega
      · simp only [hb2, ↓reduceIte] at hab
        have hB := (mem_filter.mp (hmem_odd ⟨b.val / 2, by omega⟩)).2.2
        rw [← hab] at hB; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h1 : 2 * n - 1 - (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val =
          2 * n - 1 - (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val :=
        congrArg (Fin.val : Fin n → ℕ) hab
      have hpa := (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).isLt
      have hpb := (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).isLt
      have hsub : (M.partner (botIdx (eBT ⟨a.val - 2 * r, by omega⟩).val)).val =
          (M.partner (botIdx (eBT ⟨b.val - 2 * r, by omega⟩).val)).val := by omega
      have h2 := eBT.injective
        (Subtype.ext (botIdx_injective n (M.partner_injective (Fin.ext hsub))))
      have hv : a.val - 2 * r = b.val - 2 * r := congrArg Fin.val h2
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨hr, σ, ?_, ?_⟩
  · intro t
    have h0 : 2 * t.val < 2 * r := by omega
    have h1 : 2 * t.val + 1 < 2 * r := by omega
    have he0 : (2 * t.val) % 2 = 0 := by omega
    have ho1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨2 * t.val / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    have hge := hTL_partner_ge t
    ext
    change (M.partner (topIdx (σFun ⟨2 * t.val, by omega⟩))).val =
      (topIdx (σFun ⟨2 * t.val + 1, by omega⟩)).val
    simp only [σFun, h0, h1, he0, ho1, ↓reduceDIte, ↓reduceIte, hd0, hd1, topIdx_val]
    have hlt := (M.partner (topIdx (eTL t).val)).isLt
    omega
  · intro s
    have hge : ¬ (2 * r + s.val < 2 * r) := by omega
    have hsub : (⟨2 * r + s.val - 2 * r, by omega⟩ : Fin (n - 2 * r)) = s :=
      Fin.ext (by dsimp; omega)
    have hgep := hBT_partner_ge s
    ext
    change (M.partner (botIdx (eBT s).val)).val = (topIdx (σFun ⟨2 * r + s.val, by omega⟩)).val
    simp only [σFun, hge, ↓reduceDIte, hsub, topIdx_val]
    have hlt := (M.partner (botIdx (eBT s).val)).isLt
    omega

private theorem matching_rep_even_injective {n r : ℕ} (M : NoncrossingMatching n)
    (hr : 2 * r ≤ n) (τInv σ : Equiv.Perm (Fin n))
    (hτ_bot : ∀ t : Fin r,
      M.partner (botIdx (τInv ⟨2 * t.val, by omega⟩)) = botIdx (τInv ⟨2 * t.val + 1, by omega⟩))
    (hσ_top : ∀ t : Fin r,
      M.partner (topIdx (σ ⟨2 * t.val, by omega⟩)) = topIdx (σ ⟨2 * t.val + 1, by omega⟩))
    (hthru : ∀ s : Fin (n - 2 * r),
      M.partner (botIdx (τInv ⟨2 * r + s.val, by omega⟩)) = topIdx (σ ⟨2 * r + s.val, by omega⟩)) :
    let rep : Fin n → Fin (2 * n) := fun j =>
      if h1 : j.val < r then botIdx (τInv ⟨2 * j.val, by omega⟩)
      else if h2 : j.val < 2 * r then topIdx (σ ⟨2 * (j.val - r), by omega⟩)
      else botIdx (τInv j)
    Function.Injective (fun j : Fin n => arcEvenIdx M (rep j)) := by
  intro rep
  have hpair_ne : ∀ a b : Fin n, a ≠ b → rep a ≠ rep b ∧ rep a ≠ M.partner (rep b) := by
    intro a b hab
    have hsame_arc : ∀ x y : Fin n, (rep x = rep y ∨ rep x = M.partner (rep y)) → x = y := by
      intro x y hxy
      by_cases hx1 : x.val < r <;> by_cases hy1 : y.val < r
      · simp only [rep, hx1, hy1, ↓reduceDIte] at hxy
        rcases hxy with h | h
        · have := τInv.injective (botIdx_injective n h)
          have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
        · rw [hτ_bot ⟨y.val, hy1⟩] at h
          have := τInv.injective (botIdx_injective n h)
          have hv := congrArg Fin.val this; dsimp at hv; omega
      · by_cases hy2 : y.val < 2 * r
        · simp only [rep, hx1, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h (botIdx_ne_topIdx _ _)
          · rw [hσ_top ⟨y.val - r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
        · simp only [rep, hx1, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · have := τInv.injective (botIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
          · have hy_eq : y = ⟨2 * r + (y.val - 2 * r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy_eq, hthru ⟨y.val - 2 * r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
      · by_cases hx2 : x.val < 2 * r
        · simp only [rep, hx1, hx2, hy1, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h.symm (botIdx_ne_topIdx _ _)
          · rw [hτ_bot ⟨y.val, hy1⟩] at h
            exact absurd h.symm (botIdx_ne_topIdx _ _)
        · simp only [rep, hx1, hx2, hy1, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · have := τInv.injective (botIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
          · rw [hτ_bot ⟨y.val, hy1⟩] at h
            have := τInv.injective (botIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
      · by_cases hx2 : x.val < 2 * r <;> by_cases hy2 : y.val < 2 * r
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · have := σ.injective (topIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; exact Fin.ext (by omega)
          · rw [hσ_top ⟨y.val - r, by omega⟩] at h
            have := σ.injective (topIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h.symm (botIdx_ne_topIdx _ _)
          · have hy_eq : y = ⟨2 * r + (y.val - 2 * r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy_eq, hthru ⟨y.val - 2 * r, by omega⟩] at h
            have := σ.injective (topIdx_injective n h)
            have hv := congrArg Fin.val this; dsimp at hv; omega
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact absurd h (botIdx_ne_topIdx _ _)
          · rw [hσ_top ⟨y.val - r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
        · simp only [rep, hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
          rcases hxy with h | h
          · exact τInv.injective (botIdx_injective n h)
          · have hy_eq : y = ⟨2 * r + (y.val - 2 * r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hy_eq, hthru ⟨y.val - 2 * r, by omega⟩] at h
            exact absurd h (botIdx_ne_topIdx _ _)
    exact ⟨fun h => hab (hsame_arc a b (Or.inl h)), fun h => hab (hsame_arc a b (Or.inr h))⟩
  intro a b hab
  by_contra hne
  obtain ⟨h1, h2⟩ := hpair_ne a b hne
  have hev : evenIdx (arcEvenIdx M (rep a)) = evenIdx (arcEvenIdx M (rep b)) :=
    congrArg evenIdx hab
  have hcase : ∀ z : Fin (2 * n), evenIdx (arcEvenIdx M z) = z ∨
      evenIdx (arcEvenIdx M z) = M.partner z := fun z => by
    unfold arcEvenIdx
    by_cases h : z.val % 2 = 0
    · left; simp only [h, ↓reduceIte]; exact Fin.ext (by simp [evenIdx]; omega)
    · right; simp only [h, ↓reduceIte]
      have hp : (M.partner z).val % 2 = 0 := by have := M.partner_parity z; omega
      exact Fin.ext (by simp [evenIdx]; omega)
  rcases hcase (rep a) with ha | ha <;> rcases hcase (rep b) with hb | hb
  · rw [ha, hb] at hev; exact h1 hev
  · rw [ha, hb] at hev; exact h2 hev
  · rw [ha, hb] at hev
    exact h2 (by rw [← M.partner_partner (rep a), hev])
  · rw [ha, hb] at hev; exact h1 (M.partner_injective hev)

/-- **Integral Temperley–Lieb Factorization**: over ANY commutative ring `k`, every planar tangle
diagram operator `tangleDiagramOp k M` lies in the Temperley–Lieb subalgebra `tlSubalgebra k n`. -/
theorem tangleDiagramOp_mem_tlSubalgebra {n : ℕ} (M : NoncrossingMatching n) :
    tangleDiagramOp k M ∈ tlSubalgebra k n := by
  obtain ⟨hr, eBT, τInv, hτ_bot, hτ_thru⟩ := exists_bot_perm M
  obtain ⟨_, σ, hσ_top, hσ_thru⟩ := exists_top_perm M eBT
  set r := (botCapLo M).card
  have hthru : ∀ s : Fin (n - 2 * r),
      M.partner (botIdx (τInv ⟨2 * r + s.val, by omega⟩)) =
        topIdx (σ ⟨2 * r + s.val, by omega⟩) := fun s => by
    rw [hτ_thru s, hσ_thru s]
  let τ : Equiv.Perm (Fin n) := τInv.symm
  let rep : Fin n → Fin (2 * n) := fun j =>
    if h1 : j.val < r then botIdx (τInv ⟨2 * j.val, by omega⟩)
    else if h2 : j.val < 2 * r then topIdx (σ ⟨2 * (j.val - r), by omega⟩)
    else botIdx (τInv j)
  have hrep_even_inj : Function.Injective (fun j : Fin n => arcEvenIdx M (rep j)) :=
    matching_rep_even_injective M hr τInv σ hτ_bot hσ_top hthru
  let eRep : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun j => arcEvenIdx M (rep j))
      (Finite.injective_iff_bijective.mp hrep_even_inj)
  set T : Module.End k (TensorPower k n) :=
    permOp k n σ * disjointCupCapProd k n r hr * permOp k n τ
  set ε : k := ∏ j : Fin n, orientSign k (rep j)
  have hε_sq : ε * ε = 1 := by
    dsimp only [ε]; rw [← Finset.prod_mul_distrib]; simp [orientSign_mul_self]
  have hbend : bendEquiv k n T = ε • matchingTensor k M := by
    ext w
    rw [bendEquiv_apply, Pi.smul_apply, smul_eq_mul]
    have hT_apply : T (Pi.single (botWord w) 1) (topWord w) =
        disjointCupCapProd k n r hr (Pi.single (fun j => botWord w (τInv j)) 1)
          (fun j => topWord w (σ j)) := by
      dsimp only [T]
      rw [mul_assoc, mul_apply_eq_comp, permOp_apply, mul_apply_eq_comp, permOp_single]
      rfl
    rw [hT_apply, disjointCupCapProd_single]
    have hflip_split : (∏ i : Fin n, flipSign k (w (botIdx i))) =
        (∏ t : Fin r, flipSign k (w (botIdx (τInv ⟨2 * t.val, by omega⟩))) *
          flipSign k (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩)))) *
        (∏ s : Fin (n - 2 * r), flipSign k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩)))) := by
      rw [← Equiv.prod_comp τInv]
      let eIdx : Fin r ⊕ Fin r ⊕ Fin (n - 2 * r) ≃ Fin n :=
        { toFun := fun x => match x with
            | Sum.inl t => ⟨2 * t.val, by omega⟩
            | Sum.inr (Sum.inl t) => ⟨2 * t.val + 1, by omega⟩
            | Sum.inr (Sum.inr s) => ⟨2 * r + s.val, by omega⟩
          invFun := fun j =>
            if h1 : j.val < 2 * r then
              if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
              else Sum.inr (Sum.inl ⟨j.val / 2, by omega⟩)
            else Sum.inr (Sum.inr ⟨j.val - 2 * r, by omega⟩)
          left_inv := fun x => by
            rcases x with t | t | s
            · have h1 : 2 * t.val < 2 * r := by omega
              have h2 : (2 * t.val) % 2 = 0 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; congr 1; ext; dsimp; omega
            · have h1 : 2 * t.val + 1 < 2 * r := by omega
              have h2 : (2 * t.val + 1) % 2 ≠ 0 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; congr 2; ext; dsimp; omega
            · have h1 : ¬ (2 * r + s.val < 2 * r) := by omega
              simp only [h1, ↓reduceDIte]; congr 2; ext; dsimp; omega
          right_inv := fun j => by
            by_cases h1 : j.val < 2 * r
            · by_cases h2 : j.val % 2 = 0
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ext; dsimp; omega
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ext; dsimp; omega
            · simp only [h1, ↓reduceDIte]; ext; dsimp; omega }
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type, Fintype.prod_sum_type,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      rfl
    have htail_prod : (if ∀ j : Fin n, 2 * r ≤ j.val →
          botWord w (τInv j) = topWord w (σ j) then (1 : k) else 0) =
        ∏ s : Fin (n - 2 * r),
          if botWord w (τInv ⟨2 * r + s.val, by omega⟩) =
            topWord w (σ ⟨2 * r + s.val, by omega⟩) then (1 : k) else 0 := by
      split_ifs with hall
      · symm
        refine Finset.prod_eq_one fun s _ => ?_
        have hs := hall ⟨2 * r + s.val, by omega⟩ (by dsimp; omega)
        simp only [hs, ↓reduceIte]
      · push Not at hall
        rcases hall with ⟨j, hj, hne⟩
        symm
        refine Finset.prod_eq_zero (mem_univ (⟨j.val - 2 * r, by omega⟩ : Fin (n - 2 * r))) ?_
        have hjeq : (⟨2 * r + (j.val - 2 * r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [hjeq, ite_eq_right_iff]; exact fun h => absurd h hne
    rw [hflip_split, htail_prod]
    have hLHS :
        ((∏ t : Fin r, flipSign k (w (botIdx (τInv ⟨2 * t.val, by omega⟩))) *
            flipSign k (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩)))) *
          (∏ s : Fin (n - 2 * r),
            flipSign k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩))))) *
        ((∏ t : Fin r,
          if topWord w (σ ⟨2 * t.val, by omega⟩) =
              topWord w (σ ⟨2 * t.val + 1, by omega⟩) then (0 : k)
          else if botWord w (τInv ⟨2 * t.val, by omega⟩) =
                topWord w (σ ⟨2 * t.val, by omega⟩) ∧
              botWord w (τInv ⟨2 * t.val + 1, by omega⟩) =
                topWord w (σ ⟨2 * t.val + 1, by omega⟩) then 1
          else if botWord w (τInv ⟨2 * t.val, by omega⟩) =
                topWord w (σ ⟨2 * t.val + 1, by omega⟩) ∧
              botWord w (τInv ⟨2 * t.val + 1, by omega⟩) =
                topWord w (σ ⟨2 * t.val, by omega⟩) then -1
          else 0) *
        (∏ s : Fin (n - 2 * r),
          if botWord w (τInv ⟨2 * r + s.val, by omega⟩) =
            topWord w (σ ⟨2 * r + s.val, by omega⟩) then (1 : k) else 0)) =
        (∏ t : Fin r,
          arcCoeff k (w (botIdx (τInv ⟨2 * t.val, by omega⟩)))
            (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩))) *
          arcCoeff k (w (topIdx (σ ⟨2 * t.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * t.val + 1, by omega⟩)))) *
        (∏ s : Fin (n - 2 * r),
          arcCoeff k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * r + s.val, by omega⟩)))) := by
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        exact cupCap_four_bool k _ _ _ _
      · refine Finset.prod_congr rfl fun s _ => ?_
        exact thru_two_bool k _ _
    rw [hLHS, Finset.prod_mul_distrib]
    have hrep_prod :
        (∏ j : Fin n, arcCoeff k (w (rep j)) (w (M.partner (rep j)))) =
        ((∏ t : Fin r,
          arcCoeff k (w (botIdx (τInv ⟨2 * t.val, by omega⟩)))
            (w (botIdx (τInv ⟨2 * t.val + 1, by omega⟩)))) *
        (∏ t : Fin r,
          arcCoeff k (w (topIdx (σ ⟨2 * t.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * t.val + 1, by omega⟩))))) *
        (∏ s : Fin (n - 2 * r),
          arcCoeff k (w (botIdx (τInv ⟨2 * r + s.val, by omega⟩)))
            (w (topIdx (σ ⟨2 * r + s.val, by omega⟩)))) := by
      let eRepIdx : Fin r ⊕ Fin r ⊕ Fin (n - 2 * r) ≃ Fin n :=
        { toFun := fun x => match x with
            | Sum.inl t => ⟨t.val, by omega⟩
            | Sum.inr (Sum.inl t) => ⟨r + t.val, by omega⟩
            | Sum.inr (Sum.inr s) => ⟨2 * r + s.val, by omega⟩
          invFun := fun j =>
            if h1 : j.val < r then Sum.inl ⟨j.val, h1⟩
            else if h2 : j.val < 2 * r then Sum.inr (Sum.inl ⟨j.val - r, by omega⟩)
            else Sum.inr (Sum.inr ⟨j.val - 2 * r, by omega⟩)
          left_inv := fun x => by
            rcases x with t | t | s
            · simp [t.isLt]
            · have h1 : ¬ (r + t.val < r) := by omega
              have h2 : r + t.val < 2 * r := by omega
              simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega
            · have h1 : ¬ (2 * r + s.val < r) := by omega
              have h2 : ¬ (2 * r + s.val < 2 * r) := by omega
              simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega
          right_inv := fun j => by
            by_cases h1 : j.val < r
            · simp [h1]
            · by_cases h2 : j.val < 2 * r
              · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega
              · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega }
      rw [← Equiv.prod_comp eRepIdx, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : t.val < r := t.isLt
          change arcCoeff k (w (rep ⟨t.val, by omega⟩))
            (w (M.partner (rep ⟨t.val, by omega⟩))) = _
          simp only [rep, h1, ↓reduceDIte, hτ_bot t]
        · refine Finset.prod_congr rfl fun t _ => ?_
          have h1 : ¬ (r + t.val < r) := by omega
          have h2 : r + t.val < 2 * r := by omega
          have hsub : r + t.val - r = t.val := by omega
          change arcCoeff k (w (rep ⟨r + t.val, by omega⟩))
            (w (M.partner (rep ⟨r + t.val, by omega⟩))) = _
          simp only [rep, h1, h2, ↓reduceDIte, hsub, hσ_top t]
      · refine Finset.prod_congr rfl fun s _ => ?_
        have h1 : ¬ (2 * r + s.val < r) := by omega
        have h2 : ¬ (2 * r + s.val < 2 * r) := by omega
        change arcCoeff k (w (rep ⟨2 * r + s.val, by omega⟩))
          (w (M.partner (rep ⟨2 * r + s.val, by omega⟩))) = _
        simp only [rep, h1, h2, ↓reduceDIte, hthru s]
    rw [← hrep_prod]
    calc
      (∏ j : Fin n, arcCoeff k (w (rep j)) (w (M.partner (rep j))))
          = ∏ j : Fin n,
              (orientSign k (rep j) *
                arcCoeff k (w (evenIdx (arcEvenIdx M (rep j))))
                  (w (M.partner (evenIdx (arcEvenIdx M (rep j)))))) :=
            Finset.prod_congr rfl fun j _ => arcCoeff_eq_orientSign_mul k M (rep j) w
      _ = ε * ∏ j : Fin n,
            arcCoeff k (w (evenIdx (eRep j))) (w (M.partner (evenIdx (eRep j)))) := by
            rw [Finset.prod_mul_distrib]; rfl
      _ = ε * matchingTensor k M w := by
            rw [Equiv.prod_comp eRep
              (fun i => arcCoeff k (w (evenIdx i)) (w (M.partner (evenIdx i))))]
            rfl
  have htangle : tangleDiagramOp k M = ε • T := by
    apply (bendEquiv k n).injective
    rw [bendEquiv_tangleDiagramOp, map_smul, hbend, smul_smul, hε_sq, one_smul]
  rw [htangle]
  exact Subalgebra.smul_mem _ (mul_mem (mul_mem (permOp_mem_tlSubalgebra k n σ)
    (disjointCupCapProd_mem_tlSubalgebra k n r hr)) (permOp_mem_tlSubalgebra k n τ)) ε

/-- **Temperley–Lieb Schur–Weyl Duality for `sl₂`**: over any characteristic-zero field `K`, the
Temperley–Lieb subalgebra `tlSubalgebra K n` coincides with the full `sl₂`-commutant
`sl2EndSubalgebra K n`. -/
theorem tlSubalgebra_eq_sl2EndSubalgebra {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    tlSubalgebra K n = sl2EndSubalgebra K n := by
  refine le_antisymm (tlSubalgebra_le_sl2EndSubalgebra K n) ?_
  intro T hT
  set b := sl2EndBasisTangleDiagramOp (K := K) n
  have hrep : (⟨T, hT⟩ : sl2EndSubalgebra K n) = ∑ M : NoncrossingMatching n,
      (b.repr ⟨T, hT⟩ M) • b M := (b.sum_repr ⟨T, hT⟩).symm
  have hT_eq : T = ∑ M : NoncrossingMatching n, (b.repr ⟨T, hT⟩ M) • tangleDiagramOp K M := by
    have hval := congrArg (sl2EndSubalgebra K n).val hrep
    rw [map_sum] at hval
    simp only [map_smul, Subalgebra.coe_val, b, sl2EndBasisTangleDiagramOp_apply] at hval
    exact hval
  rw [hT_eq]
  exact sum_mem fun M _ =>
    Subalgebra.smul_mem _ (tangleDiagramOp_mem_tlSubalgebra K M) _

/-- Over any characteristic-zero field `K`, `dim_K tlSubalgebra K n = catalan n`. -/
theorem finrank_tlSubalgebra {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (tlSubalgebra K n) = catalan n := by
  rw [tlSubalgebra_eq_sl2EndSubalgebra, finrank_sl2EndSubalgebra]

end SchurWeylDuality

/-! ### Section 6: Symplectic Invariant Pairing and Loop-Counting Inner Product -/

section LoopCounting

open NoncrossingMatching

variable (k : Type*) [CommRing k]

/-- The canonical `sl₂`-invariant tensor-power symplectic pairing on `TensorPower k m`,
induced by `ω(e_x, e_y) = arcCoeff k x y` on every tensor factor. -/
def sympPairing (m : ℕ) : TensorPower k m →ₗ[k] TensorPower k m →ₗ[k] k where
  toFun f :=
    { toFun := fun g =>
        ∑ u : Fin m → Bool, (∏ i : Fin m, flipSign k (u i)) * f u * g (fun i => !(u i))
      map_add' := fun g₁ g₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_; ring }
  map_add' f₁ f₂ := LinearMap.ext fun g => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r f := LinearMap.ext fun g => by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; ring

theorem sympPairing_apply {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m f g =
      ∑ u : Fin m → Bool, (∏ i : Fin m, flipSign k (u i)) * f u * g (fun i => !(u i)) :=
  rfl

/-- `sympPairing k m` equals the tensor product of the symplectic form `ω = arcCoeff` on every
tensor factor. -/
theorem sympPairing_eq_tensorSymp {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m f g =
      ∑ u : Fin m → Bool, ∑ v : Fin m → Bool,
        (∏ i : Fin m, arcCoeff k (u i) (v i)) * f u * g v := by
  rw [sympPairing_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (fun i => !(u i))]
  · congr 2
    refine Finset.prod_congr rfl fun i _ => (arcCoeff_not_right k (u i)).symm
  · intro v _ hv
    have hex : ∃ i : Fin m, v i ≠ !(u i) := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    have hzero : ∏ j : Fin m, arcCoeff k (u j) (v j) = 0 := by
      refine Finset.prod_eq_zero (mem_univ i) ?_
      cases h1 : u i <;> cases h2 : v i <;> simp_all [arcCoeff]
    rw [hzero, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- `sl₂`-invariance of `sympPairing` under `opE`:
`sympPairing (opE f) g + sympPairing f (opE g) = 0`. -/
theorem sympPairing_opE_add {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m (opE k m f) g + sympPairing k m f (opE k m g) = 0 := by
  simp only [sympPairing_apply, opE_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun u i => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = false then g (Function.update (fun j => !(u j)) i true) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  let flipI : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun u => Function.update u i (!(u i))
      invFun := fun u => Function.update u i (!(u i))
      left_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji]
      right_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji] }
  rw [← Equiv.sum_comp flipI (fun u => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = false then g (Function.update (fun j => !(u j)) i true) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  cases hui : u i
  · have hfi : flipI u i = true := by simp [flipI, hui]
    have hnot : (!(flipI u i)) = false := by simp [hfi]
    have hupd1 : flipI u = Function.update u i true := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hupd2 : Function.update (fun j => !(flipI u j)) i true = fun j => !(u j) := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hprod : (∏ j : Fin m, flipSign k (flipI u j)) = -(∏ j : Fin m, flipSign k (u j)) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
        hfi, hui, flipSign_true, flipSign_false, neg_one_mul, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipI, hji]
    simp only [hnot, ↓reduceIte]
    rw [hprod, hupd2, hupd1]
    ring
  · have hfi : flipI u i = false := by simp [flipI, hui]
    simp [hfi]

/-- `sl₂`-invariance of `sympPairing` under `opF`:
`sympPairing (opF f) g + sympPairing f (opF g) = 0`. -/
theorem sympPairing_opF_add {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m (opF k m f) g + sympPairing k m f (opF k m g) = 0 := by
  simp only [sympPairing_apply, opF_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun u i => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = true then g (Function.update (fun j => !(u j)) i false) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  let flipI : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun u => Function.update u i (!(u i))
      invFun := fun u => Function.update u i (!(u i))
      left_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji]
      right_inv := fun u => by
        ext j; by_cases hji : j = i <;> simp [hji] }
  rw [← Equiv.sum_comp flipI (fun u => (∏ j : Fin m, flipSign k (u j)) * f u *
      if (!(u i)) = true then g (Function.update (fun j => !(u j)) i false) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  cases hui : u i
  · have hfi : flipI u i = true := by simp [flipI, hui]
    simp [hfi]
  · have hfi : flipI u i = false := by simp [flipI, hui]
    have hnot : (!(flipI u i)) = true := by simp [hfi]
    have hupd1 : flipI u = Function.update u i false := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hupd2 : Function.update (fun j => !(flipI u j)) i false = fun j => !(u j) := by
      ext j; by_cases hji : j = i <;> simp [flipI, hji, hui]
    have hprod : (∏ j : Fin m, flipSign k (flipI u j)) = -(∏ j : Fin m, flipSign k (u j)) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
        hfi, hui, flipSign_false, flipSign_true, one_mul, neg_one_mul, neg_neg]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [flipI, hji]
    simp only [hnot, ↓reduceIte]
    rw [hprod, hupd2, hupd1]
    ring

/-- `sl₂`-invariance of `sympPairing` under `opH`:
`sympPairing (opH f) g + sympPairing f (opH g) = 0`. -/
theorem sympPairing_opH_add {m : ℕ} (f g : TensorPower k m) :
    sympPairing k m (opH k m f) g + sympPairing k m f (opH k m g) = 0 := by
  simp only [sympPairing_apply, opH_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hneg : negCount u + negCount (fun i => !(u i)) = m := by
    unfold negCount
    have hdisj : Disjoint (univ.filter fun i : Fin m => u i = true)
        (univ.filter fun i : Fin m => (!(u i)) = true) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
    have hunion : (univ.filter fun i : Fin m => u i = true) ∪
        (univ.filter fun i : Fin m => (!(u i)) = true) = univ := by
      ext i; cases h : u i <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hsum_zero : (((m : ℤ) - 2 * (negCount u : ℤ) : ℤ) : k) +
      (((m : ℤ) - 2 * (negCount (fun i => !(u i)) : ℤ) : ℤ) : k) = 0 := by
    rw [← Int.cast_add]
    have : ((m : ℤ) - 2 * (negCount u : ℤ)) +
        ((m : ℤ) - 2 * (negCount (fun i => !(u i)) : ℤ)) = 0 := by omega
    rw [this, Int.cast_zero]
  linear_combination ((∏ i : Fin m, flipSign k (u i)) * f u * g (fun i => !(u i))) * hsum_zero

/-- The even-vertex transition permutation `i ↦ (M₂(M₁(2i))) / 2` on `Fin m`, whose cycles are
in bijection with the closed loops in the union `M₁ ∪ M₂`. -/
def loopPerm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(M₂.partner (M₁.partner (evenIdx i))).val / 2, by omega⟩
  invFun i := ⟨(M₁.partner (M₂.partner (evenIdx i))).val / 2, by omega⟩
  left_inv i := by
    have hp1 : (M₁.partner (evenIdx i)).val % 2 = 1 := M₁.partner_evenIdx_mod_two i
    have hp2 : (M₂.partner (M₁.partner (evenIdx i))).val % 2 = 0 := by
      have := M₂.partner_parity (M₁.partner (evenIdx i)); omega
    have heq : evenIdx (⟨(M₂.partner (M₁.partner (evenIdx i))).val / 2, by omega⟩ : Fin m) =
        M₂.partner (M₁.partner (evenIdx i)) := Fin.ext (by simp only [evenIdx_val]; omega)
    ext; dsimp only; rw [heq, M₂.partner_partner, M₁.partner_partner, evenIdx_val]; omega
  right_inv i := by
    have hp1 : (M₂.partner (evenIdx i)).val % 2 = 1 := M₂.partner_evenIdx_mod_two i
    have hp2 : (M₁.partner (M₂.partner (evenIdx i))).val % 2 = 0 := by
      have := M₁.partner_parity (M₂.partner (evenIdx i)); omega
    have heq : evenIdx (⟨(M₁.partner (M₂.partner (evenIdx i))).val / 2, by omega⟩ : Fin m) =
        M₁.partner (M₂.partner (evenIdx i)) := Fin.ext (by simp only [evenIdx_val]; omega)
    ext; dsimp only; rw [heq, M₁.partner_partner, M₂.partner_partner, evenIdx_val]; omega

theorem evenIdx_loopPerm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) (i : Fin m) :
    evenIdx (loopPerm M₁ M₂ i) = M₂.partner (M₁.partner (evenIdx i)) := by
  have hp1 : (M₁.partner (evenIdx i)).val % 2 = 1 := M₁.partner_evenIdx_mod_two i
  have hp2 : (M₂.partner (M₁.partner (evenIdx i))).val % 2 = 0 := by
    have := M₂.partner_parity (M₁.partner (evenIdx i)); omega
  exact Fin.ext (by simp only [evenIdx_val, loopPerm]; dsimp; omega)

theorem evenIdx_loopPerm_symm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) (i : Fin m) :
    evenIdx ((loopPerm M₁ M₂).symm i) = M₁.partner (M₂.partner (evenIdx i)) := by
  have hp1 : (M₂.partner (evenIdx i)).val % 2 = 1 := M₂.partner_evenIdx_mod_two i
  have hp2 : (M₁.partner (M₂.partner (evenIdx i))).val % 2 = 0 := by
    have := M₁.partner_parity (M₂.partner (evenIdx i)); omega
  exact Fin.ext (by simp only [evenIdx_val, loopPerm]; dsimp; omega)

/-- Equivalence relation on `Fin m` whose equivalence classes are the closed loops of `M₁ ∪ M₂`. -/
def loopSetoid {m : ℕ} (M₁ M₂ : NoncrossingMatching m) : Setoid (Fin m) :=
  Relation.EqvGen.setoid (fun i j => loopPerm M₁ M₂ i = j)

/-- The number of closed loops formed by superimposing two noncrossing matchings `M₁` and `M₂`
on `Fin (2 * m)`. -/
def numLoops {m : ℕ} (M₁ M₂ : NoncrossingMatching m) : ℕ := by
  classical
  exact Fintype.card (Quotient (loopSetoid M₁ M₂))

/-- Superimposing a noncrossing matching `M` with itself produces `m` closed loops. -/
theorem numLoops_self {m : ℕ} (M : NoncrossingMatching m) : numLoops M M = m := by
  classical
  unfold numLoops
  have hperm : loopPerm M M = 1 := by
    ext i; dsimp [loopPerm]; rw [M.partner_partner, evenIdx_val]; omega
  have heq_rel : ∀ i j : Fin m, (loopSetoid M M).r i j ↔ i = j := by
    intro i j
    constructor
    · intro h
      induction h with
      | rel x y hxy => simpa [hperm] using hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl i
  have hequiv : Quotient (loopSetoid M M) ≃ Fin m :=
    { toFun := Quotient.lift id (fun a b hab => (heq_rel a b).mp hab)
      invFun := fun i => ⟦i⟧
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_fin]

/-- Loop count is symmetric in `M₁` and `M₂`. -/
theorem numLoops_symm {m : ℕ} (M₁ M₂ : NoncrossingMatching m) :
    numLoops M₁ M₂ = numLoops M₂ M₁ := by
  classical
  unfold numLoops
  have hrel : ∀ i j : Fin m, (loopSetoid M₁ M₂).r i j ↔ (loopSetoid M₂ M₁).r i j := by
    have hfwd : ∀ (A B : NoncrossingMatching m) (i j : Fin m),
        (loopSetoid A B).r i j → (loopSetoid B A).r i j := by
      intro A B i j h
      induction h with
      | rel x y hxy =>
        apply Relation.EqvGen.symm
        apply Relation.EqvGen.rel
        have h1 : loopPerm B A y = (loopPerm A B).symm y := by
          ext; rfl
        rw [h1, ← hxy, Equiv.symm_apply_apply]
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    intro i j; exact ⟨hfwd M₁ M₂ i j, hfwd M₂ M₁ i j⟩
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun i => (⟦i⟧ : Quotient (loopSetoid M₂ M₁)))
        (fun a b hab => Quotient.sound ((hrel a b).mp hab))
      invFun := Quotient.lift (fun i => (⟦i⟧ : Quotient (loopSetoid M₁ M₂)))
        (fun a b hab => Quotient.sound ((hrel a b).mpr hab))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- **Kauffman Loop-Counting Inner Product**: for any two noncrossing matchings
`M₁ M₂ : NoncrossingMatching m` and any commutative ring `k`, the symplectic pairing of
`matchingTensor k M₁` and `matchingTensor k M₂` equals `2 ^ (numLoops M₁ M₂)`. -/
theorem matchingPairing_eq_two_pow_loops {m : ℕ} (M₁ M₂ : NoncrossingMatching m) :
    sympPairing k (2 * m) (matchingTensor k M₁) (matchingTensor k M₂) =
      (2 : k) ^ numLoops M₁ M₂ := by
  classical
  let compat (u : Fin (2 * m) → Bool) : Prop :=
    ∀ j : Fin (2 * m), u (M₁.partner j) = !(u j) ∧ u (M₂.partner j) = !(u j)
  have hterm : ∀ u : Fin (2 * m) → Bool,
      (∏ j : Fin (2 * m), flipSign k (u j)) *
          matchingTensor k M₁ u * matchingTensor k M₂ (fun j => !(u j)) =
        if compat u then (1 : k) else 0 := by
    intro u
    by_cases hc : compat u
    · simp only [hc, ↓reduceIte]
      have hM1 : matchingTensor k M₁ u = ∏ i : Fin m, flipSign k (u (evenIdx i)) :=
        matchingTensor_compat_eq_prod_flipSign k M₁ fun j => (hc j).1
      have hM2_compat : ∀ j : Fin (2 * m), (!(u (M₂.partner j))) = !(!(u j)) := fun j => by
        rw [(hc j).2]
      have hM2 : matchingTensor k M₂ (fun j => !(u j)) =
          ∏ i : Fin m, flipSign k (!(u (evenIdx i))) :=
        matchingTensor_compat_eq_prod_flipSign k M₂ hM2_compat
      have hflip : (∏ j : Fin (2 * m), flipSign k (u j)) = (-1 : k) ^ m := by
        rw [← Equiv.prod_comp M₁.arcSplitEquiv, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
        have hpair : ∀ i : Fin m,
            flipSign k (u (M₁.arcSplitEquiv (Sum.inl i))) *
              flipSign k (u (M₁.arcSplitEquiv (Sum.inr i))) = (-1 : k) := fun i => by
          change flipSign k (u (evenIdx i)) * flipSign k (u (M₁.partner (evenIdx i))) = -1
          rw [(hc (evenIdx i)).1, flipSign_not, mul_neg, flipSign_mul_self]
        simp [hpair]
      have hM2_sign : (∏ i : Fin m, flipSign k (!(u (evenIdx i)))) =
          (-1 : k) ^ m * ∏ i : Fin m, flipSign k (u (evenIdx i)) := by
        calc
          (∏ i : Fin m, flipSign k (!(u (evenIdx i))))
              = ∏ i : Fin m, ((-1 : k) * flipSign k (u (evenIdx i))) :=
                Finset.prod_congr rfl fun i _ => by rw [flipSign_not, neg_one_mul]
          _ = (-1 : k) ^ m * ∏ i : Fin m, flipSign k (u (evenIdx i)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
      rw [hflip, hM1, hM2, hM2_sign]
      have hsq1 : ((-1 : k) ^ m) * ((-1 : k) ^ m) = 1 := by
        rw [← mul_pow]; norm_num
      have hsq2 : (∏ i : Fin m, flipSign k (u (evenIdx i))) *
          (∏ i : Fin m, flipSign k (u (evenIdx i))) = 1 := by
        rw [← Finset.prod_mul_distrib]; simp [flipSign_mul_self]
      calc
        (-1 : k) ^ m * (∏ i : Fin m, flipSign k (u (evenIdx i))) *
            ((-1 : k) ^ m * ∏ i : Fin m, flipSign k (u (evenIdx i)))
            = ((-1 : k) ^ m * (-1 : k) ^ m) *
                ((∏ i : Fin m, flipSign k (u (evenIdx i))) *
                  (∏ i : Fin m, flipSign k (u (evenIdx i)))) := by ring
        _ = 1 := by rw [hsq1, hsq2, one_mul]
    · simp only [hc, ↓reduceIte]
      by_contra hnz
      apply hc
      intro j
      have hnz1 : matchingTensor k M₁ u ≠ 0 := by
        intro h; rw [h, mul_zero, zero_mul] at hnz; exact hnz rfl
      have hnz2 : matchingTensor k M₂ (fun i => !(u i)) ≠ 0 := by
        intro h; rw [h, mul_zero] at hnz; exact hnz rfl
      refine ⟨matchingTensor_ne_zero_compat k M₁ hnz1 j, ?_⟩
      have h2 := matchingTensor_ne_zero_compat k M₂ hnz2 j
      simpa using h2
  rw [sympPairing_apply]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hbij : {u : Fin (2 * m) → Bool // compat u} ≃ (Quotient (loopSetoid M₁ M₂) → Bool) :=
    { toFun := fun ⟨u, hu⟩ =>
        Quotient.lift (fun i : Fin m => u (evenIdx i)) (fun a b hab => by
          change Relation.EqvGen _ a b at hab
          induction hab with
          | rel x y hxy =>
            rw [← hxy, evenIdx_loopPerm, (hu _).2, (hu _).1, Bool.not_not]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      invFun := fun g =>
        ⟨fun j => if h : j.val % 2 = 0 then g ⟦⟨j.val / 2, by omega⟩⟧
          else !(g ⟦⟨(M₁.partner j).val / 2, by omega⟩⟧), by
          intro j
          constructor
          · by_cases hj : j.val % 2 = 0
            · have hp : (M₁.partner j).val % 2 ≠ 0 := by have := M₁.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte, M₁.partner_partner]
            · have hp : (M₁.partner j).val % 2 = 0 := by have := M₁.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte, Bool.not_not]
          · by_cases hj : j.val % 2 = 0
            · have hp : (M₂.partner j).val % 2 ≠ 0 := by have := M₂.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte]
              congr 1
              apply congrArg g
              apply Quotient.sound
              apply Relation.EqvGen.rel
              have hj_eq : j = evenIdx ⟨j.val / 2, by omega⟩ := Fin.ext (by simp [evenIdx]; omega)
              have h1 : evenIdx ⟨(M₁.partner (M₂.partner j)).val / 2, by omega⟩ =
                  M₁.partner (M₂.partner j) := by
                have hp2 : (M₁.partner (M₂.partner j)).val % 2 = 0 := by
                  have := M₁.partner_parity (M₂.partner j); omega
                exact Fin.ext (by simp [evenIdx]; omega)
              apply evenIdx_injective m
              rw [evenIdx_loopPerm, h1, M₁.partner_partner, M₂.partner_partner, ← hj_eq]
            · have hp : (M₂.partner j).val % 2 = 0 := by have := M₂.partner_parity j; omega
              simp only [hj, hp, ↓reduceDIte, Bool.not_not]
              apply congrArg g
              apply Quotient.sound
              apply Relation.EqvGen.symm
              apply Relation.EqvGen.rel
              have h1 : evenIdx ⟨(M₁.partner j).val / 2, by omega⟩ = M₁.partner j := by
                have hp1 : (M₁.partner j).val % 2 = 0 := by have := M₁.partner_parity j; omega
                exact Fin.ext (by simp [evenIdx]; omega)
              apply evenIdx_injective m
              rw [evenIdx_loopPerm, h1, M₁.partner_partner]
              exact Fin.ext (by simp [evenIdx]; omega)⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext
        ext j
        by_cases hj : j.val % 2 = 0
        · simp only [hj, ↓reduceDIte]
          change u (evenIdx ⟨j.val / 2, by omega⟩) = u j
          have h1 : evenIdx (⟨j.val / 2, by omega⟩ : Fin m) = j :=
            Fin.ext (by simp only [evenIdx_val]; omega)
          rw [h1]
        · simp only [hj, ↓reduceDIte]
          change (!(u (evenIdx ⟨(M₁.partner j).val / 2, by omega⟩))) = u j
          have hp : (M₁.partner j).val % 2 = 0 := by have := M₁.partner_parity j; omega
          have h1 : evenIdx (⟨(M₁.partner j).val / 2, by omega⟩ : Fin m) = M₁.partner j :=
            Fin.ext (by simp only [evenIdx_val]; omega)
          rw [h1, (hu j).1, Bool.not_not]
      right_inv := fun g => by
        funext q
        refine Quotient.inductionOn q fun i => ?_
        have he : (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
        change (if h : (evenIdx i).val % 2 = 0 then g ⟦⟨(evenIdx i).val / 2, by omega⟩⟧
          else !(g ⟦⟨(M₁.partner (evenIdx i)).val / 2, by omega⟩⟧)) = g ⟦i⟧
        simp only [he, ↓reduceDIte]
        have hi : (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i :=
          Fin.ext (by simp only [evenIdx_val]; omega)
        rw [hi] }
  have hcard : (univ.filter compat).card = 2 ^ numLoops M₁ M₂ := by
    rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_bool]
    rfl
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- The symplectic self-pairing of `matchingTensor k M` equals `2 ^ m`. -/
theorem matchingPairing_self {m : ℕ} (M : NoncrossingMatching m) :
    sympPairing k (2 * m) (matchingTensor k M) (matchingTensor k M) = (2 : k) ^ m := by
  rw [matchingPairing_eq_two_pow_loops, numLoops_self]

end LoopCounting

end ExoticS4.SchurWeylSL2
