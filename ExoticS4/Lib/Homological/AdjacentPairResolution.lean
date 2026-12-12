/-
Adjacent-pair cup-insertion resolution of `Sym^m V` (`dim V = 2`), Paper X Prop 7.2 / §C.4
(l. 4142–4153) and §C.1 (l. 7031–7048).
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Adjacent-pair resolution of `Sym^m V`

Over any commutative ring `k`, we formalize the combinatorial resolution of `Sym^m V` (`dim V = 2`)
by adjacent-pair cup insertions (Paper X Prop 7.2, l. 4142–4153; §C.1, l. 7031–7048).

In homological degree `j`, the chain module is
`ChainSpace k m j := AdjacentPairSet m j → (Fin (m - 2 * j) → Bool) → k`,
where `AdjacentPairSet m j` indexes `j` pairwise disjoint adjacent pairs `{a, a + 1} ⊆ {0, …, m-1}`.
The differential `d m j : ChainSpace k m (j + 1) →ₗ[k] ChainSpace k m j` removes the `r`-th pair
with sign `(-1)^r` and inserts the skew cup `01 - 10` at that pair's slot position.

## Main results

1. `card_adjacentPairSet`: `Fintype.card (AdjacentPairSet m j) = Nat.choose (m - j) j`.
2. `d_comp_d`: `d m j ∘ₗ d m (j + 1) = 0`.
3. `eulerCharacteristic_eq`:
   `∑ j : Fin (m / 2 + 1), (-1 : ℤ) ^ j.val * (Nat.choose (m - j.val) j.val * 2 ^ (m - 2 * j.val))`
   `= m + 1`.
4. `exact_of_pos`: `LinearMap.ker (d m j) = LinearMap.range (d m (j + 1))` (exactness in every
   positive homological degree `j + 1 ≥ 1`, over any `CommRing k`).
5. `h0EquivSym`: `(ChainSpace k m 0 ⧸ LinearMap.range (d m 0)) ≃ₗ[k] (Fin (m + 1) → k)`.
-/

@[expose] public section

namespace ExoticS4.AdjacentPairResolution

/-! ### 1. Disjoint adjacent pairs and their cardinality -/

/-- A configuration of `j` pairwise disjoint adjacent pairs `{pos r, pos r + 1} ⊆ {0, …, m - 1}`,
recorded by their left endpoints `pos : Fin j → ℕ` in increasing order with gaps at least `2`. -/
@[ext]
structure AdjacentPairSet (m j : ℕ) where
  /-- Left endpoints of the `j` adjacent pairs. -/
  pos : Fin j → ℕ
  /-- Each pair `{pos r, pos r + 1}` lies inside `{0, …, m - 1}`. -/
  lt_bound : ∀ r : Fin j, pos r + 1 < m
  /-- Consecutive pairs are disjoint: `pos r + 2 ≤ pos (r + 1)`. -/
  gap : ∀ (r : Fin j) (hr : r.val + 1 < j), pos r + 2 ≤ pos ⟨r.val + 1, hr⟩

instance (m j : ℕ) : DecidableEq (AdjacentPairSet m j) := fun J₁ J₂ =>
  decidable_of_iff (J₁.pos = J₂.pos) ⟨AdjacentPairSet.ext, congrArg AdjacentPairSet.pos⟩

namespace AdjacentPairSet

theorem pos_add_two_mul_le {m j : ℕ} (J : AdjacentPairSet m j) {r s : Fin j} (h : r ≤ s) :
    J.pos r + 2 * (s.val - r.val) ≤ J.pos s := by
  have hle : r.val ≤ s.val := h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing s with
  | zero =>
    have hrs : s = r := Fin.ext (by omega)
    subst hrs; simp
  | succ d ih =>
    have hsLt := s.isLt
    have hs' : r.val + d < j := by omega
    have hstep := ih (s := ⟨r.val + d, hs'⟩) (by change r.val ≤ r.val + d; omega)
      (by simp) (by simp)
    have hgap := J.gap ⟨r.val + d, hs'⟩ (show r.val + d + 1 < j by omega)
    have hs_eq : (⟨(⟨r.val + d, hs'⟩ : Fin j).val + 1, show r.val + d + 1 < j by omega⟩ : Fin j) =
        s := Fin.ext (by dsimp only; omega)
    rw [hs_eq] at hgap
    change J.pos r + 2 * (r.val + d - r.val) ≤ J.pos ⟨r.val + d, hs'⟩ at hstep
    omega

theorem two_mul_le_pos {m j : ℕ} (J : AdjacentPairSet m j) (r : Fin j) :
    2 * r.val ≤ J.pos r := by
  have hr := r.isLt
  have h := J.pos_add_two_mul_le (r := ⟨0, by omega⟩) (s := r) (Nat.zero_le _)
  change J.pos ⟨0, by omega⟩ + 2 * (r.val - 0) ≤ J.pos r at h
  omega

theorem two_mul_le {m j : ℕ} (J : AdjacentPairSet m j) : 2 * j ≤ m := by
  cases j with
  | zero => simp
  | succ j' =>
    have h1 := J.two_mul_le_pos ⟨j', Nat.lt_succ_self j'⟩
    have h2 := J.lt_bound ⟨j', Nat.lt_succ_self j'⟩
    change 2 * j' ≤ J.pos ⟨j', Nat.lt_succ_self j'⟩ at h1
    omega

theorem pos_sub_lt {m j : ℕ} (J : AdjacentPairSet m j) (r : Fin j) :
    J.pos r - r.val < m - j := by
  have hr := r.isLt
  have h1 := J.pos_add_two_mul_le (r := r) (s := ⟨j - 1, by omega⟩) (by
    change r.val ≤ j - 1; omega)
  have h2 := J.lt_bound ⟨j - 1, by omega⟩
  have h3 := J.two_mul_le_pos r
  change J.pos r + 2 * (j - 1 - r.val) ≤ J.pos ⟨j - 1, by omega⟩ at h1
  omega

/-- Remove the `r`-th adjacent pair from a configuration of `j + 1` pairs. -/
def removePair {m j : ℕ} (J : AdjacentPairSet m (j + 1)) (r : Fin (j + 1)) :
    AdjacentPairSet m j where
  pos q := J.pos (r.succAbove q)
  lt_bound q := J.lt_bound (r.succAbove q)
  gap q hq := by
    have hlt : r.succAbove q < r.succAbove ⟨q.val + 1, hq⟩ :=
      Fin.succAbove_lt_succAbove_iff.mpr (by exact Nat.lt_succ_self q.val)
    have h := J.pos_add_two_mul_le (le_of_lt hlt)
    have : (r.succAbove q).val < (r.succAbove ⟨q.val + 1, hq⟩).val := hlt
    omega

/-- Slot position of the `r`-th pair among the `m - 2 * j` unpaired slots left after removing it. -/
def slotPos {m j : ℕ} (J : AdjacentPairSet m (j + 1)) (r : Fin (j + 1)) : ℕ :=
  J.pos r - 2 * r.val

theorem slotPos_add_one_lt {m j : ℕ} (J : AdjacentPairSet m (j + 1)) (r : Fin (j + 1)) :
    J.slotPos r + 1 < m - 2 * j := by
  unfold slotPos
  have hr := r.isLt
  have h1 := J.pos_add_two_mul_le (r := r) (s := ⟨j, Nat.lt_succ_self j⟩) (by
    change r.val ≤ j; omega)
  have h2 := J.lt_bound ⟨j, Nat.lt_succ_self j⟩
  have h3 := J.two_mul_le_pos r
  change J.pos r + 2 * (j - r.val) ≤ J.pos ⟨j, Nat.lt_succ_self j⟩ at h1
  omega

end AdjacentPairSet

/-- Order embedding `Fin j ↪o Fin (m - j)` sending `r` to `J.pos r - r`. -/
def toOrderEmb {m j : ℕ} (J : AdjacentPairSet m j) : Fin j ↪o Fin (m - j) :=
  OrderEmbedding.ofStrictMono (fun r => ⟨J.pos r - r.val, J.pos_sub_lt r⟩) fun r s hrs => by
    change J.pos r - r.val < J.pos s - s.val
    have h1 := J.pos_add_two_mul_le (le_of_lt hrs)
    have h2 := J.two_mul_le_pos r
    have h3 := J.two_mul_le_pos s
    have hlt : r.val < s.val := hrs
    omega

/-- Bijection between `AdjacentPairSet m j` and `j`-element subsets of `Fin (m - j)`,
sending `{a_0, …, a_{j-1}}` to `{a_r - r}`. -/
def adjacentPairSetEquivFinset (m j : ℕ) :
    AdjacentPairSet m j ≃ Finset.powersetCard j (Finset.univ : Finset (Fin (m - j))) where
  toFun J := ⟨Finset.univ.map (toOrderEmb J).toEmbedding, by simp [Finset.mem_powersetCard]⟩
  invFun s :=
    let hs : s.val.card = j := (Finset.mem_powersetCard.mp s.property).2
    let f : Fin j ↪o Fin (m - j) := s.val.orderEmbOfFin hs
    { pos := fun r => (f r).val + r.val
      lt_bound := fun r => by
        have h1 := (f r).isLt
        have h2 := r.isLt
        omega
      gap := fun r hr => by
        have hlt : (f r).val < (f ⟨r.val + 1, hr⟩).val :=
          f.strictMono (Nat.lt_succ_self r.val)
        change (f r).val + r.val + 2 ≤ (f ⟨r.val + 1, hr⟩).val + (r.val + 1)
        omega }
  left_inv J := by
    ext r
    change ((Finset.univ.map (toOrderEmb J).toEmbedding).orderEmbOfFin (by simp) r).val + r.val =
      J.pos r
    have heq : ⇑(toOrderEmb J) =
        ⇑((Finset.univ.map (toOrderEmb J).toEmbedding).orderEmbOfFin (by simp)) :=
      Finset.orderEmbOfFin_unique (by simp)
        (fun q => Finset.mem_map.mpr ⟨q, Finset.mem_univ q, rfl⟩) (toOrderEmb J).strictMono
    rw [← heq]
    have h2 := J.two_mul_le_pos r
    change J.pos r - r.val + r.val = J.pos r
    omega
  right_inv s := by
    dsimp only
    apply Subtype.ext
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    let hs : s.val.card = j := (Finset.mem_powersetCard.mp s.property).2
    constructor
    · rintro ⟨r, hr⟩
      have hfx : s.val.orderEmbOfFin hs r = x := Fin.ext (by
        have := congrArg Fin.val hr
        simpa [toOrderEmb] using this)
      rw [← hfx]
      exact Finset.orderEmbOfFin_mem s.val hs r
    · intro hx
      have hrange : x ∈ Set.range (s.val.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨r, hr⟩ := hrange
      refine ⟨r, Fin.ext ?_⟩
      simpa [toOrderEmb] using congrArg Fin.val hr

noncomputable instance (m j : ℕ) : Fintype (AdjacentPairSet m j) :=
  Fintype.ofEquiv _ (adjacentPairSetEquivFinset m j).symm

/-- **Theorem 1.** The number of configurations of `j` disjoint adjacent pairs in `{0, …, m - 1}`
equals `Nat.choose (m - j) j` (Paper X l. 4142–4153, l. 7031–7048). -/
theorem card_adjacentPairSet (m j : ℕ) :
    Fintype.card (AdjacentPairSet m j) = Nat.choose (m - j) j := by
  rw [Fintype.card_congr (adjacentPairSetEquivFinset m j), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Chain spaces and cup-insertion differential -/

/-- The degree-`j` chain module of the adjacent-pair resolution of `Sym^m V`. -/
abbrev ChainSpace (k : Type*) (m j : ℕ) : Type _ :=
  AdjacentPairSet m j → (Fin (m - 2 * j) → Bool) → k

/-- Insert two bits `(b₁, b₂)` at positions `(p, p + 1)` into a Bool word of length
`m - 2 * (j + 1)`, yielding a word of length `m - 2 * j`. -/
def insertPair {m j : ℕ} (w : Fin (m - 2 * (j + 1)) → Bool) (p : ℕ) (b₁ b₂ : Bool) :
    Fin (m - 2 * j) → Bool := fun i =>
  if i.val < p then
    if h1' : i.val < m - 2 * (j + 1) then w ⟨i.val, h1'⟩ else false
  else if i.val = p then b₁
  else if i.val = p + 1 then b₂
  else
    if h2 : i.val - 2 < m - 2 * (j + 1) then w ⟨i.val - 2, h2⟩ else false

/-- Standard basis element of `ChainSpace k m j` supported at `(J, w)`. -/
def basisVec {k : Type*} [CommRing k] (m j : ℕ)
    (J : AdjacentPairSet m j) (w : Fin (m - 2 * j) → Bool) : ChainSpace k m j :=
  fun J' w' => if J' = J ∧ w' = w then 1 else 0

/-- The cup-insertion differential `d m j : ChainSpace k m (j + 1) →ₗ[k] ChainSpace k m j`:
removes the `r`-th pair with sign `(-1)^r` and inserts the skew cup `01 - 10` at its slot. -/
noncomputable def d {k : Type*} [CommRing k] (m j : ℕ) :
    ChainSpace k m (j + 1) →ₗ[k] ChainSpace k m j where
  toFun x :=
    ∑ J : AdjacentPairSet m (j + 1), ∑ w : Fin (m - 2 * (j + 1)) → Bool,
      x J w • ∑ r : Fin (j + 1), (-1 : k) ^ r.val •
        (basisVec m j (J.removePair r) (insertPair w (J.slotPos r) false true) -
         basisVec m j (J.removePair r) (insertPair w (J.slotPos r) true false))
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem d_basisVec {k : Type*} [CommRing k] (m j : ℕ)
    (J : AdjacentPairSet m (j + 1)) (w : Fin (m - 2 * (j + 1)) → Bool) :
    d (k := k) m j (basisVec m (j + 1) J w) =
      ∑ r : Fin (j + 1), (-1 : k) ^ r.val •
        (basisVec m j (J.removePair r) (insertPair w (J.slotPos r) false true) -
         basisVec m j (J.removePair r) (insertPair w (J.slotPos r) true false)) := by
  change ∑ J' : AdjacentPairSet m (j + 1), ∑ w' : Fin (m - 2 * (j + 1)) → Bool,
      (if J' = J ∧ w' = w then (1 : k) else 0) • _ = _
  rw [Finset.sum_eq_single J]
  · rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [hw']
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro J' _ hJ'; simp [hJ']
  · intro h; exact absurd (Finset.mem_univ J) h

/-! ### 3. Euler characteristic identity -/

private def eulerRange (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose (m - j) j * 2 ^ (m - 2 * j))

private theorem eulerRange_rec (m : ℕ) :
    eulerRange (m + 2) = 2 * eulerRange (m + 1) - eulerRange m := by
  unfold eulerRange
  have hL := Finset.sum_range_succ'
    (fun j => (-1 : ℤ) ^ j * (↑(Nat.choose (m + 2 - j) j) * (2 : ℤ) ^ (m + 2 - 2 * j))) (m + 2)
  have hR := Finset.sum_range_succ'
    (fun j => (-1 : ℤ) ^ j * (↑(Nat.choose (m + 1 - j) j) * (2 : ℤ) ^ (m + 1 - 2 * j))) (m + 1)
  rw [hL, hR]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero]
  have htop :
      ∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ (j + 1) *
          (↑(Nat.choose (m + 2 - (j + 1)) (j + 1)) * 2 ^ (m + 2 - 2 * (j + 1))) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (j + 1) *
          (↑(Nat.choose (m + 2 - (j + 1)) (j + 1)) * 2 ^ (m + 2 - 2 * (j + 1))) := by
    rw [Finset.sum_range_succ]
    simp
  rw [htop]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (j + 1) *
        (↑(Nat.choose (m + 2 - (j + 1)) (j + 1)) * (2 : ℤ) ^ (m + 2 - 2 * (j + 1))) =
      2 * ((-1 : ℤ) ^ (j + 1) *
        (↑(Nat.choose (m + 1 - (j + 1)) (j + 1)) * (2 : ℤ) ^ (m + 1 - 2 * (j + 1)))) -
      (-1 : ℤ) ^ j * (↑(Nat.choose (m - j) j) * (2 : ℤ) ^ (m - 2 * j)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : m + 2 - (j + 1) = (m - j) + 1 := by omega
    have h2 : m + 1 - (j + 1) = m - j := by omega
    have h3 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ, Nat.cast_add]
    have hpow : (Nat.choose (m - j) (j + 1) : ℤ) * (2 : ℤ) ^ (m - 2 * j) =
        2 * ((Nat.choose (m - j) (j + 1) : ℤ) * (2 : ℤ) ^ (m + 1 - 2 * (j + 1))) := by
      by_cases h2j : 2 * j < m
      · have he : m - 2 * j = (m + 1 - 2 * (j + 1)) + 1 := by omega
        rw [he, pow_succ]; ring
      · have hlt : m - j < j + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
    calc (-1 : ℤ) ^ (j + 1) *
          ((↑(Nat.choose (m - j) j) + ↑(Nat.choose (m - j) (j + 1))) * (2 : ℤ) ^ (m - 2 * j))
        = (-1 : ℤ) ^ (j + 1) * (↑(Nat.choose (m - j) (j + 1)) * (2 : ℤ) ^ (m - 2 * j)) +
          (-1 : ℤ) ^ (j + 1) * (↑(Nat.choose (m - j) j) * (2 : ℤ) ^ (m - 2 * j)) := by ring
      _ = (-1 : ℤ) ^ (j + 1) *
            (2 * (↑(Nat.choose (m - j) (j + 1)) * (2 : ℤ) ^ (m + 1 - 2 * (j + 1)))) +
          (-1 : ℤ) ^ (j + 1) * (↑(Nat.choose (m - j) j) * (2 : ℤ) ^ (m - 2 * j)) := by rw [hpow]
      _ = 2 * ((-1 : ℤ) ^ (j + 1) *
            (↑(Nat.choose (m - j) (j + 1)) * (2 : ℤ) ^ (m + 1 - 2 * (j + 1)))) -
          (-1 : ℤ) ^ j * (↑(Nat.choose (m - j) j) * (2 : ℤ) ^ (m - 2 * j)) := by
          rw [pow_succ]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2m : (2 : ℤ) ^ (m + 2) = 2 * (2 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
  linarith

private theorem eulerRange_eq (m : ℕ) : eulerRange m = (m : ℤ) + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [eulerRange]
    | 1 => simp [eulerRange, Finset.sum_range_succ]
    | m + 2 =>
      rw [eulerRange_rec, ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

/-- **Theorem 3.** The Euler characteristic of the adjacent-pair resolution equals `m + 1`
(Chebyshev specialization at `v = 2`, Paper X l. 4142–4153, l. 7031–7048). -/
theorem eulerCharacteristic_eq (m : ℕ) :
    ∑ j : Fin (m / 2 + 1),
      (-1 : ℤ) ^ j.val * (Nat.choose (m - j.val) j.val * 2 ^ (m - 2 * j.val)) = m + 1 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℤ) ^ j * (↑(Nat.choose (m - j) j) * (2 : ℤ) ^ (m - 2 * j))),
    ← eulerRange_eq m, eulerRange]
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j _ hnot
  have hgt : m / 2 + 1 ≤ j := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
  have hlt : m - j < j := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-! ### 4. Free `{0, 1, C}`-word complex and contracting homotopy -/

/-- The 3-letter alphabet `{0, 1, C}` encoding unpaired bits and adjacent-pair cups. -/
private inductive Sym : Type
  | zero
  | one
  | cup
  deriving DecidableEq

private def Sym.ofBool : Bool → Sym
  | false => .zero
  | true => .one

private def Sym.weight : Sym → ℕ
  | .zero => 1
  | .one => 1
  | .cup => 2

private def Sym.isCup : Sym → ℕ
  | .cup => 1
  | _ => 0

private def wordWeight (u : List Sym) : ℕ := (u.map Sym.weight).sum
private def cupCount (u : List Sym) : ℕ := (u.map Sym.isCup).sum

private theorem wordWeight_cons (a : Sym) (u : List Sym) :
    wordWeight (a :: u) = a.weight + wordWeight u := rfl

private theorem cupCount_cons (a : Sym) (u : List Sym) :
    cupCount (a :: u) = a.isCup + cupCount u := rfl

private theorem wordWeight_append (u v : List Sym) :
    wordWeight (u ++ v) = wordWeight u + wordWeight v := by
  simp [wordWeight, List.map_append, List.sum_append]

private theorem cupCount_append (u v : List Sym) :
    cupCount (u ++ v) = cupCount u + cupCount v := by
  simp [cupCount, List.map_append, List.sum_append]

private theorem wordWeight_replicate_zero (n : ℕ) :
    wordWeight (List.replicate n .zero) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, wordWeight_cons, Sym.weight, ih]; omega

private theorem cupCount_replicate_zero (n : ℕ) :
    cupCount (List.replicate n .zero) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, cupCount_cons, Sym.isCup, ih]

section WordComplex

variable {k : Type*} [CommRing k]

private theorem mem_support_finset_sum {ι α : Type*} {s : Finset ι} {f : ι → (α →₀ k)} {v : α}
    (hv : v ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, v ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hv
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hvi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hvi⟩

private noncomputable def mapCons (a : Sym) : (List Sym →₀ k) →ₗ[k] (List Sym →₀ k) :=
  Finsupp.lmapDomain k k (a :: ·)

private noncomputable def mapZeros (n : ℕ) : (List Sym →₀ k) →ₗ[k] (List Sym →₀ k) :=
  Finsupp.lmapDomain k k (List.replicate n .zero ++ ·)

private theorem mapCons_single (a : Sym) (u : List Sym) (c : k) :
    mapCons a (Finsupp.single u c) = Finsupp.single (a :: u) c :=
  Finsupp.mapDomain_single

private theorem mapZeros_single (n : ℕ) (u : List Sym) (c : k) :
    mapZeros n (Finsupp.single u c) = Finsupp.single (List.replicate n .zero ++ u) c :=
  Finsupp.mapDomain_single

private theorem mapZeros_zero : (mapZeros (k := k) 0) = LinearMap.id := by
  ext u; simp [mapZeros_single]

private theorem mapZeros_succ (n : ℕ) (x : List Sym →₀ k) :
    mapZeros (n + 1) x = mapCons .zero (mapZeros n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapZeros_single, mapCons_single, List.replicate_succ]

private theorem mapZeros_mapCons_zero (n : ℕ) (x : List Sym →₀ k) :
    mapZeros n (mapCons .zero x) = mapZeros (n + 1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c =>
    simp [mapZeros_single, mapCons_single, List.replicate_succ', List.append_assoc]

/-- Action of the graded derivation `D` on a single `{0, 1, C}`-word. -/
private noncomputable def dWord : List Sym → (List Sym →₀ k)
  | [] => 0
  | .zero :: w => mapCons .zero (dWord w)
  | .one :: w => mapCons .one (dWord w)
  | .cup :: w =>
      Finsupp.single (.zero :: .one :: w) 1 -
      Finsupp.single (.one :: .zero :: w) 1 -
      mapCons .cup (dWord w)

private noncomputable def D : (List Sym →₀ k) →ₗ[k] (List Sym →₀ k) :=
  Finsupp.lsum k fun u => LinearMap.toSpanSingleton k _ (dWord u)

private theorem D_single (u : List Sym) (c : k) : D (Finsupp.single u c) = c • dWord u := by
  simp [D]

private theorem D_mapCons_zero (x : List Sym →₀ k) :
    D (mapCons .zero x) = mapCons .zero (D x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapCons_single, D_single, dWord]

private theorem D_mapCons_one (x : List Sym →₀ k) :
    D (mapCons .one x) = mapCons .one (D x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapCons_single, D_single, dWord]

private theorem D_mapCons_cup (x : List Sym →₀ k) :
    D (mapCons .cup x) =
      mapCons .zero (mapCons .one x) - mapCons .one (mapCons .zero x) - mapCons .cup (D x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single u c => simp [mapCons_single, D_single, dWord, smul_sub, Finsupp.smul_single]

private theorem D_mapZeros (n : ℕ) (x : List Sym →₀ k) :
    D (mapZeros n x) = mapZeros n (D x) := by
  induction n with
  | zero => simp [mapZeros_zero]
  | succ n ih => rw [mapZeros_succ, D_mapCons_zero, ih, ← mapZeros_succ]

private theorem D_dWord (u : List Sym) : D (k := k) (dWord u) = 0 := by
  induction u with
  | nil => simp [dWord]
  | cons a w ih =>
    cases a with
    | zero => simp [dWord, D_mapCons_zero, ih]
    | one => simp [dWord, D_mapCons_one, ih]
    | cup =>
      simp only [dWord, map_sub, D_single, one_smul, D_mapCons_cup, ih, map_zero, sub_zero]
      abel

private theorem D_comp_D : (D (k := k)) ∘ₗ D = 0 := by
  apply Finsupp.lhom_ext'
  intro u; apply LinearMap.ext_ring
  simp [D_single, D_dWord]

private theorem dWord_eq_zero_of_cupCount_zero {u : List Sym} (hu : cupCount u = 0) :
    dWord (k := k) u = 0 := by
  induction u with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | zero => simp [dWord, ih (by simpa [cupCount_cons, Sym.isCup] using hu)]
    | one => simp [dWord, ih (by simpa [cupCount_cons, Sym.isCup] using hu)]
    | cup => simp [cupCount_cons, Sym.isCup] at hu

/-- Structurally recursive contracting homotopy `sAux n w = S (0^n ++ w)`. -/
private noncomputable def sAux : ℕ → List Sym → (List Sym →₀ k)
  | _, [] => 0
  | n, .zero :: w => sAux (n + 1) w
  | _, .cup :: _ => 0
  | 0, .one :: w => mapCons .one (sAux 0 w)
  | n + 1, .one :: w =>
      (∑ i : Fin (n + 1), Finsupp.single
        (List.replicate i.val .zero ++ .cup :: List.replicate (n - i.val) .zero ++ w) 1) +
      mapCons .one (sAux (n + 1) w)

private noncomputable def S : (List Sym →₀ k) →ₗ[k] (List Sym →₀ k) :=
  Finsupp.lsum k fun u => LinearMap.toSpanSingleton k _ (sAux 0 u)

private theorem S_single (u : List Sym) (c : k) : S (Finsupp.single u c) = c • sAux 0 u := by
  simp [S]

private theorem sAux_append_zeros (a b : ℕ) (w : List Sym) :
    sAux (k := k) a (List.replicate b .zero ++ w) = sAux (a + b) w := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    simp only [List.replicate_succ, List.cons_append, sAux, ih]
    congr 1; omega

private theorem S_mapZeros_single (n : ℕ) (w : List Sym) (c : k) :
    S (mapZeros n (Finsupp.single w c)) = c • sAux n w := by
  rw [mapZeros_single, S_single, sAux_append_zeros, Nat.zero_add]

private theorem S_mapCons_one (x : List Sym →₀ k) :
    S (mapCons .one x) = mapCons .one (S x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapCons_single, S_single, sAux]

private theorem S_mapZeros_mapCons_cup (n : ℕ) (x : List Sym →₀ k) :
    S (mapZeros n (mapCons .cup x)) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapCons_single, S_mapZeros_single, sAux]

private theorem S_mapZeros_succ_mapCons_one (n : ℕ) (x : List Sym →₀ k) :
    S (mapZeros (n + 1) (mapCons .one x)) =
      (∑ i : Fin (n + 1), mapZeros i.val (mapCons .cup (mapZeros (n - i.val) x))) +
      mapCons .one (S (mapZeros (n + 1) x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]; abel
  | single u c =>
    rw [mapCons_single, S_mapZeros_single, S_mapZeros_single]
    simp only [sAux, smul_add, Finset.smul_sum, map_smul, mapZeros_single, mapCons_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, List.append_assoc, List.cons_append]

/-- Projection to sorted `{0, 1}`-words `1^a 0^b` in degree `0` (and `0` in degree `≥ 1`). -/
private noncomputable def pWord (u : List Sym) : List Sym →₀ k :=
  if cupCount u = 0 then
    Finsupp.single (List.replicate (u.count .one) .one ++ List.replicate (u.count .zero) .zero) 1
  else 0

private noncomputable def P : (List Sym →₀ k) →ₗ[k] (List Sym →₀ k) :=
  Finsupp.lsum k fun u => LinearMap.toSpanSingleton k _ (pWord u)

private theorem P_single (u : List Sym) (c : k) : P (Finsupp.single u c) = c • pWord u := by
  simp [P]

private theorem pWord_cons_one (u : List Sym) :
    pWord (k := k) (.one :: u) = mapCons .one (pWord u) := by
  unfold pWord
  simp only [cupCount_cons, Sym.isCup, Nat.zero_add]
  split_ifs with h
  · simp [mapCons_single, List.replicate_succ]
  · simp

private theorem pWord_zeros_cons_one (n : ℕ) (w : List Sym) :
    pWord (k := k) (List.replicate n .zero ++ .one :: w) =
      mapCons .one (pWord (List.replicate n .zero ++ w)) := by
  unfold pWord
  simp only [cupCount_append, cupCount_replicate_zero, cupCount_cons, Sym.isCup, Nat.zero_add]
  split_ifs with h
  · simp only [List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : Sym.one ≠ Sym.zero), mapCons_single]
    rfl
  · simp

private theorem P_mapCons_zero (x : List Sym →₀ k) :
    P (mapCons .zero x) = Finsupp.lmapDomain k k (· ++ [.zero]) (P x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single u c =>
    simp only [mapCons_single, P_single, map_smul]
    congr 1
    unfold pWord
    simp only [cupCount_cons, Sym.isCup, Nat.zero_add]
    split_ifs with h
    · simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, List.count_cons_self,
        List.count_cons_of_ne (by decide : Sym.zero ≠ Sym.one),
        List.replicate_succ', List.append_assoc]
    · simp

private theorem P_mapCons_one (x : List Sym →₀ k) :
    P (mapCons .one x) = mapCons .one (P x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapCons_single, P_single, pWord_cons_one]

private theorem P_mapCons_cup (x : List Sym →₀ k) : P (mapCons .cup x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c => simp [mapCons_single, P_single, pWord, cupCount_cons, Sym.isCup]

private theorem P_dWord (u : List Sym) : P (k := k) (dWord u) = 0 := by
  induction u with
  | nil => simp [dWord]
  | cons a w ih =>
    cases a with
    | zero => simp [dWord, P_mapCons_zero, ih]
    | one => simp [dWord, P_mapCons_one, ih]
    | cup =>
      simp only [dWord, map_sub, P_single, one_smul, P_mapCons_cup, sub_zero]
      unfold pWord
      have hcup : cupCount (.zero :: .one :: w) = cupCount (.one :: .zero :: w) := by
        simp [cupCount_cons, Sym.isCup]
      rw [hcup]
      split_ifs with h
      · have h1 : (.zero :: .one :: w).count Sym.one = (.one :: .zero :: w).count Sym.one := by
          simp
        have h0 : (.zero :: .one :: w).count Sym.zero = (.one :: .zero :: w).count Sym.zero := by
          simp
        rw [h1, h0, sub_self]
      · simp

private theorem P_comp_D : (P (k := k)) ∘ₗ D = 0 := by
  apply Finsupp.lhom_ext'
  intro u; apply LinearMap.ext_ring
  simp [D_single, P_dWord]

private theorem sum_telescope_zeros (n : ℕ) (w : List Sym) :
    ∑ i : Fin (n + 1),
      (Finsupp.single
          (List.replicate (i.val + 1) .zero ++ .one :: List.replicate (n - i.val) .zero ++ w)
          (1 : k) -
       Finsupp.single
          (List.replicate i.val .zero ++ .one :: List.replicate (n - i.val + 1) .zero ++ w)
          (1 : k)) =
    Finsupp.single (List.replicate (n + 1) .zero ++ .one :: w) 1 -
    Finsupp.single (.one :: List.replicate (n + 1) .zero ++ w) 1 := by
  let f : ℕ → List Sym →₀ k := fun i =>
    Finsupp.single (List.replicate i .zero ++ .one :: List.replicate (n + 1 - i) .zero ++ w) 1
  have hcongr : ∀ i : Fin (n + 1),
      Finsupp.single
          (List.replicate (i.val + 1) .zero ++ .one :: List.replicate (n - i.val) .zero ++ w)
          (1 : k) -
      Finsupp.single
          (List.replicate i.val .zero ++ .one :: List.replicate (n - i.val + 1) .zero ++ w)
          (1 : k) = f (i.val + 1) - f i.val := by
    intro i
    have h1 : n + 1 - (i.val + 1) = n - i.val := by omega
    have h2 : n + 1 - i.val = n - i.val + 1 := by omega
    simp [f, h1, h2]
  simp_rw [hcongr]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) (n + 1), Finset.sum_range_sub]
  simp [f]

/-- Core contracting homotopy identity on `List Sym →₀ k`:
`D (sAux n w) + S (mapZeros n (dWord w)) = single (0^n ++ w) 1 - pWord (0^n ++ w)`. -/
private theorem homotopy_aux (w : List Sym) (n : ℕ) :
    D (k := k) (sAux n w) + S (mapZeros n (dWord w)) =
      Finsupp.single (List.replicate n .zero ++ w) 1 -
      pWord (List.replicate n .zero ++ w) := by
  induction w generalizing n with
  | nil =>
    simp only [sAux, dWord, map_zero, add_zero, List.append_nil, pWord,
      cupCount_replicate_zero, ite_true]
    have h1 : (List.replicate n Sym.zero).count .one = 0 := by simp [List.count_replicate]
    have h0 : (List.replicate n Sym.zero).count .zero = n := by simp
    rw [h1, h0]; simp
  | cons a w' ih =>
    cases a with
    | zero =>
      simp only [sAux, dWord, mapZeros_mapCons_zero]
      have hz : List.replicate n .zero ++ .zero :: w' = List.replicate (n + 1) .zero ++ w' := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hz]
      exact ih (n + 1)
    | cup =>
      simp only [sAux, map_zero, zero_add, dWord, map_sub, S_mapZeros_mapCons_cup, sub_zero]
      rw [S_mapZeros_single, S_mapZeros_single, one_smul, one_smul]
      have hp : pWord (k := k) (List.replicate n .zero ++ .cup :: w') = 0 := by
        simp [pWord, cupCount_append, cupCount_cons, Sym.isCup]
      rw [hp, sub_zero]
      cases n with
      | zero => simp [sAux]
      | succ m =>
        simp only [sAux]
        rw [Fin.sum_univ_castSucc (n := m + 1)]
        have hsum : ∑ x : Fin (m + 1),
            Finsupp.single (List.replicate x.val .zero ++ .cup ::
              List.replicate (m + 1 - x.val) .zero ++ w') (1 : k) =
          ∑ x : Fin (m + 1),
            Finsupp.single (List.replicate x.val .zero ++ .cup ::
              List.replicate (m - x.val) .zero ++ .zero :: w') (1 : k) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx : m + 1 - x.val = (m - x.val) + 1 := by omega
          congr 1
          simp only [List.append_assoc, List.cons_append, hx, List.replicate_succ',
            List.nil_append]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, List.replicate_zero]
        rw [hsum]
        have hlast : List.replicate (m + 1) Sym.zero ++ .cup :: [] ++ w' =
            List.replicate (m + 1) Sym.zero ++ .cup :: w' := by
          simp
        rw [hlast]; abel
    | one =>
      cases n with
      | zero =>
        simp only [sAux, dWord, mapZeros_zero, LinearMap.id_apply, D_mapCons_one, S_mapCons_one,
          List.replicate_zero, List.nil_append]
        rw [← map_add]
        have h0 := ih 0
        simp only [mapZeros_zero, LinearMap.id_apply, List.replicate_zero, List.nil_append] at h0
        rw [h0, map_sub, mapCons_single, pWord_cons_one]
      | succ m =>
        simp only [sAux, dWord, map_add, map_sum, D_mapCons_one, S_mapZeros_succ_mapCons_one]
        have hDsum : ∀ i : Fin (m + 1),
            D (Finsupp.single
                (List.replicate i.val .zero ++ .cup :: List.replicate (m - i.val) .zero ++ w')
                (1 : k)) =
              (Finsupp.single
                  (List.replicate (i.val + 1) .zero ++ .one ::
                    List.replicate (m - i.val) .zero ++ w') 1 -
               Finsupp.single
                  (List.replicate i.val .zero ++ .one ::
                    List.replicate (m - i.val + 1) .zero ++ w') 1) -
              mapZeros i.val (mapCons .cup (mapZeros (m - i.val) (dWord w'))) := by
          intro i
          rw [List.append_assoc, List.cons_append, ← mapZeros_single, ← mapCons_single,
            ← mapZeros_single, D_mapZeros, D_mapCons_cup, D_mapZeros, D_single, one_smul]
          simp only [map_sub, mapZeros_single, mapCons_single]
          congr 1; congr 1
          · congr 1; rw [List.replicate_succ', List.append_assoc]; simp
          · congr 1; rw [List.replicate_succ, List.append_assoc]; simp
        simp_rw [hDsum]
        rw [Finset.sum_sub_distrib, sum_telescope_zeros]
        have hih := ih (m + 1)
        have hmc := congrArg (mapCons (k := k) .one) hih
        simp only [map_add, map_sub, mapCons_single] at hmc
        rw [pWord_zeros_cons_one]
        have hcancel :
            (Finsupp.single (List.replicate (m + 1) .zero ++ .one :: w') (1 : k) -
              Finsupp.single (.one :: List.replicate (m + 1) .zero ++ w') 1 -
              ∑ i : Fin (m + 1), mapZeros i.val (mapCons .cup (mapZeros (m - i.val) (dWord w')))) +
            mapCons .one (D (sAux (m + 1) w')) +
            ((∑ i : Fin (m + 1),
              mapZeros i.val (mapCons .cup (mapZeros (m - i.val) (dWord w')))) +
              mapCons .one (S (mapZeros (m + 1) (dWord w')))) =
            Finsupp.single (List.replicate (m + 1) .zero ++ .one :: w') 1 -
            Finsupp.single (.one :: List.replicate (m + 1) .zero ++ w') 1 +
            (mapCons .one (D (sAux (m + 1) w')) +
              mapCons .one (S (mapZeros (m + 1) (dWord w')))) := by abel
        rw [hcancel, hmc]
        simp only [List.cons_append]
        abel

private theorem D_comp_S_add_S_comp_D (x : List Sym →₀ k) :
    D (S x) + S (D x) = x - P x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc D (S x) + D (S y) + (S (D x) + S (D y))
        = (D (S x) + S (D x)) + (D (S y) + S (D y)) := by abel
      _ = (x - P x) + (y - P y) := by rw [hx, hy]
      _ = x + y - (P x + P y) := by abel
  | single u c =>
    simp only [S_single, D_single, P_single, map_smul, ← smul_add]
    have h := homotopy_aux (k := k) u 0
    simp only [mapZeros_zero, LinearMap.id_apply, List.replicate_zero, List.nil_append] at h
    rw [h, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem mem_support_mapCons {a : Sym} {x : List Sym →₀ k} {v : List Sym}
    (hv : v ∈ (mapCons a x).support) : ∃ u ∈ x.support, v = a :: u := by
  classical
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hv) with ⟨u, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

private theorem mem_support_sAux {n : ℕ} {u v : List Sym}
    (hv : v ∈ (sAux (k := k) n u).support) :
    wordWeight v = n + wordWeight u ∧ cupCount v = cupCount u + 1 := by
  induction u generalizing n v with
  | nil => simp [sAux] at hv
  | cons a w ih =>
    cases a with
    | zero =>
      obtain ⟨h1, h2⟩ := ih hv
      refine ⟨?_, ?_⟩ <;> simp [wordWeight_cons, cupCount_cons, Sym.weight, Sym.isCup] <;> omega
    | cup => simp [sAux] at hv
    | one =>
      cases n with
      | zero =>
        obtain ⟨v', hv', rfl⟩ := mem_support_mapCons hv
        obtain ⟨h1, h2⟩ := ih hv'
        refine ⟨?_, ?_⟩ <;> simp [wordWeight_cons, cupCount_cons, Sym.weight, Sym.isCup] <;> omega
      | succ m =>
        simp only [sAux] at hv
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · obtain ⟨i, _, hi⟩ := mem_support_finset_sum hv1
          have hveq : v = List.replicate i.val .zero ++ .cup ::
              List.replicate (m - i.val) .zero ++ w :=
            Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
          subst hveq
          refine ⟨?_, ?_⟩
          · simp only [wordWeight_append, wordWeight_replicate_zero, wordWeight_cons, Sym.weight]
            have := i.isLt; omega
          · simp only [cupCount_append, cupCount_replicate_zero, cupCount_cons, Sym.isCup]; omega
        · obtain ⟨v', hv', rfl⟩ := mem_support_mapCons hv2
          obtain ⟨h1, h2⟩ := ih hv'
          refine ⟨?_, ?_⟩ <;> simp [wordWeight_cons, cupCount_cons, Sym.weight, Sym.isCup] <;> omega

private theorem mem_support_S {m j : ℕ} {x : List Sym →₀ k}
    (hx : ∀ u ∈ x.support, wordWeight u = m ∧ cupCount u = j)
    {v : List Sym} (hv : v ∈ (S x).support) :
    wordWeight v = m ∧ cupCount v = j + 1 := by
  simp only [S, Finsupp.lsum_apply] at hv
  obtain ⟨u, hu, hvu⟩ := mem_support_finset_sum hv
  obtain ⟨hw, hc⟩ := mem_support_sAux (Finsupp.support_smul hvu)
  obtain ⟨hwu, hcu⟩ := hx u hu
  omega

end WordComplex

/-! ### 5. Bijection between `(AdjacentPairSet, Bool word)` and `{0, 1, C}`-words -/

private def cupPositions (off : ℕ) : List Sym → List ℕ
  | [] => []
  | .zero :: w => cupPositions (off + 1) w
  | .one :: w => cupPositions (off + 1) w
  | .cup :: w => off :: cupPositions (off + 2) w

private def wordBits : List Sym → List Bool
  | [] => []
  | .zero :: w => false :: wordBits w
  | .one :: w => true :: wordBits w
  | .cup :: w => wordBits w

private def cupSlotPos : List Sym → ℕ → ℕ
  | [], _ => 0
  | .zero :: w, r => cupSlotPos w r + 1
  | .one :: w, r => cupSlotPos w r + 1
  | .cup :: _, 0 => 0
  | .cup :: w, r + 1 => cupSlotPos w r

private def replaceCup : List Sym → ℕ → Sym → Sym → List Sym
  | [], _, _, _ => []
  | .zero :: w, r, a, b => .zero :: replaceCup w r a b
  | .one :: w, r, a, b => .one :: replaceCup w r a b
  | .cup :: w, 0, a, b => a :: b :: w
  | .cup :: w, r + 1, a, b => .cup :: replaceCup w r a b

private theorem dWord_eq_sum_replaceCup {k : Type*} [CommRing k] (u : List Sym) :
    dWord (k := k) u = ∑ r ∈ Finset.range (cupCount u), (-1 : k) ^ r •
      (Finsupp.single (replaceCup u r .zero .one) 1 -
       Finsupp.single (replaceCup u r .one .zero) 1) := by
  induction u with
  | nil => simp [dWord, cupCount]
  | cons a w ih =>
    cases a with
    | zero =>
      simp only [dWord, cupCount_cons, Sym.isCup, Nat.zero_add, replaceCup, ih,
        map_sum, map_smul, map_sub, mapCons_single]
    | one =>
      simp only [dWord, cupCount_cons, Sym.isCup, Nat.zero_add, replaceCup, ih,
        map_sum, map_smul, map_sub, mapCons_single]
    | cup =>
      have hcup : cupCount (.cup :: w) = cupCount w + 1 := by
        simp [cupCount_cons, Sym.isCup, Nat.add_comm]
      rw [dWord, ih, hcup, Finset.sum_range_succ']
      simp only [pow_zero, one_smul, replaceCup, pow_succ, mul_neg, mul_one, neg_smul,
        Finset.sum_neg_distrib, map_sum, map_smul, map_sub, mapCons_single]
      abel

private theorem cupPositions_length (off : ℕ) (u : List Sym) :
    (cupPositions off u).length = cupCount u := by
  induction u generalizing off with
  | nil => rfl
  | cons a w ih => cases a <;> simp [cupPositions, cupCount_cons, Sym.isCup, ih]; omega

private theorem wordBits_length (u : List Sym) :
    (wordBits u).length + 2 * cupCount u = wordWeight u := by
  induction u with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [wordBits, cupCount_cons, wordWeight_cons, Sym.isCup, Sym.weight] <;> omega

private theorem mem_cupPositions_ge {off : ℕ} {u : List Sym} {x : ℕ}
    (hx : x ∈ cupPositions off u) : off ≤ x := by
  induction u generalizing off with
  | nil => simp [cupPositions] at hx
  | cons a w ih =>
    cases a with
    | zero => have := ih hx; omega
    | one => have := ih hx; omega
    | cup =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_rfl
      · have := ih hmem; omega

private theorem mem_cupPositions_lt {off : ℕ} {u : List Sym} {x : ℕ}
    (hx : x ∈ cupPositions off u) : x + 1 < off + wordWeight u := by
  induction u generalizing off with
  | nil => simp [cupPositions] at hx
  | cons a w ih =>
    cases a with
    | zero => have := ih hx; simp [wordWeight_cons, Sym.weight]; omega
    | one => have := ih hx; simp [wordWeight_cons, Sym.weight]; omega
    | cup =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [wordWeight_cons, Sym.weight]; omega
      · have := ih hmem; simp [wordWeight_cons, Sym.weight]; omega

private theorem cupPositions_gap (off : ℕ) (u : List Sym) (i : ℕ)
    (hi : i + 1 < (cupPositions off u).length) :
    (cupPositions off u)[i] + 2 ≤ (cupPositions off u)[i + 1] := by
  induction u generalizing off i with
  | nil => simp [cupPositions] at hi
  | cons a w ih =>
    cases a with
    | zero => exact ih (off + 1) i hi
    | one => exact ih (off + 1) i hi
    | cup =>
      cases i with
      | zero =>
        simp only [cupPositions, List.getElem_cons_zero, List.getElem_cons_succ]
        exact mem_cupPositions_ge (List.getElem_mem _)
      | succ i' =>
        simp only [cupPositions, List.getElem_cons_succ]
        exact ih (off + 2) i' (by simpa [cupPositions] using hi)

private theorem cupPositions_replaceCup (off : ℕ) (u : List Sym) (r : ℕ) (b₁ b₂ : Bool) :
    cupPositions off (replaceCup u r (Sym.ofBool b₁) (Sym.ofBool b₂)) =
      (cupPositions off u).eraseIdx r := by
  induction u generalizing off r with
  | nil => simp [replaceCup, cupPositions]
  | cons a w ih =>
    cases a with
    | zero => exact ih (off + 1) r
    | one => exact ih (off + 1) r
    | cup =>
      cases r with
      | zero => cases b₁ <;> cases b₂ <;> simp [replaceCup, Sym.ofBool, cupPositions]
      | succ r' => simp [replaceCup, cupPositions, ih]

private theorem cupSlotPos_add (off : ℕ) (u : List Sym) {r : ℕ} (hr : r < cupCount u) :
    cupSlotPos u r + 2 * r + off =
      (cupPositions off u)[r]'(by rw [cupPositions_length]; exact hr) := by
  induction u generalizing off r with
  | nil => simp [cupCount] at hr
  | cons a w ih =>
    cases a with
    | zero =>
      have := ih (off + 1) (by simpa [cupCount_cons, Sym.isCup] using hr)
      simp only [cupSlotPos, cupPositions]; omega
    | one =>
      have := ih (off + 1) (by simpa [cupCount_cons, Sym.isCup] using hr)
      simp only [cupSlotPos, cupPositions]; omega
    | cup =>
      cases r with
      | zero => simp [cupSlotPos, cupPositions]
      | succ r' =>
        have hr' : r' < cupCount w := by simp [cupCount_cons, Sym.isCup] at hr; omega
        have := ih (off + 2) hr'
        simp only [cupSlotPos, cupPositions, List.getElem_cons_succ]; omega

private theorem wordBits_replaceCup (u : List Sym) {r : ℕ} (hr : r < cupCount u) (b₁ b₂ : Bool) :
    wordBits (replaceCup u r (Sym.ofBool b₁) (Sym.ofBool b₂)) =
      (wordBits u).take (cupSlotPos u r) ++ [b₁, b₂] ++ (wordBits u).drop (cupSlotPos u r) := by
  induction u generalizing r with
  | nil => simp [cupCount] at hr
  | cons a w ih =>
    cases a with
    | zero =>
      have hr' : r < cupCount w := by simpa [cupCount_cons, Sym.isCup] using hr
      simp [replaceCup, wordBits, cupSlotPos, ih hr']
    | one =>
      have hr' : r < cupCount w := by simpa [cupCount_cons, Sym.isCup] using hr
      simp [replaceCup, wordBits, cupSlotPos, ih hr']
    | cup =>
      cases r with
      | zero => cases b₁ <;> cases b₂ <;> simp [replaceCup, Sym.ofBool, wordBits, cupSlotPos]
      | succ r' =>
        have hr' : r' < cupCount w := by simp [cupCount_cons, Sym.isCup] at hr; omega
        simp [replaceCup, wordBits, cupSlotPos, ih hr']

private theorem eq_of_cupPositions_eq_of_wordBits_eq {off : ℕ} {u₁ u₂ : List Sym}
    (hp : cupPositions off u₁ = cupPositions off u₂)
    (hb : wordBits u₁ = wordBits u₂) : u₁ = u₂ := by
  induction u₁ generalizing off u₂ with
  | nil =>
    cases u₂ with
    | nil => rfl
    | cons a w₂ => cases a <;> simp [cupPositions, wordBits] at hp hb
  | cons a₁ w₁ ih =>
    cases u₂ with
    | nil => cases a₁ <;> simp [cupPositions, wordBits] at hp hb
    | cons a₂ w₂ =>
      cases a₁ <;> cases a₂ <;> simp only [cupPositions, wordBits] at hp hb
      · simp only [List.cons.injEq, true_and] at hb
        exact congrArg (.zero :: ·) (ih hp hb)
      · simp at hb
      · exfalso; have := mem_cupPositions_ge (hp ▸ List.mem_cons_self); omega
      · simp at hb
      · simp only [List.cons.injEq, true_and] at hb
        exact congrArg (.one :: ·) (ih hp hb)
      · exfalso; have := mem_cupPositions_ge (hp ▸ List.mem_cons_self); omega
      · exfalso; have := mem_cupPositions_ge (hp.symm ▸ List.mem_cons_self); omega
      · exfalso; have := mem_cupPositions_ge (hp.symm ▸ List.mem_cons_self); omega
      · simp only [List.cons.injEq, true_and] at hp
        exact congrArg (.cup :: ·) (ih hp hb)

private def buildWord (off : ℕ) : List ℕ → List Bool → List Sym
  | [], bs => bs.map Sym.ofBool
  | p :: ps, bs =>
      if off = p then .cup :: buildWord (off + 2) ps bs
      else match bs with
        | [] => []
        | b :: bs' => Sym.ofBool b :: buildWord (off + 1) (p :: ps) bs'
termination_by ps bs => ps.length + bs.length

private theorem cupPositions_map_ofBool (off : ℕ) (bs : List Bool) :
    cupPositions off (bs.map Sym.ofBool) = [] := by
  induction bs generalizing off with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [Sym.ofBool, cupPositions, ih]

private theorem wordBits_map_ofBool (bs : List Bool) :
    wordBits (bs.map Sym.ofBool) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [Sym.ofBool, wordBits, ih]

private theorem list_gap_bound {ps : List ℕ}
    (hgap : ∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] + 2 ≤ ps[i + 1])
    {j : ℕ} (hj : j < ps.length) : ps[0]'(by omega) + 2 * j ≤ ps[j] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ih (by omega)
    have := hgap j hj
    omega

private theorem buildWord_spec (off : ℕ) (ps : List ℕ) (bs : List Bool)
    (hge : ∀ p ∈ ps, off ≤ p)
    (hgap : ∀ (i : ℕ) (hi : i + 1 < ps.length), ps[i] + 2 ≤ ps[i + 1])
    (hlt : ∀ p ∈ ps, p + 1 < off + bs.length + 2 * ps.length) :
    cupPositions off (buildWord off ps bs) = ps ∧
    wordBits (buildWord off ps bs) = bs := by
  induction hn : ps.length + bs.length generalizing off ps bs with
  | zero =>
    have hps : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hps; subst hbs; simp [buildWord, cupPositions, wordBits]
  | succ n ih =>
    cases ps with
    | nil => simp [buildWord, cupPositions_map_ofBool, wordBits_map_ofBool]
    | cons p ps' =>
      rw [buildWord.eq_def]
      dsimp only
      split_ifs with heq
      · subst heq
        have hge' : ∀ q ∈ ps', off + 2 ≤ q := by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
          have := list_gap_bound hgap (j := i + 1) (by simp; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this; omega
        have hgap' : ∀ (i : ℕ) (hi : i + 1 < ps'.length), ps'[i] + 2 ≤ ps'[i + 1] := by
          intro i hi
          have h := hgap (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using h
        have hlt' : ∀ q ∈ ps', q + 1 < (off + 2) + bs.length + 2 * ps'.length := fun q hq => by
          have := hlt q (List.mem_cons_of_mem _ hq); simp only [List.length_cons] at this; omega
        obtain ⟨hcp, hwb⟩ := ih (off + 2) ps' bs hge' hgap' hlt' (by simp at hn; omega)
        simp [cupPositions, wordBits, hcp, hwb]
      · have hlt_p : off < p := Nat.lt_of_le_of_ne (hge p List.mem_cons_self) heq
        cases bs with
        | nil =>
          exfalso
          have hlast := list_gap_bound hgap (j := ps'.length) (by simp)
          have hltlast := hlt ((p :: ps')[ps'.length]'(by simp)) (List.getElem_mem _)
          simp only [List.getElem_cons_zero, List.length_nil, List.length_cons,
            Nat.add_zero] at hlast hltlast
          omega
        | cons b bs' =>
          have hge' : ∀ q ∈ p :: ps', off + 1 ≤ q := fun q hq => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
            have := list_gap_bound hgap hi
            simp only [List.getElem_cons_zero] at this; omega
          have hlt' : ∀ q ∈ p :: ps',
              q + 1 < (off + 1) + bs'.length + 2 * (p :: ps').length := fun q hq => by
            have := hlt q hq; simp only [List.length_cons] at this ⊢; omega
          obtain ⟨hcp, hwb⟩ := ih (off + 1) (p :: ps') bs' hge' hgap hlt'
            (by simp only [List.length_cons] at hn ⊢; omega)
          cases b <;> simp [Sym.ofBool, cupPositions, wordBits, hcp, hwb]

private def basisToWord (m j : ℕ) (J : AdjacentPairSet m j)
    (w : Fin (m - 2 * j) → Bool) : List Sym :=
  buildWord 0 (List.ofFn J.pos) (List.ofFn w)

private theorem basisToWord_spec (m j : ℕ) (J : AdjacentPairSet m j)
    (w : Fin (m - 2 * j) → Bool) :
    cupPositions 0 (basisToWord m j J w) = List.ofFn J.pos ∧
    wordBits (basisToWord m j J w) = List.ofFn w := by
  apply buildWord_spec
  · intro _ _; exact Nat.zero_le _
  · intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact J.gap ⟨i, by omega⟩ hi
  · intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨r, rfl⟩ := hp
    have h2j := J.two_mul_le
    have hlt := J.lt_bound r
    simp only [List.length_ofFn, Nat.zero_add]; omega

private theorem cupPositions_basisToWord (m j : ℕ) (J : AdjacentPairSet m j)
    (w : Fin (m - 2 * j) → Bool) :
    cupPositions 0 (basisToWord m j J w) = List.ofFn J.pos :=
  (basisToWord_spec m j J w).1

private theorem wordBits_basisToWord (m j : ℕ) (J : AdjacentPairSet m j)
    (w : Fin (m - 2 * j) → Bool) :
    wordBits (basisToWord m j J w) = List.ofFn w :=
  (basisToWord_spec m j J w).2

private theorem cupCount_basisToWord (m j : ℕ) (J : AdjacentPairSet m j)
    (w : Fin (m - 2 * j) → Bool) :
    cupCount (basisToWord m j J w) = j := by
  rw [← cupPositions_length 0, cupPositions_basisToWord, List.length_ofFn]

private theorem wordWeight_basisToWord (m j : ℕ) (J : AdjacentPairSet m j)
    (w : Fin (m - 2 * j) → Bool) :
    wordWeight (basisToWord m j J w) = m := by
  have h1 := wordBits_length (basisToWord m j J w)
  rw [wordBits_basisToWord, List.length_ofFn, cupCount_basisToWord] at h1
  have h2 := J.two_mul_le
  omega

private theorem basisToWord_injective (m j : ℕ) {J₁ J₂ : AdjacentPairSet m j}
    {w₁ w₂ : Fin (m - 2 * j) → Bool}
    (h : basisToWord m j J₁ w₁ = basisToWord m j J₂ w₂) : J₁ = J₂ ∧ w₁ = w₂ := by
  have hp : List.ofFn J₁.pos = List.ofFn J₂.pos := by
    rw [← cupPositions_basisToWord m j J₁ w₁, ← cupPositions_basisToWord m j J₂ w₂, h]
  have hb : List.ofFn w₁ = List.ofFn w₂ := by
    rw [← wordBits_basisToWord m j J₁ w₁, ← wordBits_basisToWord m j J₂ w₂, h]
  exact ⟨AdjacentPairSet.ext (List.ofFn_injective hp), List.ofFn_injective hb⟩

private theorem basisToWord_surjective {m j : ℕ} {u : List Sym}
    (hw : wordWeight u = m) (hc : cupCount u = j) :
    ∃ (J : AdjacentPairSet m j) (w : Fin (m - 2 * j) → Bool), basisToWord m j J w = u := by
  have hlen : (cupPositions 0 u).length = j := by rw [cupPositions_length, hc]
  let J : AdjacentPairSet m j :=
    { pos := fun r => (cupPositions 0 u)[r.val]'(by omega)
      lt_bound := fun r => by
        have := mem_cupPositions_lt (List.getElem_mem (l := cupPositions 0 u) (n := r.val)
          (by omega))
        omega
      gap := fun r hr => cupPositions_gap 0 u r.val (by omega) }
  have hblen : (wordBits u).length = m - 2 * j := by have := wordBits_length u; omega
  let w : Fin (m - 2 * j) → Bool := fun i => (wordBits u)[i.val]'(by omega)
  refine ⟨J, w, eq_of_cupPositions_eq_of_wordBits_eq (off := 0) ?_ ?_⟩
  · rw [cupPositions_basisToWord]
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [J]
  · rw [wordBits_basisToWord]
    refine List.ext_getElem (by simp [hblen]) fun i hi _ => by simp [w]

private theorem ofFn_insertPair {m j : ℕ} (w : Fin (m - 2 * (j + 1)) → Bool)
    {p : ℕ} (hp : p + 1 < m - 2 * j) (b₁ b₂ : Bool) :
    List.ofFn (insertPair w p b₁ b₂) =
      (List.ofFn w).take p ++ [b₁, b₂] ++ (List.ofFn w).drop p := by
  have hlen : (List.ofFn (insertPair w p b₁ b₂)).length =
      ((List.ofFn w).take p ++ [b₁, b₂] ++ (List.ofFn w).drop p).length := by
    simp only [List.length_ofFn, List.length_append, List.length_take, List.length_drop,
      List.length_cons, List.length_nil]
    omega
  refine List.ext_getElem hlen fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn, insertPair]
  by_cases h1 : i < p
  · have h1' : i < m - 2 * (j + 1) := by omega
    simp only [h1, ↓reduceIte, h1', ↓reduceDIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_take, List.getElem_ofFn]
  · by_cases h2 : i = p
    · subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left (show i ≤ m - 2 * (j + 1) by omega)]
    · by_cases h3 : i = p + 1
      · subst h3
        simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left (show p ≤ m - 2 * (j + 1) by omega)]
      · have h4 : i - 2 < m - 2 * (j + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, h4, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_ofFn]
        have ht : ((List.ofFn w).take p ++ [b₁, b₂]).length = p + 2 := by simp; omega
        congr 1; apply Fin.ext; dsimp only; omega

private theorem replaceCup_basisToWord (m j : ℕ) (J : AdjacentPairSet m (j + 1))
    (w : Fin (m - 2 * (j + 1)) → Bool) (r : Fin (j + 1)) (b₁ b₂ : Bool) :
    replaceCup (basisToWord m (j + 1) J w) r.val (Sym.ofBool b₁) (Sym.ofBool b₂) =
      basisToWord m j (J.removePair r) (insertPair w (J.slotPos r) b₁ b₂) := by
  apply eq_of_cupPositions_eq_of_wordBits_eq (off := 0)
  · rw [cupPositions_replaceCup, cupPositions_basisToWord, cupPositions_basisToWord]
    have hlen : ((List.ofFn J.pos).eraseIdx r.val).length =
        (List.ofFn (J.removePair r).pos).length := by
      simp only [List.length_eraseIdx, List.length_ofFn, r.isLt, ↓reduceIte]
      omega
    refine List.ext_getElem hlen fun i hi _ => ?_
    simp only [List.length_eraseIdx, List.length_ofFn, r.isLt, ↓reduceIte] at hi
    rw [List.getElem_eraseIdx, List.getElem_ofFn]
    simp only [AdjacentPairSet.removePair, Fin.succAbove]
    split_ifs with hlt
    · simp only [List.getElem_ofFn, Fin.lt_def, Fin.val_castSucc, hlt, ↓reduceIte]
      rfl
    · have hnot : ¬ (⟨i, by omega⟩ : Fin j).castSucc < r := by
        simp [Fin.lt_def]; omega
      simp only [List.getElem_ofFn, hnot, ↓reduceIte]
      rfl
  · have hcup : r.val < cupCount (basisToWord m (j + 1) J w) := by
      rw [cupCount_basisToWord]; exact r.isLt
    have hslot : cupSlotPos (basisToWord m (j + 1) J w) r.val = J.slotPos r := by
      have h := cupSlotPos_add 0 (basisToWord m (j + 1) J w) hcup
      simp only [cupPositions_basisToWord, List.getElem_ofFn, Nat.add_zero] at h
      have hpos : J.pos ⟨r.val, r.isLt⟩ = J.pos r := rfl
      rw [hpos] at h
      unfold AdjacentPairSet.slotPos; omega
    rw [wordBits_replaceCup _ hcup, wordBits_basisToWord, wordBits_basisToWord, hslot,
      ofFn_insertPair w (J.slotPos_add_one_lt r)]

/-! ### 6. Bridging linear maps `toWordChain` / `fromWordChain` and main theorems -/

section Bridge

variable {k : Type*} [CommRing k]

private noncomputable def toWordChain (m j : ℕ) : ChainSpace k m j →ₗ[k] (List Sym →₀ k) where
  toFun x := ∑ J : AdjacentPairSet m j, ∑ w : Fin (m - 2 * j) → Bool,
    Finsupp.single (basisToWord m j J w) (x J w)
  map_add' x y := by simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun w _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]

private def fromWordChain (m j : ℕ) : (List Sym →₀ k) →ₗ[k] ChainSpace k m j where
  toFun f J w := f (basisToWord m j J w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ k)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private theorem fromWordChain_toWordChain (m j : ℕ) (x : ChainSpace k m j) :
    fromWordChain m j (toWordChain m j x) = x := by
  funext J w
  change (∑ J' : AdjacentPairSet m j, ∑ w' : Fin (m - 2 * j) → Bool,
    Finsupp.single (basisToWord m j J' w') (x J' w')) (basisToWord m j J w) = x J w
  simp only [finset_sum_apply]
  rw [Finset.sum_eq_single J]
  · rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'
      exact Finsupp.single_eq_of_ne fun h => hw' (basisToWord_injective m j h).2.symm
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro J' _ hJ'
    refine Finset.sum_eq_zero fun w' _ => ?_
    exact Finsupp.single_eq_of_ne fun h => hJ' (basisToWord_injective m j h).1.symm
  · intro h; exact absurd (Finset.mem_univ J) h

private theorem toWordChain_injective (m j : ℕ) :
    Function.Injective (toWordChain (k := k) m j) :=
  Function.LeftInverse.injective (fromWordChain_toWordChain m j)

private theorem toWordChain_basisVec (m j : ℕ)
    (J : AdjacentPairSet m j) (w : Fin (m - 2 * j) → Bool) :
    toWordChain (k := k) m j (basisVec m j J w) = Finsupp.single (basisToWord m j J w) 1 := by
  change ∑ J' : AdjacentPairSet m j, ∑ w' : Fin (m - 2 * j) → Bool,
      Finsupp.single (basisToWord m j J' w') (if J' = J ∧ w' = w then (1 : k) else 0) = _
  rw [Finset.sum_eq_single J]
  · rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [hw']
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro J' _ hJ'; simp [hJ']
  · intro h; exact absurd (Finset.mem_univ J) h

private theorem mem_support_toWordChain {m j : ℕ} {x : ChainSpace k m j} {u : List Sym}
    (hu : u ∈ (toWordChain m j x).support) : wordWeight u = m ∧ cupCount u = j := by
  simp only [toWordChain, LinearMap.coe_mk, AddHom.coe_mk] at hu
  obtain ⟨J, _, hJ⟩ := mem_support_finset_sum hu
  obtain ⟨w, _, hw⟩ := mem_support_finset_sum hJ
  have heq : u = basisToWord m j J w := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst heq
  exact ⟨wordWeight_basisToWord m j J w, cupCount_basisToWord m j J w⟩

private theorem toWordChain_fromWordChain_of_support {m j : ℕ} {f : List Sym →₀ k}
    (hf : ∀ u ∈ f.support, wordWeight u = m ∧ cupCount u = j) :
    toWordChain m j (fromWordChain m j f) = f := by
  ext u
  by_cases hu : wordWeight u = m ∧ cupCount u = j
  · obtain ⟨J, w, rfl⟩ := basisToWord_surjective hu.1 hu.2
    exact congrFun (congrFun (fromWordChain_toWordChain (k := k) m j (fromWordChain m j f)) J) w
  · have h1 : u ∉ (toWordChain m j (fromWordChain m j f)).support := fun h =>
      hu (mem_support_toWordChain h)
    have h2 : u ∉ f.support := fun h => hu (hf u h)
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

private theorem toWordChain_d (m j : ℕ) (x : ChainSpace k m (j + 1)) :
    toWordChain m j (d m j x) = D (toWordChain m (j + 1) x) := by
  have hx : x = ∑ J : AdjacentPairSet m (j + 1), ∑ w : Fin (m - 2 * (j + 1)) → Bool,
      x J w • basisVec m (j + 1) J w := by
    funext J w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single J]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hw'; simp [Ne.symm hw']
      · intro h; exact absurd (Finset.mem_univ w) h
    · intro J' _ hJ'
      refine Finset.sum_eq_zero fun w' _ => ?_; simp [Ne.symm hJ']
    · intro h; exact absurd (Finset.mem_univ J) h
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [d_basisVec, toWordChain_basisVec, D_single, one_smul, dWord_eq_sum_replaceCup,
    cupCount_basisToWord, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun r => (-1 : k) ^ r •
      (Finsupp.single (replaceCup (basisToWord m (j + 1) J w) r .zero .one) 1 -
       Finsupp.single (replaceCup (basisToWord m (j + 1) J w) r .one .zero) 1))]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [map_smul, map_sub, toWordChain_basisVec,
    ← replaceCup_basisToWord m j J w r false true, ← replaceCup_basisToWord m j J w r true false,
    Sym.ofBool]

/-- **Theorem 2.** The cup-insertion maps form a chain complex: `d m j ∘ₗ d m (j + 1) = 0`
(Paper X Prop 7.2, l. 4142–4153). -/
theorem d_comp_d (m j : ℕ) :
    (d (k := k) m j) ∘ₗ d m (j + 1) = 0 := by
  refine LinearMap.ext fun x => toWordChain_injective m j ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, toWordChain_d]
  exact congrFun (congrArg DFunLike.coe (D_comp_D (k := k))) (toWordChain m (j + 2) x)

/-- **Theorem 4.** The adjacent-pair resolution is exact in every positive homological degree
`j + 1 ≥ 1`: `ker (d m j) = range (d m (j + 1))`, over any commutative ring `k`
(Paper X Prop 7.2, l. 4142–4153). -/
theorem exact_of_pos (m j : ℕ) :
    LinearMap.ker (d (k := k) m j) = LinearMap.range (d (k := k) m (j + 1)) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    let y : ChainSpace k m (j + 2) := fromWordChain m (j + 2) (S (toWordChain m (j + 1) x))
    refine ⟨y, toWordChain_injective m (j + 1) ?_⟩
    rw [toWordChain_d, toWordChain_fromWordChain_of_support
      (fun _ hv => mem_support_S (fun _ hu => mem_support_toWordChain hu) hv)]
    have hhom := D_comp_S_add_S_comp_D (toWordChain m (j + 1) x)
    have hDx : D (toWordChain m (j + 1) x) = 0 := by rw [← toWordChain_d, hx, map_zero]
    have hPx : P (toWordChain m (j + 1) x) = 0 := by
      simp only [P, Finsupp.lsum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hcu : cupCount u = j + 1 := (mem_support_toWordChain hu).2
      simp [pWord, hcu]
    rw [hDx, map_zero, add_zero, hPx, sub_zero] at hhom
    exact hhom
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrFun (congrArg DFunLike.coe (d_comp_d (k := k) m j)) y

/-! ### 7. Degree-0 homology `H⁰ ≅ Sym^m V` -/

/-- The unique configuration of `0` adjacent pairs in `{0, …, m - 1}`. -/
def emptyPairSet (m : ℕ) : AdjacentPairSet m 0 where
  pos := Fin.elim0
  lt_bound r := r.elim0
  gap r := r.elim0

private theorem eq_emptyPairSet {m : ℕ} (J : AdjacentPairSet m 0) : J = emptyPairSet m := by
  ext r; exact r.elim0

/-- The sorted word `1^a 0^{m-a}` with `a` leading `true`s followed by `m - a` `false`s. -/
def sortedWord (m : ℕ) (a : Fin (m + 1)) : Fin (m - 2 * 0) → Bool :=
  fun i => decide (i.val < a.val)

private theorem basisToWord_zero (m : ℕ) (w : Fin (m - 2 * 0) → Bool) :
    basisToWord m 0 (emptyPairSet m) w = (List.ofFn w).map Sym.ofBool := by
  simp [basisToWord, buildWord]

private theorem ofFn_sortedWord (m : ℕ) (a : Fin (m + 1)) :
    List.ofFn (sortedWord m a) =
      List.replicate a.val true ++ List.replicate (m - a.val) false := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn, sortedWord]
  by_cases h : i < a.val
  · simp [h, List.getElem_append_left]
  · simp only [h, decide_false]
    rw [List.getElem_append_right (by simp; omega)]
    simp

private theorem basisToWord_sortedWord (m : ℕ) (a : Fin (m + 1)) :
    basisToWord m 0 (emptyPairSet m) (sortedWord m a) =
      List.replicate a.val .one ++ List.replicate (m - a.val) .zero := by
  rw [basisToWord_zero, ofFn_sortedWord, List.map_append, List.map_replicate, List.map_replicate]
  rfl

private theorem count_one_map_ofBool (l : List Bool) :
    (l.map Sym.ofBool).count .one = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [Sym.ofBool, ih]

private theorem count_zero_map_ofBool (l : List Bool) :
    (l.map Sym.ofBool).count .zero = l.count false := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [Sym.ofBool, ih]

private theorem count_true_add_false (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

/-- Projection `ChainSpace k m 0 →ₗ[k] (Fin (m + 1) → k)` summing coefficients by weight
(number of `true` entries). -/
noncomputable def symProj (k : Type*) [CommRing k] (m : ℕ) :
    ChainSpace k m 0 →ₗ[k] (Fin (m + 1) → k) where
  toFun x a := ∑ w : Fin (m - 2 * 0) → Bool,
    if (List.ofFn w).count true = a.val then x (emptyPairSet m) w else 0
  map_add' x y := by
    ext a; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  map_smul' c x := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp

/-- Inclusion `(Fin (m + 1) → k) →ₗ[k] ChainSpace k m 0` onto the sorted words `1^a 0^{m-a}`. -/
noncomputable def symIncl (k : Type*) [CommRing k] (m : ℕ) :
    (Fin (m + 1) → k) →ₗ[k] ChainSpace k m 0 where
  toFun c := ∑ a : Fin (m + 1), c a • basisVec m 0 (emptyPairSet m) (sortedWord m a)
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

private theorem toWordChain_symIncl_symProj (m : ℕ) (x : ChainSpace k m 0) :
    toWordChain m 0 (symIncl k m (symProj k m x)) = P (toWordChain m 0 x) := by
  have hx : x = ∑ w : Fin (m - 2 * 0) → Bool,
      x (emptyPairSet m) w • basisVec m 0 (emptyPairSet m) w := by
    funext J w
    rw [eq_emptyPairSet J]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [Ne.symm hw']
    · intro h; exact absurd (Finset.mem_univ w) h
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  set c : ℕ := (List.ofFn w).count true
  have hc : c < m + 1 := by
    have := List.count_le_length (a := true) (l := List.ofFn w)
    simp only [List.length_ofFn] at this; omega
  have hproj : symProj k m (basisVec m 0 (emptyPairSet m) w) =
      fun a => if a = ⟨c, hc⟩ then 1 else 0 := by
    ext a
    simp only [symProj, LinearMap.coe_mk, AddHom.coe_mk, basisVec]
    rw [Finset.sum_eq_single w]
    · simp only [true_and, ↓reduceIte]
      have hc_eq : (List.ofFn w).count true = c := rfl
      rw [hc_eq]
      by_cases hca : c = a.val
      · have ha : a = ⟨c, hc⟩ := Fin.ext hca.symm
        rw [ha]; simp
      · have ha : a ≠ ⟨c, hc⟩ := fun h => hca (congrArg Fin.val h).symm
        simp only [hca, ha, ↓reduceIte]
    · intro w' _ hw'; simp [hw']
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [hproj]
  simp only [symIncl, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, toWordChain_basisVec]
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp only [ite_true, one_smul, P_single, basisToWord_sortedWord, pWord,
      cupCount_basisToWord, ite_true]
    rw [basisToWord_zero, count_one_map_ofBool, count_zero_map_ofBool]
    have h2 : (List.ofFn w).count false = m - c := by
      have := count_true_add_false (List.ofFn w)
      simp only [List.length_ofFn] at this; omega
    rw [h2]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `symProj` is a left inverse to `symIncl`. -/
theorem symProj_symIncl (m : ℕ) (c : Fin (m + 1) → k) :
    symProj k m (symIncl k m c) = c := by
  ext a
  simp only [symIncl, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp only [symProj, LinearMap.coe_mk, AddHom.coe_mk, basisVec, true_and]
    rw [Finset.sum_eq_single (sortedWord m a)]
    · have hcard : (List.ofFn (sortedWord m a)).count true = a.val := by
        rw [ofFn_sortedWord, List.count_append, List.count_replicate_self, List.count_replicate]
        simp
      simp [hcard]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hba
    suffices symProj k m (basisVec m 0 (emptyPairSet m) (sortedWord m b)) a = 0 by simp [this]
    simp only [symProj, LinearMap.coe_mk, AddHom.coe_mk, basisVec, true_and]
    rw [Finset.sum_eq_single (sortedWord m b)]
    · have hcard : (List.ofFn (sortedWord m b)).count true = b.val := by
        rw [ofFn_sortedWord, List.count_append, List.count_replicate_self, List.count_replicate]
        simp
      simp [hcard, Fin.val_ne_of_ne hba]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `symProj` vanishes on boundaries `d m 0 y`. -/
theorem symProj_d (m : ℕ) (y : ChainSpace k m 1) :
    symProj k m (d m 0 y) = 0 := by
  have h : toWordChain m 0 (symIncl k m (symProj k m (d m 0 y))) =
      toWordChain m 0 (symIncl k m 0) := by
    rw [toWordChain_symIncl_symProj, toWordChain_d, map_zero, map_zero]
    exact congrFun (congrArg DFunLike.coe (P_comp_D (k := k))) (toWordChain m 1 y)
  have h2 := toWordChain_injective m 0 h
  have h3 := congrArg (symProj k m) h2
  simpa [symProj_symIncl] using h3

/-- Every degree-`0` chain is homologous to its sorted projection `symIncl (symProj x)`. -/
theorem sub_symIncl_symProj_mem_range (m : ℕ) (x : ChainSpace k m 0) :
    x - symIncl k m (symProj k m x) ∈ LinearMap.range (d (k := k) m 0) := by
  let y : ChainSpace k m 1 := fromWordChain m 1 (S (toWordChain m 0 x))
  refine ⟨y, toWordChain_injective m 0 ?_⟩
  rw [toWordChain_d, toWordChain_fromWordChain_of_support
    (fun _ hv => mem_support_S (fun _ hu => mem_support_toWordChain hu) hv),
    map_sub, toWordChain_symIncl_symProj]
  have hhom := D_comp_S_add_S_comp_D (toWordChain m 0 x)
  have hDx : D (toWordChain m 0 x) = 0 := by
    simp only [D, Finsupp.lsum_apply]
    refine Finset.sum_eq_zero fun u hu => ?_
    simp [dWord_eq_zero_of_cupCount_zero (mem_support_toWordChain hu).2]
  rw [hDx, map_zero, add_zero] at hhom
  exact hhom

/-- **Theorem 5.** Degree-0 homology `ChainSpace k m 0 ⧸ range (d m 0)` is canonically
isomorphic as a `k`-module to `Fin (m + 1) → k` (identifying `H⁰ ≅ Sym^m V` on the basis of
sorted words `1^a 0^{m-a}`, Paper X Prop 7.2, l. 4142–4153). -/
noncomputable def h0EquivSym (k : Type*) [CommRing k] (m : ℕ) :
    (ChainSpace k m 0 ⧸ LinearMap.range (d (k := k) m 0)) ≃ₗ[k] (Fin (m + 1) → k) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.range (d (k := k) m 0)).liftQ (symProj k m) (by
      rintro _ ⟨y, rfl⟩; exact symProj_d m y))
    ((LinearMap.range (d (k := k) m 0)).mkQ ∘ₗ symIncl k m)
    (LinearMap.ext fun c => symProj_symIncl m c)
    (by
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa using (LinearMap.range (d (k := k) m 0)).neg_mem (sub_symIncl_symProj_mem_range m x))

end Bridge

end ExoticS4.AdjacentPairResolution
