import ExoticS4.Paper.PlanarHom.CutWords
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Prod
import ExoticS4.Lib.Interfaces.Gl2Disk

/-!
# The number of crossingless matchings is a Catalan number

`Nat.card (Matching (2 * n)) = catalan n` and `Nat.card (Matching (2 * n + 1)) = 0`.

This is the count behind `AnnularTheory.end_rank` (paper X, lines 1786-1806 and 3980-3984): the
chains of length zero and weight zero of the annular cut complex are spanned by the matching
idempotents on the `2n` bent feet.

The proof is the first-return decomposition: a matching of `k + 2` points with `0` paired to
`j + 1` consists of a matching of the `j` points inside the arc and a matching of the `k - j`
points outside, which gives the convolution recursion of Mathlib's `catalan`.
-/

namespace ExoticS4.PlanarHom

namespace Matching

variable {k : ℕ}

instance : Finite (Matching k) :=
  Finite.of_injective Matching.toFun fun _ _ h => Matching.ext h

/-- A matching as a function on natural numbers (the identity outside `[0, k)`). -/
def nat (m : Matching k) (y : ℕ) : ℕ := if h : y < k then (m ⟨y, h⟩).val else y

theorem nat_apply (m : Matching k) (i : Fin k) : m.nat i.val = (m i).val := by
  simp [nat]

theorem nat_lt (m : Matching k) {y : ℕ} (h : y < k) : m.nat y < k := by
  simp [nat, h]

theorem nat_nat (m : Matching k) {y : ℕ} (h : y < k) : m.nat (m.nat y) = y := by
  simp [nat, h]

theorem nat_ne (m : Matching k) {y : ℕ} (h : y < k) : m.nat y ≠ y := by
  simp only [nat, h, dite_true]
  exact fun h' => m.ne ⟨y, h⟩ (Fin.ext h')

theorem nat_nest (m : Matching k) {a b : ℕ} (hab : a < b) (hb : b < m.nat a) (ha : a < k) :
    a < m.nat b ∧ m.nat b < m.nat a := by
  have hbk : b < k := hb.trans (m.nat_lt ha)
  simp only [nat, ha, hbk, dite_true] at hb ⊢
  have := m.nest' ⟨a, ha⟩ ⟨b, hbk⟩ hab hb
  exact this

theorem ext_nat {m m' : Matching k} (h : ∀ x < k, m.nat x = m'.nat x) : m = m' := by
  apply Matching.ext
  funext i
  apply Fin.ext
  rw [← nat_apply, ← nat_apply, h i i.2]

/-- A matching from a function on natural numbers. -/
def ofNat (g : ℕ → ℕ) (hlt : ∀ x < k, g x < k) (hinv : ∀ x < k, g (g x) = x)
    (hne : ∀ x < k, g x ≠ x)
    (hnest : ∀ a b, a < b → b < g a → g a < k → a < g b ∧ g b < g a) : Matching k where
  toFun i := ⟨g i, hlt i i.2⟩
  invol' i := Fin.ext (hinv i i.2)
  ne' i h := hne i i.2 (congrArg Fin.val h)
  nest' a b hab hb := hnest a b hab hb (hlt a a.2)

theorem ofNat_nat (g : ℕ → ℕ) (hlt : ∀ x < k, g x < k) (hinv : ∀ x < k, g (g x) = x)
    (hne : ∀ x < k, g x ≠ x)
    (hnest : ∀ a b, a < b → b < g a → g a < k → a < g b ∧ g b < g a) {x : ℕ} (hx : x < k) :
    (ofNat g hlt hinv hne hnest).nat x = g x := by
  simp [nat, hx, ofNat]

/-- The restriction of a matching of `K` points to the window `[c, c + a)`, when the window is
closed under the matching. -/
def window {K : ℕ} (m : Matching K) (c a : ℕ) (hK : c + a ≤ K)
    (hw : ∀ y < a, c ≤ m.nat (y + c) ∧ m.nat (y + c) < c + a) : Matching a :=
  ofNat (fun y => m.nat (y + c) - c)
    (fun y hy => by have := hw y hy; omega)
    (fun y hy => by
      have h1 := hw y hy
      have h2 := m.nat_nat (show y + c < K by omega)
      show m.nat (m.nat (y + c) - c + c) - c = y
      rw [Nat.sub_add_cancel h1.1, h2]
      omega)
    (fun y hy => by
      have h1 := hw y hy
      have h2 := m.nat_ne (show y + c < K by omega)
      omega)
    (fun x b hxb hb hx => by
      have h1 := hw x (by omega)
      have h3 := m.nat_nest (a := x + c) (b := b + c) (by omega) (by omega) (by omega)
      have h2 := hw b (by omega)
      omega)

theorem window_nat {K : ℕ} (m : Matching K) (c a : ℕ) (hK : c + a ≤ K)
    (hw : ∀ y < a, c ≤ m.nat (y + c) ∧ m.nat (y + c) < c + a) {y : ℕ} (hy : y < a) :
    (m.window c a hK hw).nat y = m.nat (y + c) - c :=
  ofNat_nat _ _ _ _ _ hy

/-! ### The first-return decomposition -/

theorem nat_zero_pos (m : Matching (k + 2)) : 0 < m.nat 0 := by
  have := m.nat_ne (show 0 < k + 2 by omega)
  omega

/-- The points strictly inside the arc at `0` are matched among themselves. -/
theorem inside (m : Matching (k + 2)) {j : ℕ} (hj : m.nat 0 = j + 1) :
    ∀ y < j, 1 ≤ m.nat (y + 1) ∧ m.nat (y + 1) < 1 + j := by
  intro y hy
  have := m.nat_nest (a := 0) (b := y + 1) (by omega) (by omega) (by omega)
  omega

/-- The points outside the arc at `0` are matched among themselves. -/
theorem outside (m : Matching (k + 2)) {j : ℕ} (hj : m.nat 0 = j + 1) :
    ∀ y < k - j, j + 2 ≤ m.nat (y + (j + 2)) ∧ m.nat (y + (j + 2)) < j + 2 + (k - j) := by
  intro y hy
  have hjk : j + 1 < k + 2 := hj ▸ m.nat_lt (by omega)
  have hlt := m.nat_lt (show y + (j + 2) < k + 2 by omega)
  have hinv := m.nat_nat (show y + (j + 2) < k + 2 by omega)
  refine ⟨?_, by omega⟩
  by_contra hcon
  rcases Nat.lt_or_ge (m.nat (y + (j + 2))) (j + 1) with h1 | h1
  · rcases Nat.eq_zero_or_pos (m.nat (y + (j + 2))) with h0 | h0
    · rw [h0] at hinv; omega
    · have := m.nat_nest (a := 0) (b := m.nat (y + (j + 2))) h0 (by omega) (by omega)
      omega
  · have h2 : m.nat (y + (j + 2)) = j + 1 := by omega
    have h3 := m.nat_nat (show 0 < k + 2 by omega)
    rw [h2, ← hj, h3] at hinv
    omega

/-- The matchings of `k + 2` points pairing `0` with `j + 1`, as a pair of matchings. -/
def split (j : ℕ) (hj : j ≤ k) (m : {m : Matching (k + 2) // m.nat 0 = j + 1}) :
    Matching j × Matching (k - j) :=
  (m.1.window 1 j (by omega) (m.1.inside m.2),
    m.1.window (j + 2) (k - j) (by omega) (m.1.outside m.2))

theorem split_injective (j : ℕ) (hj : j ≤ k) : Function.Injective (split (k := k) j hj) := by
  rintro ⟨m, hm⟩ ⟨m', hm'⟩ h
  apply Subtype.ext
  apply ext_nat
  intro x hx
  change m.nat x = m'.nat x
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [split] at h1 h2
  rcases Nat.lt_trichotomy x (j + 1) with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rw [hm, hm']
    · have e : (m.window 1 j (by omega) (m.inside hm)).nat (x - 1) =
          (m'.window 1 j (by omega) (m'.inside hm')).nat (x - 1) := by rw [h1]
      rw [window_nat _ _ _ _ _ (by omega), window_nat _ _ _ _ _ (by omega),
        Nat.sub_add_cancel hpos] at e
      have a1 := m.inside hm (x - 1) (by omega)
      have a2 := m'.inside hm' (x - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at a1 a2
      omega
  · subst heq
    rw [← hm, m.nat_nat (by omega), hm, ← hm', m'.nat_nat (by omega)]
  · have e : (m.window (j + 2) (k - j) (by omega) (m.outside hm)).nat (x - (j + 2)) =
        (m'.window (j + 2) (k - j) (by omega) (m'.outside hm')).nat (x - (j + 2)) := by rw [h2]
    rw [window_nat _ _ _ _ _ (by omega), window_nat _ _ _ _ _ (by omega),
      Nat.sub_add_cancel (by omega)] at e
    have a1 := m.outside hm (x - (j + 2)) (by omega)
    have a2 := m'.outside hm' (x - (j + 2)) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at a1 a2
    omega

/-- The function underlying `join`. -/
def joinFun (j : ℕ) (m₁ : Matching j) (m₂ : Matching (k - j)) (x : ℕ) : ℕ :=
  if x = 0 then j + 1 else if x = j + 1 then 0 else
    if x ≤ j then m₁.nat (x - 1) + 1 else m₂.nat (x - (j + 2)) + (j + 2)

theorem joinFun_zero (j : ℕ) (m₁ : Matching j) (m₂ : Matching (k - j)) :
    joinFun j m₁ m₂ 0 = j + 1 := by simp [joinFun]

theorem joinFun_mid (j : ℕ) (m₁ : Matching j) (m₂ : Matching (k - j)) :
    joinFun j m₁ m₂ (j + 1) = 0 := by simp [joinFun]

theorem joinFun_in (j : ℕ) (m₁ : Matching j) (m₂ : Matching (k - j)) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x ≤ j) : joinFun j m₁ m₂ x = m₁.nat (x - 1) + 1 := by
  simp only [joinFun]
  split_ifs <;> first | rfl | omega

theorem joinFun_out (j : ℕ) (m₁ : Matching j) (m₂ : Matching (k - j)) {x : ℕ}
    (h : j + 2 ≤ x) : joinFun j m₁ m₂ x = m₂.nat (x - (j + 2)) + (j + 2) := by
  simp only [joinFun]
  split_ifs <;> first | rfl | omega

/-- Put an arc from `0` to `j + 1` around a matching of `j` points and juxtapose a matching of
the remaining `k - j` points. -/
def join (j : ℕ) (hj : j ≤ k) (m₁ : Matching j) (m₂ : Matching (k - j)) : Matching (k + 2) :=
  ofNat (joinFun j m₁ m₂)
    (fun x hx => by
      rcases Nat.lt_trichotomy x (j + 1) with hlt | heq | hgt
      · rcases Nat.eq_zero_or_pos x with rfl | hpos
        · rw [joinFun_zero]; omega
        · rw [joinFun_in _ _ _ hpos (by omega)]
          have := m₁.nat_lt (show x - 1 < j by omega)
          omega
      · rw [heq, joinFun_mid]; omega
      · rw [joinFun_out _ _ _ (by omega)]
        have := m₂.nat_lt (show x - (j + 2) < k - j by omega)
        omega)
    (fun x hx => by
      rcases Nat.lt_trichotomy x (j + 1) with hlt | heq | hgt
      · rcases Nat.eq_zero_or_pos x with rfl | hpos
        · rw [joinFun_zero, joinFun_mid]
        · have h1 := m₁.nat_lt (show x - 1 < j by omega)
          rw [joinFun_in _ _ _ hpos (by omega), joinFun_in _ _ _ (by omega) (by omega),
            Nat.add_sub_cancel, m₁.nat_nat (by omega)]
          omega
      · rw [heq, joinFun_mid, joinFun_zero]
      · have h1 := m₂.nat_lt (show x - (j + 2) < k - j by omega)
        rw [joinFun_out (x := x) _ _ _ (by omega), joinFun_out _ _ _ (by omega),
          Nat.add_sub_cancel, m₂.nat_nat (by omega)]
        omega)
    (fun x hx => by
      rcases Nat.lt_trichotomy x (j + 1) with hlt | heq | hgt
      · rcases Nat.eq_zero_or_pos x with rfl | hpos
        · rw [joinFun_zero]; omega
        · rw [joinFun_in _ _ _ hpos (by omega)]
          have := m₁.nat_ne (show x - 1 < j by omega)
          omega
      · rw [heq, joinFun_mid]; omega
      · rw [joinFun_out _ _ _ (by omega)]
        have := m₂.nat_ne (show x - (j + 2) < k - j by omega)
        omega)
    (fun a b hab hb ha => by
      rcases Nat.lt_trichotomy a (j + 1) with hlt | heq | hgt
      · rcases Nat.eq_zero_or_pos a with rfl | hpos
        · rw [joinFun_zero] at hb ⊢
          rw [joinFun_in _ _ _ (by omega) (by omega)]
          have := m₁.nat_lt (show b - 1 < j by omega)
          omega
        · rw [joinFun_in _ _ _ hpos (by omega)] at hb ha ⊢
          have h1 := m₁.nat_lt (show a - 1 < j by omega)
          rw [joinFun_in _ _ _ (by omega) (by omega)]
          have h2 := m₁.nat_nest (a := a - 1) (b := b - 1) (by omega) (by omega) (by omega)
          omega
      · rw [heq, joinFun_mid] at hb; omega
      · rw [joinFun_out _ _ _ (by omega)] at hb ha ⊢
        rw [joinFun_out _ _ _ (by omega)]
        have h2 := m₂.nat_nest (a := a - (j + 2)) (b := b - (j + 2)) (by omega) (by omega)
          (by omega)
        omega)

theorem join_nat (j : ℕ) (hj : j ≤ k) (m₁ : Matching j) (m₂ : Matching (k - j)) {x : ℕ}
    (hx : x < k + 2) : (join j hj m₁ m₂).nat x = joinFun j m₁ m₂ x :=
  ofNat_nat _ _ _ _ _ hx

theorem join_injective (j : ℕ) (hj : j ≤ k) :
    Function.Injective fun p : Matching j × Matching (k - j) => join j hj p.1 p.2 := by
  rintro ⟨m₁, m₂⟩ ⟨m₁', m₂'⟩ h
  change join j hj m₁ m₂ = join j hj m₁' m₂' at h
  have key1 : m₁ = m₁' := by
    refine ext_nat fun y hy => ?_
    have e : (join j hj m₁ m₂).nat (y + 1) = (join j hj m₁' m₂').nat (y + 1) := by rw [h]
    rw [join_nat _ _ _ _ (by omega), join_nat _ _ _ _ (by omega),
      joinFun_in _ _ _ (by omega) (by omega), joinFun_in _ _ _ (by omega) (by omega),
      Nat.add_sub_cancel] at e
    omega
  have key2 : m₂ = m₂' := by
    refine ext_nat fun y hy => ?_
    have e : (join j hj m₁ m₂).nat (y + (j + 2)) = (join j hj m₁' m₂').nat (y + (j + 2)) := by
      rw [h]
    rw [join_nat _ _ _ _ (by omega), join_nat _ _ _ _ (by omega),
      joinFun_out _ _ _ (by omega), joinFun_out _ _ _ (by omega), Nat.add_sub_cancel] at e
    omega
  rw [key1, key2]

/-- The number of matchings pairing `0` with `j + 1`. -/
theorem card_fiber (j : ℕ) (hj : j ≤ k) :
    Nat.card {m : Matching (k + 2) // m.nat 0 = j + 1} =
      Nat.card (Matching j) * Nat.card (Matching (k - j)) := by
  rw [← Nat.card_prod]
  apply le_antisymm
  · exact Nat.card_le_card_of_injective _ (split_injective j hj)
  · refine Nat.card_le_card_of_injective
      (fun p : Matching j × Matching (k - j) =>
        (⟨join j hj p.1 p.2, by rw [join_nat _ _ _ _ (by omega), joinFun_zero]⟩ :
          {m : Matching (k + 2) // m.nat 0 = j + 1})) ?_
    intro p p' h
    exact join_injective j hj (congrArg Subtype.val h)

/-- **The first-return recursion** for the number of crossingless matchings. -/
theorem card_succ_succ (k : ℕ) :
    Nat.card (Matching (k + 2)) =
      ∑ j ∈ Finset.range (k + 1), Nat.card (Matching j) * Nat.card (Matching (k - j)) := by
  let f : Matching (k + 2) → Fin (k + 1) := fun m =>
    ⟨m.nat 0 - 1, by have := m.nat_lt (show 0 < k + 2 by omega); have := m.nat_zero_pos; omega⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← card_fiber j.val (by omega)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun m => ?_)
  have := m.nat_zero_pos
  simp only [f, Fin.ext_iff]
  omega

theorem card_zero : Nat.card (Matching 0) = 1 := by
  have : Subsingleton (Matching 0) :=
    ⟨fun a b => Matching.ext (funext fun i => i.elim0)⟩
  have : Nonempty (Matching 0) :=
    ⟨⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  exact Nat.card_unique

theorem card_one : Nat.card (Matching 1) = 0 := by
  have : IsEmpty (Matching 1) := ⟨fun m => m.ne 0 (Subsingleton.elim _ _)⟩
  exact Nat.card_of_isEmpty

end Matching

/-- Splitting a sum over `range (2 n + 1)` by parity. -/
theorem sum_range_parity (F : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1), F j =
      ∑ i ∈ Finset.range (n + 1), F (2 * i) + ∑ i ∈ Finset.range n, F (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => F (2 * i)) (n + 1),
      Finset.sum_range_succ (fun i => F (2 * i + 1)) n,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    omega

/-- **The number of crossingless matchings of `2n` points is the Catalan number `catalan n`**,
and there are none on an odd number of points. -/
theorem Matching.card_eq_catalan (n : ℕ) :
    Nat.card (Matching (2 * n)) = catalan n ∧ Nat.card (Matching (2 * n + 1)) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨by rw [catalan_zero]; exact Matching.card_zero, Matching.card_one⟩
    | succ n =>
      constructor
      · rw [show 2 * (n + 1) = 2 * n + 2 by omega, Matching.card_succ_succ, sum_range_parity,
          catalan_succ, ← Finset.sum_range (fun i => catalan i * catalan (n - i))]
        have h0 : ∑ i ∈ Finset.range n, Nat.card (Matching (2 * i + 1)) *
            Nat.card (Matching (2 * n - (2 * i + 1))) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [(ih i (by have := Finset.mem_range.1 hi; omega)).2, zero_mul]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [(ih i (by omega)).1, show 2 * n - 2 * i = 2 * (n - i) by omega,
          (ih (n - i) (by omega)).1]
      · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, Matching.card_succ_succ]
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
        · rw [show 2 * n + 1 - 2 * i = 2 * (n - i) + 1 by omega,
            (ih (n - i) (by omega)).2, mul_zero]
        · rw [(ih i (by omega)).2, zero_mul]

end ExoticS4.PlanarHom

namespace ExoticS4

/-- The skeleton's crossingless matchings of `2m` points are those of `CutWords.lean`. -/
def Matching.equivPlanarHom (m : ℕ) : Matching m ≃ PlanarHom.Matching (2 * m) where
  toFun a := ⟨a.σ, a.invol, a.noFix, a.noncrossing⟩
  invFun b :=
    { σ := ⟨b.toFun, b.toFun, b.invol', b.invol'⟩
      invol := b.invol'
      noFix := b.ne'
      noncrossing := b.nest' }
  left_inv a := by
    obtain ⟨σ, h1, h2, h3⟩ := a
    have : (⟨σ, σ, h1, h1⟩ : Equiv.Perm (Fin (2 * m))) = σ := Equiv.ext fun _ => rfl
    simp only [this]
  right_inv _ := rfl

/-- **The matching webs `z_a` on `2m` endpoints are counted by the Catalan number**
(the count behind `AnnularTheory.end_rank`; paper X, lines 1786-1806). -/
theorem Matching.card_eq_catalan (m : ℕ) : Nat.card (Matching m) = catalan m := by
  rw [Nat.card_congr (Matching.equivPlanarHom m)]
  exact (PlanarHom.Matching.card_eq_catalan m).1

end ExoticS4
