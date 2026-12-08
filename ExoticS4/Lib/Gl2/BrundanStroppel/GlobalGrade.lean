module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CornerBasis
public import ExoticS4.Lib.Gl2.BrundanStroppel.KinkGrade

/-!
# Global degree equality in the all-cup corner

Straightening consecutive cups of a matching lowers the clockwise-arc count by one while
preserving the circle count and circle orientations. By induction on the number of arcs, the
combinatorial clockwise-arc degree of an oriented closed diagram equals the quantum degree
`m - c(a, b) + 2 |S|` of the corresponding dotted basis morphism in `Arc₀`
(Brundan–Stroppel I, Lemma 2.1; X 3984–3996).
-/

public section

namespace ExoticS4.Gl2.BrundanStroppel

open Equiv

/-! ### Circle parity alternation -/

section Parity

private theorem even_card_of_closed_invol {m : ℕ} (M : Matching m)
    (T : Finset (Fin (2 * m))) (hclosed : ∀ x ∈ T, M.σ x ∈ T) : Even T.card := by
  classical
  let Tl := T.filter fun x => x < M.σ x
  let Tr := T.filter fun x => ¬ x < M.σ x
  have hsum : Tl.card + Tr.card = T.card := Finset.card_filter_add_card_filter_not _
  have heq : Tl.card = Tr.card := by
    refine Finset.card_bij (fun x _ => M.σ x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxT, hxl⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hclosed x hxT, ?_⟩
      simpa only [M.invol] using not_lt_of_ge hxl.le
    · intro x _ y _ h
      exact M.σ.injective h
    · intro y hy
      obtain ⟨hyT, hyn⟩ := Finset.mem_filter.1 hy
      refine ⟨M.σ y, Finset.mem_filter.2 ⟨hclosed y hyT, ?_⟩, M.invol y⟩
      rw [M.invol]
      exact lt_of_le_of_ne (le_of_not_gt hyn) (M.noFix y)
  exact ⟨Tl.card, by omega⟩

private theorem even_card_lt_mate_of_lt {m : ℕ} (M : Matching m)
    (S : Finset (Fin (2 * m))) (hclosed : ∀ x ∈ S, M.σ x ∈ S)
    {u : Fin (2 * m)} (hu : u ∉ S) (hlt : u < M.σ u) :
    Even (S.filter (· < M.σ u)).card ↔ Even (S.filter (· < u)).card := by
  classical
  let A := S.filter (· < u)
  let B := S.filter fun x => u < x ∧ x < M.σ u
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_filter.1 hxA).2.not_gt (Finset.mem_filter.1 hxB).2.1
  have hunion : S.filter (· < M.σ u) = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxm⟩
      rcases lt_trichotomy x u with h | rfl | h
      · exact Or.inl ⟨hxS, h⟩
      · exact (hu hxS).elim
      · exact Or.inr ⟨hxS, h, hxm⟩
    · rintro (⟨hxS, hxu⟩ | ⟨hxS, _, hxm⟩)
      · exact ⟨hxS, hxu.trans hlt⟩
      · exact ⟨hxS, hxm⟩
  have hBclosed : ∀ x ∈ B, M.σ x ∈ B := by
    intro x hx
    obtain ⟨hxS, hux, hxm⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hclosed x hxS, M.noncrossing u x hux hxm⟩
  have hBeven : Even B.card := even_card_of_closed_invol M B hBclosed
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.even_add]
  tauto

private theorem even_card_lt_mate {m : ℕ} (M : Matching m)
    (S : Finset (Fin (2 * m))) (hclosed : ∀ x ∈ S, M.σ x ∈ S)
    {u : Fin (2 * m)} (hu : u ∉ S) :
    Even (S.filter (· < M.σ u)).card ↔ Even (S.filter (· < u)).card := by
  rcases lt_or_gt_of_ne (M.noFix u) with h | h
  · have hmu : M.σ u ∉ S := fun hm => hu (by simpa only [M.invol] using hclosed _ hm)
    have hlt : M.σ u < M.σ (M.σ u) := by simpa only [M.invol] using h
    simpa only [M.invol] using (even_card_lt_mate_of_lt M S hclosed hmu hlt).symm
  · exact even_card_lt_mate_of_lt M S hclosed hu h

open Classical in
/-- On any circle of two noncrossing matchings, the number of vertices from other circles
strictly to the left of a vertex has constant parity. -/
theorem even_card_outside_const {m : ℕ} (a b : Matching m) (c : Circle a b)
    {u v : Fin (2 * m)} (hu : circle a b u = c) (hv : circle a b v = c) :
    Even (Finset.univ.filter fun x => circle a b x ≠ c ∧ x < u).card ↔
      Even (Finset.univ.filter fun x => circle a b x ≠ c ∧ x < v).card := by
  let S : Finset (Fin (2 * m)) := Finset.univ.filter fun x => circle a b x ≠ c
  have hSa : ∀ x ∈ S, a.σ x ∈ S := fun x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, circle_left] at hx ⊢
    exact hx
  have hSb : ∀ x ∈ S, b.σ x ∈ S := fun x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, circle_right] at hx ⊢
    exact hx
  have hfilt (w : Fin (2 * m)) :
      Finset.univ.filter (fun x => circle a b x ≠ c ∧ x < w) = S.filter (· < w) := by
    ext x
    simp [S]
  rw [hfilt u, hfilt v]
  have huv : pairOrbit a.σ b.σ u = pairOrbit a.σ b.σ v := by
    rw [← circle_eq_pairOrbit, ← circle_eq_pairOrbit, hu, hv]
  obtain ⟨g, hg, rfl⟩ := (pairOrbit_eq_iff a.σ b.σ).1 huv
  have key : ∀ g ∈ Subgroup.closure {a.σ, b.σ}, ∀ w : Fin (2 * m), circle a b w = c →
      (Even (S.filter (· < g w)).card ↔ Even (S.filter (· < w)).card) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      intro w hw
      have hwS : w ∉ S := by simp [S, hw]
      rcases Set.mem_insert_iff.1 h with rfl | h
      · exact even_card_lt_mate a S hSa hwS
      · obtain rfl := Set.mem_singleton_iff.1 h
        exact even_card_lt_mate b S hSb hwS
    | one => intro _ _; exact Iff.rfl
    | mul g h _ hh pg ph =>
      intro w hw
      have hhw : circle a b (h w) = c := by
        rw [circle_eq_pairOrbit, pairOrbit_apply_of_mem a.σ b.σ hh w, ← circle_eq_pairOrbit]
        exact hw
      exact (pg (h w) hhw).trans (ph w hw)
    | inv g hg pg =>
      intro w hw
      have hgw : circle a b (g⁻¹ w) = c := by
        rw [circle_eq_pairOrbit, pairOrbit_apply_of_mem a.σ b.σ (inv_mem hg) w,
          ← circle_eq_pairOrbit]
        exact hw
      simpa using (pg (g⁻¹ w) hgw).symm
  exact key g hg v hv

private theorem card_filter_lt_fin {N : ℕ} (w : Fin N) :
    (Finset.univ.filter (· < w)).card = w.val := by
  have heq : Finset.univ.filter (· < w) = Finset.Iio w := by
    ext x
    simp
  rw [heq, Fin.card_Iio]

open Classical in
/-- The vertices of any circle alternate in parity when read from left to right: a vertex has
the same parity as the leftmost vertex of its circle iff an even number of vertices on that
circle lie strictly to its left. -/
theorem even_iff_even_leftmost_iff_even_circle_lt {m : ℕ} (a b : Matching m)
    (u : Fin (2 * m)) :
    (Even u.val ↔ Even (leftmost a b (circle a b u)).val) ↔
      Even (Finset.univ.filter fun x => circle a b x = circle a b u ∧ x < u).card := by
  let c := circle a b u
  let l := leftmost a b c
  have hsplit (w : Fin (2 * m)) :
      (Finset.univ.filter fun x => circle a b x = c ∧ x < w).card +
        (Finset.univ.filter fun x => circle a b x ≠ c ∧ x < w).card = w.val := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· < w))
      (fun x => circle a b x = c)
    rw [Finset.filter_filter, Finset.filter_filter, card_filter_lt_fin] at h
    have h1 : (Finset.univ.filter fun x => circle a b x = c ∧ x < w) =
        Finset.univ.filter (fun x => x < w ∧ circle a b x = c) := by
      ext x; simp [and_comm]
    have h2 : (Finset.univ.filter fun x => circle a b x ≠ c ∧ x < w) =
        Finset.univ.filter (fun x => x < w ∧ ¬ circle a b x = c) := by
      ext x; simp [and_comm]
    rw [h1, h2]
    exact h
  have hin_l : (Finset.univ.filter fun x => circle a b x = c ∧ x < l).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hx, hxl⟩
    have hle : l ≤ x := by
      dsimp only [l]
      rw [← hx]
      exact leftmost_le a b x
    exact hxl.not_ge hle
  have hl_eq : (Finset.univ.filter fun x => circle a b x ≠ c ∧ x < l).card = l.val := by
    have h := hsplit l
    omega
  have hout := even_card_outside_const a b c rfl (circle_leftmost a b c)
  rw [hl_eq] at hout
  have hu_even : Even u.val ↔
      (Even (Finset.univ.filter fun x => circle a b x = c ∧ x < u).card ↔
        Even (Finset.univ.filter fun x => circle a b x ≠ c ∧ x < u).card) := by
    rw [← hsplit u, Nat.even_add]
  tauto

end Parity

/-! ### Deleting an adjacent cup and straightening a kink -/

section KinkReduction

private def skipPair {n : ℕ} (i : Fin (2 * (n + 1))) (_hi : i.val + 1 < 2 * (n + 1)) :
    Fin (2 * n) ↪o Fin (2 * (n + 1)) where
  toFun k := if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + 2, by omega⟩
  inj' k₁ k₂ h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    change (if k₁.val < i.val then (⟨k₁.val, _⟩ : Fin (2 * (n + 1))) else ⟨k₁.val + 2, _⟩).val =
      (if k₂.val < i.val then (⟨k₂.val, _⟩ : Fin (2 * (n + 1))) else ⟨k₂.val + 2, _⟩).val at hv
    split_ifs at hv <;> simp only at hv <;> omega
  map_rel_iff' {k₁ k₂} := by
    change (if k₁.val < i.val then (⟨k₁.val, _⟩ : Fin (2 * (n + 1))) else ⟨k₁.val + 2, _⟩).val ≤
      (if k₂.val < i.val then (⟨k₂.val, _⟩ : Fin (2 * (n + 1))) else ⟨k₂.val + 2, _⟩).val ↔
      k₁.val ≤ k₂.val
    split_ifs <;> simp only <;> omega

private theorem skipPair_val {n : ℕ} {i : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1))
    (k : Fin (2 * n)) :
    (skipPair i hi k).val = if k.val < i.val then k.val else k.val + 2 := by
  change (if k.val < i.val then (⟨k.val, _⟩ : Fin (2 * (n + 1))) else ⟨k.val + 2, _⟩).val = _
  split_ifs <;> rfl

private theorem skipPair_ne_left {n : ℕ} {i : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1))
    (k : Fin (2 * n)) : skipPair i hi k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipPair_val] at hv
  split_ifs at hv <;> omega

private theorem skipPair_ne_right {n : ℕ} {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (k : Fin (2 * n)) :
    skipPair i hi k ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipPair_val] at hv
  split_ifs at hv <;> omega

private def unskipPair {n : ℕ} {i j : Fin (2 * (n + 1))} (hj : j.val = i.val + 1)
    (x : Fin (2 * (n + 1))) (hxi : x ≠ i) (hxj : x ≠ j) : Fin (2 * n) :=
  if h : x.val < i.val then ⟨x.val, by omega⟩
  else ⟨x.val - 2, by
    have h1 : x.val ≠ i.val := fun he => hxi (Fin.ext he)
    have h2 : x.val ≠ j.val := fun he => hxj (Fin.ext he)
    omega⟩

private theorem skipPair_unskipPair {n : ℕ} {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (x : Fin (2 * (n + 1))) (hxi : x ≠ i) (hxj : x ≠ j) :
    skipPair i hi (unskipPair hj x hxi hxj) = x := by
  apply Fin.ext
  have h1 : x.val ≠ i.val := fun he => hxi (Fin.ext he)
  have h2 : x.val ≠ j.val := fun he => hxj (Fin.ext he)
  rw [skipPair_val]
  unfold unskipPair
  split_ifs <;> simp_all <;> omega

private theorem unskipPair_skipPair {n : ℕ} {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (k : Fin (2 * n)) :
    unskipPair hj (skipPair i hi k) (skipPair_ne_left hi k) (skipPair_ne_right hi hj k) = k :=
  (skipPair i hi).injective (skipPair_unskipPair hi hj _ _ _)

private theorem val_succ_of_adjacent {m : ℕ} {i j : Fin (2 * m)} (hij : i < j)
    (hgap : ∀ k : Fin (2 * m), i < k → ¬ k < j) : j.val = i.val + 1 := by
  by_contra hne
  have hlt : i.val + 1 < j.val := by omega
  exact hgap ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def]) (by simpa [Fin.lt_def] using hlt)

private theorem no_between_of_val_succ {m : ℕ} {i j : Fin (2 * m)} (hj : j.val = i.val + 1)
    (x : Fin (2 * m)) : ¬ (i < x ∧ x < j) := by
  rintro ⟨h1, h2⟩
  have h1' : i.val < x.val := h1
  have h2' : x.val < j.val := h2
  omega

private def matchingOfConjugate {n : ℕ} {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (f : Fin (2 * (n + 1)) → Fin (2 * (n + 1)))
    (hclosed : ∀ x, x ≠ i → x ≠ j → f x ≠ i ∧ f x ≠ j)
    (hinvol : ∀ x, x ≠ i → x ≠ j → f (f x) = x)
    (hnoFix : ∀ x, x ≠ i → x ≠ j → f x ≠ x)
    (hnc : ∀ x y, x ≠ i → x ≠ j → y ≠ i → y ≠ j →
      x < y → y < f x → x < f y ∧ f y < f x) : Matching n := by
  let g : Fin (2 * n) → Fin (2 * n) := fun k =>
    let x := skipPair i hi k
    let hx := hclosed x (skipPair_ne_left hi k) (skipPair_ne_right hi hj k)
    unskipPair hj (f x) hx.1 hx.2
  have hspec (k : Fin (2 * n)) : skipPair i hi (g k) = f (skipPair i hi k) :=
    skipPair_unskipPair hi hj _ _ _
  have hginv : Function.Involutive g := fun k => (skipPair i hi).injective <| by
    rw [hspec, hspec, hinvol _ (skipPair_ne_left hi k) (skipPair_ne_right hi hj k)]
  refine ⟨hginv.toPerm g, hginv, ?_, ?_⟩
  · intro k h
    exact hnoFix _ (skipPair_ne_left hi k) (skipPair_ne_right hi hj k)
      ((hspec k).symm.trans (congrArg (skipPair i hi) h))
  · intro k₁ k₂ h1 h2
    have h1' : skipPair i hi k₁ < skipPair i hi k₂ := (skipPair i hi).lt_iff_lt.2 h1
    have h2' : skipPair i hi k₂ < f (skipPair i hi k₁) := by
      rw [← hspec k₁]
      exact (skipPair i hi).lt_iff_lt.2 h2
    obtain ⟨ha, hb⟩ := hnc _ _ (skipPair_ne_left hi k₁) (skipPair_ne_right hi hj k₁)
      (skipPair_ne_left hi k₂) (skipPair_ne_right hi hj k₂) h1' h2'
    rw [← hspec k₂] at ha hb
    rw [← hspec k₁] at hb
    exact ⟨(skipPair i hi).lt_iff_lt.1 ha, (skipPair i hi).lt_iff_lt.1 hb⟩

private theorem skipPair_matchingOfConjugate {n : ℕ} {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (f : Fin (2 * (n + 1)) → Fin (2 * (n + 1)))
    (hclosed : ∀ x, x ≠ i → x ≠ j → f x ≠ i ∧ f x ≠ j)
    (hinvol : ∀ x, x ≠ i → x ≠ j → f (f x) = x)
    (hnoFix : ∀ x, x ≠ i → x ≠ j → f x ≠ x)
    (hnc : ∀ x y, x ≠ i → x ≠ j → y ≠ i → y ≠ j →
      x < y → y < f x → x < f y ∧ f y < f x) (k : Fin (2 * n)) :
    skipPair i hi ((matchingOfConjugate hi hj f hclosed hinvol hnoFix hnc).σ k) =
      f (skipPair i hi k) :=
  skipPair_unskipPair hi hj _ (hclosed _ (skipPair_ne_left hi k) (skipPair_ne_right hi hj k)).1
    (hclosed _ (skipPair_ne_left hi k) (skipPair_ne_right hi hj k)).2

private def eraseCup {n : ℕ} (a : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcup : a.σ i = j) : Matching n :=
  have haj : a.σ j = i := by rw [← hcup, a.invol]
  matchingOfConjugate hi hj a.σ
    (fun x hxi hxj =>
      ⟨fun h => hxj (a.σ.injective (h.trans haj.symm)),
        fun h => hxi (a.σ.injective (h.trans hcup.symm))⟩)
    (fun x _ _ => a.invol x)
    (fun x _ _ => a.noFix x)
    (fun x y _ _ _ _ h1 h2 => a.noncrossing x y h1 h2)

private theorem skipPair_eraseCup {n : ℕ} (a : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcup : a.σ i = j) (k : Fin (2 * n)) :
    skipPair i hi ((eraseCup a hi hj hcup).σ k) = a.σ (skipPair i hi k) := by
  unfold eraseCup
  exact skipPair_matchingOfConjugate hi hj a.σ _ _ _ _ k

private def straightenFun {m : ℕ} (b : Matching m) (i j x : Fin (2 * m)) : Fin (2 * m) :=
  if x = b.σ i then b.σ j else if x = b.σ j then b.σ i else b.σ x

private theorem straightenFun_side_pq {m : ℕ} (b : Matching m) {i j u v : Fin (2 * m)}
    (hj : j.val = i.val + 1) (hbu : b.σ u = v) (hu1 : u ≠ i) (hv2 : v ≠ j) :
    (u < b.σ i ∧ b.σ i < v) ↔ (u < b.σ j ∧ b.σ j < v) := by
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hside : (u < i ∧ i < v) ↔ (u < j ∧ j < v) := by
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨h1.trans hij, lt_of_le_of_ne ?_ hv2.symm⟩
      exact le_of_not_gt fun h => no_between_of_val_succ hj v ⟨h2, h⟩
    · refine ⟨lt_of_le_of_ne ?_ hu1, hij.trans h2⟩
      exact le_of_not_gt fun h => no_between_of_val_succ hj u ⟨h, h1⟩
  have h1 : (u < b.σ i ∧ b.σ i < v) ↔ (u < i ∧ i < v) := by
    constructor <;> rintro ⟨ha, hb⟩
    · simpa only [b.invol, hbu] using b.noncrossing u (b.σ i) ha (hbu.symm ▸ hb)
    · simpa only [hbu] using b.noncrossing u i ha (hbu.symm ▸ hb)
  have h2 : (u < b.σ j ∧ b.σ j < v) ↔ (u < j ∧ j < v) := by
    constructor <;> rintro ⟨ha, hb⟩
    · simpa only [b.invol, hbu] using b.noncrossing u (b.σ j) ha (hbu.symm ▸ hb)
    · simpa only [hbu] using b.noncrossing u j ha (hbu.symm ▸ hb)
  exact h1.trans (hside.trans h2.symm)

private theorem straightenFun_noncrossing {m : ℕ} (b : Matching m) {i j : Fin (2 * m)}
    (hj : j.val = i.val + 1) (hcap : b.σ i ≠ j) {x y : Fin (2 * m)}
    (hxi : x ≠ i) (hxj : x ≠ j) (hyi : y ≠ i) (hyj : y ≠ j)
    (hxy : x < y) (hyf : y < straightenFun b i j x) :
    x < straightenFun b i j y ∧ straightenFun b i j y < straightenFun b i j x := by
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hqi : b.σ j ≠ i := fun h => hcap (by rw [← h, b.invol])
  have hpq : b.σ i ≠ b.σ j := fun h => hij.ne (b.σ.injective h)
  have hp : b.σ i < i ∨ j < b.σ i := by
    rcases lt_or_gt_of_ne (b.noFix i) with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne
        (le_of_not_gt fun h' => no_between_of_val_succ hj _ ⟨h, h'⟩) hcap.symm)
  have hq : b.σ j < i ∨ j < b.σ j := by
    rcases lt_or_gt_of_ne (b.noFix j) with h | h
    · exact Or.inl (lt_of_le_of_ne
        (le_of_not_gt fun h' => no_between_of_val_succ hj _ ⟨h', h⟩) hqi)
    · exact Or.inr h
  have hnot_bad : ¬ (b.σ j < i ∧ j < b.σ i) := by
    rintro ⟨hq1, hp1⟩
    have hh := (b.noncrossing (b.σ j) i hq1 (by rw [b.invol]; exact hij)).2
    rw [b.invol] at hh
    exact hp1.not_gt hh
  by_cases hxp : x = b.σ i
  · subst x
    simp only [straightenFun, ↓reduceIte] at hyf ⊢
    rw [ite_eq_right hxy.ne.symm, ite_eq_right hyf.ne]
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have hqp : b.σ j < b.σ i := by
        apply lt_of_le_of_ne _ hpq.symm
        by_contra h
        have hh := (b.noncrossing (b.σ i) (b.σ j) (lt_of_not_ge h) (by rw [b.invol]; exact hq)).2
        rw [b.invol, b.invol] at hh
        exact hij.not_gt hh
      exact ((hxy.trans hyf).not_gt hqp).elim
    · rcases lt_or_gt_of_ne hyi with hy1 | hy1
      · obtain ⟨ha, hb⟩ := b.noncrossing (b.σ i) y hxy (by rw [b.invol]; exact hy1)
        rw [b.invol] at hb
        exact ⟨ha, hb.trans (hij.trans hq)⟩
      · have hjy : j < y := lt_of_le_of_ne
          (le_of_not_gt fun h => no_between_of_val_succ hj y ⟨hy1, h⟩) hyj.symm
        obtain ⟨ha, hb⟩ := b.noncrossing j y hjy hyf
        exact ⟨hp.trans (hij.trans ha), hb⟩
    · exact (hnot_bad ⟨hq, hp⟩).elim
    · exact ((hxy.trans hyf).not_gt (b.noncrossing i j hij hp).2).elim
  · by_cases hxq : x = b.σ j
    · subst x
      simp only [straightenFun, ite_eq_right hxp, ↓reduceIte] at hyf ⊢
      rw [ite_eq_right hyf.ne, ite_eq_right hxy.ne.symm]
      have hby_ne_i : b.σ y ≠ i := fun h => hyf.ne (by rw [← h, b.invol])
      have hby_ne_j : b.σ y ≠ j := fun h => hxy.ne.symm (by rw [← h, b.invol])
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · obtain ⟨ha, hb⟩ := b.noncrossing (b.σ j) y hxy
          (by rw [b.invol]; exact hyf.trans (hp.trans hij))
        rw [b.invol] at hb
        refine ⟨ha, lt_of_le_of_ne (le_of_not_gt fun hgt => ?_)
          (fun h => hyi (by rw [← b.invol y, h, b.invol]))⟩
        have hlt_i : b.σ y < i := lt_of_le_of_ne
          (le_of_not_gt fun h => no_between_of_val_succ hj _ ⟨h, hb⟩) hby_ne_i
        have hh := (b.noncrossing (b.σ i) (b.σ y) hgt (by rw [b.invol]; exact hlt_i)).1
        rw [b.invol] at hh
        exact hyf.not_gt hh
      · exact ((hxy.trans hyf).not_gt (hp.trans (hij.trans hq))).elim
      · exact (hnot_bad ⟨hq, hp⟩).elim
      · obtain ⟨ha, hb⟩ := b.noncrossing i y (hij.trans (hq.trans hxy)) hyf
        refine ⟨lt_of_le_of_ne (le_of_not_gt fun hlt => ?_)
          (fun h => hyj (by rw [← b.invol y, ← h, b.invol])), hb⟩
        have hjby : j < b.σ y := lt_of_le_of_ne
          (le_of_not_gt fun h => no_between_of_val_succ hj _ ⟨ha, h⟩) hby_ne_j.symm
        have hh := (b.noncrossing j (b.σ y) hjby hlt).2
        rw [b.invol] at hh
        exact hxy.not_gt hh
    · simp only [straightenFun, ite_eq_right hxp, ite_eq_right hxq] at hyf ⊢
      have hbx2 : b.σ x ≠ j := fun h => hxq (by rw [← h, b.invol])
      by_cases hyp : y = b.σ i
      · subst y
        rw [ite_eq_left rfl]
        exact (straightenFun_side_pq b hj rfl hxi hbx2).1 ⟨hxy, hyf⟩
      · by_cases hyq : y = b.σ j
        · subst y
          rw [ite_eq_right hyp, ite_eq_left rfl]
          exact (straightenFun_side_pq b hj rfl hxi hbx2).2 ⟨hxy, hyf⟩
        · rw [ite_eq_right hyp, ite_eq_right hyq]
          exact b.noncrossing x y hxy hyf

private def straightenKink {n : ℕ} (b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcap : b.σ i ≠ j) : Matching n :=
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hpq : b.σ i ≠ b.σ j := fun h => hij.ne (b.σ.injective h)
  have hpi : b.σ i ≠ i := b.noFix i
  have hqi : b.σ j ≠ i := fun h => hcap (by rw [← h, b.invol])
  have hqj : b.σ j ≠ j := b.noFix j
  matchingOfConjugate hi hj (straightenFun b i j)
    (fun x hxi hxj => by
      unfold straightenFun
      split_ifs with h1 h2
      · exact ⟨hqi, hqj⟩
      · exact ⟨hpi, hcap⟩
      · exact ⟨fun h => h1 (by rw [← h, b.invol]), fun h => h2 (by rw [← h, b.invol])⟩)
    (fun x hxi hxj => by
      unfold straightenFun
      by_cases h1 : x = b.σ i
      · subst x; simp [hpq.symm]
      by_cases h2 : x = b.σ j
      · subst x; simp
      have h3 : b.σ x ≠ b.σ i := fun h => hxi (b.σ.injective h)
      have h4 : b.σ x ≠ b.σ j := fun h => hxj (b.σ.injective h)
      simp [h1, h2, h3, h4, b.invol])
    (fun x _ _ => by
      unfold straightenFun
      split_ifs with h1 h2
      · exact h1 ▸ hpq.symm
      · exact h2 ▸ hpq
      · exact b.noFix x)
    (fun x y hxi hxj hyi hyj hxy hyf =>
      straightenFun_noncrossing b hj hcap hxi hxj hyi hyj hxy hyf)

private theorem skipPair_straightenKink {n : ℕ} (b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcap : b.σ i ≠ j) (k : Fin (2 * n)) :
    skipPair i hi ((straightenKink b hi hj hcap).σ k) = straightenFun b i j (skipPair i hi k) := by
  unfold straightenKink
  exact skipPair_matchingOfConjugate hi hj (straightenFun b i j) _ _ _ _ k

private def eraseWeight {n : ℕ} {a : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcup : a.σ i = j) : Weight n := by
  classical
  let s : Finset (Fin (2 * n)) := Finset.univ.filter fun k => skipPair i hi k ∈ w.val
  have hji : j ∈ w.val ↔ i ∉ w.val := by simpa only [hcup] using member_mate_iff a ha i
  have hmap : s.map (skipPair i hi).toEmbedding = (w.val.erase i).erase j := by
    ext x
    simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Finset.mem_erase]
    constructor
    · rintro ⟨k, hkw, rfl⟩
      exact ⟨skipPair_ne_right hi hj k, skipPair_ne_left hi k, hkw⟩
    · rintro ⟨hxj, hxi, hxw⟩
      exact ⟨unskipPair hj x hxi hxj, by rwa [skipPair_unskipPair], skipPair_unskipPair hi hj _ _ _⟩
  have hcard : s.card = n := by
    have hm := congrArg Finset.card hmap
    rw [Finset.card_map] at hm
    by_cases hiw : i ∈ w.val
    · have hjw : j ∉ w.val := hji.not.2 (not_not_intro hiw)
      rw [Finset.erase_eq_of_notMem (by simp [hjw]), Finset.card_erase_of_mem hiw, w.property] at hm
      omega
    · have hjw : j ∈ w.val := hji.2 hiw
      rw [Finset.erase_eq_of_notMem hiw, Finset.card_erase_of_mem hjw, w.property] at hm
      omega
  exact ⟨s, hcard⟩

private theorem mem_eraseWeight {n : ℕ} {a : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcup : a.σ i = j)
    (k : Fin (2 * n)) :
    k ∈ (eraseWeight ha hi hj hcup).val ↔ skipPair i hi k ∈ w.val := by
  classical
  simp [eraseWeight]

private theorem oriented_eraseCup {n : ℕ} {a : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcup : a.σ i = j)
    {b : Matching (n + 1)} (hb : (CupDiagram.ofMatching b).Oriented w) (hbcup : b.σ i = j) :
    (CupDiagram.ofMatching (eraseCup b hi hj hbcup)).Oriented (eraseWeight ha hi hj hcup) := by
  refine ⟨fun k _ => ?_, fun k _ h => ((eraseCup b hi hj hbcup).noFix k h).elim⟩
  change k ∈ (eraseWeight ha hi hj hcup).val ↔
    (eraseCup b hi hj hbcup).σ k ∉ (eraseWeight ha hi hj hcup).val
  rw [mem_eraseWeight, mem_eraseWeight, skipPair_eraseCup]
  have h := member_mate_iff b hb (skipPair i hi k)
  tauto

private theorem oriented_straightenKink {n : ℕ} {a b : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w) (hb : (CupDiagram.ofMatching b).Oriented w)
    {i j : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hcap : b.σ i ≠ j) :
    (CupDiagram.ofMatching (straightenKink b hi hj hcap)).Oriented (eraseWeight ha hi hj hcup) := by
  refine ⟨fun k _ => ?_, fun k _ h => ((straightenKink b hi hj hcap).noFix k h).elim⟩
  change k ∈ (eraseWeight ha hi hj hcup).val ↔
    (straightenKink b hi hj hcap).σ k ∉ (eraseWeight ha hi hj hcup).val
  rw [mem_eraseWeight, mem_eraseWeight, skipPair_straightenKink]
  unfold straightenFun
  have hji : j ∈ w.val ↔ i ∉ w.val := by simpa only [hcup] using member_mate_iff a ha i
  have hpi := member_mate_iff b hb i
  have hqj := member_mate_iff b hb j
  split_ifs with h1 h2
  · rw [h1]; tauto
  · rw [h2]; tauto
  · have h := member_mate_iff b hb (skipPair i hi k); tauto

end KinkReduction

/-! ### Degree change under cup removal and kink straightening -/

section DegreeStep

private theorem arcDegree_symm {m : ℕ} (w : Weight m) (u v : Fin (2 * m)) :
    arcDegree w u v = arcDegree w v u := by
  simp only [arcDegree_eq, min_comm]

private theorem two_mul_degree_eq_sum_arcDegree {m : ℕ} (M : Matching m) (w : Weight m) :
    2 * (CupDiagram.ofMatching M).degree w = ∑ u : Fin (2 * m), arcDegree w u (M.σ u) := by
  classical
  let L := Finset.univ.filter fun u : Fin (2 * m) => u < M.σ u
  let R := Finset.univ.filter fun u : Fin (2 * m) => ¬ u < M.σ u
  have hsplit : ∑ u : Fin (2 * m), arcDegree w u (M.σ u) =
      (∑ u ∈ L, arcDegree w u (M.σ u)) + ∑ u ∈ R, arcDegree w u (M.σ u) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u < M.σ u) _).symm
  have hL : ∑ u ∈ L, arcDegree w u (M.σ u) = (CupDiagram.ofMatching M).degree w := by
    unfold CupDiagram.degree CupDiagram.ofMatching
    rw [Finset.card_filter]
    have hcongr : ∑ u ∈ L, arcDegree w u (M.σ u) =
        ∑ u ∈ L, if u ∉ w.val then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hlt : u < M.σ u := (Finset.mem_filter.1 hu).2
      simp only [arcDegree_eq, min_eq_left hlt.le]
      by_cases h : u ∈ w.val <;> simp [h]
    rw [hcongr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hlt : u < M.σ u <;> by_cases hw : u ∈ w.val <;> simp [hlt, hw]
  have hLR : ∑ u ∈ R, arcDegree w u (M.σ u) = ∑ u ∈ L, arcDegree w u (M.σ u) := by
    refine Finset.sum_bij (fun u _ => M.σ u) ?_ ?_ ?_ ?_
    · intro u hu
      have hnot : ¬ u < M.σ u := (Finset.mem_filter.1 hu).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [M.invol]
      exact lt_of_le_of_ne (le_of_not_gt hnot) (M.noFix u)
    · intro u _ v _ h; exact M.σ.injective h
    · intro v hv
      have hlt : v < M.σ v := (Finset.mem_filter.1 hv).2
      refine ⟨M.σ v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, M.invol v⟩
      simpa only [M.invol] using not_lt_of_ge hlt.le
    · intro u _
      rw [M.invol, arcDegree_symm]
  omega

private theorem arcDegree_skipPair {n : ℕ} {a : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (hcup : a.σ i = j)
    (u v : Fin (2 * n)) :
    arcDegree (eraseWeight ha hi hj hcup) u v =
      arcDegree w (skipPair i hi u) (skipPair i hi v) := by
  simp only [arcDegree_eq, ← (skipPair i hi).monotone.map_min, mem_eraseWeight]

private theorem sum_compl_pair {n : ℕ} {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1) (f : Fin (2 * (n + 1)) → ℕ) :
    ∑ x : Fin (2 * (n + 1)), f x = f i + f j + ∑ k : Fin (2 * n), f (skipPair i hi k) := by
  classical
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have h1 : (Finset.univ : Finset (Fin (2 * (n + 1)))) =
      insert i (insert j (Finset.univ.map (skipPair i hi).toEmbedding)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and,
      RelEmbedding.coe_toEmbedding, true_iff]
    by_cases hxi : x = i
    · exact Or.inl hxi
    by_cases hxj : x = j
    · exact Or.inr (Or.inl hxj)
    exact Or.inr (Or.inr ⟨unskipPair hj x hxi hxj, skipPair_unskipPair hi hj x hxi hxj⟩)
  have hjnot : j ∉ Finset.univ.map (skipPair i hi).toEmbedding := by
    rintro h
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 h
    exact skipPair_ne_right hi hj k hk
  have hinot : i ∉ insert j (Finset.univ.map (skipPair i hi).toEmbedding) := by
    intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hij rfl
    · obtain ⟨k, _, hk⟩ := Finset.mem_map.1 h
      exact skipPair_ne_left hi k hk
  rw [h1, Finset.sum_insert hinot, Finset.sum_insert hjnot, Finset.sum_map, add_assoc]
  rfl

private theorem degree_eraseCup_eq {n : ℕ} {a b : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w)
    {i j : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hbcup : b.σ i = j) :
    (CupDiagram.ofMatching b).degree w =
      (CupDiagram.ofMatching (eraseCup b hi hj hbcup)).degree (eraseWeight ha hi hj hcup) +
        arcDegree w i j := by
  have h1 := two_mul_degree_eq_sum_arcDegree b w
  have h2 := two_mul_degree_eq_sum_arcDegree (eraseCup b hi hj hbcup) (eraseWeight ha hi hj hcup)
  rw [sum_compl_pair hi hj] at h1
  have hbj : b.σ j = i := by rw [← hbcup, b.invol]
  have hsum : ∑ k : Fin (2 * n), arcDegree w (skipPair i hi k) (b.σ (skipPair i hi k)) =
      ∑ k : Fin (2 * n),
        arcDegree (eraseWeight ha hi hj hcup) k ((eraseCup b hi hj hbcup).σ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [arcDegree_skipPair, skipPair_eraseCup]
  rw [hbcup, hbj, arcDegree_symm w j i, hsum] at h1
  omega

private theorem degree_straightenKink_eq {n : ℕ} {a b : Matching (n + 1)} {w : Weight (n + 1)}
    (ha : (CupDiagram.ofMatching a).Oriented w) (hb : (CupDiagram.ofMatching b).Oriented w)
    {i j : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hcap : b.σ i ≠ j) :
    (CupDiagram.ofMatching a).degree w + (CupDiagram.ofMatching b).degree w =
      (CupDiagram.ofMatching (eraseCup a hi hj hcup)).degree (eraseWeight ha hi hj hcup) +
        (CupDiagram.ofMatching (straightenKink b hi hj hcap)).degree
          (eraseWeight ha hi hj hcup) + 1 := by
  classical
  have hij : i < j := by rw [Fin.lt_def]; omega
  have ha_deg := degree_eraseCup_eq ha hi hj hcup hcup
  have h1 := two_mul_degree_eq_sum_arcDegree b w
  have h2 := two_mul_degree_eq_sum_arcDegree (straightenKink b hi hj hcap)
    (eraseWeight ha hi hj hcup)
  rw [sum_compl_pair hi hj] at h1
  let p' := unskipPair hj (b.σ i) (b.noFix i) hcap
  let q' := unskipPair hj (b.σ j) (fun h => hcap (by rw [← h, b.invol])) (b.noFix j)
  have hp' : skipPair i hi p' = b.σ i := skipPair_unskipPair hi hj _ _ _
  have hq' : skipPair i hi q' = b.σ j := skipPair_unskipPair hi hj _ _ _
  have hpq' : p' ≠ q' := fun h => hij.ne (b.σ.injective (hp'.symm.trans ((congrArg _ h).trans hq')))
  have hdiff : ∑ k : Fin (2 * n), arcDegree w (skipPair i hi k) (b.σ (skipPair i hi k)) +
      2 * arcDegree w (b.σ i) (b.σ j) =
      ∑ k : Fin (2 * n),
        arcDegree (eraseWeight ha hi hj hcup) k ((straightenKink b hi hj hcap).σ k) +
          (arcDegree w i (b.σ i) + arcDegree w j (b.σ j)) := by
    have hsplit (f : Fin (2 * n) → ℕ) :
        ∑ k : Fin (2 * n), f k =
          f p' + f q' + ∑ k ∈ (Finset.univ.erase p').erase q', f k := by
      have hqmem : q' ∈ Finset.univ.erase p' := Finset.mem_erase.2 ⟨hpq'.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p'),
        ← Finset.add_sum_erase _ _ hqmem, add_assoc]
    rw [hsplit (fun k => arcDegree w (skipPair i hi k) (b.σ (skipPair i hi k))),
      hsplit (fun k => arcDegree (eraseWeight ha hi hj hcup) k
        ((straightenKink b hi hj hcap).σ k))]
    have hrest :
        ∑ k ∈ (Finset.univ.erase p').erase q',
          arcDegree w (skipPair i hi k) (b.σ (skipPair i hi k)) =
        ∑ k ∈ (Finset.univ.erase p').erase q',
          arcDegree (eraseWeight ha hi hj hcup) k ((straightenKink b hi hj hcap).σ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_erase] at hk
      have hkp : skipPair i hi k ≠ b.σ i :=
        fun h => hk.2.1 ((skipPair i hi).injective (h.trans hp'.symm))
      have hkq : skipPair i hi k ≠ b.σ j :=
        fun h => hk.1 ((skipPair i hi).injective (h.trans hq'.symm))
      rw [arcDegree_skipPair, skipPair_straightenKink, straightenFun, ite_eq_right hkp,
        ite_eq_right hkq]
    have hp1 : arcDegree w (skipPair i hi p') (b.σ (skipPair i hi p')) = arcDegree w i (b.σ i) := by
      rw [hp', b.invol, arcDegree_symm]
    have hq1 : arcDegree w (skipPair i hi q') (b.σ (skipPair i hi q')) = arcDegree w j (b.σ j) := by
      rw [hq', b.invol, arcDegree_symm]
    have hp2 : arcDegree (eraseWeight ha hi hj hcup) p' ((straightenKink b hi hj hcap).σ p') =
        arcDegree w (b.σ i) (b.σ j) := by
      rw [arcDegree_skipPair, skipPair_straightenKink, hp', straightenFun, ite_eq_left rfl]
    have hq2 : arcDegree (eraseWeight ha hi hj hcup) q' ((straightenKink b hi hj hcap).σ q') =
        arcDegree w (b.σ i) (b.σ j) := by
      have hpq : b.σ j ≠ b.σ i := fun h => hij.ne (b.σ.injective h.symm)
      rw [arcDegree_skipPair, skipPair_straightenKink, hq', straightenFun, ite_eq_right hpq,
        ite_eq_left rfl, arcDegree_symm]
    rw [hrest, hp1, hq1, hp2, hq2]
    omega
  have hkink := kink_arcDegree a b w ha hb hij hcup hcap
    (no_between_of_val_succ hj _) (no_between_of_val_succ hj _)
  omega

end DegreeStep

/-! ### Circle bijections and clockwise-circle counts -/

section CircleStep

private theorem pairOrbit_map_eq {α β : Type*} (f g : Perm α) (h : α → β)
    (hf : ∀ x, h (f x) = h x) (hg : ∀ x, h (g x) = h x)
    {x y : α} (he : pairOrbit f g x = pairOrbit f g y) : h x = h y := by
  obtain ⟨π, hπ, rfl⟩ := (pairOrbit_eq_iff f g).1 he
  have key : ∀ π ∈ Subgroup.closure {f, g}, ∀ z, h (π z) = h z := by
    intro π hπ
    induction hπ using Subgroup.closure_induction with
    | mem π hmem =>
      intro z
      rcases Set.mem_insert_iff.1 hmem with rfl | hmem
      · exact hf z
      · obtain rfl := Set.mem_singleton_iff.1 hmem
        exact hg z
    | one => intro _; rfl
    | mul π₁ π₂ _ _ p₁ p₂ => intro z; exact (p₁ (π₂ z)).trans (p₂ z)
    | inv π _ p => intro z; simpa using (p (π⁻¹ z)).symm
  exact key π hπ y

private def circleEquivOfCup {n : ℕ} (a b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hbcup : b.σ i = j) :
    Circle (eraseCup a hi hj hcup) (eraseCup b hi hj hbcup) ⊕ Unit ≃ Circle a b := by
  let a' := eraseCup a hi hj hcup
  let b' := eraseCup b hi hj hbcup
  have haj : a.σ j = i := by rw [← hcup, a.invol]
  have hbj : b.σ j = i := by rw [← hbcup, b.invol]
  have hji : j ≠ i := fun h => by have := congrArg Fin.val h; omega
  let toF : Circle a' b' ⊕ Unit → Circle a b := Sum.elim
    (Quotient.lift (fun k => circle a b (skipPair i hi k)) fun _ _ h =>
      pairOrbit_map_eq a'.σ b'.σ (fun k => circle a b (skipPair i hi k))
        (fun k => by rw [skipPair_eraseCup, circle_left])
        (fun k => by rw [skipPair_eraseCup, circle_right]) (Quotient.sound h))
    (fun _ => circle a b i)
  let proj : Fin (2 * (n + 1)) → Circle a' b' ⊕ Unit := fun x =>
    if hxi : x = i then Sum.inr ()
    else if hxj : x = j then Sum.inr ()
    else Sum.inl (circle a' b' (unskipPair hj x hxi hxj))
  have hproj_a (x : Fin (2 * (n + 1))) : proj (a.σ x) = proj x := by
    by_cases hxi : x = i
    · subst x; simp [proj, hcup, hji]
    by_cases hxj : x = j
    · subst x; simp [proj, haj]
    have h1 : a.σ x ≠ i := fun h => hxj (a.σ.injective (h.trans haj.symm))
    have h2 : a.σ x ≠ j := fun h => hxi (a.σ.injective (h.trans hcup.symm))
    simp only [proj, dite_eq_right hxi, dite_eq_right hxj, dite_eq_right h1, dite_eq_right h2]
    congr 1
    have hu : unskipPair hj (a.σ x) h1 h2 = a'.σ (unskipPair hj x hxi hxj) :=
      (skipPair i hi).injective (by
        rw [skipPair_unskipPair, skipPair_eraseCup, skipPair_unskipPair])
    rw [hu, circle_left]
  have hproj_b (x : Fin (2 * (n + 1))) : proj (b.σ x) = proj x := by
    by_cases hxi : x = i
    · subst x; simp [proj, hbcup, hji]
    by_cases hxj : x = j
    · subst x; simp [proj, hbj]
    have h1 : b.σ x ≠ i := fun h => hxj (b.σ.injective (h.trans hbj.symm))
    have h2 : b.σ x ≠ j := fun h => hxi (b.σ.injective (h.trans hbcup.symm))
    simp only [proj, dite_eq_right hxi, dite_eq_right hxj, dite_eq_right h1, dite_eq_right h2]
    congr 1
    have hu : unskipPair hj (b.σ x) h1 h2 = b'.σ (unskipPair hj x hxi hxj) :=
      (skipPair i hi).injective (by
        rw [skipPair_unskipPair, skipPair_eraseCup, skipPair_unskipPair])
    rw [hu, circle_right]
  let invF : Circle a b → Circle a' b' ⊕ Unit :=
    Quotient.lift proj fun _ _ h => pairOrbit_map_eq a.σ b.σ proj hproj_a hproj_b (Quotient.sound h)
  refine ⟨toF, invF, ?_, ?_⟩
  · rintro (c' | ⟨⟩)
    · induction c' using Quotient.inductionOn with | _ k
      have h1 : toF (Sum.inl (circle a' b' k)) = circle a b (skipPair i hi k) := by
        rw [circle_eq_pairOrbit]; rfl
      have h2 : invF (circle a b (skipPair i hi k)) = proj (skipPair i hi k) := by
        rw [circle_eq_pairOrbit]; rfl
      have h3 : (Quotient.mk _ k : Circle a' b') = circle a' b' k :=
        (circle_eq_pairOrbit a' b' k).symm
      rw [h3, h1, h2]
      simp only [proj, dite_eq_right (skipPair_ne_left hi k),
        dite_eq_right (skipPair_ne_right hi hj k), unskipPair_skipPair]
    · have h1 : toF (Sum.inr ()) = circle a b i := rfl
      have h2 : invF (circle a b i) = proj i := by rw [circle_eq_pairOrbit]; rfl
      change invF (toF (Sum.inr ())) = Sum.inr ()
      rw [h1, h2]
      simp [proj]
  · intro c
    induction c using Quotient.inductionOn with | _ x
    have h0 : (Quotient.mk _ x : Circle a b) = circle a b x :=
      (circle_eq_pairOrbit a b x).symm
    have h1 : invF (circle a b x) = proj x := by rw [circle_eq_pairOrbit]; rfl
    rw [h0, h1]
    by_cases hxi : x = i
    · subst x; simp [proj, toF]
    by_cases hxj : x = j
    · subst x
      simp only [proj, dite_eq_right hxi, ↓reduceDIte, toF]
      exact (hcup ▸ circle_left a b i).symm
    simp only [proj, dite_eq_right hxi, dite_eq_right hxj, toF, Sum.elim_inl]
    rw [circle_eq_pairOrbit]
    change circle a b (skipPair i hi (unskipPair hj x hxi hxj)) = circle a b x
    rw [skipPair_unskipPair]

private theorem circleEquivOfCup_inl {n : ℕ} (a b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hbcup : b.σ i = j) (k : Fin (2 * n)) :
    circleEquivOfCup a b hi hj hcup hbcup
      (Sum.inl (circle (eraseCup a hi hj hcup) (eraseCup b hi hj hbcup) k)) =
      circle a b (skipPair i hi k) := by
  rw [circle_eq_pairOrbit]
  rfl

private theorem circleEquivOfCup_inr {n : ℕ} (a b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hbcup : b.σ i = j) :
    circleEquivOfCup a b hi hj hcup hbcup (Sum.inr ()) = circle a b i := rfl

private def circleEquivOfKink {n : ℕ} (a b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hcap : b.σ i ≠ j) :
    Circle (eraseCup a hi hj hcup) (straightenKink b hi hj hcap) ≃ Circle a b := by
  let a' := eraseCup a hi hj hcup
  let b' := straightenKink b hi hj hcap
  have haj : a.σ j = i := by rw [← hcup, a.invol]
  have hji : j ≠ i := fun h => by have := congrArg Fin.val h; omega
  let p' := unskipPair hj (b.σ i) (b.noFix i) hcap
  let q' := unskipPair hj (b.σ j) (fun h => hcap (by rw [← h, b.invol])) (b.noFix j)
  have hp' : skipPair i hi p' = b.σ i := skipPair_unskipPair hi hj _ _ _
  have hq' : skipPair i hi q' = b.σ j := skipPair_unskipPair hi hj _ _ _
  have hbp' : b'.σ p' = q' := (skipPair i hi).injective <| by
    rw [skipPair_straightenKink, hp', hq', straightenFun, ite_eq_left rfl]
  let toF : Circle a' b' → Circle a b :=
    Quotient.lift (fun k => circle a b (skipPair i hi k)) fun _ _ h =>
      pairOrbit_map_eq a'.σ b'.σ (fun k => circle a b (skipPair i hi k))
        (fun k => by rw [skipPair_eraseCup, circle_left])
        (fun k => by
          rw [skipPair_straightenKink]
          unfold straightenFun
          split_ifs with h1 h2
          · rw [h1, circle_right, ← hcup, circle_left, circle_right]
          · rw [h2, circle_right, circle_right, ← hcup, circle_left]
          · exact circle_right a b _)
        (Quotient.sound h)
  let proj : Fin (2 * (n + 1)) → Circle a' b' := fun x =>
    if hxi : x = i then circle a' b' p'
    else if hxj : x = j then circle a' b' p'
    else circle a' b' (unskipPair hj x hxi hxj)
  have hproj_a (x : Fin (2 * (n + 1))) : proj (a.σ x) = proj x := by
    by_cases hxi : x = i
    · subst x; simp [proj, hcup, hji]
    by_cases hxj : x = j
    · subst x; simp [proj, haj]
    have h1 : a.σ x ≠ i := fun h => hxj (a.σ.injective (h.trans haj.symm))
    have h2 : a.σ x ≠ j := fun h => hxi (a.σ.injective (h.trans hcup.symm))
    simp only [proj, dite_eq_right hxi, dite_eq_right hxj, dite_eq_right h1, dite_eq_right h2]
    have hu : unskipPair hj (a.σ x) h1 h2 = a'.σ (unskipPair hj x hxi hxj) :=
      (skipPair i hi).injective (by
        rw [skipPair_unskipPair, skipPair_eraseCup, skipPair_unskipPair])
    rw [hu, circle_left]
  have hproj_b (x : Fin (2 * (n + 1))) : proj (b.σ x) = proj x := by
    by_cases hxi : x = i
    · subst x
      simp only [proj, dite_eq_left rfl, dite_eq_right (b.noFix i), dite_eq_right hcap]
      rfl
    by_cases hxj : x = j
    · subst x
      have hqi : b.σ j ≠ i := fun h => hcap (by rw [← h, b.invol])
      simp only [proj, dite_eq_right hxi, dite_eq_right hqi, dite_eq_right (b.noFix j), ↓reduceDIte]
      change circle a' b' q' = circle a' b' p'
      rw [← hbp', circle_right]
    by_cases hxp : x = b.σ i
    · subst x
      simp only [proj, b.invol, dite_eq_left rfl, dite_eq_right (b.noFix i), dite_eq_right hcap]
      rfl
    by_cases hxq : x = b.σ j
    · subst x
      simp only [proj, b.invol, dite_eq_right hji, dite_eq_right hxi, dite_eq_right hxj,
        ↓reduceDIte]
      change circle a' b' p' = circle a' b' q'
      rw [← hbp', circle_right]
    have h1 : b.σ x ≠ i := fun h => hxp (by rw [← h, b.invol])
    have h2 : b.σ x ≠ j := fun h => hxq (by rw [← h, b.invol])
    simp only [proj, dite_eq_right hxi, dite_eq_right hxj, dite_eq_right h1, dite_eq_right h2]
    have hu : unskipPair hj (b.σ x) h1 h2 = b'.σ (unskipPair hj x hxi hxj) :=
      (skipPair i hi).injective (by
        rw [skipPair_unskipPair, skipPair_straightenKink, skipPair_unskipPair,
          straightenFun, ite_eq_right hxp, ite_eq_right hxq])
    rw [hu, circle_right]
  let invF : Circle a b → Circle a' b' :=
    Quotient.lift proj fun _ _ h => pairOrbit_map_eq a.σ b.σ proj hproj_a hproj_b (Quotient.sound h)
  refine ⟨toF, invF, ?_, ?_⟩
  · intro c'
    induction c' using Quotient.inductionOn with | _ k
    have h0 : (Quotient.mk _ k : Circle a' b') = circle a' b' k :=
      (circle_eq_pairOrbit a' b' k).symm
    have h1 : toF (circle a' b' k) = circle a b (skipPair i hi k) := by
      rw [circle_eq_pairOrbit]; rfl
    have h2 : invF (circle a b (skipPair i hi k)) = proj (skipPair i hi k) := by
      rw [circle_eq_pairOrbit]; rfl
    rw [h0, h1, h2]
    simp only [proj, dite_eq_right (skipPair_ne_left hi k),
      dite_eq_right (skipPair_ne_right hi hj k), unskipPair_skipPair]
  · intro c
    induction c using Quotient.inductionOn with | _ x
    have h0 : (Quotient.mk _ x : Circle a b) = circle a b x :=
      (circle_eq_pairOrbit a b x).symm
    have h1 : invF (circle a b x) = proj x := by rw [circle_eq_pairOrbit]; rfl
    rw [h0, h1]
    by_cases hxi : x = i
    · subst x
      simp only [proj, dite_eq_left rfl]
      rw [circle_eq_pairOrbit]
      change circle a b (skipPair i hi p') = circle a b i
      rw [hp', circle_right]
    by_cases hxj : x = j
    · subst x
      simp only [proj, dite_eq_right hxi, ↓reduceDIte]
      rw [circle_eq_pairOrbit]
      change circle a b (skipPair i hi p') = circle a b j
      rw [hp', circle_right, ← hcup, circle_left]
    simp only [proj, dite_eq_right hxi, dite_eq_right hxj]
    rw [circle_eq_pairOrbit]
    change circle a b (skipPair i hi (unskipPair hj x hxi hxj)) = circle a b x
    rw [skipPair_unskipPair]

private theorem circleEquivOfKink_apply {n : ℕ} (a b : Matching (n + 1)) {i j : Fin (2 * (n + 1))}
    (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hcap : b.σ i ≠ j) (k : Fin (2 * n)) :
    circleEquivOfKink a b hi hj hcup hcap
      (circle (eraseCup a hi hj hcup) (straightenKink b hi hj hcap) k) =
      circle a b (skipPair i hi k) := by
  rw [circle_eq_pairOrbit]
  rfl

private theorem clockwise_card_of_cup {n : ℕ} (a b : Matching (n + 1))
    (x : HomDiagram (.ofMatching a) (.ofMatching b))
    {i j : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hbcup : b.σ i = j) :
    let a' := eraseCup a hi hj hcup
    let b' := eraseCup b hi hj hbcup
    let x' : HomDiagram (.ofMatching a') (.ofMatching b') :=
      ⟨eraseWeight x.property.1 hi hj hcup,
        oriented_eraseCup x.property.1 hi hj hcup x.property.1 hcup,
        oriented_eraseCup x.property.1 hi hj hcup x.property.2 hbcup⟩
    (clockwiseCircles x).card = (clockwiseCircles x').card + arcDegree x.val i j := by
  classical
  intro a' b' x'
  let e := circleEquivOfCup a b hi hj hcup hbcup
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hlm_inl (c' : Circle a' b') :
      leftmost a b (e (Sum.inl c')) = skipPair i hi (leftmost a' b' c') := by
    have hmem : circle a b (skipPair i hi (leftmost a' b' c')) = e (Sum.inl c') := by
      rw [← circleEquivOfCup_inl a b hi hj hcup hbcup, circle_leftmost]
    apply le_antisymm
    · rw [← hmem]; exact leftmost_le a b _
    · let l := leftmost a b (e (Sum.inl c'))
      have hcl : circle a b l = e (Sum.inl c') := circle_leftmost a b (e (Sum.inl c'))
      have hl_ne_i : l ≠ i := fun h => by
        have h1 : e (Sum.inl c') = e (Sum.inr ()) := by
          rw [← hcl, h, circleEquivOfCup_inr]
        cases e.injective h1
      have hl_ne_j : l ≠ j := fun h => by
        have h1 : e (Sum.inl c') = e (Sum.inr ()) := by
          rw [← hcl, h, circleEquivOfCup_inr, ← hcup, circle_left]
        cases e.injective h1
      let k := unskipPair hj l hl_ne_i hl_ne_j
      have hk : skipPair i hi k = l := skipPair_unskipPair hi hj l hl_ne_i hl_ne_j
      have hck : circle a' b' k = c' := Sum.inl.inj <| e.injective <| by
        rw [circleEquivOfCup_inl, hk, hcl]
      have hle : leftmost a' b' c' ≤ k := by rw [← hck]; exact leftmost_le a' b' k
      simpa only [hk] using (skipPair i hi).monotone hle
  have hlm_inr : leftmost a b (e (Sum.inr ())) = i := by
    apply le_antisymm
    · rw [circleEquivOfCup_inr]; exact leftmost_le a b i
    · let l := leftmost a b (e (Sum.inr ()))
      have hl : circle a b l = circle a b i :=
        (circle_leftmost a b (e (Sum.inr ()))).trans (circleEquivOfCup_inr a b hi hj hcup hbcup)
      by_cases hli : l = i
      · exact hli.ge
      by_cases hlj : l = j
      · change i ≤ l; rw [hlj]; exact hij.le
      exfalso
      let k := unskipPair hj l hli hlj
      have h1 : e (Sum.inl (circle a' b' k)) = e (Sum.inr ()) := by
        rw [circleEquivOfCup_inl, circleEquivOfCup_inr, skipPair_unskipPair, hl]
      cases e.injective h1
  have hiff_inl (c' : Circle a' b') :
      e (Sum.inl c') ∈ clockwiseCircles x ↔ c' ∈ clockwiseCircles x' := by
    rw [mem_clockwiseCircles, mem_clockwiseCircles, hlm_inl]
    exact not_congr (mem_eraseWeight x.property.1 hi hj hcup _).symm
  have hiff_inr : e (Sum.inr ()) ∈ clockwiseCircles x ↔ i ∉ x.val.val := by
    rw [mem_clockwiseCircles, hlm_inr]
  let S' : Finset (Circle a' b' ⊕ Unit) :=
    (clockwiseCircles x').map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (if i ∉ x.val.val then {Sum.inr ()} else ∅)
  have hmap : S'.map e.toEmbedding = clockwiseCircles x := by
    ext c
    obtain ⟨s, rfl⟩ := e.surjective c
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq, exists_eq_right, S',
      Finset.mem_union]
    rcases s with c' | ⟨⟩
    · simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, hiff_inl]
      split_ifs <;> simp
    · simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or,
        hiff_inr]
      split_ifs with h <;> simp [h]
  have hdisj : Disjoint ((clockwiseCircles x').map ⟨Sum.inl, Sum.inl_injective⟩)
      (if i ∉ x.val.val then {Sum.inr ()} else ∅) := by
    split_ifs <;> simp
  have hcard : (clockwiseCircles x).card = S'.card := by
    rw [← hmap, Finset.card_map]
  rw [hcard, Finset.card_union_of_disjoint hdisj, Finset.card_map, arcDegree_eq,
    min_eq_left hij.le]
  by_cases hiw : i ∈ x.val.val <;> simp [hiw]

private theorem clockwise_card_of_kink {n : ℕ} (a b : Matching (n + 1))
    (x : HomDiagram (.ofMatching a) (.ofMatching b))
    {i j : Fin (2 * (n + 1))} (hi : i.val + 1 < 2 * (n + 1)) (hj : j.val = i.val + 1)
    (hcup : a.σ i = j) (hcap : b.σ i ≠ j) :
    let a' := eraseCup a hi hj hcup
    let b' := straightenKink b hi hj hcap
    let x' : HomDiagram (.ofMatching a') (.ofMatching b') :=
      ⟨eraseWeight x.property.1 hi hj hcup,
        oriented_eraseCup x.property.1 hi hj hcup x.property.1 hcup,
        oriented_straightenKink x.property.1 x.property.2 hi hj hcup hcap⟩
    (clockwiseCircles x).card = (clockwiseCircles x').card := by
  classical
  intro a' b' x'
  let e := circleEquivOfKink a b hi hj hcup hcap
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hiff (c' : Circle a' b') : e c' ∈ clockwiseCircles x ↔ c' ∈ clockwiseCircles x' := by
    rw [mem_clockwiseCircles, mem_clockwiseCircles]
    apply not_congr
    rw [mem_eraseWeight]
    let l' := leftmost a' b' c'
    let u := skipPair i hi l'
    let l := leftmost a b (e c')
    have hcu : circle a b u = e c' := by
      rw [← circleEquivOfKink_apply a b hi hj hcup hcap, circle_leftmost]
    have hlu : l ≤ u := by dsimp only [l]; rw [← hcu]; exact leftmost_le a b u
    by_cases hli : l = i
    · have hci : circle a b i = e c' :=
        (congrArg (circle a b) hli.symm).trans (circle_leftmost a b (e c'))
      have hcj : circle a b j = e c' := by
        have h1 : circle a b (a.σ i) = circle a b i := circle_left a b i
        rwa [hcup, hci] at h1
      have hiu : i < u := lt_of_le_of_ne (hli ▸ hlu) (skipPair_ne_left hi l').symm
      have hju : j < u := lt_of_le_of_ne
        (le_of_not_gt fun h => no_between_of_val_succ hj u ⟨hiu, h⟩)
        (skipPair_ne_right hi hj l').symm
      have hfilt : Finset.univ.filter (fun z => circle a b z = circle a b u ∧ z < u) = {i, j} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hcu]
        constructor
        · rintro ⟨hcz, hzu⟩
          by_contra hne
          push Not at hne
          let k := unskipPair hj z hne.1 hne.2
          have hk : skipPair i hi k = z := skipPair_unskipPair hi hj z hne.1 hne.2
          have hck : circle a' b' k = c' := e.injective (by
            rw [circleEquivOfKink_apply, hk, hcz])
          have hle' : l' ≤ k := by dsimp only [l']; rw [← hck]; exact leftmost_le a' b' k
          exact hzu.not_ge (hk ▸ (skipPair i hi).monotone hle')
        · rintro (rfl | rfl)
          · exact ⟨hci, hiu⟩
          · exact ⟨hcj, hju⟩
      have heven_card : Even (Finset.univ.filter
          (fun z => circle a b z = circle a b u ∧ z < u)).card := by
        rw [hfilt, Finset.card_pair hij.ne]
        exact even_two
      have heven : Even u.val ↔ Even l.val := by
        simpa only [hcu] using (even_iff_even_leftmost_iff_even_circle_lt a b u).2 heven_card
      have hmem_u : u ∈ x.val.val ↔ Down a b (clockwiseCircles x) u := by
        conv_lhs => rw [← orientCircles_clockwiseCircles x]
        exact mem_orientCircles a b _ u
      have hmem_l : l ∈ x.val.val ↔ Down a b (clockwiseCircles x) l := by
        conv_lhs => rw [← orientCircles_clockwiseCircles x]
        exact mem_orientCircles a b _ l
      change l ∈ x.val.val ↔ u ∈ x.val.val
      rw [hmem_u, hmem_l, down_iff, down_iff, hcu, circle_leftmost]
      tauto
    · have hlj : l ≠ j := fun h => by
        have hlt : i < l := by rw [h]; exact hij
        have hci : circle a b i = e c' := by
          have h1 : circle a b (a.σ i) = circle a b i := circle_left a b i
          rw [hcup, ← h] at h1
          exact h1.symm.trans (circle_leftmost a b (e c'))
        have hle : l ≤ i := by dsimp only [l]; rw [← hci]; exact leftmost_le a b i
        exact hlt.not_ge hle
      let k := unskipPair hj l hli hlj
      have hk : skipPair i hi k = l := skipPair_unskipPair hi hj l hli hlj
      have hck : circle a' b' k = c' := e.injective (by
        rw [circleEquivOfKink_apply, hk]
        exact circle_leftmost a b (e c'))
      have hle' : l' ≤ k := by dsimp only [l']; rw [← hck]; exact leftmost_le a' b' k
      have heq : u = l := le_antisymm (hk ▸ (skipPair i hi).monotone hle') hlu
      change l ∈ x.val.val ↔ u ∈ x.val.val
      rw [heq]
  have hmap : (clockwiseCircles x').map e.toEmbedding = clockwiseCircles x := by
    ext c
    obtain ⟨c', rfl⟩ := e.surjective c
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq, exists_eq_right, hiff]
  rw [← hmap, Finset.card_map]

end CircleStep

/-! ### Global degree equality -/

/-- **Brundan–Stroppel I, Lemma 2.1 (global degree formula):**
For any oriented closed diagram on two noncrossing matchings of `2m` vertices, its clockwise-arc
degree plus the number of circles equals `m + 2 * |clockwiseCircles|`. -/
theorem homDiagram_degree_add_circleCount :
    ∀ {m : ℕ} (a b : Matching m) (x : HomDiagram (.ofMatching a) (.ofMatching b)),
      x.degree + a.circleCount b = m + 2 * (clockwiseCircles x).card
  | 0, a, b, x => by
    classical
    have hdeg : x.degree = 0 := by
      simp [HomDiagram.degree, CupDiagram.degree]
    have hfin : IsEmpty (Fin (2 * 0)) := ⟨fun i => Fin.elim0 i⟩
    have hc_empty : IsEmpty (Circle a b) := Quotient.instIsEmpty
    have hcirc : a.circleCount b = 0 := Nat.card_eq_zero.2 (Or.inl hc_empty)
    have hcw : (clockwiseCircles x).card = 0 := by
      rw [Finset.eq_empty_of_isEmpty (clockwiseCircles x), Finset.card_empty]
    omega
  | n + 1, a, b, x => by
    obtain ⟨i, _, j, _, hij, hcup, _, _, hgap⟩ :=
      exists_adjacent_cupPair a Finset.univ (fun _ _ => Finset.mem_univ _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hj : j.val = i.val + 1 :=
      val_succ_of_adjacent hij (fun k h1 h2 => hgap k (Finset.mem_univ k) h1 h2)
    have hi : i.val + 1 < 2 * (n + 1) := hj ▸ j.isLt
    by_cases hcap : b.σ i = j
    · let a' := eraseCup a hi hj hcup
      let b' := eraseCup b hi hj hcap
      let x' : HomDiagram (.ofMatching a') (.ofMatching b') :=
        ⟨eraseWeight x.property.1 hi hj hcup,
          oriented_eraseCup x.property.1 hi hj hcup x.property.1 hcup,
          oriented_eraseCup x.property.1 hi hj hcup x.property.2 hcap⟩
      have ih := homDiagram_degree_add_circleCount a' b' x'
      have hda := degree_eraseCup_eq x.property.1 hi hj hcup hcup
      have hdb := degree_eraseCup_eq x.property.1 hi hj hcup hcap
      have hdeg : x.degree = x'.degree + 2 * arcDegree x.val i j := by
        dsimp only [HomDiagram.degree, a', b', x']
        omega
      have hcirc : a.circleCount b = a'.circleCount b' + 1 := by
        unfold Matching.circleCount
        rw [← Nat.card_congr (circleEquivOfCup a b hi hj hcup hcap), Nat.card_sum]
        have hunit : Nat.card Unit = 1 := Nat.card_unique
        rw [hunit]
      have hcw := clockwise_card_of_cup a b x hi hj hcup hcap
      change (clockwiseCircles x).card = (clockwiseCircles x').card + arcDegree x.val i j at hcw
      omega
    · let a' := eraseCup a hi hj hcup
      let b' := straightenKink b hi hj hcap
      let x' : HomDiagram (.ofMatching a') (.ofMatching b') :=
        ⟨eraseWeight x.property.1 hi hj hcup,
          oriented_eraseCup x.property.1 hi hj hcup x.property.1 hcup,
          oriented_straightenKink x.property.1 x.property.2 hi hj hcup hcap⟩
      have ih := homDiagram_degree_add_circleCount a' b' x'
      have hdeg : x.degree = x'.degree + 1 :=
        degree_straightenKink_eq x.property.1 x.property.2 hi hj hcup hcap
      have hcirc : a.circleCount b = a'.circleCount b' := by
        unfold Matching.circleCount
        exact (Nat.card_congr (circleEquivOfKink a b hi hj hcup hcap)).symm
      have hcw := clockwise_card_of_kink a b x hi hj hcup hcap
      change (clockwiseCircles x).card = (clockwiseCircles x').card at hcw
      omega

/-- Global degree formula for `orientCircles a b S`. -/
theorem orientCircles_degree_add_circleCount {m : ℕ} (a b : Matching m)
    (S : Finset (Circle a b)) :
    (orientCircles a b S).degree + a.circleCount b = m + 2 * S.card := by
  have h := homDiagram_degree_add_circleCount a b (orientCircles a b S)
  rwa [clockwiseCircles_orientCircles] at h

/-- Integer form of the global degree formula: `deg = m - c(a, b) + 2 |S|`. -/
theorem orientCircles_degree_int {m : ℕ} (a b : Matching m) (S : Finset (Circle a b)) :
    ((orientCircles a b S).degree : ℤ) = (m : ℤ) - (a.circleCount b : ℤ) + 2 * S.card := by
  have h := orientCircles_degree_add_circleCount a b S
  omega

/-- **Global degree equality (`Brundan–Stroppel I, Lemma 2.1`)**:
the combinatorial clockwise-arc degree of `cornerDiagramEquiv r a b S` equals the quantum
degree `Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S` of the corresponding
dotted basis morphism in `Arc₀` (X 3984–3996). -/
theorem cornerDiagramEquiv_degree {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (r a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    ((cornerDiagramEquiv (P := P) (k := k) r a b S).degree : ℤ) =
      Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S := by
  rw [cornerDiagramEquiv_degree_eq, orientCircles_degree_int, Finset.card_map,
    Arc₀.degree, Matching.card_evens a, Matching.circles_toArc]

end ExoticS4.Gl2.BrundanStroppel
