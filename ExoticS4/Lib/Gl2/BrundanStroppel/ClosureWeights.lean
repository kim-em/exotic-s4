module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CanonicalCups

/-!
# Closing the weights of a balanced extended block

Brundan–Stroppel I, §4.1–4.2, adjoins down symbols at the left and up symbols at the
right. The padded weights give closed matchings and form a lower set for the prefix-count
order. This is the closure used to compare multiplication in X 3984–3996.
-/

public section

namespace ExoticS4.Gl2.BrundanStroppel

namespace Weight

variable {m : ℕ}

/-- The original vertices inside the padded block. -/
@[expose] def middleFoot (m : ℕ) : Fin (2 * m) ↪ Fin (2 * (2 * m)) where
  toFun i := ⟨m + i.val, by omega⟩
  inj' := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg (fun x => x.val) h))

private def leftFoot (m : ℕ) : Fin m ↪ Fin (2 * (2 * m)) where
  toFun i := ⟨i.val, by omega⟩
  inj' := fun i j h => Fin.ext (congrArg (fun x => x.val) h)

@[simp] theorem val_middleFoot (i : Fin (2 * m)) : (middleFoot m i).val = m + i.val :=
  rfl

private theorem val_leftFoot (i : Fin m) : (leftFoot m i).val = i.val :=
  rfl

private theorem mem_map_leftFoot (i : Fin (2 * (2 * m))) :
    i ∈ Finset.univ.map (leftFoot m) ↔ i.val < m := by
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 h
    exact j.isLt
  · intro h
    exact Finset.mem_map.2 ⟨(⟨i.val, h⟩ : Fin m), Finset.mem_univ _, Fin.ext rfl⟩

/-- The padded weight with `m` down symbols on the left and `m` up symbols on the right. -/
def pad (w : Weight m) : Weight (2 * m) := by
  let left := Finset.univ.map (leftFoot m)
  let middle := w.val.map (middleFoot m)
  have hdisj : Disjoint left middle := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨k, _, h⟩ := Finset.mem_map.1 hj
    have hv := congrArg Fin.val h
    simp only [val_middleFoot, val_leftFoot] at hv
    omega
  exact ⟨left.disjUnion middle hdisj, by rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin, w.property, Nat.two_mul]⟩

theorem mem_pad (w : Weight m) (i : Fin (2 * (2 * m))) :
    i ∈ w.pad.val ↔ i.val < m ∨ i ∈ w.val.map (middleFoot m) := by
  unfold pad
  simp only [Finset.mem_disjUnion, mem_map_leftFoot]

@[simp] theorem middleFoot_mem_pad (w : Weight m) (i : Fin (2 * m)) :
    middleFoot m i ∈ w.pad.val ↔ i ∈ w.val := by
  rw [mem_pad]
  simp

theorem middleFoot_surj {i : Fin (2 * (2 * m))} (hl : m ≤ i.val) (hr : i.val < 3 * m) :
    ∃ j : Fin (2 * m), middleFoot m j = i :=
  ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

theorem pad_injective : Function.Injective (pad (m := m)) := by
  intro w v he
  apply Subtype.ext
  ext i
  simpa using (show middleFoot m i ∈ w.pad.val ↔ middleFoot m i ∈ v.pad.val by rw [he])

theorem mem_pad_of_lt (w : Weight m) {i : Fin (2 * (2 * m))} (hi : i.val < m) :
    i ∈ w.pad.val :=
  (mem_pad w i).2 (Or.inl hi)

theorem lt_of_mem_pad {w : Weight m} {i : Fin (2 * (2 * m))} (hi : i ∈ w.pad.val) :
    i.val < 3 * m := by
  rcases (mem_pad w i).1 hi with h | h
  · omega
  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 h
    simp only [val_middleFoot]
    omega

/-- A balanced weight has as many up symbols as down symbols. -/
theorem card_ups (w : Weight m) : w.valᶜ.card = m := by
  rw [Finset.card_compl, Fintype.card_fin, w.property]
  omega

/-- Every prefix of a padded weight has at least as many down symbols as up symbols. -/
theorem pad_prefix_balance (w : Weight m) (n : ℕ) :
    (w.pad.valᶜ.filter (fun i => i.val < n)).card ≤
      (w.pad.val.filter (fun i => i.val < n)).card := by
  by_cases hleft : n ≤ m
  · suffices w.pad.valᶜ.filter (fun i => i.val < n) = ∅ by simp [this]
    apply Finset.filter_eq_empty_iff.2
    intro i hi hin
    exact (Finset.mem_compl.1 hi) (w.mem_pad_of_lt (hin.trans_le hleft))
  by_cases hright : 3 * m ≤ n
  · rw [Finset.filter_true_of_mem fun _ hi => (lt_of_mem_pad hi).trans_le hright, w.pad.property]
    exact (Finset.card_filter_le _ _).trans_eq w.pad.card_ups
  have hups (i) (hi : i ∈ w.pad.valᶜ.filter (fun i => i.val < n)) :
      i ∈ w.valᶜ.map (middleFoot m) := by
    obtain ⟨hup, hin⟩ := Finset.mem_filter.1 hi
    have hm : m ≤ i.val := Nat.le_of_not_gt fun h => Finset.mem_compl.1 hup (w.mem_pad_of_lt h)
    obtain ⟨j, rfl⟩ := middleFoot_surj hm (hin.trans (Nat.lt_of_not_ge hright))
    exact Finset.mem_map.2 ⟨j, Finset.mem_compl.2 fun h =>
      Finset.mem_compl.1 hup ((middleFoot_mem_pad w j).2 h), rfl⟩
  have hdowns (i) (hi : i ∈ Finset.univ.map (leftFoot m)) :
      i ∈ w.pad.val.filter (fun i => i.val < n) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨w.mem_pad_of_lt j.isLt, j.isLt.trans_le (Nat.le_of_not_ge hleft)⟩
  have hu : (w.pad.valᶜ.filter (fun i => i.val < n)).card ≤ m := by
    simpa [w.card_ups] using Finset.card_le_card hups
  have hd : m ≤ (w.pad.val.filter (fun i => i.val < n)).card := by
    simpa using Finset.card_le_card hdowns
  exact hu.trans hd

/-- The prefix-count form of the Bruhat order on balanced binary weights.
Moving a down symbol to the right can only decrease these prefix counts. -/
def PrefixLE (u v : Weight m) : Prop :=
  ∀ n : ℕ, (v.val.filter (fun i => i.val < n)).card ≤ (u.val.filter (fun i => i.val < n)).card

theorem prefixLE_iff (u v : Weight m) :
    u.PrefixLE v ↔
      ∀ n : ℕ, (v.val.filter (fun i => i.val < n)).card ≤
        (u.val.filter (fun i => i.val < n)).card := by
  unfold PrefixLE
  rfl

theorem prefixLE_refl (u : Weight m) : u.PrefixLE u := fun _ => le_rfl

theorem prefixLE_trans {u v w : Weight m} (h₁ : u.PrefixLE v) (h₂ : v.PrefixLE w) :
    u.PrefixLE w := fun n => (h₂ n).trans (h₁ n)

private theorem pad_prefix_card (w : Weight m) (n : ℕ) :
    (w.pad.val.filter (fun i => i.val < n)).card =
      (Finset.univ.filter (fun i : Fin m => i.val < n)).card +
        (w.val.filter (fun i => m + i.val < n)).card := by
  unfold pad
  rw [Finset.filter_disjUnion, Finset.card_disjUnion, Finset.filter_map,
    Finset.filter_map, Finset.card_map, Finset.card_map]
  rfl

/-- Closing the weights preserves and reflects their prefix-count comparisons. -/
theorem pad_prefixLE_iff (u v : Weight m) : u.pad.PrefixLE v.pad ↔ u.PrefixLE v := by
  constructor
  · intro h n
    have hp := h (m + n)
    rw [pad_prefix_card, pad_prefix_card, Nat.add_le_add_iff_left] at hp
    simpa only [Nat.add_lt_add_iff_left] using hp
  · intro h n
    rw [pad_prefix_card, pad_prefix_card, Nat.add_le_add_iff_left]
    by_cases hn : m ≤ n
    · have hp (i : Fin (2 * m)) : m + i.val < n ↔ i.val < n - m := by omega
      simp only [hp]
      exact h (n - m)
    · have hp (i : Fin (2 * m)) : ¬ m + i.val < n := by omega
      simp only [Finset.filter_false_of_mem fun i _ => hp i, Finset.card_empty, le_refl]

private theorem exists_pad_of_boundary (v : Weight (2 * m))
    (hl : ∀ i : Fin (2 * (2 * m)), i.val < m → i ∈ v.val)
    (hr : ∀ i ∈ v.val, i.val < 3 * m) : ∃ w : Weight m, w.pad = v := by
  let middle := Finset.univ.filter fun j => middleFoot m j ∈ v.val
  let left := Finset.univ.map (leftFoot m)
  have hdisj : Disjoint left (middle.map (middleFoot m)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hj
    have h := (mem_map_leftFoot _).1 hi
    simp only [val_middleFoot] at h
    omega
  have heq : v.val = left.disjUnion (middle.map (middleFoot m)) hdisj := by
    ext x
    rw [Finset.mem_disjUnion, mem_map_leftFoot]
    constructor
    · intro h
      by_cases hx : x.val < m
      · exact Or.inl hx
      obtain ⟨j, rfl⟩ := middleFoot_surj (Nat.le_of_not_gt hx) (hr _ h)
      exact Or.inr (Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)
    · rintro (hx | hx)
      · exact hl _ hx
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
        exact (Finset.mem_filter.1 hj).2
  have hc : middle.card = m := by
    have h := congrArg Finset.card heq
    simp only [v.property, Finset.card_disjUnion, left, Finset.card_map,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  exact ⟨⟨middle, hc⟩, Subtype.ext heq.symm⟩

/-- The padded weights form a lower set, as used in the closure quotient
(Brundan–Stroppel I, Lemma 4.1). -/
theorem exists_pad_of_prefixLE {v : Weight (2 * m)} {w : Weight m} (h : v.PrefixLE w.pad) :
    ∃ u : Weight m, u.pad = v := by
  let left := Finset.univ.map (leftFoot m)
  have hwleft : w.pad.val.filter (fun i => i.val < m) = left := by
    ext i
    rw [Finset.mem_filter, mem_map_leftFoot]
    exact ⟨And.right, fun h => ⟨w.mem_pad_of_lt h, h⟩⟩
  have hvleft : v.val.filter (fun i => i.val < m) = left := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact (mem_map_leftFoot _).2 (Finset.mem_filter.1 hi).2
    · simpa only [hwleft] using h m
  have hwright : w.pad.val.filter (fun i => i.val < 3 * m) = w.pad.val :=
    Finset.filter_true_of_mem fun _ hi => lt_of_mem_pad hi
  have hvright : v.val.filter (fun i => i.val < 3 * m) = v.val :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      simpa only [hwright, w.pad.property, v.property] using h (3 * m))
  apply exists_pad_of_boundary v
  · intro i hi
    have hmem : i ∈ v.val.filter (fun x => x.val < m) := by
      rw [hvleft]
      exact (mem_map_leftFoot i).2 hi
    exact (Finset.mem_filter.1 hmem).1
  · intro i hi
    have hmem : i ∈ v.val.filter (fun x => x.val < 3 * m) := by rwa [hvright]
    exact (Finset.mem_filter.1 hmem).2

end Weight

end ExoticS4.Gl2.BrundanStroppel
