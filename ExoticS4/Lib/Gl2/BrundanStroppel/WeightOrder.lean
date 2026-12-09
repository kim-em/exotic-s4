module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CanonicalCups

/-!
# A rank for deleting maximal diagram labels

The sum of down positions strictly increases when a down symbol moves past an up symbol
to its right. Reversing each clockwise cup of an oriented diagram shows that an outer
weight has smaller rank than the middle weight unless the two are equal. This supplies
the weight comparison of Brundan–Stroppel I, Lemma 2.3, used in the U14 deletion proof
for the maximal-length bound of X 4001–4007.
-/

public section

namespace ExoticS4.Gl2.BrundanStroppel

variable {m : ℕ}

namespace Weight

/-- The sum of the down positions is strictly monotone for a directed Bruhat swap. -/
def rank (w : Weight m) : ℕ := ∑ i ∈ w.val, i.val

theorem rank_eq (w : Weight m) : w.rank = ∑ i ∈ w.val, i.val := by
  unfold rank
  rfl

end Weight

namespace CupDiagram

open Classical in
private theorem reorientClockwise (a : CupDiagram m) {w : Weight m} (hw : a.Oriented w)
    {i : Fin (2 * m)} (hi : i < a.mate i) (hup : i ∉ w.val) :
    ∃ v : Weight m, a.Oriented v ∧ a.degree v < a.degree w ∧ Weight.rank v < Weight.rank w ∧
      ∀ x, a.mate x = x → (x ∈ v.val ↔ x ∈ w.val) := by
  let j := a.mate i
  have hji : a.mate j = i := a.invol i
  have hj : j ∈ w.val := by
    by_contra hn
    exact hup ((hw.1 i hi).2 hn)
  let s := insert i (w.val.erase j)
  have hins : i ∉ w.val.erase j := fun h => hup (Finset.mem_of_mem_erase h)
  have hcard : s.card = m := by
    rw [Finset.card_insert_of_notMem hins, Finset.card_erase_add_one hj, w.property]
  let v : Weight m := ⟨s, hcard⟩
  have down_i : i ∈ v.val := Finset.mem_insert_self _ _
  have up_j : j ∉ v.val := by
    simpa [v, s] using (show j ≠ i from hi.ne.symm)
  have old {x : Fin (2 * m)} (hxi : x ≠ i) (hxj : x ≠ j) :
      x ∈ v.val ↔ x ∈ w.val := by
    simp [v, s, hxi, hxj]
  have ray {x : Fin (2 * m)} (h : a.mate x = x) : x ≠ i ∧ x ≠ j :=
    ⟨fun he => hi.ne (by simpa [he] using h.symm),
      fun he => hi.ne (by simpa [he, hji] using h)⟩
  have hor : a.Oriented v := by
    constructor
    · intro x hx
      by_cases hxi : x = i
      · subst x
        exact ⟨fun _ => up_j, fun _ => down_i⟩
      have hxj : x ≠ j := fun h => hx.not_ge (by rw [h, hji]; exact hi.le)
      have hmi : a.mate x ≠ i := fun h => hxj (a.invol.injective (h.trans hji.symm))
      have hmj : a.mate x ≠ j := fun h => hxi (a.invol.injective h)
      rw [old hxi hxj, old hmi hmj]
      exact hw.1 x hx
    · intro x y hx hy hxy hxnew
      obtain ⟨hxi, hxj⟩ := ray hx
      obtain ⟨hyi, hyj⟩ := ray hy
      exact (old hyi hyj).2 (hw.2 x y hx hy hxy ((old hxi hxj).1 hxnew))
  refine ⟨v, hor, ?_, ?_, fun _ h => old (ray h).1 (ray h).2⟩
  · unfold degree
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.2
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨_, hxl, hxup⟩ := Finset.mem_filter.1 hx
      have hxi : x ≠ i := fun h => hxup (h ▸ down_i)
      have hxj : x ≠ j := fun h => hxl.not_ge (by rw [h, hji]; exact hi.le)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxl, fun hm => hxup ((old hxi hxj).2 hm)⟩
    · intro he
      have hold : i ∈ Finset.univ.filter fun x => x < a.mate x ∧ x ∉ w.val :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hup⟩
      exact (Finset.mem_filter.1 (he.symm ▸ hold)).2.2 down_i
  · unfold Weight.rank
    change (∑ x ∈ s, x.val) < ∑ x ∈ w.val, x.val
    rw [Finset.sum_insert hins, ← Finset.add_sum_erase _ _ hj]
    exact Nat.add_lt_add_right hi _

/-- Unless the middle weight equals the canonical outer weight, its rank is strictly
larger. Ray labels are held fixed when reversing clockwise cups (Brundan–Stroppel I,
Lemma 2.3). -/
theorem rank_lt_of_oriented_ne (outer middle : Weight m)
    (hm : (cups outer).Oriented middle) (hne : outer ≠ middle) :
    Weight.rank outer < Weight.rank middle := by
  generalize hd : (cups outer).degree middle = n
  induction n using Nat.strong_induction_on generalizing middle with
  | ind n ih =>
    have hn : n ≠ 0 := fun h =>
      hne ((cups outer).weight_eq_of_degree_zero (cups_oriented outer) hm
        (cups_degree_zero outer) (hd.trans h))
    classical
    have hpos : 0 < (cups outer).degree middle := Nat.pos_of_ne_zero (hd ▸ hn)
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    obtain ⟨_, hil, hiu⟩ := Finset.mem_filter.1 hi
    obtain ⟨v, hv, hdeg, hrank, _⟩ := reorientClockwise (cups outer) hm hil hiu
    by_cases h : outer = v
    · exact h ▸ hrank
    · exact (ih _ (hdeg.trans_eq hd) v hv h rfl).trans hrank

/-- The labels on rays agree with the canonical labels for every oriented weight.
Reversing individual cups keeps the rays fixed (Brundan–Stroppel I, §2). -/
theorem mem_iff_of_ray (outer middle : Weight m)
    (hm : (cups outer).Oriented middle) (i : Fin (2 * m)) (hi : (cups outer).mate i = i) :
    i ∈ middle.val ↔ i ∈ outer.val := by
  generalize hd : (cups outer).degree middle = n
  induction n using Nat.strong_induction_on generalizing middle with
  | ind n ih =>
    by_cases h : n = 0
    · have he := (cups outer).weight_eq_of_degree_zero hm (cups_oriented outer)
        (hd.trans h) (cups_degree_zero outer)
      rw [he]
    classical
    have hpos : 0 < (cups outer).degree middle := Nat.pos_of_ne_zero (hd ▸ h)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
    obtain ⟨_, hjl, hju⟩ := Finset.mem_filter.1 hj
    obtain ⟨v, hv, hdeg, _, hlabels⟩ := reorientClockwise (cups outer) hm hjl hju
    exact (hlabels i hi).symm.trans (ih _ (hdeg.trans_eq hd) v hv rfl)

end CupDiagram

/-- The basis labels surviving a collection of middle-label deletions. -/
abbrev SurvivingDiagram (remaining : Set (Weight m)) (a b : Weight m) :=
  {d : ExtendedHomDiagram a b // d.val ∈ remaining}

/-- A Hom incident to a maximal remaining outer weight has that middle weight.
This is the basis restriction in the maximal-idempotent proof (Brundan–Stroppel I,
Theorem 4.4 and Corollary 4.5; X 4001–4007). -/
theorem middle_eq_maximum_of_right {remaining : Set (Weight m)} {a μ : Weight m}
    (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ)
    (d : SurvivingDiagram remaining a μ) : d.val.val = μ := by
  by_contra h
  exact (not_lt_of_ge (maximum _ d.property))
    (CupDiagram.rank_lt_of_oriented_ne μ d.val.val d.val.property.2 (Ne.symm h))

/-- A pair of surviving basis factors incident to the maximum specifies exactly one
diagram with that middle weight. The product with coefficient one is a separate
surgery comparison (Brundan–Stroppel I, Theorem 4.4(iii)). -/
def maximumBasisEquiv {remaining : Set (Weight m)} {a b μ : Weight m}
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    SurvivingDiagram remaining a μ × SurvivingDiagram remaining μ b ≃
      {d : ExtendedHomDiagram a b // d.val = μ} where
  toFun p :=
    let hs := middle_eq_maximum_of_right maximum p.1
    have ht : p.2.val.val = μ := by
      by_contra h
      exact (not_lt_of_ge (maximum _ p.2.property))
        (CupDiagram.rank_lt_of_oriented_ne μ p.2.val.val p.2.val.property.1 (Ne.symm h))
    ⟨⟨μ, hs ▸ p.1.val.property.1, ht ▸ p.2.val.property.2⟩, rfl⟩
  invFun d :=
    let h := d.property
    (⟨⟨μ, h ▸ d.val.property.1, cups_oriented μ⟩, hμ⟩,
      ⟨⟨μ, cups_oriented μ, h ▸ d.val.property.2⟩, hμ⟩)
  left_inv p := by
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext (middle_eq_maximum_of_right maximum p.1).symm)
    · apply Subtype.ext
      apply Subtype.ext
      by_contra h
      exact (not_lt_of_ge (maximum _ p.2.property))
        (CupDiagram.rank_lt_of_oriented_ne μ p.2.val.val p.2.val.property.1 h)
  right_inv d := Subtype.ext (Subtype.ext d.property.symm)

end ExoticS4.Gl2.BrundanStroppel
