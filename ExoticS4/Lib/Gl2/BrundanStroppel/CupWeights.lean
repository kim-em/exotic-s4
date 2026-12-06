module

public import ExoticS4.Lib.Gl2.Matching

/-!
# The all-cup labels of the balanced Brundan–Stroppel block

A weight in the block at \(2m\) positions has \(m\) down symbols. In the all-cup
weights these symbols occupy the left endpoints of the matching. This is
the injection of objects behind the corner in X 3982–3988, and the cup rule
of Brundan–Stroppel I, §2 and (6.7).
-/

@[expose] public section

namespace ExoticS4.Gl2.BrundanStroppel

/-- A weight in the balanced block, specified by the positions of its down symbols. -/
abbrev Weight (m : ℕ) := {down : Finset (Fin (2 * m)) // down.card = m}

variable {m : ℕ}

/-- Every cup supplies one left endpoint among the \(2m\) feet. -/
theorem card_leftEndpoints (a : Matching m) :
    (Finset.univ.filter fun i => i < a.σ i).card = m := by
  let e : {i // i < a.σ i} ≃ {i // ¬ i < a.σ i} :=
    { toFun := fun i => ⟨a.σ i, by simpa only [a.invol] using not_lt_of_ge i.property.le⟩
      invFun := fun i => ⟨a.σ i, by
        rw [a.invol]
        exact lt_of_le_of_ne (le_of_not_gt i.property) (a.noFix i)⟩
      left_inv := fun i => Subtype.ext (a.invol i)
      right_inv := fun i => Subtype.ext (a.invol i) }
  have hcard := Fintype.card_congr e
  have hsum := Fintype.card_subtype_compl (fun i : Fin (2 * m) => i < a.σ i)
  rw [Fintype.card_fin] at hsum
  have hfilter : Fintype.card {i : Fin (2 * m) // i < a.σ i} =
      (Finset.univ.filter fun i => i < a.σ i).card :=
    Fintype.card_of_subtype _ (fun i => by simp)
  rw [← hfilter]
  omega

/-- The down symbols of the weight of a matching are the left endpoints of its cups. -/
def cupWeight (a : Matching m) : Weight m :=
  ⟨Finset.univ.filter fun i => i < a.σ i, card_leftEndpoints a⟩

@[simp] theorem mem_cupWeight (a : Matching m) (i : Fin (2 * m)) :
    i ∈ (cupWeight a).val ↔ i < a.σ i := by
  simp [cupWeight]

private theorem rightEndpoint_iff (a : Matching m) (i : Fin (2 * m)) :
    a.σ i < i ↔ ¬ i < a.σ i :=
  ⟨fun hi => not_lt_of_ge hi.le,
    fun hi => lt_of_le_of_ne (le_of_not_gt hi) (a.noFix i)⟩

private theorem no_later_leftEndpoint (a b : Matching m) {j : Fin (2 * m)}
    (hlabel : ∀ i, i < a.σ i ↔ i < b.σ i)
    (earlier : ∀ i < j, a.σ i < i → a.σ i = b.σ i) (hb : b.σ j < j) :
    ¬ a.σ j < b.σ j := by
  intro hlt
  have hnest := a.noncrossing (a.σ j) (b.σ j) hlt (by simpa only [a.invol] using hb)
  have hsmall : a.σ (b.σ j) < j := by simpa only [a.invol] using hnest.2
  have hopen := (hlabel (b.σ j)).2 (by simpa only [b.invol] using hb)
  have hr := earlier (a.σ (b.σ j)) hsmall (by simpa only [a.invol] using hopen)
  exact (ne_of_lt hsmall) (b.σ.injective (hr.symm.trans (a.invol _)))

/-- Distinct matching identities have distinct extended-block weight labels (X 3984–3988). -/
theorem cupWeight_injective : Function.Injective (cupWeight (m := m)) := by
  intro a b h
  have hlabel (i) : i < a.σ i ↔ i < b.σ i := by rw [← mem_cupWeight, ← mem_cupWeight, h]
  have hclose (i) : a.σ i < i ↔ b.σ i < i := by
    simp only [rightEndpoint_iff, hlabel]
  have hr (i : Fin (2 * m)) : a.σ i < i → a.σ i = b.σ i := by
    induction i using Fin.strong_induction_on with
    | _ j ih =>
      intro ha
      have hb := (hclose j).1 ha
      have ih' (i) (hi : i < j) (hbi : b.σ i < i) : b.σ i = a.σ i :=
        (ih i hi ((hclose i).2 hbi)).symm
      exact le_antisymm
        (le_of_not_gt (no_later_leftEndpoint b a (fun i => (hlabel i).symm) ih' ha))
        (le_of_not_gt (no_later_leftEndpoint a b hlabel ih hb))
  have hp : a.σ = b.σ := Equiv.ext fun i => by
    rcases lt_trichotomy (a.σ i) i with hlt | heq | hgt
    · exact hr i hlt
    · exact (a.noFix i heq).elim
    · have hmate := hr (a.σ i) (by simpa only [a.invol] using hgt)
      exact b.σ.injective (hmate.symm.trans ((a.invol i).trans (b.invol i).symm))
  cases a
  cases b
  cases hp
  rfl

/-- In any remaining set of feet closed under the matching, an adjacent down–up pair
in its weight word is an actual cup. This verifies one greedy pairing step
of Brundan–Stroppel I, §2. -/
theorem cupPair_of_adjacent (a : Matching m) (live : Finset (Fin (2 * m)))
    (closed : ∀ i ∈ live, a.σ i ∈ live) {i j : Fin (2 * m)}
    (hi : i ∈ live) (hj : j ∈ live) (hij : i < j)
    (hgap : ∀ k ∈ live, i < k → ¬ k < j)
    (hdown : i ∈ (cupWeight a).val) (hup : j ∉ (cupWeight a).val) : a.σ i = j := by
  have hleft := (mem_cupWeight a i).1 hdown
  have hright := (rightEndpoint_iff a j).2 (mt (mem_cupWeight a j).2 hup)
  rcases lt_trichotomy (a.σ i) j with hlt | heq | hgt
  · exact (hgap (a.σ i) (closed i hi) hleft hlt).elim
  · exact heq
  · exact (hgap (a.σ j) (closed j hj) (a.noncrossing i j hij hgt).1 hright).elim

/-- Every nonempty remaining set closed under a matching contains an adjacent down–up pair
of its weight. Thus the Brundan–Stroppel pairing rule can continue until all its cups have
been recovered (Brundan–Stroppel I, §2 and (6.7), X 3984–3988). -/
theorem exists_adjacent_cupPair (a : Matching m) (live : Finset (Fin (2 * m)))
    (closed : ∀ i ∈ live, a.σ i ∈ live) (hne : live.Nonempty) :
    ∃ i ∈ live, ∃ j ∈ live, i < j ∧ a.σ i = j ∧
      i ∈ (cupWeight a).val ∧ j ∉ (cupWeight a).val ∧
      ∀ k ∈ live, i < k → ¬ k < j := by
  let closes := live.filter fun i => a.σ i < i
  have hcloses : closes.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    rcases lt_trichotomy (a.σ i) i with hlt | heq | hgt
    · exact ⟨i, Finset.mem_filter.2 ⟨hi, hlt⟩⟩
    · exact (a.noFix i heq).elim
    · exact ⟨a.σ i, Finset.mem_filter.2 ⟨closed i hi, by simpa only [a.invol] using hgt⟩⟩
  let j := closes.min' hcloses
  obtain ⟨hjl, hjr⟩ := Finset.mem_filter.1 (closes.min'_mem hcloses)
  have hdown : a.σ j ∈ (cupWeight a).val :=
    (mem_cupWeight a _).2 (by simpa only [a.invol] using hjr)
  have hup : j ∉ (cupWeight a).val := mt (mem_cupWeight a j).1 (not_lt_of_ge hjr.le)
  refine ⟨a.σ j, closed j hjl, j, hjl, hjr, a.invol j, hdown, hup, ?_⟩
  intro k hk hik hkj
  have hσkj : a.σ k < j := by
    simpa only [a.invol] using
      (a.noncrossing (a.σ j) k hik (by simpa only [a.invol] using hkj)).2
  have impossible (u) (hul : u ∈ live) (hur : a.σ u < u) (huj : u < j) : False :=
    (not_le_of_gt huj) (closes.min'_le u (Finset.mem_filter.2 ⟨hul, hur⟩))
  rcases lt_trichotomy (a.σ k) k with hlt | heq | hgt
  · exact impossible k hk hlt hkj
  · exact a.noFix k heq
  · exact impossible (a.σ k) (closed k hk) (by simpa only [a.invol] using hgt) hσkj

/-- Removing a cup leaves the remaining feet closed under the matching, so the
adjacent-pair test can be applied again (Brundan–Stroppel I, §2). -/
theorem erase_cupPair_closed (a : Matching m) (live : Finset (Fin (2 * m)))
    (closed : ∀ k ∈ live, a.σ k ∈ live) (i : Fin (2 * m)) :
    ∀ k ∈ (live.erase i).erase (a.σ i), a.σ k ∈ (live.erase i).erase (a.σ i) := by
  intro k hk
  simp only [Finset.mem_erase] at hk ⊢
  exact ⟨fun h => hk.2.1 (a.σ.injective h),
    fun h => hk.1 (a.σ.injective (h.trans (a.invol i).symm)),
    closed k hk.2.2⟩

end ExoticS4.Gl2.BrundanStroppel
