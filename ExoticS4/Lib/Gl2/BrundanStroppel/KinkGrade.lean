module

public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosedDiagrams

/-!
# The degree change of a kink straightening

Removing a cup between consecutive vertices of a circle and joining its two
cap partners lowers the clockwise-arc count by one. The calculation is the
local step in Brundan–Stroppel I, Lemma 2.1 (X 3984–3996).
-/

public section

namespace ExoticS4.Gl2.BrundanStroppel

variable {m : ℕ}

/-- An arc contributes one to the degree if its left vertex is up. -/
def arcDegree (w : Weight m) (i j : Fin (2 * m)) : ℕ :=
  if min i j ∈ w.val then 0 else 1

theorem arcDegree_eq (w : Weight m) (i j : Fin (2 * m)) :
    arcDegree w i j = if min i j ∈ w.val then 0 else 1 := by
  unfold arcDegree
  rfl

/-- Straightening the two cap partners of a cup removes one clockwise arc.
The adjacency conditions only concern the two partners, so the formula also applies
to consecutive feet of one circle when other circles have vertices between them. -/
theorem kink_arcDegree (a b : Matching m) (w : Weight m)
    (ha : (CupDiagram.ofMatching a).Oriented w) (hb : (CupDiagram.ofMatching b).Oriented w)
    {i j : Fin (2 * m)} (hij : i < j) (hcup : a.σ i = j) (hcap : b.σ i ≠ j)
    (hid : ¬ (i < b.σ i ∧ b.σ i < j)) (hjd : ¬ (i < b.σ j ∧ b.σ j < j)) :
    arcDegree w i j + arcDegree w i (b.σ i) + arcDegree w j (b.σ j) =
      arcDegree w (b.σ i) (b.σ j) + 1 := by
  have hp : b.σ i < i ∨ j < b.σ i := by
    rcases lt_or_gt_of_ne (b.noFix i) with hl | hr
    · exact Or.inl hl
    · exact Or.inr (lt_of_le_of_ne (le_of_not_gt fun hj => hid ⟨hr, hj⟩) hcap.symm)
  have hq : b.σ j < i ∨ j < b.σ j := by
    have hne : b.σ j ≠ i := by
      intro he
      apply hcap
      rw [← he, b.invol]
    rcases lt_or_gt_of_ne (b.noFix j) with hl | hr
    · exact Or.inl (lt_of_le_of_ne (le_of_not_gt fun hi => hjd ⟨hi, hl⟩) hne)
    · exact Or.inr hr
  have hji : j ∈ w.val ↔ i ∉ w.val := by simpa only [hcup] using member_mate_iff a ha i
  have hpi := member_mate_iff b hb i
  have hqj := member_mate_iff b hb j
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have hqp : b.σ j < b.σ i := by
      apply lt_of_le_of_ne _ (fun h => hij.ne (b.σ.injective h).symm)
      by_contra h
      have hl : b.σ j < b.σ (b.σ i) := by rw [b.invol]; exact hq
      have hh := (b.noncrossing (b.σ i) (b.σ j) (lt_of_not_ge h) hl).2
      rw [b.invol, b.invol] at hh
      exact hij.not_gt hh
    simp only [arcDegree, min_eq_left hij.le, min_eq_right hp.le,
      min_eq_right (hq.trans hij).le, min_eq_right hqp.le]
    by_cases hi : i ∈ w.val <;> simp [hi, hji, hpi, hqj]
  · simp only [arcDegree, min_eq_left hij.le, min_eq_right hp.le,
      min_eq_left hq.le, min_eq_left (hp.trans (hij.trans hq)).le]
    by_cases hi : i ∈ w.val <;> simp [hi, hji, hpi]
  · have hl : i < b.σ (b.σ j) := by rw [b.invol]; exact hij
    have hh := (b.noncrossing (b.σ j) i hq hl).2
    rw [b.invol] at hh
    exact (hp.not_gt hh).elim
  · have hqp : b.σ j < b.σ i := (b.noncrossing i j hij hp).2
    simp only [arcDegree, min_eq_left hij.le, min_eq_left (hij.trans hp).le,
      min_eq_left hq.le, min_eq_right hqp.le]
    by_cases hi : i ∈ w.val <;> simp [hi, hji, hqj]

end ExoticS4.Gl2.BrundanStroppel
