import ExoticS4.Paper.PlanarHom.Tracks
import Mathlib.Tactic.Linarith

/-!
# Exchanging two adjacent flips in different tracks

Let `a → b → c` be two consecutive flips between label-preserving crossingless matchings, the
first in track `t` and the second in track `s ≠ t`.  In the arc algebra of track-respecting
matchings, which is the tensor product of the arc algebras of the tracks (paper X, lines
4115-4116), the two letters commute: there is exactly one other factorization `a → b' → c`, with
the flip in track `s` first.  This file constructs `b'` (`swapMid`) and proves that `b`, `b'` are
the only intermediate matchings (`eq_or_eq_swapMid`).  It also provides the bookkeeping for
sorting a bar by such exchanges (`barWeight`, `AdjSorted`).
-/

namespace ExoticS4.PlanarHom

variable {k : ℕ} (τ : Fin k → ℕ)

/-- The matching pairs feet with the same label. -/
def Matching.Preserves (m : Matching k) : Prop := ∀ i, τ (m i) = τ i

open Classical in
/-- The label of the feet moved between two matchings (`0` if none is moved).  For a flip between
label-preserving matchings all moved feet have the same label. -/
noncomputable def letterLabel (m m' : Matching k) : ℕ :=
  if h : ∃ a, m a ≠ m' a then τ (Classical.choose h) else 0

variable {τ}

theorem letterLabel_eq {m m' : Matching k} {s : ℕ} (h : ∃ i, m i ≠ m' i)
    (hall : ∀ i, m i ≠ m' i → τ i = s) : letterLabel τ m m' = s := by
  have e : letterLabel τ m m' = τ (Classical.choose h) := by simp [letterLabel, h]
  rw [e]
  exact hall _ (Classical.choose_spec h)

/-- All feet moved by a flip between label-preserving matchings carry the label of the flip. -/
theorem Matching.IsFlip.label_spec {m m' : Matching k} (hm : m.Preserves τ)
    (hm' : m'.Preserves τ) (hf : m.IsFlip m') :
    (∀ i, m i ≠ m' i → τ i = letterLabel τ m m') ∧ ∃ i, m i ≠ m' i := by
  obtain ⟨x, w, hwx, hwm, hx, hmx, hrest⟩ := hf
  have hex : ∃ i, m i ≠ m' i := ⟨x, fun h => hwm (by rw [h, hx])⟩
  have hw : τ w = τ x := by rw [← hx]; exact hm' x
  have hall : ∀ i, m i ≠ m' i → τ i = τ x := by
    intro i hi
    by_contra hne
    apply hi
    refine (hrest i ?_ ?_ ?_ ?_).symm
    · rintro rfl; exact hne rfl
    · rintro rfl; exact hne (hm x)
    · rintro rfl; exact hne hw
    · rintro rfl; exact hne ((hm w).trans hw)
  rw [letterLabel_eq hex hall]
  exact ⟨hall, hex⟩

theorem Matching.IsFlip.eq_of_label_ne {m m' : Matching k} (hm : m.Preserves τ)
    (hm' : m'.Preserves τ) (hf : m.IsFlip m') {i : Fin k} (hi : τ i ≠ letterLabel τ m m') :
    m i = m' i := by
  by_contra h
  exact hi ((hf.label_spec hm hm').1 i h)

/-- The matching that agrees with `c` on the feet labelled `s` and with `a` elsewhere. -/
def swapMid (hτ : NonInterleaving τ) (a c : Matching k) (s : ℕ) (ha : a.Preserves τ)
    (hc : c.Preserves τ) : Matching k where
  toFun i := if τ i = s then c i else a i
  invol' i := by
    by_cases h : τ i = s
    · simp [h, hc i]
    · simp [h, ha i]
  ne' i := by
    by_cases h : τ i = s
    · simp only [h, ite_true]; exact c.ne i
    · simp only [h, ite_false]; exact a.ne i
  nest' := by
    refine nest_of_trackwise hτ _ (fun i => ?_) (fun x y hxy hlt hy => ?_)
    · by_cases h : τ i = s
      · simp only [h, ite_true]; exact (hc i).trans h
      · simp only [h, ite_false]; exact ha i
    · by_cases h : τ x = s
      · have h' : τ y = s := hxy ▸ h
        simp only [h, h', ite_true] at hy ⊢
        exact c.nest' x y hlt hy
      · have h' : ¬ τ y = s := hxy ▸ h
        simp only [h, h', ite_false] at hy ⊢
        exact a.nest' x y hlt hy

section

variable (hτ : NonInterleaving τ) {a b c : Matching k} {s : ℕ} (ha : a.Preserves τ)
  (hc : c.Preserves τ)

theorem swapMid_of_eq {i : Fin k} (h : τ i = s) : swapMid hτ a c s ha hc i = c i := by
  simp [swapMid, h]

theorem swapMid_of_ne {i : Fin k} (h : τ i ≠ s) : swapMid hτ a c s ha hc i = a i := by
  simp [swapMid, h]

theorem swapMid_preserves : (swapMid hτ a c s ha hc).Preserves τ := by
  intro i
  by_cases h : τ i = s
  · rw [swapMid_of_eq hτ ha hc h]; exact hc i
  · rw [swapMid_of_ne hτ ha hc h]; exact ha i

variable (hb : b.Preserves τ) (hab : a.IsFlip b) (hbc : b.IsFlip c)
  (hs : letterLabel τ b c = s) (hne : letterLabel τ a b ≠ s)

include hb hab hbc hs hne

/-- With the flip in track `s` done first, the first letter is the flip in track `s`. -/
theorem isFlip_swapMid_left : a.IsFlip (swapMid hτ a c s ha hc) := by
  have F1 : ∀ i, τ i = s → a i = b i := fun i hi =>
    hab.eq_of_label_ne ha hb (by rw [hi]; exact fun h => hne h.symm)
  have hmoved := (hbc.label_spec hb hc).1
  obtain ⟨x, w, hwx, hwm, hx, hmx, hrest⟩ := hbc
  have hτx : τ x = s := by
    rw [← hs]; exact hmoved x (fun h => hwm (by rw [h, hx]))
  have hτw : τ w = s := by rw [← hx, hc x, hτx]
  have hτbx : τ (b x) = s := by rw [hb x, hτx]
  refine ⟨x, w, hwx, ?_, ?_, ?_, ?_⟩
  · rw [F1 x hτx]; exact hwm
  · rw [swapMid_of_eq hτ ha hc hτx, hx]
  · rw [F1 x hτx, swapMid_of_eq hτ ha hc hτbx, hmx, F1 w hτw]
  · intro i h1 h2 h3 h4
    by_cases hi : τ i = s
    · rw [swapMid_of_eq hτ ha hc hi, F1 i hi]
      exact hrest i h1 (by rwa [← F1 x hτx]) h3 (by rwa [← F1 w hτw])
    · exact swapMid_of_ne hτ ha hc hi

/-- With the flip in track `s` done first, the second letter is the original first flip. -/
theorem isFlip_swapMid_right : (swapMid hτ a c s ha hc).IsFlip c := by
  have F2 : ∀ i, τ i ≠ s → b i = c i := fun i hi =>
    hbc.eq_of_label_ne hb hc (by rw [hs]; exact hi)
  have hmoved := (hab.label_spec ha hb).1
  obtain ⟨x, w, hwx, hwm, hx, hmx, hrest⟩ := hab
  have hτx : τ x ≠ s := by
    rw [hmoved x (fun h => hwm (by rw [h, hx]))]; exact hne
  have hτw : τ w ≠ s := by rw [← hx, hb x]; exact hτx
  have hτax : τ (a x) ≠ s := by rw [ha x]; exact hτx
  refine ⟨x, w, hwx, ?_, ?_, ?_, ?_⟩
  · rw [swapMid_of_ne hτ ha hc hτx]; exact hwm
  · rw [← F2 x hτx, hx]
  · rw [swapMid_of_ne hτ ha hc hτx, ← F2 _ hτax, hmx, swapMid_of_ne hτ ha hc hτw]
  · intro i h1 h2 h3 h4
    rw [swapMid_of_ne hτ ha hc hτx] at h2
    rw [swapMid_of_ne hτ ha hc hτw] at h4
    by_cases hi : τ i = s
    · rw [swapMid_of_eq hτ ha hc hi]
    · rw [swapMid_of_ne hτ ha hc hi, ← F2 i hi]
      exact hrest i h1 h2 h3 h4

theorem letterLabel_swapMid_left : letterLabel τ a (swapMid hτ a c s ha hc) = s := by
  have F1 : ∀ i, τ i = s → a i = b i := fun i hi =>
    hab.eq_of_label_ne ha hb (by rw [hi]; exact fun h => hne h.symm)
  obtain ⟨hall, i₀, hi₀⟩ := hbc.label_spec hb hc
  have hτi₀ : τ i₀ = s := by rw [← hs]; exact hall i₀ hi₀
  refine letterLabel_eq ⟨i₀, ?_⟩ fun i hi => ?_
  · rw [swapMid_of_eq hτ ha hc hτi₀, F1 i₀ hτi₀]; exact hi₀
  · by_contra h
    exact hi (swapMid_of_ne hτ ha hc h).symm

theorem letterLabel_swapMid_right :
    letterLabel τ (swapMid hτ a c s ha hc) c = letterLabel τ a b := by
  have F2 : ∀ i, τ i ≠ s → b i = c i := fun i hi =>
    hbc.eq_of_label_ne hb hc (by rw [hs]; exact hi)
  obtain ⟨hall, i₁, hi₁⟩ := hab.label_spec ha hb
  have hτi₁ : τ i₁ ≠ s := by rw [hall i₁ hi₁]; exact hne
  refine letterLabel_eq ⟨i₁, ?_⟩ fun i hi => ?_
  · rw [swapMid_of_ne hτ ha hc hτi₁, ← F2 i₁ hτi₁]; exact hi₁
  · have hτi : τ i ≠ s := fun h => hi (swapMid_of_eq hτ ha hc h)
    rw [swapMid_of_ne hτ ha hc hτi, ← F2 i hτi] at hi
    exact hall i hi

/-- **The two factorizations.**  A label-preserving matching `y` with flips `a → y → c` in
some tracks is `b` or the exchanged matching `swapMid`. -/
theorem eq_or_eq_swapMid {y : Matching k} (hy : y.Preserves τ) (hay : a.IsFlip y)
    (hyc : y.IsFlip c) :
    y = b ∨ y = swapMid hτ a c s ha hc := by
  have F1 : ∀ i, τ i ≠ letterLabel τ a b → a i = b i := fun i hi => hab.eq_of_label_ne ha hb hi
  have F2 : ∀ i, τ i ≠ s → b i = c i := fun i hi =>
    hbc.eq_of_label_ne hb hc (by rw [hs]; exact hi)
  have G1 : ∀ i, τ i ≠ letterLabel τ a y → a i = y i := fun i hi => hay.eq_of_label_ne ha hy hi
  have G2 : ∀ i, τ i ≠ letterLabel τ y c → y i = c i := fun i hi => hyc.eq_of_label_ne hy hc hi
  obtain ⟨hall₁, i₁, hi₁⟩ := hab.label_spec ha hb
  obtain ⟨hall₀, i₀, hi₀⟩ := hbc.label_spec hb hc
  have hτi₁ : τ i₁ = letterLabel τ a b := hall₁ i₁ hi₁
  have hτi₀ : τ i₀ = s := by rw [← hs]; exact hall₀ i₀ hi₀
  -- the track of the first flip is one of the two tracks of `a → y → c`
  have ht : letterLabel τ a b = letterLabel τ a y ∨ letterLabel τ a b = letterLabel τ y c := by
    by_contra hcon
    push Not at hcon
    apply hi₁
    rw [G1 i₁ (hτi₁ ▸ hcon.1), G2 i₁ (hτi₁ ▸ hcon.2), F2 i₁ (hτi₁ ▸ hne)]
  have hs' : s = letterLabel τ a y ∨ s = letterLabel τ y c := by
    by_contra hcon
    push Not at hcon
    apply hi₀
    rw [← F1 i₀ (hτi₀ ▸ fun h => hne h.symm), G1 i₀ (hτi₀ ▸ hcon.1), G2 i₀ (hτi₀ ▸ hcon.2)]
  have hcases : (letterLabel τ a y = letterLabel τ a b ∧ letterLabel τ y c = s) ∨
      (letterLabel τ a y = s ∧ letterLabel τ y c = letterLabel τ a b) := by
    rcases ht with h1 | h1 <;> rcases hs' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact absurd (h1.trans h2.symm) hne
  rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · left
    apply Matching.ext
    funext i
    by_cases hi : τ i = s
    · rw [← G1 i (by rw [hu, hi]; exact fun h => hne h.symm),
        F1 i (by rw [hi]; exact fun h => hne h.symm)]
    · rw [G2 i (by rw [hv]; exact hi), F2 i hi]
  · right
    apply Matching.ext
    funext i
    by_cases hi : τ i = s
    · rw [swapMid_of_eq hτ ha hc hi, G2 i (by rw [hv, hi]; exact fun h => hne h.symm)]
    · rw [swapMid_of_ne hτ ha hc hi, G1 i (by rw [hu]; exact hi)]

end

/-! ### Sorting a bar by exchanges -/

section Lists

variable {α : Type*} (lab : α → α → ℕ)

/-- A weight on lists that decreases when an adjacent inversion of labels is exchanged. -/
def barWeight : List α → ℕ
  | x :: y :: l => (l.length + 1) * lab x y + barWeight (y :: l)
  | _ => 0

/-- The labels of consecutive letters are weakly increasing. -/
def AdjSorted : List α → Prop
  | x :: y :: z :: l => lab x y ≤ lab y z ∧ AdjSorted (y :: z :: l)
  | _ => True

variable {lab}

theorem exists_inversion : ∀ {l : List α}, ¬ AdjSorted lab l →
    ∃ p a b c q, l = p ++ a :: b :: c :: q ∧ lab b c < lab a b
  | [], h => absurd trivial h
  | [_], h => absurd trivial h
  | [_, _], h => absurd trivial h
  | x :: y :: z :: l, h => by
    by_cases hxy : lab x y ≤ lab y z
    · have h' : ¬ AdjSorted lab (y :: z :: l) := fun h'' => h ⟨hxy, h''⟩
      obtain ⟨p, a, b, c, q, hl, hlt⟩ := exists_inversion h'
      exact ⟨x :: p, a, b, c, q, by rw [hl]; rfl, hlt⟩
    · exact ⟨[], x, y, z, l, rfl, not_le.1 hxy⟩

theorem barWeight_swap {a b b' c : α} (h1 : lab a b' = lab b c) (h2 : lab b' c = lab a b)
    (hlt : lab b c < lab a b) (q : List α) : ∀ p : List α,
    barWeight lab (p ++ a :: b' :: c :: q) < barWeight lab (p ++ a :: b :: c :: q)
  | [] => by
    simp only [List.nil_append, barWeight, List.length_cons, h1, h2]
    nlinarith
  | [x] => by
    have := barWeight_swap h1 h2 hlt q []
    simp only [List.nil_append] at this
    simp only [List.cons_append, List.nil_append, barWeight, List.length_cons] at this ⊢
    omega
  | x :: y :: p => by
    have := barWeight_swap h1 h2 hlt q (y :: p)
    simp only [List.cons_append, barWeight, List.length_cons, List.length_append] at this ⊢
    omega

end Lists

end ExoticS4.PlanarHom
