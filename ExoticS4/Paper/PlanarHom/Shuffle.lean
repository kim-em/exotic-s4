import ExoticS4.Paper.PlanarHom.SwapMid
import ExoticS4.Paper.PlanarHom.Cycle
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A degree-zero cocycle of `A` is a signed shuffle (paper X, lines 4115-4127)

In "Recovery of the annular Homs" the paper identifies the track-respecting subcomplex `A` of the
cut complex with the tensor product of the annular Hom complexes "by the Eilenberg-Zilber
comparison for the tensor product of bars".  In combined degree zero the content of that
comparison is combinatorial, and this file proves it in the model of `CutWords.lean`.

At an edge, the arc algebra on track-respecting matchings is the tensor product of the arc
algebras of the tracks, so the two letters of a factorization `a → b → c` with flips in different
tracks commute, and the product is a basis element with exactly two factorizations (`SwapMid.lean`).
Hence the internal bar face of a degree-zero word at such a pair of letters is shared with
exactly one other word, the one with the two letters exchanged (`Spine.Word.swap`), and with
nothing else (`Spine.Word.crossFace_eq`).  Consequently:

* `Spine.mem_support_swap`: the support of a chain of `A` of combined degree zero whose
  differential has vanishing cross-track internal faces is closed under exchanging adjacent
  letters in different tracks.  (The coefficients differ by the ratio of the two face signs:
  the chain is a signed shuffle.)
* `Spine.bar_length_of_sorted`: such a chain vanishes on all words of positive bar length as
  soon as it vanishes on those that are *sorted*, i.e. in which at every edge the letters occur
  in weakly increasing order of track labels.

The sorted words are the basis of the tensor product of the bar complexes of the tracks, and
the projection to them is the Alexander-Whitney map; this is used in `TensorModel.lean`.
-/

namespace ExoticS4.PlanarHom

theorem endAt?_mid {α : Type*} (s : Bool) (p q : List α) (a b b' c : α) :
    endAt? s (p ++ a :: b' :: c :: q) = endAt? s (p ++ a :: b :: c :: q) := by
  cases s
  · cases p <;> rfl
  · simp [endAt?, view, List.head?_reverse]

theorem eraseIdx_mid {α : Type*} (p l : List α) (a b : α) :
    (p ++ a :: b :: l).eraseIdx (p.length + 1) = p ++ a :: l := by
  rw [List.eraseIdx_append_of_length_le (by omega)]
  simp

theorem isChain_mid {α : Type*} {R : α → α → Prop} {p q : List α} {a b c : α} :
    (p ++ a :: b :: c :: q).IsChain R ↔
      (p ++ [a]).IsChain R ∧ R a b ∧ R b c ∧ (c :: q).IsChain R := by
  rw [List.isChain_split, List.isChain_cons_cons, List.isChain_cons_cons]

namespace Spine

variable {E : Type*} {S : Spine E} (τ : ∀ e, Fin (S.k e) → ℕ)

/-- Every matching of the word pairs feet with the same label. -/
def Word.Preserves (w : S.Word) : Prop := ∀ e, ∀ m ∈ w.bar e, m.Preserves (τ e)

/-- At every edge the letters occur in weakly increasing order of labels.  These words form
the basis of the tensor product of the bar complexes of the separate tracks. -/
def Word.Sorted (w : S.Word) : Prop := ∀ e, AdjSorted (letterLabel (τ e)) (w.bar e)

/-- The letters at positions `i`, `i + 1` of the bar at `e` are flips in different tracks. -/
def CrossAt (w : S.Word) (e : E) (i : ℕ) : Prop :=
  ∃ p a b c q, w.bar e = p ++ a :: b :: c :: q ∧ i = p.length + 1 ∧
    letterLabel (τ e) a b ≠ letterLabel (τ e) b c

variable [DecidableEq E]

/-- The internal bar face at position `i` of the bar at `e`: the basis word of the cut complex
with entry `i` deleted and the product of the two adjacent letters in its place.  When the two
letters lie in different tracks, the product is the basis element of bidegree `(1, 1)` in the two
tracks, so the face is determined by the remaining bars and the position. -/
def crossFace (w : S.Word) (e : E) (i : ℕ) : S.Bars × E × ℕ :=
  (Function.update w.bar e ((w.bar e).eraseIdx i), e, i)

/-- Replace the bar at one edge, keeping its two ends. -/
def Word.replace (w : S.Word) (e : E) (l : List (Matching (S.k e))) (hl : l ≠ [])
    (hchain : l.IsChain Matching.IsFlip) (hend : ∀ s, endAt? s l = endAt? s (w.bar e)) :
    S.Word where
  bar := Function.update w.bar e l
  ne_nil e' := by
    by_cases h : e' = e
    · subst h; simpa using hl
    · simpa [Function.update_of_ne h] using w.ne_nil e'
  chain e' := by
    by_cases h : e' = e
    · subst h; simpa using hchain
    · simpa [Function.update_of_ne h] using w.chain e'
  digon := by
    have key : ∀ x, S.endMap (Function.update w.bar e l) x = S.endMap w.bar x := by
      rintro ⟨⟨e', s⟩, i⟩
      by_cases h : e' = e
      · subst h
        simp only [endMap, endFun, Function.update_self, hend]
      · simp only [endMap, Function.update_of_ne h]
    intro x
    rw [key, key]
    exact w.digon x

variable {τ} (hτ : ∀ e, NonInterleaving (τ e))

/-- **Exchange two adjacent letters in different tracks.** -/
noncomputable def Word.swap (w : S.Word) (hw : w.Preserves τ) (e : E) (p q : List (Matching (S.k e)))
    (a b c : Matching (S.k e)) (hbar : w.bar e = p ++ a :: b :: c :: q)
    (hne : letterLabel (τ e) a b ≠ letterLabel (τ e) b c) : S.Word :=
  have ha : a.Preserves (τ e) := hw e a (by rw [hbar]; simp)
  have hb : b.Preserves (τ e) := hw e b (by rw [hbar]; simp)
  have hc : c.Preserves (τ e) := hw e c (by rw [hbar]; simp)
  have hch := isChain_mid.1 (hbar ▸ w.chain e)
  w.replace e (p ++ a :: swapMid (hτ e) a c (letterLabel (τ e) b c) ha hc :: c :: q) (by simp)
    (isChain_mid.2 ⟨hch.1,
      isFlip_swapMid_left (hτ e) ha hc hb hch.2.1 hch.2.2.1 rfl hne,
      isFlip_swapMid_right (hτ e) ha hc hb hch.2.1 hch.2.2.1 rfl hne, hch.2.2.2⟩)
    (fun s => by rw [hbar]; exact endAt?_mid s p q a _ _ c)

theorem Word.swap_bar (w : S.Word) (hw : w.Preserves τ) (e : E)
    (p q : List (Matching (S.k e))) (a b c : Matching (S.k e))
    (hbar : w.bar e = p ++ a :: b :: c :: q)
    (hne : letterLabel (τ e) a b ≠ letterLabel (τ e) b c) :
    (w.swap hτ hw e p q a b c hbar hne).bar = Function.update w.bar e
      (p ++ a :: swapMid (hτ e) a c (letterLabel (τ e) b c) (hw e a (by rw [hbar]; simp))
        (hw e c (by rw [hbar]; simp)) :: c :: q) :=
  rfl

theorem Word.swap_preserves (w : S.Word) (hw : w.Preserves τ) (e : E)
    (p q : List (Matching (S.k e))) (a b c : Matching (S.k e))
    (hbar : w.bar e = p ++ a :: b :: c :: q)
    (hne : letterLabel (τ e) a b ≠ letterLabel (τ e) b c) :
    (w.swap hτ hw e p q a b c hbar hne).Preserves τ := by
  intro e' m hm
  rw [Word.swap_bar] at hm
  by_cases h : e' = e
  · subst h
    simp only [Function.update_self, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | rfl | rfl | hm
    · exact hw e' m (by rw [hbar]; simp [hm])
    · exact hw e' m (by rw [hbar]; simp)
    · exact swapMid_preserves _ _ _
    · exact hw e' m (by rw [hbar]; simp)
    · exact hw e' m (by rw [hbar]; simp [hm])
  · rw [Function.update_of_ne h] at hm
    exact hw e' m hm

/-- **The words sharing a cross-track internal face** (the two factorizations of the product of
two commuting letters): if a label-preserving word `w'` has the same cross-track internal face as
`w` at the pair of letters `a → b → c`, then `w'` is `w` or the exchanged word. -/
theorem Word.crossFace_eq (w w' : S.Word) (hw : w.Preserves τ) (hw' : w'.Preserves τ) (e : E)
    (p q : List (Matching (S.k e))) (a b c : Matching (S.k e))
    (hbar : w.bar e = p ++ a :: b :: c :: q)
    (hne : letterLabel (τ e) a b ≠ letterLabel (τ e) b c) (e' : E) (i' : ℕ)
    (h' : CrossAt τ w' e' i') (hF : crossFace w' e' i' = crossFace w e (p.length + 1)) :
    e' = e ∧ i' = p.length + 1 ∧ (w' = w ∨ w' = w.swap hτ hw e p q a b c hbar hne) := by
  obtain ⟨hbars, he, hi⟩ : _ ∧ e' = e ∧ i' = p.length + 1 := by
    simpa [crossFace, Prod.ext_iff] using hF
  subst he hi
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨p', a', y, c', q', hbar', hlen, -⟩ := h'
  have hoff : ∀ e'', e'' ≠ e' → w'.bar e'' = w.bar e'' := by
    intro e'' hne'
    simpa [Function.update_of_ne hne'] using congrFun hbars e''
  have hon : p' ++ a' :: c' :: q' = p ++ a :: c :: q := by
    have := congrFun hbars e'
    simp only [Function.update_self] at this
    rw [hbar', hbar, hlen, eraseIdx_mid, ← hlen, eraseIdx_mid] at this
    exact this
  obtain ⟨rfl, hrest⟩ := List.append_inj hon (by omega)
  obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ c' = c ∧ q' = q := by simpa using hrest
  have ha : a'.Preserves (τ e') := hw e' a' (by rw [hbar]; simp)
  have hb : b.Preserves (τ e') := hw e' b (by rw [hbar]; simp)
  have hc : c'.Preserves (τ e') := hw e' c' (by rw [hbar]; simp)
  have hy : y.Preserves (τ e') := hw' e' y (by rw [hbar']; simp)
  have hch := isChain_mid.1 (hbar ▸ w.chain e')
  have hch' := isChain_mid.1 (hbar' ▸ w'.chain e')
  rcases eq_or_eq_swapMid (hτ e') ha hc hb hch.2.1 hch.2.2.1 rfl hne hy hch'.2.1 hch'.2.2.1
    with rfl | rfl
  · left
    apply Word.ext
    funext e''
    by_cases h : e'' = e'
    · subst h; rw [hbar, hbar']
    · exact hoff e'' h
  · right
    apply Word.ext
    funext e''
    rw [Word.swap_bar]
    by_cases h : e'' = e'
    · subst h; rw [Function.update_self, hbar']
    · rw [Function.update_of_ne h]; exact hoff e'' h

variable [Fintype E] {R : Type*} [Semiring R]

variable (τ) in
open Classical in
/-- The component of the cut-complex differential of a degree-zero chain of `A` on the basis
words having a product of two letters in different tracks: the signed sum of the internal faces
at all such pairs of adjacent letters. -/
noncomputable def crossBoundary (σ : S.Word → E → ℕ → R) (z : S.Word →₀ R) :
    (S.Bars × E × ℕ) →₀ R :=
  z.sum fun w c => ∑ e, ∑ i ∈ (Finset.range (w.bar e).length).filter fun i => CrossAt τ w e i,
    Finsupp.single (crossFace w e i) (σ w e i * c)

/-- **A degree-zero cocycle of `A` is a shuffle.**  If the cross-track internal faces of the
differential of a chain `z` of label-preserving degree-zero words vanish, the support of `z` is
closed under exchanging adjacent letters in different tracks. -/
theorem mem_support_swap (σ : S.Word → E → ℕ → R) (hσ : ∀ w e i, IsUnit (σ w e i))
    (z : S.Word →₀ R) (hpres : ∀ w ∈ z.support, w.Preserves τ)
    (hz : crossBoundary τ σ z = 0) (w : S.Word) (hw : w ∈ z.support) (e : E)
    (p q : List (Matching (S.k e))) (a b c : Matching (S.k e))
    (hbar : w.bar e = p ++ a :: b :: c :: q)
    (hne : letterLabel (τ e) a b ≠ letterLabel (τ e) b c) :
    w.swap hτ (hpres w hw) e p q a b c hbar hne ∈ z.support := by
  classical
  by_contra hnot
  have key : ∀ w' ∈ z.support, ∀ e' i', CrossAt τ w' e' i' →
      crossFace w' e' i' = crossFace w e (p.length + 1) →
      w' = w ∧ e' = e ∧ i' = p.length + 1 := by
    intro w' hw' e' i' hc hF
    obtain ⟨he, hi, hww⟩ := Word.crossFace_eq hτ w w' (hpres w hw) (hpres w' hw') e p q a b c
      hbar hne e' i' hc hF
    rcases hww with rfl | rfl
    · exact ⟨rfl, he, hi⟩
    · exact absurd hw' hnot
  have h0 : crossBoundary τ σ z (crossFace w e (p.length + 1)) = 0 := by rw [hz]; rfl
  rw [crossBoundary, Finsupp.sum, Finset.sum_apply', Finset.sum_eq_single w] at h0
  · rw [Finset.sum_apply', Finset.sum_eq_single e] at h0
    · rw [Finset.sum_apply', Finset.sum_eq_single (p.length + 1)] at h0
      · rw [Finsupp.single_eq_same] at h0
        exact (Finsupp.mem_support_iff.1 hw) ((hσ _ _ _).mul_right_eq_zero.1 h0)
      · intro i' hi' hne'
        have : crossFace w e i' ≠ crossFace w e (p.length + 1) := fun h =>
          hne' (key w hw e i' (Finset.mem_filter.1 hi').2 h).2.2
        simp [this]
      · intro hmem
        refine (hmem (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, p, a, b, c, q, hbar, rfl,
          hne⟩)).elim
        rw [hbar]; simp
    · intro e' _ hne'
      rw [Finset.sum_apply']
      refine Finset.sum_eq_zero fun i' hi' => ?_
      have : crossFace w e' i' ≠ crossFace w e (p.length + 1) := fun h =>
        hne' (key w hw e' i' (Finset.mem_filter.1 hi').2 h).2.1
      simp [this]
    · intro hmem
      exact (hmem (Finset.mem_univ e)).elim
  · intro w' hw' hne'
    rw [Finset.sum_apply']
    refine Finset.sum_eq_zero fun e' _ => ?_
    rw [Finset.sum_apply']
    refine Finset.sum_eq_zero fun i' hi' => ?_
    have : crossFace w' e' i' ≠ crossFace w e (p.length + 1) := fun h =>
      hne' (key w' hw' e' i' (Finset.mem_filter.1 hi').2 h).1
    simp [this]
  · intro hmem
    exact absurd hw hmem

variable (τ) in
/-- The total weight of a word; it decreases under exchange of an adjacent inversion. -/
noncomputable def Word.weight (w : S.Word) : ℕ := ∑ e, barWeight (letterLabel (τ e)) (w.bar e)

theorem Word.weight_swap (w : S.Word) (hw : w.Preserves τ) (e : E)
    (p q : List (Matching (S.k e))) (a b c : Matching (S.k e))
    (hbar : w.bar e = p ++ a :: b :: c :: q)
    (hlt : letterLabel (τ e) b c < letterLabel (τ e) a b) :
    (w.swap hτ hw e p q a b c hbar (ne_of_gt hlt)).weight τ < w.weight τ := by
  have ha : a.Preserves (τ e) := hw e a (by rw [hbar]; simp)
  have hb : b.Preserves (τ e) := hw e b (by rw [hbar]; simp)
  have hc : c.Preserves (τ e) := hw e c (by rw [hbar]; simp)
  have hch := isChain_mid.1 (hbar ▸ w.chain e)
  have e1 : barWeight (letterLabel (τ e)) (w.bar e) =
      barWeight (letterLabel (τ e)) (p ++ a :: b :: c :: q) := congrArg _ hbar
  refine Finset.sum_lt_sum (fun e' _ => ?_) ⟨e, Finset.mem_univ e, ?_⟩
  · by_cases h : e' = e
    · subst h
      rw [Word.swap_bar, Function.update_self, e1]
      exact (barWeight_swap
        (letterLabel_swapMid_left (hτ e') ha hc hb hch.2.1 hch.2.2.1 rfl (ne_of_gt hlt))
        (letterLabel_swapMid_right (hτ e') ha hc hb hch.2.1 hch.2.2.1 rfl (ne_of_gt hlt))
        hlt q p).le
    · rw [Word.swap_bar, Function.update_of_ne h]
  · rw [Word.swap_bar, Function.update_self, e1]
    exact barWeight_swap
      (letterLabel_swapMid_left (hτ e) ha hc hb hch.2.1 hch.2.2.1 rfl (ne_of_gt hlt))
      (letterLabel_swapMid_right (hτ e) ha hc hb hch.2.1 hch.2.2.1 rfl (ne_of_gt hlt))
      hlt q p

include hτ in
/-- **Reduction to sorted words.**  Let `z` be a chain of label-preserving degree-zero words
whose differential has vanishing cross-track internal faces.  If every *sorted* word in the
support of `z` has all bars of length zero (one matching per edge), so does every word in the
support. -/
theorem bar_length_of_sorted (σ : S.Word → E → ℕ → R) (hσ : ∀ w e i, IsUnit (σ w e i))
    (z : S.Word →₀ R) (hpres : ∀ w ∈ z.support, w.Preserves τ)
    (hz : crossBoundary τ σ z = 0)
    (hsorted : ∀ w ∈ z.support, w.Sorted τ → ∀ e, (w.bar e).length = 1) :
    ∀ w ∈ z.support, ∀ e, (w.bar e).length = 1 := by
  suffices H : ∀ n, ∀ w ∈ z.support, w.weight τ = n → ∀ e, (w.bar e).length = 1 from
    fun w hw => H _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hn
    by_cases hs : w.Sorted τ
    · exact hsorted w hw hs
    · simp only [Word.Sorted, not_forall] at hs
      obtain ⟨e, he⟩ := hs
      obtain ⟨p, a, b, c, q, hbar, hlt⟩ := exists_inversion he
      have hmem := mem_support_swap hτ σ hσ z hpres hz w hw e p q a b c hbar (ne_of_gt hlt)
      have hwt := Word.weight_swap hτ w (hpres w hw) e p q a b c hbar hlt
      have := ih _ (hn ▸ hwt) _ hmem rfl e
      rw [Word.swap_bar, Function.update_self] at this
      simp at this
      omega

end Spine

end ExoticS4.PlanarHom
