/-
Cyclically reduced words, conjugacy criterion, cyclic length, non-self-inverseness,
torsion-freeness, power conjugacy, and unique roots in free groups.
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Tactic.Group

/-!
# Cyclically reduced words and conjugacy in free groups

This file develops the combinatorial theory of cyclically reduced words and conjugacy in
`FreeGroup α`, supporting Paper X, Proposition 7.2 (l. 4016–4114) and
`blueprint/notes-B-sec6-7.md` §C.10.

## Main declarations

* `IsCyclicallyReduced`: alias for `FreeGroup.IsCyclicallyReduced`, together with
  characterizations via boundary non-cancellation (`isCyclicallyReduced_iff_head_getLast`),
  all cyclic rotations being reduced (`isCyclicallyReduced_iff_forall_rotated_reduced`),
  and invariance under inversion (`isCyclicallyReduced_invRev`), rotation
  (`isCyclicallyReduced_rotate`), doubling (`isCyclicallyReduced_append_self`), and
  iterated concatenation (`wordPow`, `isCyclicallyReduced_pow`).
* `cyclicReduce`: strips matching inverse prefix/suffix pairs from `FreeGroup.reduce L`,
  returning `(p, w)` with `IsCyclicallyReduced w` and
  `FreeGroup.mk L = FreeGroup.mk p * FreeGroup.mk w * (FreeGroup.mk p)⁻¹`.
* `isConj_iff_isRotated_of_isCyclicallyReduced` and `isConj_iff_cyclicReduce_isRotated`:
  two cyclically reduced words represent conjugate elements of `FreeGroup α` if and only if
  they are cyclic rotations of each other.
* `cyclicLength`: the length of the cyclically reduced core of an element, shown to be a
  conjugacy invariant (`cyclicLength_conj`), equal to the minimum reduced-word length in the
  conjugacy class (`cyclicLength_le_length_toWord_of_isConj`), invariant under inversion
  (`cyclicLength_inv`), and multiplicative on integer powers (`cyclicLength_pow`,
  `cyclicLength_zpow`).
* `eq_one_of_isConj_inv`: no nontrivial element of a free group is conjugate to its inverse.
* `torsionFree_freeGroup`, `zpow_eq_one_iff`, `isConj_zpow_iff`, `eq_of_pow_eq_pow`,
  `eq_of_zpow_eq_zpow`: torsion-freeness, distinctness of conjugacy classes of powers of a
  nontrivial element, and unique extraction of roots in `FreeGroup α`.
-/

@[expose] public section

namespace ExoticS4.FreeGroupCyclicallyReduced

universe u

variable {α : Type u}

/-! ### Cyclically reduced words -/

/-- A word `L : List (α × Bool)` is cyclically reduced if it is reduced (`FreeGroup.IsReduced L`)
and its first and last letters do not cancel across the wrap-around boundary. -/
abbrev IsCyclicallyReduced (L : List (α × Bool)) : Prop :=
  FreeGroup.IsCyclicallyReduced L

/-- Helper relation on adjacent letters in a reduced word: they are not formal inverses. -/
private abbrev adjRel (a b : α × Bool) : Prop :=
  a.1 = b.1 → a.2 = b.2

private theorem adjRel_symm {a b : α × Bool} (h : adjRel a b) : adjRel b a :=
  fun h1 => (h h1.symm).symm

private theorem adjRel_iff_ne_inv {a b : α × Bool} :
    adjRel a b ↔ a ≠ (b.1, !b.2) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases a2 <;> cases b2 <;> simp [adjRel]

private theorem adjRel_inv_inv {a b : α × Bool} :
    adjRel (b.1, !b.2) (a.1, !a.2) ↔ adjRel a b := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases a2 <;> cases b2 <;> simp [adjRel, eq_comm]

theorem isCyclicallyReduced_iff {L : List (α × Bool)} :
    IsCyclicallyReduced L ↔
      FreeGroup.IsReduced L ∧ ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a.1 = b.1 → a.2 = b.2 :=
  Iff.rfl

theorem isCyclicallyReduced_nil : IsCyclicallyReduced ([] : List (α × Bool)) :=
  FreeGroup.IsCyclicallyReduced.nil

theorem isCyclicallyReduced_singleton (x : α × Bool) : IsCyclicallyReduced [x] :=
  FreeGroup.IsCyclicallyReduced.singleton

theorem isCyclicallyReduced_cons_append_iff {a b : α × Bool} {L : List (α × Bool)} :
    IsCyclicallyReduced (b :: L ++ [a]) ↔
      FreeGroup.IsReduced (b :: L ++ [a]) ∧ (a.1 = b.1 → a.2 = b.2) :=
  FreeGroup.isCyclicallyReduced_cons_append_iff

/-- A word is cyclically reduced iff it is reduced and whenever it is nonempty its first letter
is not the formal inverse of its last letter. -/
theorem isCyclicallyReduced_iff_head_getLast {L : List (α × Bool)} :
    IsCyclicallyReduced L ↔
      FreeGroup.IsReduced L ∧
        ∀ (h : L ≠ []), L.head h ≠ ((L.getLast h).1, !(L.getLast h).2) := by
  rw [isCyclicallyReduced_iff]
  refine and_congr_right fun _ => ⟨fun h hne => ?_, fun h a ha b hb => ?_⟩
  · have hlast : L.getLast hne ∈ L.getLast? := by
      rw [List.getLast?_eq_some_getLast hne]
      exact Option.mem_some_self _
    have hhead : L.head hne ∈ L.head? := by
      rw [List.head?_eq_some_head hne]
      exact Option.mem_some_self _
    exact adjRel_iff_ne_inv.mp (adjRel_symm (h _ hlast _ hhead))
  · have hne : L ≠ [] := by
      rintro rfl
      simp at hb
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
    rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hb
    subst ha hb
    exact adjRel_symm (adjRel_iff_ne_inv.mpr (h hne))

/-- Concatenation of two words is reduced iff each is reduced and their boundary letters do not
cancel. -/
theorem isReduced_append_iff {L₁ L₂ : List (α × Bool)} :
    FreeGroup.IsReduced (L₁ ++ L₂) ↔
      FreeGroup.IsReduced L₁ ∧ FreeGroup.IsReduced L₂ ∧
        ∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, a.1 = b.1 → a.2 = b.2 :=
  List.isChain_append

/-- Word inversion preserves reducedness. -/
theorem isReduced_invRev_iff {L : List (α × Bool)} :
    FreeGroup.IsReduced (FreeGroup.invRev L) ↔ FreeGroup.IsReduced L := by
  have hmap : FreeGroup.invRev L = (L.map fun g => (g.1, !g.2)).reverse := by
    simp [FreeGroup.invRev]
  rw [hmap, FreeGroup.IsReduced, FreeGroup.IsReduced, List.isChain_reverse, List.isChain_map]
  have hrel : (fun a b : α × Bool => (b.1 = a.1 → (!b.2) = (!a.2))) =
      (fun a b : α × Bool => (a.1 = b.1 → a.2 = b.2)) := by
    funext a b
    exact propext (adjRel_inv_inv (a := a) (b := b))
  rw [hrel]

theorem isReduced_invRev {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) :=
  isReduced_invRev_iff.mpr h

/-- Word inversion preserves cyclic reduction. -/
theorem isCyclicallyReduced_invRev {L : List (α × Bool)} (h : IsCyclicallyReduced L) :
    IsCyclicallyReduced (FreeGroup.invRev L) := by
  rw [isCyclicallyReduced_iff] at h ⊢
  refine ⟨isReduced_invRev h.1, fun a ha b hb => ?_⟩
  have hrev : FreeGroup.invRev L = (L.map fun g => (g.1, !g.2)).reverse := by
    simp [FreeGroup.invRev]
  rw [hrev, List.getLast?_reverse, List.head?_map] at ha
  rw [hrev, List.head?_reverse, List.getLast?_map] at hb
  rcases Option.mem_map.mp ha with ⟨a', ha', rfl⟩
  rcases Option.mem_map.mp hb with ⟨b', hb', rfl⟩
  exact adjRel_inv_inv.mpr (h.2 b' hb' a' ha')

theorem isCyclicallyReduced_invRev_iff {L : List (α × Bool)} :
    IsCyclicallyReduced (FreeGroup.invRev L) ↔ IsCyclicallyReduced L :=
  ⟨fun h => by simpa [FreeGroup.invRev_invRev] using isCyclicallyReduced_invRev h,
    isCyclicallyReduced_invRev⟩

/-- Rotating a cyclically reduced word by one step preserves cyclic reduction. -/
theorem isCyclicallyReduced_rotate_one {L : List (α × Bool)} (h : IsCyclicallyReduced L) :
    IsCyclicallyReduced (L.rotate 1) := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · rw [List.rotate_cons_succ, List.rotate_zero, isCyclicallyReduced_cons_append_iff]
    rw [isCyclicallyReduced_iff] at h
    have hred : FreeGroup.IsReduced (b :: t) := h.1.infix ⟨[a], [], by simp⟩
    have hab : adjRel a b := (FreeGroup.isReduced_cons_cons.mp h.1).1
    have hlast : ∀ c ∈ (b :: t).getLast?, adjRel c a := by
      intro c hc
      apply h.2 c _ a (by simp)
      simpa using hc
    refine ⟨?_, hab⟩
    rw [isReduced_append_iff]
    refine ⟨hred, FreeGroup.IsReduced.singleton, fun c hc d hd => ?_⟩
    simp only [List.head?_cons, Option.mem_some_iff] at hd
    subst hd
    exact hlast c hc

/-- Any rotation of a cyclically reduced word is cyclically reduced. -/
theorem isCyclicallyReduced_rotate {L : List (α × Bool)} (h : IsCyclicallyReduced L) (n : ℕ) :
    IsCyclicallyReduced (L.rotate n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate]
    exact isCyclicallyReduced_rotate_one ih

/-- Cyclic reduction is invariant under `List.IsRotated`. -/
theorem isCyclicallyReduced_of_isRotated {L L' : List (α × Bool)}
    (hrot : L.IsRotated L') (h : IsCyclicallyReduced L) : IsCyclicallyReduced L' := by
  rcases hrot with ⟨n, rfl⟩
  exact isCyclicallyReduced_rotate h n

theorem isCyclicallyReduced_isRotated_iff {L L' : List (α × Bool)} (hrot : L.IsRotated L') :
    IsCyclicallyReduced L ↔ IsCyclicallyReduced L' :=
  ⟨isCyclicallyReduced_of_isRotated hrot, isCyclicallyReduced_of_isRotated hrot.symm⟩

/-- A word is cyclically reduced if and only if every cyclic rotation of it is reduced. -/
theorem isCyclicallyReduced_iff_forall_rotated_reduced {L : List (α × Bool)} :
    IsCyclicallyReduced L ↔ ∀ L', L.IsRotated L' → FreeGroup.IsReduced L' := by
  constructor
  · intro h L' hrot
    exact (isCyclicallyReduced_of_isRotated hrot h).isReduced
  · intro h
    rw [isCyclicallyReduced_iff]
    refine ⟨h L (List.IsRotated.refl L), ?_⟩
    rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp
    · simp
    · intro c hc d hd
      have hne : (a :: b :: t) ≠ [] := List.cons_ne_nil _ _
      have hrot : (a :: b :: t).IsRotated ((a :: b :: t).getLast hne :: (a :: b :: t).dropLast) :=
        (List.IsRotated.cons_getLast_dropLast (a :: b :: t) hne).symm
      have hred : FreeGroup.IsReduced ((a :: b :: t).getLast hne :: (a :: b :: t).dropLast) :=
        h _ hrot
      have hdrop : (a :: b :: t).dropLast = a :: (b :: t).dropLast := by
        simp [List.dropLast_cons_of_ne_nil]
      rw [hdrop, FreeGroup.isReduced_cons_cons] at hred
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hc
      simp only [List.head?_cons, Option.mem_some_iff] at hd
      subst hc hd
      exact hred.1

/-- The `n`-fold concatenation of a word `w`. -/
def wordPow (w : List (α × Bool)) (n : ℕ) : List (α × Bool) :=
  (List.replicate n w).flatten

@[simp]
theorem wordPow_zero (w : List (α × Bool)) : wordPow w 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_one (w : List (α × Bool)) : wordPow w 1 = w := by
  simp [wordPow]

theorem wordPow_succ (w : List (α × Bool)) (n : ℕ) :
    wordPow w (n + 1) = w ++ wordPow w n := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_succ' (w : List (α × Bool)) (n : ℕ) :
    wordPow w (n + 1) = wordPow w n ++ w := by
  simp [wordPow, List.replicate_succ']

@[simp]
theorem length_wordPow (w : List (α × Bool)) (n : ℕ) :
    (wordPow w n).length = n * w.length := by
  simp [wordPow]

@[simp]
theorem mk_wordPow (w : List (α × Bool)) (n : ℕ) :
    FreeGroup.mk (wordPow w n) = (FreeGroup.mk w) ^ n := by
  induction n with
  | zero => simp [FreeGroup.one_eq_mk]
  | succ n ih =>
    rw [wordPow_succ', ← FreeGroup.mul_mk, ih, pow_succ]

theorem invRev_wordPow (w : List (α × Bool)) (n : ℕ) :
    FreeGroup.invRev (wordPow w n) = wordPow (FreeGroup.invRev w) n := by
  induction n with
  | zero => simp [FreeGroup.invRev]
  | succ n ih =>
    rw [wordPow_succ, FreeGroup.invRev_append, ih, wordPow_succ']

/-- For any cyclically reduced word `w`, the `n`-fold concatenation `wordPow w n` is
cyclically reduced. -/
theorem isCyclicallyReduced_pow {w : List (α × Bool)} (h : IsCyclicallyReduced w) (n : ℕ) :
    IsCyclicallyReduced (wordPow w n) :=
  h.flatten_replicate n

/-- For any cyclically reduced word `w`, its square `w ++ w` is cyclically reduced. -/
theorem isCyclicallyReduced_append_self {w : List (α × Bool)} (h : IsCyclicallyReduced w) :
    IsCyclicallyReduced (w ++ w) := by
  simpa [wordPow] using isCyclicallyReduced_pow h 2

/-! ### Cyclic reduction algorithm -/

section CyclicReduce

variable [DecidableEq α]

/-- Cyclic reduction of a word `L`: first freely reduce `L`, then strip matching inverse
prefix/suffix pairs, returning `(p, w)` where `w` is cyclically reduced and
`FreeGroup.reduce L = p ++ w ++ FreeGroup.invRev p`. -/
def cyclicReduce (L : List (α × Bool)) : List (α × Bool) × List (α × Bool) :=
  let R := FreeGroup.reduce L
  (FreeGroup.reduceCyclically.conjugator R, FreeGroup.reduceCyclically R)

@[simp]
theorem cyclicReduce_nil : cyclicReduce ([] : List (α × Bool)) = ([], []) := by
  simp [cyclicReduce]

@[simp]
theorem cyclicReduce_singleton (x : α × Bool) : cyclicReduce [x] = ([], [x]) := by
  simp [cyclicReduce]

@[simp]
theorem cyclicReduce_reduce (L : List (α × Bool)) :
    cyclicReduce (FreeGroup.reduce L) = cyclicReduce L := by
  simp [cyclicReduce]

theorem cyclicReduce_eq_of_mk_eq {L₁ L₂ : List (α × Bool)}
    (h : FreeGroup.mk L₁ = FreeGroup.mk L₂) : cyclicReduce L₁ = cyclicReduce L₂ := by
  simp [cyclicReduce, FreeGroup.reduce.sound h]

theorem cyclicReduce_toWord_mk (L : List (α × Bool)) :
    cyclicReduce (FreeGroup.mk L).toWord = cyclicReduce L := by
  simp [cyclicReduce]

/-- The second component of `cyclicReduce L` is cyclically reduced. -/
theorem isCyclicallyReduced_cyclicReduce (L : List (α × Bool)) :
    IsCyclicallyReduced (cyclicReduce L).2 := by
  exact FreeGroup.reduceCyclically.isCyclicallyReduced
    (FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem)

/-- Decomposition of `FreeGroup.reduce L` via `cyclicReduce L`. -/
theorem cyclicReduce_append_invRev (L : List (α × Bool)) :
    (cyclicReduce L).1 ++ (cyclicReduce L).2 ++ FreeGroup.invRev (cyclicReduce L).1 =
      FreeGroup.reduce L :=
  FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically (FreeGroup.reduce L)

/-- Every word is conjugate in `FreeGroup α` to its cyclically reduced core via the stripped
prefix. -/
theorem mk_cyclicReduce (L : List (α × Bool)) :
    FreeGroup.mk L =
      FreeGroup.mk (cyclicReduce L).1 * FreeGroup.mk (cyclicReduce L).2 *
        (FreeGroup.mk (cyclicReduce L).1)⁻¹ := by
  rw [← FreeGroup.reduce.self (L := L), ← cyclicReduce_append_invRev L]
  simp [FreeGroup.inv_mk]

theorem isConj_mk_cyclicReduce (L : List (α × Bool)) :
    IsConj (FreeGroup.mk L) (FreeGroup.mk (cyclicReduce L).2) := by
  refine (isConj_iff.mpr ⟨(FreeGroup.mk (cyclicReduce L).1)⁻¹, ?_⟩)
  rw [mk_cyclicReduce L]
  group

theorem isConj_cyclicReduce_toWord (g : FreeGroup α) :
    IsConj g (FreeGroup.mk (cyclicReduce g.toWord).2) := by
  simpa [FreeGroup.mk_toWord] using isConj_mk_cyclicReduce g.toWord

theorem length_reduce_eq_cyclicReduce (L : List (α × Bool)) :
    (FreeGroup.reduce L).length =
      2 * (cyclicReduce L).1.length + (cyclicReduce L).2.length := by
  have h := congrArg List.length (cyclicReduce_append_invRev L)
  simp only [List.length_append, FreeGroup.invRev_length] at h
  omega

/-- The cyclically reduced core is no longer than the freely reduced word. -/
theorem length_cyclicReduce_le (L : List (α × Bool)) :
    (cyclicReduce L).2.length ≤ (FreeGroup.reduce L).length := by
  have h := length_reduce_eq_cyclicReduce L
  omega

private theorem reduceCyclically_eq_of_isCyclicallyReduced {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) :
    FreeGroup.reduceCyclically L = L ∧ FreeGroup.reduceCyclically.conjugator L = [] := by
  cases L using List.bidirectionalRec with
  | nil => simp
  | singleton x => simp
  | cons_append a l b =>
    rw [← List.cons_append, isCyclicallyReduced_cons_append_iff] at h
    have hnot : ¬ (b.1 = a.1 ∧ (!b.2) = a.2) := by
      rintro ⟨h1, h2⟩
      have := h.2 h1
      rw [← h2] at this
      exact Bool.not_ne_self b.2 this.symm
    rw [FreeGroup.reduceCyclically.cons_append, FreeGroup.reduceCyclically.conjugator.cons_append,
      ite_eq_right (fun h => absurd h hnot), ite_eq_right (fun h => absurd h hnot)]
    exact ⟨rfl, rfl⟩

/-- If `L` is already cyclically reduced, `cyclicReduce L` leaves it unchanged with empty
conjugator. -/
theorem cyclicReduce_eq_of_isCyclicallyReduced {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) : cyclicReduce L = ([], L) := by
  have hred : FreeGroup.reduce L = L := h.isReduced.reduce_eq
  have hpair := reduceCyclically_eq_of_isCyclicallyReduced h
  simp [cyclicReduce, hred, hpair.1, hpair.2]

/-- The cyclically reduced core has the same length as `FreeGroup.reduce L` iff
`FreeGroup.reduce L` is already cyclically reduced. -/
theorem length_cyclicReduce_eq_iff (L : List (α × Bool)) :
    (cyclicReduce L).2.length = (FreeGroup.reduce L).length ↔
      IsCyclicallyReduced (FreeGroup.reduce L) := by
  constructor
  · intro hlen
    have hsum := length_reduce_eq_cyclicReduce L
    have hp0 : (cyclicReduce L).1.length = 0 := by omega
    have hpnil : (cyclicReduce L).1 = [] := List.length_eq_zero_iff.mp hp0
    have heq : (cyclicReduce L).2 = FreeGroup.reduce L := by
      have h := cyclicReduce_append_invRev L
      simpa [hpnil, FreeGroup.invRev] using h
    rw [← heq]
    exact isCyclicallyReduced_cyclicReduce L
  · intro hcr
    have h := cyclicReduce_eq_of_isCyclicallyReduced hcr
    rw [cyclicReduce_reduce] at h
    rw [h]

/-- The cyclically reduced core of `L` is empty iff `L` represents the identity element. -/
theorem cyclicReduce_snd_eq_nil_iff (L : List (α × Bool)) :
    (cyclicReduce L).2 = [] ↔ FreeGroup.mk L = 1 := by
  constructor
  · intro hnil
    rw [mk_cyclicReduce L, hnil, ← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel]
  · intro h1
    have hred : FreeGroup.reduce L = [] := by
      simpa [FreeGroup.one_eq_mk] using FreeGroup.reduce.sound h1
    simp [cyclicReduce, hred]

private theorem reduceCyclically_invRev (L : List (α × Bool)) :
    FreeGroup.reduceCyclically (FreeGroup.invRev L) =
      FreeGroup.invRev (FreeGroup.reduceCyclically L) ∧
    FreeGroup.reduceCyclically.conjugator (FreeGroup.invRev L) =
      FreeGroup.reduceCyclically.conjugator L := by
  induction L using List.bidirectionalRec with
  | nil => simp [FreeGroup.invRev]
  | singleton x => simp [FreeGroup.invRev]
  | cons_append a l b ih =>
    have hinv : FreeGroup.invRev (a :: (l ++ [b])) =
        (b.1, !b.2) :: (FreeGroup.invRev l ++ [(a.1, !a.2)]) := by
      simp [FreeGroup.invRev]
    rw [hinv, FreeGroup.reduceCyclically.cons_append, FreeGroup.reduceCyclically.cons_append,
      FreeGroup.reduceCyclically.conjugator.cons_append,
      FreeGroup.reduceCyclically.conjugator.cons_append]
    dsimp only
    have hcond : (a.1 = b.1 ∧ (!(!a.2)) = (!b.2)) ↔ (b.1 = a.1 ∧ (!b.2) = a.2) := by
      cases a.2 <;> cases b.2 <;> simp [eq_comm]
    split_ifs with h1 h2 h3
    · have hb : (b.1, !b.2) = a := Prod.ext h2.1 h2.2
      exact ⟨ih.1, by rw [hb, ih.2]⟩
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · exact ⟨by simpa using hinv.symm, rfl⟩

/-- `cyclicReduce` commutes with word inversion on the core and preserves the conjugator. -/
theorem cyclicReduce_invRev (L : List (α × Bool)) :
    cyclicReduce (FreeGroup.invRev L) =
      ((cyclicReduce L).1, FreeGroup.invRev (cyclicReduce L).2) := by
  simp only [cyclicReduce, FreeGroup.reduce_invRev]
  have h := reduceCyclically_invRev (FreeGroup.reduce L)
  exact Prod.ext h.2 h.1

theorem cyclicReduce_toWord_inv (g : FreeGroup α) :
    cyclicReduce g⁻¹.toWord =
      ((cyclicReduce g.toWord).1, FreeGroup.invRev (cyclicReduce g.toWord).2) := by
  rw [FreeGroup.toWord_inv, cyclicReduce_invRev]

end CyclicReduce

/-! ### Conjugacy criterion in free groups -/

/-- Rotated words represent conjugate elements in `FreeGroup α`. -/
theorem isConj_of_isRotated {u v : List (α × Bool)} (h : u.IsRotated v) :
    IsConj (FreeGroup.mk u) (FreeGroup.mk v) := by
  rcases h with ⟨n, rfl⟩
  rw [List.rotate_eq_drop_append_take_mod, isConj_iff]
  set a := u.take (n % u.length)
  set b := u.drop (n % u.length)
  have hab : a ++ b = u := List.take_append_drop _ u
  refine ⟨(FreeGroup.mk a)⁻¹, ?_⟩
  rw [← hab]
  simp only [← FreeGroup.mul_mk]
  group

private theorem mk_conj_singleton_cons {x : α × Bool} {u' : List (α × Bool)} :
    FreeGroup.mk [x] * FreeGroup.mk ((x.1, !x.2) :: u') * (FreeGroup.mk [x])⁻¹ =
      FreeGroup.mk (u' ++ [(x.1, !x.2)]) := by
  have hinv : FreeGroup.mk [(x.1, !x.2)] = (FreeGroup.mk [x])⁻¹ := by
    rw [FreeGroup.inv_mk]
    simp [FreeGroup.invRev]
  rw [show (x.1, !x.2) :: u' = [(x.1, !x.2)] ++ u' from rfl,
    ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hinv]
  group

private theorem mk_conj_singleton_concat {x : α × Bool} {u' : List (α × Bool)} :
    FreeGroup.mk [x] * FreeGroup.mk (u' ++ [x]) * (FreeGroup.mk [x])⁻¹ =
      FreeGroup.mk (x :: u') := by
  rw [show x :: u' = [x] ++ u' from rfl, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  group

private theorem isRotated_of_conj_word :
    ∀ (n : ℕ) {L u v : List (α × Bool)},
      L.length = n →
      FreeGroup.IsReduced L →
      IsCyclicallyReduced u →
      IsCyclicallyReduced v →
      FreeGroup.mk L * FreeGroup.mk u * (FreeGroup.mk L)⁻¹ = FreeGroup.mk v →
      u.IsRotated v
  | 0, L, u, v, hlen, _, hu, hv, hconj => by
    classical
    have hL : L = [] := List.length_eq_zero_iff.mp hlen
    subst hL
    simp only [← FreeGroup.one_eq_mk, one_mul, inv_one, mul_one] at hconj
    have heq : u = v := by
      rw [← hu.isReduced.reduce_eq, ← hv.isReduced.reduce_eq]
      exact FreeGroup.reduce.sound hconj
    rw [heq]
  | n + 1, L, u, v, hlen, hL, hu, hv, hconj => by
    classical
    rcases eq_or_ne u [] with rfl | hu_ne
    · simp only [← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel] at hconj
      have hv_nil : v = [] := by
        rw [← hv.isReduced.reduce_eq, ← FreeGroup.reduce_nil]
        exact FreeGroup.reduce.sound hconj.symm
      rw [hv_nil]
    · have hL_ne : L ≠ [] := by
        rintro rfl
        simp at hlen
      -- First rule out the case where `L ++ u ++ invRev L` is already reduced.
      have hnot_red : ¬ FreeGroup.IsReduced (L ++ u ++ FreeGroup.invRev L) := by
        intro hred
        have hmk : FreeGroup.mk (L ++ u ++ FreeGroup.invRev L) = FreeGroup.mk v := by
          simpa [FreeGroup.mul_mk, FreeGroup.inv_mk] using hconj
        have hv_eq : v = L ++ u ++ FreeGroup.invRev L := by
          rw [← hv.isReduced.reduce_eq, ← hred.reduce_eq]
          exact FreeGroup.reduce.sound hmk.symm
        rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, L₁, rfl⟩
        have hhead : a ∈ v.head? := by simp [hv_eq]
        have hlast : (a.1, !a.2) ∈ v.getLast? := by
          have hv_split : v = (a :: L₁ ++ u ++ FreeGroup.invRev L₁) ++ [(a.1, !a.2)] := by
            simp [hv_eq, FreeGroup.invRev, List.append_assoc]
          rw [hv_split, List.getLast?_concat]
          exact Option.mem_some_self _
        have hrel := hv.2 _ hlast _ hhead rfl
        exact Bool.not_ne_self a.2 hrel
      -- Since `u ≠ []`, cancellation must occur at either the `L`/`u` or `u`/`invRev L` boundary.
      have hsplit : ¬ FreeGroup.IsReduced (L ++ u) ∨
          ¬ FreeGroup.IsReduced (u ++ FreeGroup.invRev L) := by
        by_contra hboth
        push Not at hboth
        exact hnot_red (FreeGroup.IsReduced.append_overlap hboth.1 hboth.2 hu_ne)
      -- Split off the last letter `x` of `L`.
      rcases List.eq_nil_or_concat L with rfl | ⟨L', x, rfl⟩
      · exact absurd rfl hL_ne
      rw [List.concat_eq_append] at *
      have hL'_len : L'.length = n := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hL'_red : FreeGroup.IsReduced L' := hL.infix ⟨[], [x], by simp⟩
      rcases hsplit with hLu | huL
      · -- Cancellation between `x` (last letter of `L`) and `b` (first letter of `u`).
        rcases List.exists_cons_of_ne_nil hu_ne with ⟨b, u', rfl⟩
        have hnot_adj : ¬ adjRel x b := by
          intro hadj
          apply hLu
          rw [isReduced_append_iff]
          refine ⟨hL, hu.isReduced, fun c hc d hd => ?_⟩
          simp only [List.getLast?_concat, Option.mem_some_iff] at hc
          simp only [List.head?_cons, Option.mem_some_iff] at hd
          subst hc hd
          exact hadj
        have hb : b = (x.1, !x.2) := by
          have h1 : x.1 = b.1 ∧ x.2 ≠ b.2 := by
            by_contra h
            apply hnot_adj
            intro h1
            by_contra h2
            exact h ⟨h1, h2⟩
          refine Prod.ext h1.1.symm ?_
          cases hx : x.2 <;> cases hb2 : b.2 <;> simp_all
        subst b
        have hrot_step : ((x.1, !x.2) :: u').IsRotated (u' ++ [(x.1, !x.2)]) :=
          List.IsRotated.cons_append_singleton
        have hu'_cr : IsCyclicallyReduced (u' ++ [(x.1, !x.2)]) :=
          isCyclicallyReduced_of_isRotated hrot_step hu
        have hconj' : FreeGroup.mk L' * FreeGroup.mk (u' ++ [(x.1, !x.2)]) *
            (FreeGroup.mk L')⁻¹ = FreeGroup.mk v := by
          rw [← mk_conj_singleton_cons]
          have : FreeGroup.mk (L' ++ [x]) = FreeGroup.mk L' * FreeGroup.mk [x] := rfl
          rw [this] at hconj
          simpa [mul_assoc, mul_inv_rev] using hconj
        exact hrot_step.trans
          (isRotated_of_conj_word n hL'_len hL'_red hu'_cr hv hconj')
      · -- Cancellation between `y` (last letter of `u`) and `(x.1, !x.2)` (first of `invRev L`).
        rcases List.eq_nil_or_concat u with rfl | ⟨u', y, rfl⟩
        · exact absurd rfl hu_ne
        rw [List.concat_eq_append] at *
        have hinvL : FreeGroup.invRev (L' ++ [x]) = (x.1, !x.2) :: FreeGroup.invRev L' := by
          simp [FreeGroup.invRev]
        have hnot_adj : ¬ adjRel y (x.1, !x.2) := by
          intro hadj
          apply huL
          rw [hinvL, isReduced_append_iff]
          refine ⟨hu.isReduced, hinvL ▸ isReduced_invRev hL, fun c hc d hd => ?_⟩
          simp only [List.getLast?_concat, Option.mem_some_iff] at hc
          simp only [List.head?_cons, Option.mem_some_iff] at hd
          subst hc hd
          exact hadj
        have hy : y = x := by
          have h1 : y.1 = x.1 ∧ y.2 ≠ !x.2 := by
            by_contra h
            apply hnot_adj
            intro h1
            by_contra h2
            exact h ⟨h1, h2⟩
          refine Prod.ext h1.1 ?_
          cases hx : x.2 <;> cases hy2 : y.2 <;> simp_all
        subst y
        have hrot_step : (u' ++ [x]).IsRotated (x :: u') := List.isRotated_concat x u'
        have hu'_cr : IsCyclicallyReduced (x :: u') :=
          isCyclicallyReduced_of_isRotated hrot_step hu
        have hconj' : FreeGroup.mk L' * FreeGroup.mk (x :: u') *
            (FreeGroup.mk L')⁻¹ = FreeGroup.mk v := by
          rw [← mk_conj_singleton_concat]
          have : FreeGroup.mk (L' ++ [x]) = FreeGroup.mk L' * FreeGroup.mk [x] := rfl
          rw [this] at hconj
          simpa [mul_assoc, mul_inv_rev] using hconj
        exact hrot_step.trans
          (isRotated_of_conj_word n hL'_len hL'_red hu'_cr hv hconj')

/-- **Conjugacy criterion for cyclically reduced words in a free group**: two cyclically reduced
words represent conjugate elements of `FreeGroup α` if and only if they are cyclic rotations of
each other. -/
theorem isConj_iff_isRotated_of_isCyclicallyReduced {u v : List (α × Bool)}
    (hu : IsCyclicallyReduced u) (hv : IsCyclicallyReduced v) :
    IsConj (FreeGroup.mk u) (FreeGroup.mk v) ↔ u.IsRotated v := by
  classical
  refine ⟨fun h => ?_, isConj_of_isRotated⟩
  rcases isConj_iff.mp h with ⟨c, hc⟩
  refine isRotated_of_conj_word c.toWord.length rfl FreeGroup.isReduced_toWord hu hv ?_
  simpa [FreeGroup.mk_toWord] using hc

/-- **Conjugacy criterion in `FreeGroup α`**: two elements are conjugate if and only if their
cyclically reduced cores are cyclic rotations of each other. -/
theorem isConj_iff_cyclicReduce_isRotated [DecidableEq α] (g h : FreeGroup α) :
    IsConj g h ↔ (cyclicReduce g.toWord).2.IsRotated (cyclicReduce h.toWord).2 := by
  have hg := isConj_cyclicReduce_toWord g
  have hh := isConj_cyclicReduce_toWord h
  have hiff : IsConj g h ↔
      IsConj (FreeGroup.mk (cyclicReduce g.toWord).2)
        (FreeGroup.mk (cyclicReduce h.toWord).2) :=
    ⟨fun hgh => hg.symm.trans (hgh.trans hh), fun hcore => hg.trans (hcore.trans hh.symm)⟩
  rw [hiff, isConj_iff_isRotated_of_isCyclicallyReduced
    (isCyclicallyReduced_cyclicReduce g.toWord) (isCyclicallyReduced_cyclicReduce h.toWord)]

/-! ### Cyclic length conjugacy invariant -/

section CyclicLength

variable [DecidableEq α]

/-- The cyclic length of an element `g : FreeGroup α`, defined as the length of its cyclically
reduced core `(cyclicReduce g.toWord).2`. -/
def cyclicLength (g : FreeGroup α) : ℕ :=
  (cyclicReduce g.toWord).2.length

@[simp]
theorem cyclicLength_one : cyclicLength (1 : FreeGroup α) = 0 := by
  simp [cyclicLength]

@[simp]
theorem cyclicLength_of (a : α) : cyclicLength (FreeGroup.of a) = 1 := by
  simp [cyclicLength]

theorem cyclicLength_mk_of_isCyclicallyReduced {w : List (α × Bool)}
    (hw : IsCyclicallyReduced w) : cyclicLength (FreeGroup.mk w) = w.length := by
  simp [cyclicLength, cyclicReduce_eq_of_isCyclicallyReduced hw]

/-- Cyclic length is invariant under conjugacy. -/
theorem cyclicLength_conj {g h : FreeGroup α} (hconj : IsConj g h) :
    cyclicLength g = cyclicLength h := by
  have hrot := (isConj_iff_cyclicReduce_isRotated g h).mp hconj
  exact hrot.perm.length_eq

@[simp]
theorem cyclicLength_conj_eq (c g : FreeGroup α) :
    cyclicLength (c * g * c⁻¹) = cyclicLength g :=
  cyclicLength_conj (isConj_iff.mpr ⟨c, rfl⟩).symm

/-- Cyclic length is invariant under inversion. -/
@[simp]
theorem cyclicLength_inv (g : FreeGroup α) : cyclicLength g⁻¹ = cyclicLength g := by
  simp [cyclicLength, cyclicReduce_invRev]

/-- An element has cyclic length `0` if and only if it is the identity. -/
@[simp]
theorem cyclicLength_eq_zero_iff {g : FreeGroup α} : cyclicLength g = 0 ↔ g = 1 := by
  simp [cyclicLength, List.length_eq_zero_iff, cyclicReduce_snd_eq_nil_iff, FreeGroup.mk_toWord]

theorem cyclicLength_pos_iff {g : FreeGroup α} : 0 < cyclicLength g ↔ g ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cyclicLength_eq_zero_iff]

/-- The cyclic length of `g` is bounded above by its reduced word length. -/
theorem cyclicLength_le_length_toWord (g : FreeGroup α) :
    cyclicLength g ≤ g.toWord.length := by
  simpa [cyclicLength] using length_cyclicReduce_le g.toWord

theorem cyclicLength_le_norm (g : FreeGroup α) : cyclicLength g ≤ FreeGroup.norm g :=
  cyclicLength_le_length_toWord g

theorem cyclicLength_eq_length_toWord_iff (g : FreeGroup α) :
    cyclicLength g = g.toWord.length ↔ IsCyclicallyReduced g.toWord := by
  simpa [cyclicLength] using length_cyclicReduce_eq_iff g.toWord

/-- Cyclic length is a lower bound on the reduced word length of every conjugate of `g`. -/
theorem cyclicLength_le_length_toWord_of_isConj {g h : FreeGroup α} (hconj : IsConj g h) :
    cyclicLength g ≤ h.toWord.length := by
  rw [cyclicLength_conj hconj]
  exact cyclicLength_le_length_toWord h

/-- Cyclic length is achieved as the reduced word length of a conjugate of `g`. -/
theorem exists_isConj_length_toWord_eq_cyclicLength (g : FreeGroup α) :
    ∃ h : FreeGroup α, IsConj g h ∧ h.toWord.length = cyclicLength g := by
  refine ⟨FreeGroup.mk (cyclicReduce g.toWord).2, isConj_cyclicReduce_toWord g, ?_⟩
  rw [FreeGroup.toWord_mk, (isCyclicallyReduced_cyclicReduce g.toWord).isReduced.reduce_eq]
  rfl

/-- Cyclic length scales linearly under natural-number powers. -/
@[simp]
theorem cyclicLength_pow (g : FreeGroup α) (n : ℕ) :
    cyclicLength (g ^ n) = n * cyclicLength g := by
  set w := (cyclicReduce g.toWord).2
  have hw : IsCyclicallyReduced w := isCyclicallyReduced_cyclicReduce g.toWord
  have hconj : IsConj (g ^ n) (FreeGroup.mk (wordPow w n)) := by
    rw [mk_wordPow]
    exact (isConj_cyclicReduce_toWord g).pow n
  rw [cyclicLength_conj hconj,
    cyclicLength_mk_of_isCyclicallyReduced (isCyclicallyReduced_pow hw n), length_wordPow]
  rfl

/-- Cyclic length scales by `|m|` under integer powers. -/
@[simp]
theorem cyclicLength_zpow (g : FreeGroup α) (m : ℤ) :
    cyclicLength (g ^ m) = m.natAbs * cyclicLength g := by
  cases m with
  | ofNat n =>
    simp [cyclicLength_pow]
  | negSucc n =>
    rw [zpow_negSucc, cyclicLength_inv, cyclicLength_pow]
    rfl

end CyclicLength

/-! ### Non-self-inverseness, torsion-freeness, power conjugacy, and unique roots -/

private theorem getElem_invRev (w : List (α × Bool)) (i : ℕ)
    (hi : i < (FreeGroup.invRev w).length) :
    (FreeGroup.invRev w)[i] =
      let x := w[w.length - 1 - i]'(by rw [FreeGroup.invRev_length] at hi; omega)
      (x.1, !x.2) := by
  have hi' : i < w.length := by simpa [FreeGroup.invRev_length] using hi
  simp [FreeGroup.invRev, List.getElem_reverse]

/-- No nonempty reduced word is a cyclic rotation of its formal inverse. -/
theorem not_isRotated_invRev {w : List (α × Bool)} (hred : FreeGroup.IsReduced w)
    (hne : w ≠ []) : ¬ w.IsRotated (FreeGroup.invRev w) := by
  rintro ⟨k₀, hk₀⟩
  set n := w.length
  have hn : 0 < n := List.length_pos_of_ne_nil hne
  set k := k₀ % n
  have hk_lt : k < n := Nat.mod_lt k₀ hn
  have hrot : w.rotate k = FreeGroup.invRev w := by
    simpa [k, n] using hk₀
  set d := n - 1 - k
  set r := d / 2
  have hdk : d + k = n - 1 := by omega
  have hr_lt : r < n := by omega
  have hget : (w.rotate k)[r]'(by simpa [n] using hr_lt) =
      (FreeGroup.invRev w)[r]'(by simpa [FreeGroup.invRev_length, n] using hr_lt) := by
    congr 1
  rw [List.getElem_rotate, getElem_invRev] at hget
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even case: `r + k = n - 1 - r`, forcing a letter to equal its own formal inverse.
    have hrk : (r + k) % w.length = w.length - 1 - r := by
      have h1 : r + k = w.length - 1 - r := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have heq : w[w.length - 1 - r]'(by omega) =
        ((w[w.length - 1 - r]'(by omega)).1, !(w[w.length - 1 - r]'(by omega)).2) := by
      simpa only [hrk] using hget
    have h2 : (w[w.length - 1 - r]'(by omega)).2 =
        !(w[w.length - 1 - r]'(by omega)).2 := by
      have := congrArg Prod.snd heq
      simp at this
    exact Bool.not_ne_self _ h2.symm
  · -- Odd case: `r + k` and `n - 1 - r = (r + k) + 1` are adjacent inverse letters in `w`.
    set p := r + k
    have hp_mod : p % w.length = p := Nat.mod_eq_of_lt (by omega)
    have hp1 : w.length - 1 - r = p + 1 := by omega
    have hp1_lt : p + 1 < w.length := by omega
    have heq : w[p]'(by omega) =
        ((w[p + 1]'hp1_lt).1, !(w[p + 1]'hp1_lt).2) := by
      simpa only [hp_mod, hp1] using hget
    have hadj := (List.isChain_iff_getElem.mp hred) p hp1_lt
    have h1 : (w[p]'(by omega)).1 = (w[p + 1]'hp1_lt).1 := by
      have := congrArg Prod.fst heq
      simpa using this
    have h2 : (w[p]'(by omega)).2 = !(w[p + 1]'hp1_lt).2 := by
      have := congrArg Prod.snd heq
      simpa using this
    have h3 := hadj h1
    rw [h2] at h3
    exact Bool.not_ne_self _ h3

/-- **Non-self-inverseness in free groups** (Paper X Prop. 7.2 / §C.10): no nontrivial element
of a free group is conjugate to its inverse. -/
theorem eq_one_of_isConj_inv {g : FreeGroup α} (h : IsConj g g⁻¹) : g = 1 := by
  classical
  have hrot : (cyclicReduce g.toWord).2.IsRotated
      (FreeGroup.invRev (cyclicReduce g.toWord).2) := by
    have h' := (isConj_iff_cyclicReduce_isRotated g g⁻¹).mp h
    rw [cyclicReduce_toWord_inv] at h'
    exact h'
  by_contra hne
  have hwnil : (cyclicReduce g.toWord).2 ≠ [] := by
    intro hnil
    exact hne (by simpa [FreeGroup.mk_toWord] using (cyclicReduce_snd_eq_nil_iff g.toWord).mp hnil)
  exact not_isRotated_invRev (isCyclicallyReduced_cyclicReduce g.toWord).isReduced hwnil hrot

theorem not_isConj_inv {g : FreeGroup α} (hg : g ≠ 1) : ¬ IsConj g g⁻¹ :=
  fun h => hg (eq_one_of_isConj_inv h)

/-- Free groups are torsion-free: if `g ^ n = 1` with `n ≠ 0`, then `g = 1`. -/
theorem torsionFree_freeGroup {g : FreeGroup α} {n : ℕ} (hpow : g ^ n = 1) (hn : n ≠ 0) :
    g = 1 := by
  classical
  have hlen : n * cyclicLength g = 0 := by
    simpa [hpow] using (cyclicLength_pow g n).symm
  rcases mul_eq_zero.mp hlen with rfl | hg
  · exact absurd rfl hn
  · exact cyclicLength_eq_zero_iff.mp hg

theorem pow_eq_one_iff {g : FreeGroup α} {n : ℕ} : g ^ n = 1 ↔ g = 1 ∨ n = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inr hn
    · exact Or.inl (torsionFree_freeGroup h hn)
  · rintro (rfl | rfl) <;> simp

/-- An integer power of a free-group element is trivial iff the element is trivial or the
exponent is zero. -/
theorem zpow_eq_one_iff {g : FreeGroup α} {m : ℤ} : g ^ m = 1 ↔ g = 1 ∨ m = 0 := by
  classical
  constructor
  · intro h
    have hlen : m.natAbs * cyclicLength g = 0 := by
      simpa [h] using (cyclicLength_zpow g m).symm
    rcases mul_eq_zero.mp hlen with hm | hg
    · exact Or.inr (Int.natAbs_eq_zero.mp hm)
    · exact Or.inl (cyclicLength_eq_zero_iff.mp hg)
  · rintro (rfl | rfl) <;> simp

/-- Distinct integer powers of a nontrivial element of a free group are never conjugate. -/
theorem isConj_zpow_iff {g : FreeGroup α} (hg : g ≠ 1) {m n : ℤ} :
    IsConj (g ^ m) (g ^ n) ↔ m = n := by
  classical
  refine ⟨fun hconj => ?_, fun h => h ▸ IsConj.refl _⟩
  have hlen : m.natAbs * cyclicLength g = n.natAbs * cyclicLength g := by
    have h := cyclicLength_conj hconj
    simpa [cyclicLength_zpow] using h
  have hcl_ne : cyclicLength g ≠ 0 := mt cyclicLength_eq_zero_iff.mp hg
  have habs : m.natAbs = n.natAbs := mul_right_cancel₀ hcl_ne hlen
  rcases Int.natAbs_eq_natAbs_iff.mp habs with rfl | rfl
  · rfl
  · have hinv : IsConj (g ^ n) (g ^ n)⁻¹ := by
      rw [← zpow_neg]
      exact hconj.symm
    have hgn : g ^ n = 1 := eq_one_of_isConj_inv hinv
    have hn0 : n = 0 := (zpow_eq_one_iff.mp hgn).resolve_left hg
    simp [hn0]

/-- Distinct natural-number powers of a nontrivial element of a free group are never conjugate. -/
theorem isConj_pow_iff {g : FreeGroup α} (hg : g ≠ 1) {m n : ℕ} :
    IsConj (g ^ m) (g ^ n) ↔ m = n := by
  have h := isConj_zpow_iff hg (m := (m : ℤ)) (n := (n : ℤ))
  simpa using h

/-- **Unique extraction of roots in free groups**: if `n ≠ 0` and `g ^ n = h ^ n`, then `g = h`. -/
theorem eq_of_pow_eq_pow {g h : FreeGroup α} {n : ℕ} (hn : n ≠ 0) (hpow : g ^ n = h ^ n) :
    g = h :=
  pow_left_injective hn hpow

/-- **Unique extraction of integer roots in free groups**: if `m ≠ 0` and `g ^ m = h ^ m`, then
`g = h`. -/
theorem eq_of_zpow_eq_zpow {g h : FreeGroup α} {m : ℤ} (hm : m ≠ 0) (hpow : g ^ m = h ^ m) :
    g = h := by
  cases m with
  | ofNat n =>
    have hn : n ≠ 0 := by simpa using hm
    exact eq_of_pow_eq_pow hn (by simpa using hpow)
  | negSucc n =>
    simp only [zpow_negSucc, inv_inj] at hpow
    exact eq_of_pow_eq_pow (Nat.succ_ne_zero n) hpow

/-- For any nonzero natural exponent `n`, two elements of a free group have conjugate `n`-th
powers if and only if they are conjugate. -/
theorem isConj_pow_iff_of_ne_zero {g h : FreeGroup α} {n : ℕ} (hn : n ≠ 0) :
    IsConj (g ^ n) (h ^ n) ↔ IsConj g h := by
  refine ⟨fun hconj => ?_, fun hconj => hconj.pow n⟩
  rcases isConj_iff.mp hconj with ⟨c, hc⟩
  refine isConj_iff.mpr ⟨c, eq_of_pow_eq_pow hn ?_⟩
  rw [conj_pow, hc]

/-- For any nonzero integer exponent `m`, two elements of a free group have conjugate `m`-th
powers if and only if they are conjugate. -/
theorem isConj_zpow_iff_of_ne_zero {g h : FreeGroup α} {m : ℤ} (hm : m ≠ 0) :
    IsConj (g ^ m) (h ^ m) ↔ IsConj g h := by
  refine ⟨fun hconj => ?_, fun hconj => ?_⟩
  · rcases isConj_iff.mp hconj with ⟨c, hc⟩
    refine isConj_iff.mpr ⟨c, eq_of_zpow_eq_zpow hm ?_⟩
    rw [conj_zpow, hc]
  · rcases isConj_iff.mp hconj with ⟨c, hc⟩
    exact isConj_iff.mpr ⟨c, by rw [← conj_zpow, hc]⟩

end ExoticS4.FreeGroupCyclicallyReduced
