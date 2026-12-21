import Mathlib.Data.List.Chain
import Mathlib.Data.List.Basic

/-!
# Two-ended access to lists

A bar word on a spine edge is a list of matchings; its first entry sits at one end of the edge and
its last entry at the other.  This file provides uniform access to either end, indexed by a
`Bool` (`false` = head, `true` = last), so that statements about "the bar at a port" need not
split into two mirror cases.
-/

namespace ExoticS4.PlanarHom

variable {α : Type*}

/-- The list read from the chosen end: `false` reads from the head, `true` from the last entry. -/
def view (s : Bool) (l : List α) : List α := if s then l.reverse else l

/-- The entry at the chosen end of the list, if any. -/
def endAt? (s : Bool) (l : List α) : Option α := (view s l).head?

/-- Remove the entry at the chosen end of the list. -/
def dropEnd (s : Bool) (l : List α) : List α := view s (view s l).tail

@[simp] theorem view_view (s : Bool) (l : List α) : view s (view s l) = l := by
  cases s <;> simp [view]

@[simp] theorem view_not (s : Bool) (l : List α) : view (!s) l = (view s l).reverse := by
  cases s <;> simp [view]

theorem view_reverse (s : Bool) (l : List α) : view s l.reverse = (view s l).reverse := by
  cases s <;> simp [view]

@[simp] theorem mem_view {s : Bool} {l : List α} {a : α} : a ∈ view s l ↔ a ∈ l := by
  cases s <;> simp [view]

@[simp] theorem length_view (s : Bool) (l : List α) : (view s l).length = l.length := by
  cases s <;> simp [view]

@[simp] theorem view_eq_nil {s : Bool} {l : List α} : view s l = [] ↔ l = [] := by
  cases s <;> simp [view]

@[simp] theorem view_dropEnd (s : Bool) (l : List α) : view s (dropEnd s l) = (view s l).tail := by
  simp [dropEnd]

theorem view_injective (s : Bool) : Function.Injective (view (α := α) s) :=
  Function.LeftInverse.injective (view_view s)

@[simp] theorem length_dropEnd (s : Bool) (l : List α) : (dropEnd s l).length = l.length - 1 := by
  simp [dropEnd]

theorem mem_of_mem_dropEnd {s : Bool} {l : List α} {a : α} (h : a ∈ dropEnd s l) : a ∈ l := by
  rw [dropEnd, mem_view] at h
  exact mem_view.1 (List.mem_of_mem_tail h)

/-- An entry of a list that does not survive `dropEnd` is the entry at that end. -/
theorem endAt?_of_mem_of_not_mem_dropEnd {s : Bool} {l : List α} {a : α} (h : a ∈ l)
    (h' : a ∉ dropEnd s l) : endAt? s l = some a := by
  rw [dropEnd, mem_view] at h'
  rw [← mem_view (s := s)] at h
  rw [endAt?]
  cases hv : view s l with
  | nil => simp [hv] at h
  | cons b t =>
    rw [hv] at h h'
    simp only [List.tail_cons, List.mem_cons] at h h'
    rcases h with rfl | h
    · rfl
    · exact absurd h h'

theorem endAt?_isSome {s : Bool} {l : List α} (h : l ≠ []) : ∃ a, endAt? s l = some a ∧ a ∈ l := by
  cases hv : view s l with
  | nil => exact absurd (view_eq_nil.1 hv) h
  | cons b t =>
    refine ⟨b, by simp [endAt?, hv], ?_⟩
    rw [← mem_view (s := s), hv]
    exact List.mem_cons_self

/-- Removing one end of a list of length at least two does not change the other end. -/
theorem endAt?_not_dropEnd {s : Bool} {l : List α} (h : 2 ≤ l.length) :
    endAt? (!s) (dropEnd s l) = endAt? (!s) l := by
  have h' : 2 ≤ (view s l).length := by simpa using h
  simp only [endAt?, view_not, view_dropEnd]
  cases hv : view s l with
  | nil => simp [hv] at h'
  | cons b t =>
    cases t with
    | nil => simp [hv] at h'
    | cons c u => simp [List.head?_reverse]

/-- A list is determined by one end together with what remains after removing that end. -/
theorem eq_of_dropEnd_eq {s : Bool} {l l' : List α} (hl : l ≠ []) (hl' : l' ≠ [])
    (h : dropEnd s l = dropEnd s l') (he : endAt? s l = endAt? s l') : l = l' := by
  apply view_injective s
  have h := congrArg (view s) h
  rw [view_dropEnd, view_dropEnd] at h
  rw [endAt?, endAt?] at he
  cases hv : view s l with
  | nil => exact absurd (view_eq_nil.1 hv) hl
  | cons b t =>
    cases hv' : view s l' with
    | nil => exact absurd (view_eq_nil.1 hv') hl'
    | cons b' t' =>
      rw [hv, hv'] at h he
      simp_all

theorem isChain_ne_view {s : Bool} {l : List α} (hc : l.IsChain (· ≠ ·)) :
    (view s l).IsChain (· ≠ ·) := by
  cases s
  · simpa [view] using hc
  · simp only [view, ite_true]
    rw [List.isChain_reverse]
    exact hc.imp fun _ _ hab => hab.symm

/-- If consecutive entries of `l` are distinct, the entry at an end differs from the entry
exposed by removing it. -/
theorem endAt?_ne_endAt?_dropEnd {s : Bool} {l : List α} (hc : l.IsChain (· ≠ ·))
    (h2 : 2 ≤ l.length) :
    ∃ a b, endAt? s l = some a ∧ endAt? s (dropEnd s l) = some b ∧ a ≠ b := by
  have hc' : (view s l).IsChain (· ≠ ·) := isChain_ne_view hc
  have h2 : 2 ≤ (view s l).length := by simpa using h2
  simp only [endAt?, view_dropEnd]
  generalize view s l = a at *
  match a, h2 with
  | x :: y :: t, _ =>
    rw [List.isChain_cons_cons] at hc'
    exact ⟨x, y, rfl, rfl, hc'.1⟩

/-- If consecutive entries of `l` are distinct, then removing one end of `l` can never agree with
removing the *opposite* end of a list `l'` which has the same entry as `l` at the first end. -/
theorem false_of_dropEnd_eq_dropEnd_not {s : Bool} {l l' : List α} (hc : l.IsChain (· ≠ ·))
    (h2 : 2 ≤ l.length) (h2' : 2 ≤ l'.length)
    (h : dropEnd s l = dropEnd (!s) l') (he : endAt? s l = endAt? s l') : False := by
  have h := congrArg (view s) h
  have hc' : (view s l).IsChain (· ≠ ·) := isChain_ne_view hc
  rw [view_dropEnd, dropEnd, view_not, view_not, view_reverse, view_view, List.tail_reverse,
    List.reverse_reverse] at h
  rw [endAt?, endAt?] at he
  have h2 : 2 ≤ (view s l).length := by simpa using h2
  have h2' : 2 ≤ (view s l').length := by simpa using h2'
  generalize view s l = a at *
  generalize view s l' = b at *
  match a, b, h2, h2' with
  | x :: y :: t, x' :: y' :: t', _, _ =>
    simp only [List.tail_cons, List.dropLast_cons_cons, List.cons.injEq, List.head?_cons,
      Option.some.injEq] at h he
    rw [List.isChain_cons_cons] at hc'
    exact hc'.1 (he.trans h.1.symm)

/-- For a chain of a symmetric relation, the entry at an end is related to the entry exposed by
removing it. -/
theorem rel_endAt?_dropEnd {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {s : Bool}
    {l : List α} (hc : l.IsChain R) {a b : α} (ha : endAt? s l = some a)
    (hb : endAt? s (dropEnd s l) = some b) : R a b := by
  have hc' : (view s l).IsChain R := by
    cases s
    · simpa [view] using hc
    · simp only [view, ite_true]
      rw [List.isChain_reverse]
      exact hc.imp fun _ _ hab => hR _ _ hab
  simp only [endAt?, view_dropEnd] at ha hb
  generalize view s l = v at *
  match v, ha, hb with
  | x :: y :: t, ha, hb =>
    rw [List.isChain_cons_cons] at hc'
    simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at ha hb
    rw [← ha, ← hb]
    exact hc'.1

end ExoticS4.PlanarHom
