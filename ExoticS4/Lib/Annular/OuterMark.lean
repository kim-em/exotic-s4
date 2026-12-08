module

public import ExoticS4.Lib.Gl2.Matching
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Eliminating a nested dot in every crossingless matching

In X 4454–4461, surgery on a cup and its parent replaces the pair of nested
cups by two disjoint cups. The three other markings in the neck-cutting
relation all have one fewer enclosing cup.
-/

@[expose] public noncomputable section

namespace ExoticS4.Matching

variable {m : ℕ}


/-- The left endpoints of all cups surrounding a foot. -/
def enclosing (a : Matching m) (i : Fin (2 * m)) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j => j < i ∧ i < a.σ j

@[simp] theorem mem_enclosing (a : Matching m) (i j : Fin (2 * m)) :
    j ∈ a.enclosing i ↔ j < i ∧ i < a.σ j := by simp [enclosing]

/-- A cup with at least one surrounding cup has a unique nearest parent,
whose left endpoint is the greatest enclosing left endpoint (X 4455). -/
structure ParentPair (a : Matching m) where
  /-- Left foot of the immediate enclosing cup. -/
  outer : Fin (2 * m)
  /-- Left foot of the nested cup carrying the mark. -/
  inner : Fin (2 * m)
  left_lt : outer < inner
  inner_lt : inner < a.σ inner
  right_lt : a.σ inner < a.σ outer
  nearest : ∀ z ∈ a.enclosing inner, z ≤ outer

/-- Choose the immediate parent of a nested cup by its greatest enclosing left endpoint. -/
def parentPair (a : Matching m) {i : Fin (2 * m)} (hi : i < a.σ i)
    (h : (a.enclosing i).Nonempty) : ParentPair a :=
  let j := (a.enclosing i).max' h
  have hj := (a.mem_enclosing i j).mp (Finset.max'_mem _ h)
  ⟨j, i, hj.1, hi, (a.noncrossing j i hj.1 hj.2).2, fun _ => Finset.le_max' _ _⟩

namespace ParentPair

variable {a : Matching m} (p : ParentPair a)

/-- The two new adjacent cups, with the old partner on every other foot. -/
def partner (x : Fin (2 * m)) : Fin (2 * m) :=
  if x = p.outer then p.inner else if x = p.inner then p.outer else
  if x = a.σ p.inner then a.σ p.outer else if x = a.σ p.outer then a.σ p.inner else a.σ x

theorem partner_invol (x : Fin (2 * m)) : p.partner (p.partner x) = x := by
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  have hinj := a.σ.injective
  have hi := a.invol
  simp only [partner]
  split_ifs <;> grind

theorem partner_ne (x : Fin (2 * m)) : p.partner x ≠ x := by
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  grind [partner, a.noFix]

/-- Each unchanged cup lies in one of the five complementary intervals,
or encloses the entire pair. -/
theorem intervals (x : Fin (2 * m))
    (hx : x < a.σ x) (h₀ : x ≠ p.outer) (h₁ : x ≠ p.inner) :
    a.σ x < p.outer ∨ a.σ p.outer < x ∨
      (x < p.outer ∧ a.σ p.outer < a.σ x) ∨
      (p.outer < x ∧ a.σ x < p.inner) ∨
      (p.inner < x ∧ a.σ x < a.σ p.inner) ∨
      (a.σ p.inner < x ∧ a.σ x < a.σ p.outer) := by
  have hom := p.left_lt
  have him := p.inner_lt
  have hr := p.right_lt
  have noMiddle (h : x < p.inner) (h' : p.inner < a.σ x) : x ≤ p.outer :=
    p.nearest x ((a.mem_enclosing _ _).mpr ⟨h, h'⟩)
  have nesting := a.noncrossing
  grind [a.invol]

theorem partner_noncrossing (i j : Fin (2 * m)) (hij : i < j) (hj : j < p.partner i) :
    i < p.partner j ∧ p.partner j < p.partner i := by
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  have reg (x : Fin (2 * m)) (h₀ : x ≠ p.outer) (h₁ : x ≠ p.inner)
      (h₂ : x ≠ a.σ p.inner) (h₃ : x ≠ a.σ p.outer) :
      a.σ x < p.outer ∧ x < p.outer ∨ a.σ p.outer < x ∧ a.σ p.outer < a.σ x ∨
      x < p.outer ∧ a.σ p.outer < a.σ x ∨ a.σ x < p.outer ∧ a.σ p.outer < x ∨
      p.outer < x ∧ x < p.inner ∧ p.outer < a.σ x ∧ a.σ x < p.inner ∨
      p.inner < x ∧ x < a.σ p.inner ∧ p.inner < a.σ x ∧ a.σ x < a.σ p.inner ∨
      a.σ p.inner < x ∧ x < a.σ p.outer ∧ a.σ p.inner < a.σ x ∧ a.σ x < a.σ p.outer := by
    rcases lt_or_gt_of_ne (a.noFix x) with h | h
    · have ht := p.intervals (a.σ x) (by simpa only [a.invol] using h)
          (fun e => h₃ ((a.invol x).symm.trans (congrArg a.σ e)))
          (fun e => h₂ ((a.invol x).symm.trans (congrArg a.σ e)))
      grind [a.invol]
    · have ht := p.intervals x h h₀ h₁
      grind
  have hreg := reg j
  have hnest := a.noncrossing i j
  have hi := p.intervals i
  simp only [partner] at hj ⊢
  split_ifs at hj ⊢ <;> grind [a.invol]

/-- The restored matching on the same ordered feet, including all spectators. -/
def flip (p : ParentPair a) : Matching m where
  σ := ⟨p.partner, p.partner, p.partner_invol, p.partner_invol⟩
  invol := p.partner_invol
  noFix := p.partner_ne
  noncrossing := p.partner_noncrossing

theorem enclosing_parent :
    a.enclosing p.inner = insert p.outer (a.enclosing p.outer) := by
  ext x
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  have hn := p.nearest x
  simp only [Finset.mem_insert, mem_enclosing] at *
  have := a.noncrossing x p.outer
  grind

theorem enclosing_after :
    p.flip.enclosing p.outer = a.enclosing p.outer ∧
      p.flip.enclosing (a.σ p.inner) = a.enclosing p.outer := by
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  constructor <;> ext x <;> simp only [mem_enclosing] <;>
    change (_ ∧ _ < p.partner x) ↔ _ <;>
    have hx := p.intervals x <;> grind [partner, a.invol]

/-- All three terms remaining after solving for the inner marking have strictly
smaller depth, including the right-hand cup of the flipped diagram. -/
theorem depths_lt :
    (a.enclosing p.outer).card < (a.enclosing p.inner).card ∧
    (p.flip.enclosing p.outer).card < (a.enclosing p.inner).card ∧
    (p.flip.enclosing (a.σ p.inner)).card < (a.enclosing p.inner).card := by
  rw [p.enclosing_after.1, p.enclosing_after.2, p.enclosing_parent,
    Finset.card_insert_of_notMem (by simp)]
  exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

theorem lefts :
    p.flip.σ p.outer = p.inner ∧ p.flip.σ (a.σ p.inner) = a.σ p.outer := by
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  change p.partner _ = _ ∧ p.partner _ = _
  grind [partner]

end ParentPair

/-- Mark a cup by its left endpoint. -/
abbrev CupMark (m : ℕ) := Σ a : Matching m, {i // i < a.σ i}

/-- The outer markings in the fixed meridional order of X 4458–4459. -/
abbrev OuterMark (m : ℕ) := {x : CupMark m // x.1.enclosing x.2.val = ∅}

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Under any linear map on the singly dotted generators, the signed four-term
neck-cutting relations imply that outer marks span every marked cup (X 4454–4459).
The units allow independent orientations of all four dots. -/
theorem span_outer_of_neck (dot : (a : Matching m) → Fin (2 * m) → M)
    (neck : ∀ (a : Matching m) (p : ParentPair a), ∃ s t u : k,
      dot a p.inner = s • dot a p.outer + t • dot p.flip p.outer +
        u • dot p.flip (a.σ p.inner)) (a : Matching m) (i : Fin (2 * m)) (hi : i < a.σ i) :
    dot a i ∈ Submodule.span k (Set.range fun x : OuterMark m => dot x.val.1 x.val.2) := by
  let S := Submodule.span k (Set.range fun x : OuterMark m => dot x.val.1 x.val.2)
  suffices aux : ∀ d (b : Matching m) (j : Fin (2 * m)), j < b.σ j → (b.enclosing j).card = d →
      dot b j ∈ S from aux _ a i hi rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro b j hj hd
    rcases (b.enclosing j).eq_empty_or_nonempty with empty | nonempty
    · exact Submodule.subset_span ⟨⟨⟨b, j, hj⟩, empty⟩, rfl⟩
    · let p := parentPair b hj nonempty
      have hlt := p.depths_lt
      change _ < (b.enclosing j).card ∧ _ at hlt
      rw [← hd] at ih
      obtain ⟨s, t, u, h⟩ := neck b p
      change dot b p.inner ∈ S
      rw [h]
      exact S.add_mem (S.add_mem
        (S.smul_mem s (ih _ hlt.1 b p.outer (p.left_lt.trans (p.inner_lt.trans p.right_lt)) rfl))
        (S.smul_mem t (ih _ hlt.2.1 p.flip p.outer (p.lefts.1 ▸ p.left_lt) rfl)))
        (S.smul_mem u (ih _ hlt.2.2 p.flip (b.σ p.inner) (p.lefts.2 ▸ p.right_lt) rfl))

end ExoticS4.Matching
