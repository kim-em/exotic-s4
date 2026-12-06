module

public import ExoticS4.Paper.Characters.Trace
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Data.List.Duplicate

/-!
# Finite generation of ordinary rank-two word traces

For a finite alphabet of group generators, the traces of words in which no
letter occurs twice generate every word trace. This gives the finite generation
of each constituent's ordinary traces in blueprint §3.1.
-/

@[expose] public section

namespace ExoticS4.Characters.SL2

variable {R A G α : Type*} [CommRing R] [CommRing A] [Algebra R A] [Group G]

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) A

/-- Splitting a word at a repeated letter expresses its trace in shorter word traces. -/
theorem tr_repeated_letter (a c d : SL) :
    tr (a * c * (a * d)) = tr (a * c) * tr (a * d) - tr c * tr d + tr (c * d) := by
  have h := trace_mul_add_trace_mul_inv (a * c) (a * d)
  have he : a * c * (a * d)⁻¹ = a * (c * d⁻¹) * a⁻¹ := by simp [mul_assoc]
  rw [he, tr_conj, tr_mul_inv] at h
  linear_combination h

private theorem split_duplicate {x : α} {l : List α} (h : List.Duplicate x l) :
    ∃ p c d : List α, l = p ++ x :: (c ++ x :: d) := by
  induction h with
  | cons_mem h =>
    obtain ⟨c, d, rfl⟩ := List.append_of_mem h
    exact ⟨[], c, d, rfl⟩
  | cons_duplicate h ih =>
    obtain ⟨p, c, d, rfl⟩ := ih
    exact ⟨_ :: p, c, d, rfl⟩

private def wordProd {M : Type*} [Monoid M] (g : α → M) (l : List α) := (l.map g).prod

private theorem wordProd_append {M : Type*} [Monoid M] (g : α → M) (p q : List α) :
    wordProd g (p ++ q) = wordProd g p * wordProd g q := by simp [wordProd]

/-- Traces on words with distinct letters suffice to test membership in a subalgebra. -/
theorem trace_word_mem (g : α → SL) (S : Subalgebra R A)
    (hs : ∀ l : List α, l.Nodup → tr (l.map g).prod ∈ S) (l : List α) :
    tr (l.map g).prod ∈ S := by
  change tr (wordProd g l) ∈ S
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases h : l.Nodup
    · exact hs l h
    obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.mpr h
    obtain ⟨p, c, d, rfl⟩ := split_duplicate hx
    have short (u : List α) (hu : u.length < (p ++ x :: (c ++ x :: d)).length) :=
      ih u hu
    have h₁ := short (x :: c) (by simp; omega)
    have h₂ := short (x :: (d ++ p)) (by simp; omega)
    have h₃ := short c (by simp; omega)
    have h₄ := short (d ++ p) (by simp; omega)
    have h₅ := short (c ++ (d ++ p)) (by simp; omega)
    have hmem := S.add_mem (S.sub_mem (S.mul_mem h₁ h₂) (S.mul_mem h₃ h₄)) h₅
    have cons (a : α) (ls : List α) : wordProd g (a :: ls) = g a * wordProd g ls := by
      simp [wordProd]
    rw [wordProd_append, tr_mul_comm]
    simp only [cons, wordProd_append] at hmem ⊢
    simpa only [mul_assoc, ← tr_repeated_letter] using hmem

/-- The ordinary traces of a finitely generated group's determinant-one representation
generate a finite-type algebra over any commutative base. -/
theorem fg_trace_adjoin [Group.FG G] (ρ : G →* SL) :
    (Algebra.adjoin R (Set.range fun g => tr (ρ g))).FG := by
  classical
  obtain ⟨s, hs⟩ := Monoid.isMulFG_iff.mp (Group.fg_iff_monoid_fg.mp ‹Group.FG G›)
  let g : s → SL := fun i => ρ i.val
  let traceWord (l : List s) := tr (wordProd g l)
  let short := {l : List s | l.length ≤ Fintype.card s}
  let S := Algebra.adjoin R (traceWord '' short)
  apply Subalgebra.fg_def.mpr
  refine ⟨traceWord '' short, (List.finite_length_le _ _).image _, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨l, _, rfl⟩
    apply Algebra.subset_adjoin
    refine ⟨(l.map Subtype.val).prod, ?_⟩
    simp [traceWord, wordProd, g, MonoidHom.map_list_prod]
  · apply Algebra.adjoin_le
    rintro _ ⟨u, rfl⟩
    have mu : u ∈ Submonoid.closure (s : Set G) := hs.symm ▸ Submonoid.mem_top _
    have word : ∃ l : List s, (l.map Subtype.val).prod = u := by
      induction mu using Submonoid.closure_induction with
      | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul _ _ _ _ hx hy =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨m, rfl⟩ := hy
        exact ⟨l ++ m, by simp⟩
    obtain ⟨l, rfl⟩ := word
    have h := trace_word_mem g S (fun m hm =>
      Algebra.subset_adjoin ⟨m, hm.length_le_card, rfl⟩) l
    change tr (ρ (l.map Subtype.val).prod) ∈ S
    rw [MonoidHom.map_list_prod, List.map_map]
    exact h

end ExoticS4.Characters.SL2
