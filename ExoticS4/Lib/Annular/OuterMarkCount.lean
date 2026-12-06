module

public import ExoticS4.Lib.Annular.OuterMark
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram

/-!
# Counting outer marks by cutting their two rays

The two defects of the cut half-diagram remember both endpoints, in their
original order. This gives the ballot count in X 4458–4461, including zero feet.
-/

@[expose] public noncomputable section

open Equiv TauCeti

namespace ExoticS4.Matching

variable {m : ℕ}

/-- Open the marked cup by making both of its feet fixed points of the partner permutation. -/
def cutOuterPerm (a : Matching m) (i : Fin (2 * m)) : Perm (Fin (2 * m)) :=
  swap i (a.σ i) * a.σ

theorem cutOuterPerm_apply (a : Matching m) (i x : Fin (2 * m)) :
    cutOuterPerm a i x = if x = i ∨ x = a.σ i then x else a.σ x := by
  simp only [cutOuterPerm, Perm.mul_apply, swap_apply_def]
  have := a.invol
  have := a.σ.injective
  split_ifs <;> grind

/-- Opening an outer cup produces exactly two free rays and no enclosing
arc over either ray (X 4458–4459). -/
def cutOuter : OuterMark m → HalfDiagram (2 * m) 2
  | ⟨⟨a, ⟨i, hi⟩⟩, ho⟩ => ⟨cutOuterPerm a i, by
      have outer (j : Fin (2 * m)) : ¬ (j < i ∧ i < a.σ j) := fun h => by
        have hm := (mem_enclosing a i j).mpr h
        rw [ho] at hm
        exact Finset.notMem_empty _ hm
      have fixed (x : Fin (2 * m)) : cutOuterPerm a i x = x ↔ x = i ∨ x = a.σ i := by
        rw [cutOuterPerm_apply]
        split_ifs <;> grind [a.noFix]
      refine ⟨Perm.isHalfDiagram_iff.mpr ⟨?_, Perm.isNoncrossingMatching_iff.mpr ?_, ?_⟩, ?_⟩
      · intro x
        have hinj := a.σ.injective
        simp only [cutOuterPerm_apply]
        split_ifs <;> grind [a.invol]
      · intro x y hxy hy
        simp only [cutOuterPerm_apply] at *
        split_ifs at hy ⊢ <;> grind [a.noncrossing]
      · intro x y hxy hy
        change ¬ (cutOuterPerm a i y = y)
        rw [fixed]
        rw [cutOuterPerm_apply] at hy
        split_ifs at hy <;> grind [a.invol, a.noncrossing]
      · have he : Finset.univ.filter (fun x => cutOuterPerm a i x = x) = {i, a.σ i} :=
          Finset.ext fun x => by simp [fixed, eq_comm]
        simp [he, hi.ne]⟩

theorem cutOuter_injective : Function.Injective (cutOuter (m := m)) := by
  rintro ⟨⟨a, ⟨i, hi⟩⟩, ha⟩ ⟨⟨b, ⟨j, hj⟩⟩, hb⟩ h
  have he : cutOuterPerm a i = cutOuterPerm b j := congrArg Subtype.val h
  have feet (x) : (x = i ∨ x = a.σ i) ↔ (x = j ∨ x = b.σ j) := by
    have same := DFunLike.congr_fun he x
    simp only [cutOuterPerm_apply] at same
    split_ifs at same <;> grind [a.noFix, b.noFix]
  have hi' := feet i
  have hj' := feet j
  have ha' := feet (a.σ i)
  have hleft : i = j := by grind
  subst j
  have hright : a.σ i = b.σ i := by grind
  have hp : a.σ = b.σ := mul_left_cancel (show swap i (a.σ i) * a.σ =
    swap i (a.σ i) * b.σ from he.trans (by rw [cutOuterPerm, ← hright]))
  cases a
  cases b
  cases hp
  rfl

/-- The quantitative outer-mark bound in every arity (X 4458–4461).
The codomain is Tau Ceti's two-defect ballot family. -/
def outerMarkEmbedding (m : ℕ) : OuterMark m ↪ HalfDiagram (2 * m) 2 :=
  ⟨cutOuter, cutOuter_injective⟩

instance (m : ℕ) : Finite (OuterMark m) := Finite.of_injective _ (outerMarkEmbedding m).injective

theorem card_outerMark_le (m : ℕ) : Nat.card (OuterMark m) ≤ halfCount (2 * m) 2 :=
  (Nat.card_le_card_of_injective _ (outerMarkEmbedding m).injective).trans_eq
    (Nat.card_eq_fintype_card.trans (card_halfDiagram _ _))

end ExoticS4.Matching
