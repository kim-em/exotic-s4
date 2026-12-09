/- The braid beside the last strand of the sweep (MWW (3.1), lines 410–441). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BraidSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordBeside

/-!
# The last strand

Before the moving strand has passed, the braid word avoids the strand at position `n + 1`, so it is
a word on the first `n + 1` strands beside that strand. The alternating sides restrict to the
alternating sides of the first strands.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open Equiv
variable {n : ℕ}

/-- Split off the last strand. -/
def lastStrand (n : ℕ) : Fin (n + 2) ≃ Fin (n + 1) ⊕ Unit where
  toFun i := if h : i.val < n + 1 then .inl ⟨i.val, h⟩ else .inr ()
  invFun := Sum.elim Fin.castSucc fun _ => Fin.last (n + 1)
  left_inv i := by
    by_cases h : i.val < n + 1
    · simp [h]
    · simp only [h, dite_false, Sum.elim_inr]
      exact Fin.ext (by simp; omega)
  right_inv x := by
    rcases x with i | ⟨⟩
    · simp [i.isLt]
    · simp

@[simp] theorem lastStrand_symm_inl (i : Fin (n + 1)) : (lastStrand n).symm (.inl i) = i.castSucc :=
  rfl

theorem lastStrand_castSucc (i : Fin (n + 1)) : lastStrand n i.castSucc = .inl i := by
  rw [← lastStrand_symm_inl, apply_symm_apply]

theorem lastStrand_last : lastStrand n (Fin.last (n + 1)) = .inr () := by
  simp [lastStrand]

/-- The crossings of a braid word on the first `n + 1` strands. -/
def braidLetters (β : List (Fin n × Bool)) : List (SweepLetter (Fin (n + 1))) :=
  β.map fun a => ⟨a.1.castSucc, a.1.succ, Fin.castSucc_lt_succ.ne, .internal a.2⟩

/-- The braid before the moving strand has passed lies beside the last strand. -/
theorem braidBefore_eq_lift (β : List (Fin n × Bool)) :
    braidBefore β = (braidLetters β).map (SweepLetter.lift (lastStrand n)) := by
  simp only [braidBefore, braidLetters, List.map_map]
  rfl

/-- The alternating sides restrict to the first strands. -/
theorem alternatingSides_eq (o : Bool) :
    alternatingSides (n := n) o =
      Sum.elim (fun i : Fin (n + 1) => o ^^ i.val.bodd)
        (fun _ => o ^^ (n + 1).bodd) ∘ lastStrand n := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Function.comp_apply, lastStrand_last]; rfl
  · rw [Function.comp_apply, lastStrand_castSucc]; rfl

end ExoticS4.Gl2.Tangle.SweepAround
