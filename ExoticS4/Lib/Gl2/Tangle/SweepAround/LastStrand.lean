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
open Equiv Vertical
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

section Place
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  [Fintype S] [DecidableEq S]

/-- A word which is the lift of a word beside parallel strands, with sides which split. -/
def wordBesideOf (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool) {s : C → Bool}
    {w : List (SweepLetter C)} (w' : List (SweepLetter B)) (hs : s = Sum.elim q t ∘ e)
    (hw : w = w'.map (SweepLetter.lift e)) :
    SweepIso (wordMatch (P := P) (k := k) s w) (besideMatch e (wordMatch q w')) (wordWeight s w)
      (fun i => wordWeight q w' i.1) := by
  subst hs hw
  exact wordBeside e q t w'

/-- The context of the rest of a closed word below its first letter. -/
abbrev restContext (s : C → Bool) (x : SweepLetter C) : DiagramContext P k C Empty :=
  .close .ofIsEmpty (.close (boundary s) (.reglue (sumComm C C) (.right x.front .hole)))

/-- The front and back contexts of the rest of a closed word are matched. -/
abbrev restMatch (s : C → Bool) (x : SweepLetter C) :
    (restContext (P := P) (k := k) s x).Match (.close .ofIsEmpty (.close (boundary s)
      (.reglue (sumComm C C) (.right x.back .hole)))) :=
  .close _ (.close _ (.reglue _ (.right x.change .hole)))

/-- Below the first letter of the closed sweep, the braid lies beside the last strand. -/
def braidBeside (o : Bool) (x : SweepLetter (Fin (n + 2))) (β : List (Fin n × Bool)) :=
  (wordBesideOf (P := P) (k := k) (lastStrand n) (fun i => o ^^ i.val.bodd)
    (fun _ => o ^^ (n + 1).bodd) (braidLetters β) (alternatingSides_eq o)
    (braidBefore_eq_lift β)).place (restMatch (alternatingSides o) x) fun i => x.weight i.1

end Place

end ExoticS4.Gl2.Tangle.SweepAround
