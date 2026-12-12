/- The words at the bottom of the sweep, split at the first strand (MWW (3.1), lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordBeside
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BraidSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ClosedSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.LastStrand

/-!
# The words at the bottom of the sweep

At each level of the bottom of the sweep the closed strand is the first one. The row of external
crossings is its first crossing above the row of the other strands, beside the first strand
(`externalRow_succ`).
-/

@[expose] public section
namespace ExoticS4.Gl2.Tangle.SweepAround

/-- The first strand and the others. -/
def firstSplit (m : ℕ) : Fin (m + 1) ≃ Fin m ⊕ Unit where
  toFun i := Fin.cases (.inr ()) .inl i
  invFun := Sum.elim Fin.succ fun _ => 0
  left_inv i := by cases i using Fin.cases <;> rfl
  right_inv x := by rcases x with x | _ <;> rfl

@[simp] theorem firstSplit_symm_inl {m : ℕ} (i : Fin m) : (firstSplit m).symm (.inl i) = i.succ :=
  rfl

@[simp] theorem firstSplit_symm_inr {m : ℕ} : (firstSplit m).symm (.inr ()) = 0 := rfl

/-- The row of external crossings is the first one above the others beside the first strand. -/
theorem externalRow_succ (m : ℕ) (c : Bool) : externalRow (m + 1) c =
    externalCrossing c 0 :: (externalRow m (!c)).map (SweepLetter.lift (firstSplit (m + 2))) := by
  unfold externalRow
  conv_lhs => rw [List.finRange_succ, List.map_cons, List.map_map]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, externalCrossing, neighbours, SweepLetter.lift,
    firstSplit_symm_inl, Fin.val_succ, Nat.bodd_succ, Bool.not_xor]
  congr 1
  simp

/-- A crossing of the same strands, of another kind. -/
def SweepLetter.withKind {C : Type} (κ : CrossingKind) (x : SweepLetter C) : SweepLetter C :=
  ⟨x.fst, x.snd, x.ne, κ⟩

/-- The crossing of the moving strand with the `i`th closing strand, of sign `p` in both diagrams.
It is negative in the front diagram and positive in the back diagram. -/
def closingLetter (p : Bool) {m : ℕ} (i : Fin m) : SweepLetter (Fin (m + 2)) :=
  ⟨(closingPosition i).castSucc, (closingPosition i).succ, closingPosition_ne i, .internal p⟩

/-- The crossings with the closing strands, the outermost first. -/
def closingLetters (p : Bool) (m : ℕ) : List (SweepLetter (Fin (m + 2))) :=
  (List.finRange m).map (closingLetter p)

/-- The innermost crossing with a closing strand is that of the first two strands, below the
others beside the first strand. -/
theorem closingLetters_succ (p : Bool) (m : ℕ) : closingLetters p (m + 1) =
    (closingLetters p m).map (SweepLetter.lift (firstSplit (m + 2))) ++
      [⟨0, Fin.succ 0, by simp, .internal p⟩] := by
  unfold closingLetters
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, closingLetter, SweepLetter.lift, firstSplit_symm_inl,
      closingPosition]
    have := i.isLt
    congr 1 <;> simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ] <;> omega
  · simp only [closingLetter, closingPosition]
    congr 1
    simp

/-- The braid after the moving strand has passed lies beside the first strand. -/
theorem braidAfter_eq_lift {n : ℕ} (β : List (Fin n × Bool)) :
    braidAfter β = (braidLetters β).map (SweepLetter.lift (firstSplit (n + 1))) := by
  simp only [braidAfter, braidLetters, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, neighbours, SweepLetter.lift, firstSplit_symm_inl]
  congr 1

end ExoticS4.Gl2.Tangle.SweepAround
