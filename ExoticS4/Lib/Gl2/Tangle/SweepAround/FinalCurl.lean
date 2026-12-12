/- The final RI move of the sweep (MWW (3.1) and proof of Theorem 3.3, lines 741–752). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.CurlBeside
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One

/-!
# The final RI move of the sweep

After the RII removals at the bottom of the sweep (`bottomRemovals`) the moving strand crosses the
last strand of the braid once, beside the braid closed at its other strands. Closing the moving
strand first makes this crossing a curl (`traceReordering`, `curlReordering`), which the RI move
removes (`reidemeisterOnePos`, `reidemeisterOneNeg`).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram MovieTool ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The single strand and nothing else. -/
def unitSplit : Fin 1 ≃ Unit ⊕ Empty where
  toFun _ := .inl ()
  invFun _ := 0
  left_inv i := Subsingleton.elim _ _
  right_inv x := by rcases x with _ | x <;> [rfl; exact x.elim]

/-- The strand left by the RI move: shifted by one for the positive curl, by minus one for the
negative curl. -/
def curlRemains : Bool → Diagram P k Unit
  | true => positiveStrand
  | false => negativeStrand

/-- The RI move. -/
def curlRemoval : (q : Bool) → Cx.HEquiv (curl (P := P) (k := k) q).complex
    (curlRemains q).complex
  | true => FoamCat.reidemeisterOnePos
  | false => FoamCat.reidemeisterOneNeg

/-- The final RI move: the crossing of the moving strand with the last strand, below the braid
closed at its other strands beside the moving strand, is a curl, and the RI move removes it. -/
def finalCurl (p : Bool) (t : Fin 2 → Bool) (Z : Diagram P k (Fin 1)) :
    Cx.HEquiv (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack t (beside (firstSplit 1) Z) (bottomRest p 0 t))).complex
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (t ∘ (firstSplit 1).symm ∘ Sum.inl)
          (beside unitSplit (curlRemains !p)) Z)).complex := by
  let e := firstSplit 1
  let t' := t ∘ e.symm ∘ Sum.inl
  let X : Diagram P k (Fin 2) := bottomRest p 0 t
  let h := closedStrand_ne e (closedStrand (firstSplit 0))
  let below : DiagramContext P k (Fin 1) Empty := .close (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.above t' Z)
  let closed : DiagramContext P k (Fin 2) Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t')
        (.reglue (sumComm _ _) (.left (.close (closedCuts e) .hole) Z)))
  have h₁ := (rotateReordering t t (Function.Embedding.ofIsEmpty (α := Empty)) (beside e Z) X
    fun b : Empty => b.elim).iso
  have h₂ := (traceReordering t e X Z).iso
  have h₃ := closed.mapIso (crossingOrder (P := P) (k := k) h (!p)).iso
  have h₄ := below.mapIso (curlReordering (P := P) (k := k) (f := unitSplit) h.symm
    (apply_openStrand (e := e) _) (apply_closedStrand (e := e)) (!p)).iso
  have h₅ := below.mapHEquiv ((DiagramContext.close unitSplit.toEmbedding
    (.left .hole strandsDiagram)).mapHEquiv (curlRemoval (P := P) (k := k) (!p)))
  exact (Cx.HEquiv.ofIso (h₁ ≪≫ h₂ ≪≫ h₃ ≪≫ h₄)).trans h₅

/-- The sides at the last level of the bottom. -/
def finalSides : (m : ℕ) → (Fin (m + 3) → Bool) → Fin 2 → Bool
  | 0, s => s ∘ Fin.succ
  | m + 1, s => finalSides m (s ∘ Fin.succ)

/-- The braid closed at all strands but the last. -/
def finalBraid : (m : ℕ) → Diagram P k (Fin (m + 2)) → Diagram P k (Fin 1)
  | 0, Y => .close (closedCuts (firstSplit 1)) Y
  | m + 1, Y => finalBraid m (.close (closedCuts (firstSplit (m + 2))) Y)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The diagram left at the end of the bottom is the braid closed at all strands but the last,
beside the first strand, above the last external crossing. -/
theorem bottomEnd_eq (p : Bool) : (m : ℕ) → (s : Fin (m + 3) → Bool) →
    (Y : Diagram P k (Fin (m + 2))) → bottomEnd p m s Y =
      Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (finalSides m s) (beside (firstSplit 1) (finalBraid m Y))
          (bottomRest p 0 (finalSides m s)))
  | 0, _, _ => rfl
  | m + 1, s, _ => bottomEnd_eq p m (s ∘ Fin.succ) _

/-- The exit of the front sweep below the braid (MWW (3.1), lines 709–752): the RII removals at the
bottom, then the final RI move. -/
def sweepExit {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    Cx.HEquiv (closedFront (P := P) (k := k) o (wordBelow β)).complex
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (finalSides m (alternatingSides o) ∘ (firstSplit 1).symm ∘ Sum.inl)
          (beside unitSplit (curlRemains true))
          (finalBraid m
            (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))))).complex := by
  have h := bottomRemovals (P := P) (k := k) o β
  rw [bottomEnd_eq] at h
  exact h.trans (finalCurl false _ _)

/-- The exit of the back sweep below the braid. -/
def sweepExitBack {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    Cx.HEquiv (closedBack (P := P) (k := k) o (wordBelow β)).complex
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (finalSides m (alternatingSides o) ∘ (firstSplit 1).symm ∘ Sum.inl)
          (beside unitSplit (curlRemains false))
          (finalBraid m
            (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))))).complex := by
  have h := bottomRemovalsBack (P := P) (k := k) o β
  rw [bottomEnd_eq] at h
  exact h.trans (finalCurl true _ _)

end ExoticS4.Gl2.Tangle.SweepAround
