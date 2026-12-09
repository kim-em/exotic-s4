/- One step at the bottom of the sweep (MWW Lemma 3.11, Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomCancel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Unpad

/-!
# One step at the bottom of the sweep

Cancelling the pair of crossings around the closed strand of `e` and removing the parallel strands
left around `W` leaves `W`, closed at the strand of `e'`, beside a strand on its own
(`bottomStep`). Its inverse is its transpose with the sign of the cancellation
(`bottomStep_sign`). It keeps the resolution of `W` (`bottomStep_preserves`) and vanishes unless
exactly one crossing of the pair has its second smoothing (`bottomStep_support`).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram MovieTool ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B B' : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- A diagram closed at the strand of `e'`, beside that strand. -/
abbrev closedBesideContext (e' : B ≃ B' ⊕ Unit) : DiagramContext P k B B :=
  .close e'.toEmbedding (.left (.close (closedCuts e') .hole) strandsDiagram)

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
  (W : Diagram P k B) (hc : s (closedStrand e) = !o)
  (hb : s (openStrand e (closedStrand e')) = o)

/-- The pair around the closed strand of `e` cancels, leaving `W` closed at the strand of `e'`
beside it. -/
def bottomStep : Cx.HEquiv (aroundStack s e (closedStrand e') p W).complex
    (beside e' (.close (closedCuts e') W)).complex :=
  (bottomCancel s e e' o p W hc hb).trans ((closedBesideContext e').mapHEquiv (unpad s e W))

/-- The inverse of a step is its transpose, with the sign of the cancellation. -/
theorem bottomStep_sign : TransposeSign (bottomStep s e e' o p W hc hb).hom.f
    (bottomStep s e e' o p W hc hb).inv.f
      (fun i => FoamCat.RII.orientedSign (bottomState s e e' o p W hc hb i)) := by
  have h₁ := bottomCancel_sign s e e' o p W hc hb
  have h₂ := (unpad_sign (P := P) (k := k) s e W).map (closedBesideContext e')
  have h := h₁.comp h₂ (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (h i j σ τ).trans (congrArg (· * _) (mul_one _))

/-- A step vanishes unless exactly one crossing of the pair has its second smoothing. -/
theorem bottomStep_support :
    Preserves (fun i => (bottomState s e e' o p W hc hb i).1 ≠ (bottomState s e e' o p W hc hb i).2)
      (fun _ => True) (bottomStep s e e' o p W hc hb).hom.f :=
  (bottomCancel_support s e e' o p W hc hb).comp fun _ _ _ => rfl

/-- A step keeps the resolution of `W`. -/
theorem bottomStep_preserves :
    Preserves (fun i : (aroundStack s e (closedStrand e') p W).complex.X.ι => i.1.2.1)
      (fun j : (beside e' (.close (closedCuts e') W)).complex.X.ι => j.1)
      (bottomStep s e e' o p W hc hb).hom.f := by
  have h₁ := preserves_reordering (bigonReordering s e (closedStrand e') o W p hc hb)
    (s := fun i => i.1.2.1)
    (t := fun j => ((bottomContext s e e' o p W).spectatorState antiparallelBigon j).2.1.2)
    fun i => W.bits.injective (funext fun c => by
      have h := (bigonReordering s e (closedStrand e') o W p hc hb).bits_vertex i
        (.inl (.inr (.inl c)))
      cases p <;> exact h.symm)
  have h₂ := ((bottomContext s e e' o p W).map_preserves_spectator
    antiparallelCancel.hom).postcomp fun x => x.2.1.2
  have h₃ := preserves_reordering (removalReordering e' (p ^^ o) (padded s e W))
    (s := fun j => ((bottomContext s e e' o p W).spectatorState r2Strands j).2.1.2)
    (t := fun j => j.1.1.2) fun i => W.bits.injective (funext fun c => by
      have h := (removalReordering e' (p ^^ o) (padded s e W)).bits_vertex i
        (.inr (.inl (.inr c)))
      exact h.symm)
  have h₄ := preserves_localState (unpad_preserves (P := P) (k := k) s e W)
    (closedBesideContext e')
  exact ((h₁.comp (h₂.comp h₃)).comp h₄)

end ExoticS4.Gl2.Tangle.SweepAround
