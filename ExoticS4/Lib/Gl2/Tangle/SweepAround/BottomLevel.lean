/- One level at the bottom of the sweep (MWW proof of Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomStep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PartialTrace

/-!
# One level at the bottom of the sweep

In the closure of a pair of crossings around `X`, above a diagram `R` beside the closed strand,
closing that strand first gives the pair as a bigon around `X` above `R`
(`traceReordering`). Removing the pair (`bottomStep`) leaves `X` closed at the next strand beside
a strand on its own, above `R`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram MovieTool ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B B' : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
  (X R : Diagram P k B) (hc : s (closedStrand e) = !o)
  (hb : s (openStrand e (closedStrand e')) = o)

/-- The pair of crossings around `X`, beside the closed strand of `e`. -/
abbrev aroundPair : Diagram P k C :=
  Vertical.stack s (Vertical.stack s (strandCrossing (closedStrand_ne e (closedStrand e')) p)
    (beside e X)) (strandCrossing (closedStrand_ne e (closedStrand e')) !p)

/-- The exterior of the step: the closure above `R`. -/
abbrev levelContext : DiagramContext P k B Empty :=
  .close (Function.Embedding.ofIsEmpty (α := Empty)) (Vertical.above (openSides s e) R)

/-- One level: the closure of the pair around `X` above `R` beside the closed strand, to `X`
closed at the strand of `e'` beside a strand on its own, above `R`. -/
def bottomLevel : Cx.HEquiv (traceStack s e (aroundPair s e e' p X) R).complex
    (Diagram.close .ofIsEmpty (Vertical.stack (openSides s e)
      (beside e' (.close (closedCuts e') X)) R)).complex := by
  refine (Cx.HEquiv.ofIso (traceReordering s e (aroundPair s e e' p X) R).iso).trans ?_
  exact (levelContext s e R).mapHEquiv (bottomStep s e e' o p X hc hb)

/-- The inverse of a level is its transpose, with the sign of the cancellation. -/
theorem bottomLevel_sign : TransposeSign (bottomLevel s e e' o p X R hc hb).hom.f
    (bottomLevel s e e' o p X R hc hb).inv.f (fun i => FoamCat.RII.orientedSign
      (bottomState s e e' o p X hc hb ((levelContext s e R).localState
        (aroundStack s e (closedStrand e') p X)
        ((traceReordering s e (aroundPair s e e' p X) R).vertex i)))) := by
  have h₁ := TransposeSign.reordering (traceReordering s e (aroundPair s e e' p X) R)
  have h₂ := (bottomStep_sign s e e' o p X hc hb).map (levelContext s e R)
  have h := h₁.comp h₂ (preserves_reordering _ fun _ => rfl)
  intro i j σ τ
  exact (h i j σ τ).trans (congrArg (· * _) (one_mul _))

end ExoticS4.Gl2.Tangle.SweepAround
