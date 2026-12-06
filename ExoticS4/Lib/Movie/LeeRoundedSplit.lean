module

public import ExoticS4.Lib.Movie.LeeRoundedCore
public import ExoticS4.Lib.Gl2.Tangle.Movie.LeeSplitSaddle

/-!
# The rounded split-saddle graft in the signed closed movie

The core charts and the endpoint circle order give a common comparison of
the geometric orientation sum and the signed matrix, including after an
actual positive-arity graft (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open TauCeti LeeFilling
open Gl2 Gl2.Tangle
open Gl2.Tangle.MovieTool.BentMorse

variable {source target : FramedLink} (S : SphericalCobordism source target)

/-- The orientation sum on the rounded shell, read in the closed saddle's
outgoing order, is the signed split operation (F l.1294–1306). -/
theorem evaluate_roundedSplit (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (v : Label source) :
    (fun σ => evaluate (S.labelled v) (σ ∘ out.symm)) =
      splitCoordinates (fun c => v (fun _ => c)) := by
  let : ConnectedSpace (linkSupport source) := seam.connectedSpace_iff.mpr inferInstance
  let comp : Unique (LinkComponent source) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (seam.symm 1))
  let : Unique (LinkComponent ((S.labelled v).link S.inputIndex)) := comp
  let : ConnectedSpace (S.labelled v).surface.carrier := C.connectedSpace_carrier
  let : Unique (Sheet (S.labelled v)) :=
    uniqueOfSubsingleton (Classical.choice inferInstance)
  funext σ
  have hu : (S.labelled v).IsInUnitBall := S.inUnitBall
  exact operation_split_coordinates (B := S.labelled v) (i := S.inputIndex) S.one
    (unitEndRadius hu) C.coreHomeomorph out _ σ

/-- Under the common cup normalization, the actual closed saddle matrix
reads the geometric orientation sum (F l.1294–1306; Ren–Willis l.1855–1859). -/
theorem stateAction_roundedSplit {R : Type} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    (P : Pigments R) (h : (P.r false : R) ^ 2 = 2)
    (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (v : Label source) (b : Bool) :
    stateAction (k := ℚ) ((closedSaddle (P := P) (k := ℚ) true b).val)
      (splitInputState P (fun c => v (fun _ => c))) =
      splitOutputState P (fun σ => evaluate (S.labelled v) (σ ∘ out.symm)) := by
  rw [S.evaluate_roundedSplit C out seam v, stateAction_closedSplit P h]

variable {G : BallFilling Label source} {D : BallFilling Label target}
  [ConnectedSpace G.surface.carrier]

/-- A positive-arity graft into the rounded split has the signed closed
saddle's output, with the incoming coefficients supplied by the actual inner
filling. The target order is the physical two-circle reading, and its mixed
colourings have coefficient zero (F l.1294–1306, 1351–1354). -/
theorem stateAction_roundedSplit_graft {R : Type} [CommRing R] [Algebra ℚ R]
    [Invertible (2 : R)] (P : Pigments R) (h : (P.r false : R) ^ 2 = 2)
    (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (v : Label source) (b : Bool)
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin G.n}
    (positive : 0 < G.n) (hG : G.IsInUnitBall)
    (graft : (S.labelled v).IsSubstAlong S.inputIndex G D a) :
    stateAction (k := ℚ) ((closedSaddle (P := P) (k := ℚ) true b).val)
      (splitInputState P (fun c => evaluate G (fun _ => c))) =
      splitOutputState P (fun σ => evaluate D (σ ∘ out.symm)) := by
  have hcard : Nat.card (LinkComponent target) = 2 :=
    (Nat.card_congr out).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)
  let : ConnectedSpace (S.labelled v).surface.carrier := C.connectedSpace_carrier
  have hu : (S.labelled v).IsInUnitBall := S.inUnitBall
  have hgraft := operation_graft_connected S.one positive hG graft hcard seam
    (unitEndRadius hu) C.coreHomeomorph
  change evaluate D = evaluate ((S.labelled v).updateLabel S.inputIndex (evaluate G)) at hgraft
  have heq : evaluate D = evaluate (S.labelled (evaluate G)) :=
    hgraft.trans (congrArg evaluate (S.labelled_updateLabel v (evaluate G)))
  rw [heq, S.stateAction_roundedSplit P h C out seam]

end ExoticS4.Movie.SphericalCobordism
