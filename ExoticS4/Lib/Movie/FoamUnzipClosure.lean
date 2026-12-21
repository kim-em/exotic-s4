module

public import ExoticS4.Lib.Gl2.Blanchet.BindingMatrixFactorization

/-!
# Closing tests for the reflected theta filling

The reflected theta filling is evaluated from its original facets.
Every compatible closing prefoam then contributes through the
boundary state obtained by contracting its internal circular bindings
(BHPW l.621–627, 728–747, 1578–1581).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.ThetaPrefoam

open TauCeti.CircleAlgebra

variable (R : Type*) [CommRing R]

/-- Finite cut-boundary circles of the original theta filling
(BHPW l.478–487, 728–747). -/
local instance (red : Bool) : Fintype ((foam.corners red).Boundary foam.BindingCircle) :=
  (foam.corners red).instFintypeBoundaryOfFinite _

/-- Finite cut-boundary circles with the reflected traversal
(BHPW l.621–627, 728–747). -/
local instance (red : Bool) :
    Fintype ((foam.reverse.corners red).Boundary foam.reverse.BindingCircle) :=
  (foam.reverse.corners red).instFintypeBoundaryOfFinite _

private theorem cutState_reverse :
    WebPrefoam.cutState R foam.reverse = Finsupp.single (fun _ => 0) 1 := by
  classical
  apply Finsupp.ext
  intro i
  rw [WebPrefoam.cutState_apply]
  change ((foam.surface true).reindexBoundary (foam.reverseBoundaryEquiv true)).redState R *
    ((foam.surface false).reindexBoundary (foam.reverseBoundaryEquiv false)).blueState
      R foam.dots i = _
  rw [FacetSurface.redState_reindexBoundary, FacetSurface.blueState_reindexBoundary]
  change (diskFacets ((foam.corners true).Boundary foam.BindingCircle)).redState R *
    (diskFacets ((foam.corners false).Boundary foam.BindingCircle)).blueState R
      (fun _ => ((0 : Fin 2)).val) (i ∘ (foam.reverseBoundaryEquiv false).symm) = _
  rw [diskFacets_redState, diskFacets_blueState R (fun _ => (0 : Fin 2)),
    one_mul, Finsupp.single_apply]
  have heq : (fun _ => (0 : Fin 2)) = i ∘ (foam.reverseBoundaryEquiv false).symm ↔
      (fun _ => 0) = i :=
    ⟨fun h => funext fun z => by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      (congrFun h (foam.reverseBoundaryEquiv false z)),
      fun h => congrArg (fun j => j ∘ (foam.reverseBoundaryEquiv false).symm) h⟩
  simp only [heq]

/-- Reflection of the theta filling gives the undotted tensor state
with the reflected boundary labels (BHPW l.621–627, 728–747). -/
theorem boundaryState_reverse :
    WebPrefoam.boundaryState R foam.reverse = Finsupp.single (fun _ => 0) 1 := by
  rw [WebPrefoam.boundaryState, cutState_reverse, WebCutBoundary.contractCircularBindings_single]
  let B := (WebCutBoundary.ofPrefoam foam.reverse).external
  change Finsupp.single (B.externalIndex (fun _ => 0)) (1 * B.bindingWeight R (fun _ => 0)) = _
  simp [B]

/-- An arbitrary theta closure against the reflected filling evaluates
on the undotted row. The closing state includes its actual genera,
dots and internal circular bindings (BHPW l.728–747, 1578–1581). -/
theorem reverse_eval_boundaryPairing (G : WebPrefoam BicoloredWeb.theta.reverse)
    (h : foam.reverse.BlueCornersCompatible G) :
    (foam.reverse.closedWebComposite G h).eval R =
      WebPrefoam.boundaryStatePairing R foam.reverse G h
        (Finsupp.single (fun _ => 0) 1) (WebPrefoam.boundaryState R G) := by
  rw [WebPrefoam.closedWebComposite_eval_boundaryStatePairing, boundaryState_reverse]

/-- Against every compatible theta closure, the reflected filling
agrees with the elementary undotted filling assigned to the same
reflected interval and corner cycles (BHPW l.621–627, 728–747,
1578–1581). -/
theorem reverse_eval_elementary (G : WebPrefoam BicoloredWeb.theta.reverse)
    (h : foam.reverse.BlueCornersCompatible G) :
    (foam.reverse.closedWebComposite G h).eval R =
      (((WebCutBoundary.ofPrefoam foam.reverse).external.elementary (fun _ => 0)).closedWebComposite
        G h).eval R := by
  let F := (WebCutBoundary.ofPrefoam foam.reverse).external.elementary (fun _ => 0)
  have hF : F.BlueCornersCompatible G := h
  change _ = (F.closedWebComposite G hF).eval R
  rw [reverse_eval_boundaryPairing,
    WebPrefoam.closedWebComposite_eval_boundaryStatePairing R F G hF]
  rw [show WebPrefoam.boundaryState R F = Finsupp.single (fun _ => 0) 1 from
    WebPrefoam.boundaryState_elementary R _ _]
  rfl

end ExoticS4.Gl2.Blanchet.ThetaPrefoam
