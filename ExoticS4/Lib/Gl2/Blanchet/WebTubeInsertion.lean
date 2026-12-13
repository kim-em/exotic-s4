module

public import ExoticS4.Lib.Gl2.Blanchet.WebTubeDetachment
public import ExoticS4.Lib.Gl2.Blanchet.ComplementaryClosureEvaluation
public import ExoticS4.Lib.Gl2.Blanchet.PartialSewingBoundaryCompatibility

/-!
# Red tube detachment inserted along closed common webs

BHPW (2.9), l.504–523, survives actual partial sewing to an arbitrary
exterior along full-incidence closed common webs. The remaining boundary
is closed against arbitrary compatible tests. This does not construct
embedded isotopy classes or insertion along marked proper intervals.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.TubeDetachment

open PartialComposition

local instance : IsEmpty web.Vertex := inferInstanceAs (IsEmpty Empty)

variable {W U : BicoloredWeb} (positive : Bool) (G : WebPrefoam U)
  (ι : W.Embedding web) (κ : W.reverse.Embedding U)
  (h : Compatible (attached positive) G ι κ)

include h in
/-- Removing the tube retains compatibility with the exterior on every
ordered blue side (BHPW l.478–487, 504–523). -/
theorem partialCompatible : Compatible detached G ι κ :=
  h.of_blueCornersCompatible_left (fun v => isEmptyElim v)

variable (H : WebPrefoam (externalWeb ι κ))
  (hH : (webPrefoam (attached positive) G ι κ h).BlueCornersCompatible H)

include hH in
/-- The same remaining-boundary test closes both actual sewn outputs
(BHPW l.504–523, 728–747). -/
theorem partialClosingCompatible :
    (webPrefoam detached G ι κ (partialCompatible positive G ι κ h)).BlueCornersCompatible H :=
  fun v s => (webPrefoam_blueCornersCompatible_left h (partialCompatible positive G ι κ h)
    (fun v => isEmptyElim v) v s).symm.trans (hH v s)

/-- Tube detachment preserves closure evaluation after actual partial
sewing to an arbitrary exterior. The complementary test is constructed
from that exterior and the closing prefoam; its independence of the
varied tube's surfaces is checked by definitional equality
(BHPW l.504–523, 728–747, 774). -/
theorem partial_eval_signed (R : Type*) [CommRing R] :
    ((webPrefoam (attached positive) G ι κ h).closedWebComposite H hH).eval R =
      (if positive then 1 else -1) *
        ((webPrefoam detached G ι κ (partialCompatible positive G ι κ h)).closedWebComposite H
          (partialClosingCompatible positive G ι κ h H hH)).eval R :=
  (ComplementaryPrefoam.eval_eq (attached positive) G ι κ h H hH R).trans
    ((attached_eval R positive
      (ComplementaryPrefoam.prefoam (attached positive) G ι κ h H hH)
      (ComplementaryPrefoam.blueCornersCompatible (attached positive) G ι κ h H hH)).trans
      (congrArg ((if positive then 1 else -1) * ·)
        (ComplementaryPrefoam.eval_eq detached G ι κ (partialCompatible positive G ι κ h) H
          (partialClosingCompatible positive G ι κ h H hH) R).symm))

end ExoticS4.Gl2.Blanchet.TubeDetachment
