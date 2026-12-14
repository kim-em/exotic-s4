module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryClosedBindings

/-!
# Replacing cut surfaces in a marked sewing

Sew replacement surfaces at the original marked intervals and circles.
Only the facet quotient, genera and dots are recomputed. The output
web and its ordered cut boundary are constructed from the original
marking, so the same complementary prefoam tests all replacements
(BHPW (2.6)–(2.8), l.489–502, l.616–627, l.728–774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)
  (S : (red : Bool) → FacetSurface ((F.corners red).Boundary F.BindingCircle))

/-- The ordered binding sides are finite (BHPW l.478–487). -/
local instance (priority := high) (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- Continued circular bindings are finite (BHPW l.478–487, l.728–740). -/
local instance : Fintype D.CompositeBindingCircle := Fintype.ofFinite _
/-- The output cut-boundary circles are finite (BHPW l.616–627). -/
local instance (red : Bool) :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite _
/-- There are finitely many marked boundary pieces in the input (BHPW l.616–627). -/
local instance (red : Bool) : Fintype
    (Segment F red (D.sewing red).circleLeft (D.sewing red).marksLeft) :=
  Fintype.ofFinite _
/-- There are finitely many marked boundary pieces in the exterior (BHPW l.616–627). -/
local instance (red : Bool) : Fintype
    (Segment G red (D.sewing red).circleRight (D.sewing red).marksRight) :=
  Fintype.ofFinite _

/-- The replacement cut surface indexed by the original marked cut boundary
(BHPW l.489–502, l.616–627). -/
abbrev markedLeftSurface (red : Bool) :=
  (S red).reindexBoundary
    (boundaryEquiv F red (D.sewing red).circleLeft (D.sewing red).marksLeft)

/-- The original output cut-boundary indices before contraction of sewn
symbols (BHPW l.478–487, l.616–627). -/
def outputSewnBoundaryEquiv (red : Bool) :
    (D.outputCorners red).Boundary D.CompositeBindingCircle ≃ (D.sewing red).Boundary :=
  (D.outputBoundaryEquiv red h).trans
    (Equiv.sumCongr (Equiv.refl _) (D.sewing red).regularBoundaryEquiv.symm)

/-- Sew the actual replacement cut surfaces to the exterior, using the
original marked intervals and circles and the original output boundary
(BHPW l.489–502, l.616–627). -/
def outputSurfaceWithLeft (red : Bool) :
    FacetSurface ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  ((PartialSewing.sew (D.sewing red).leftPiece (D.sewing red).rightPiece
    (D.markedLeftSurface S red) (D.sewing red).rightSurface).reindexBoundary
    (D.outputSewnBoundaryEquiv h red))

/-- The marked composite after replacing the cut facets of the first
input. The original cyclic orders determine the cut-boundary indices
(BHPW Figure 1, l.478–487, l.489–502, l.616–627). -/
def webPrefoamWithLeft (d : (S false).Component → ℕ) : WebPrefoam D.outputWeb where
  intervals := D.outputIntervals
  BindingCircle := D.CompositeBindingCircle
  corners := D.outputCorners
  surface := D.outputSurfaceWithLeft h S
  dots := PartialSewing.facetSum (D.sewing false).leftPiece (D.sewing false).rightPiece
    (D.markedLeftSurface S false) (D.sewing false).rightSurface d G.dots

/-- The original cut surfaces recover the original marked composite
(BHPW l.616–627). -/
@[simp] theorem webPrefoamWithLeft_original :
    D.webPrefoamWithLeft h F.surface F.dots = D.webPrefoam h := rfl

/-- Every closing test keeps its original ordered corners under
replacement of the input cut surfaces (BHPW l.478–487, l.489–502, l.616–627). -/
theorem webPrefoamWithLeft_blueCornersCompatible (d : (S false).Component → ℕ)
    (H : WebPrefoam D.outputWeb) (hH : (D.webPrefoam h).BlueCornersCompatible H) :
    (D.webPrefoamWithLeft h S d).BlueCornersCompatible H := hH

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
