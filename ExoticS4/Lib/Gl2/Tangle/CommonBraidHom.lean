/- Hom comparison for a presented common braid cancellation (F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.HomRetraction
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two

/-!
# Hom comparison after placed Reidemeister II cancellation

A cancelling two-crossing pair may occur in different exteriors at the two
ends of a Hom. The concrete Reidemeister II maps and a crossingless reading
of each exterior give the coefficient retraction in every quantum degree.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {P : Pigments R}

namespace Diagram

/-- The complex of a crossingless presentation is entirely in homological
degree zero, including after planar closure (F l.1347–1350, 1357–1359). -/
theorem deg_eq_zero_of_crossings_eq_zero {E : Type} (D : Diagram P k E)
    (h : D.crossings = 0) (i : D.complex.X.ι) : D.complex.deg i = 0 := by
  induction D with
  | flat => rfl
  | positive => simp [crossings] at h
  | negative => simp [crossings] at h
  | tensor _ _ ihL ihR =>
      obtain ⟨hL, hR⟩ := Nat.add_eq_zero_iff.mp h
      change _ + _ = 0
      rw [ihL hL i.1, ihR hR i.2, add_zero]
  | reglue _ _ ih => exact ih h i
  | close _ _ ih => exact ih h i

end Diagram

namespace DiagramContext

variable {E : Type}

/-- Cancel the indicated parallel or antiparallel RII pair inside an
arbitrary presented exterior (F l.1272–1283, 1348–1350). -/
def cancelBraidPair (H : DiagramContext P k Bool E) (parallel : Bool) :
    Cx.HEquiv
      (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
        else ReidemeisterDiagram.antiparallelBigon)).complex
      (H.plug ReidemeisterDiagram.r2Strands).complex :=
  match parallel with
  | true => H.mapHEquiv FoamCat.RII.Parallel.equiv
  | false => H.mapHEquiv FoamCat.antiparallelEquiv

/-- The actual all-quantum Hom after cancelling the specified common outside
pair. The closing and regluing of the two exterior diagrams remain in the
degree-zero model (F l.1346–1350). -/
def braidPairHomRetract (H J : DiagramContext P k Bool E) (parallel : Bool)
    (hH : (H.plug ReidemeisterDiagram.r2Strands).crossings = 0)
    (hJ : (J.plug ReidemeisterDiagram.r2Strands).crossings = 0) :
    GComplex.DeformationRetract
      (FoamCat.homComplex
        (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex)
      (FoamCat.homComplex (H.plug ReidemeisterDiagram.r2Strands).complex
        (J.plug ReidemeisterDiagram.r2Strands).complex) :=
  FoamCat.homDeformationRetract (H.cancelBraidPair parallel) (J.cancelBraidPair parallel)
    (Diagram.deg_eq_zero_of_crossings_eq_zero _ hH)
    (Diagram.deg_eq_zero_of_crossings_eq_zero _ hJ)

/-- The same placed comparison from a slide source identified by a marked
movie with the common-braid source, and from the cancelled endpoints to
their marked matching presentations (F l.1346–1350, 1383). -/
def braidPairSlideMatchingRetract [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) (H J : DiagramContext P k Bool E) (parallel : Bool)
    {K : Cx (FoamCat P k E)} {a b : Arc P k E}
    (slide : Cx.HEquiv K
      (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
        else ReidemeisterDiagram.antiparallelBigon)).complex)
    (left : (H.plug ReidemeisterDiagram.r2Strands).complex ≅ MatchingModel.matchingCx P a)
    (right : (J.plug ReidemeisterDiagram.r2Strands).complex ≅ MatchingModel.matchingCx P b) :
    GComplex.DeformationRetract
      (FoamCat.Reduced.homComplex K
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex)
      (Arc₀.homComplex hT a b) :=
  MatchingModel.homDeformationRetract hT
    (slide.trans ((H.cancelBraidPair parallel).trans (Cx.HEquiv.ofIso left)))
    ((J.cancelBraidPair parallel).trans (Cx.HEquiv.ofIso right))

end DiagramContext

end ExoticS4.Gl2.Tangle
