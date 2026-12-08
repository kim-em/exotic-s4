module

public import ExoticS4.Lib.Gl2.Tangle.MatchingBendHomology
public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumComparison

/-!
# The matching bends of the arc disk theory

The remaining geometric premise identifies the chosen rounded-link diagram
with the flat relative matching (F l.1201–1211, 1229–1231).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2DiskTheory
open Gl2 Gl2.Tangle
variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  (P : Pigments R) (hT : Transcendental k P.teeVal)

/-- The matching arc used by the constructed disk theory (F l.1201–1206). -/
abbrev arcGenerator {m : ℕ} (a : Matching m) : Arc P k (Matching.Evens m) :=
  Matching.toArc P k (Classical.choice ⟨a⟩) a

/-- The flat relative matching that rounds two arc disk generators
(F l.1203–1206). -/
def arcRoundedDiagram {m : ℕ} (a b : Matching m) : Diagram P k Empty :=
  .flat (MatchingModel.roundedObj P (arcGenerator P a) (arcGenerator P b) 0)

/-- The quantum shift of the arc disk bend (F l.1229–1231). -/
def arcRoundShift {m : ℕ} (_a _b : Matching m) : ℤ := -(m : ℤ)

/-- Construct the arc disk bend whenever the chosen link diagram is the flat
rounded matching (F l.1201–1211, 1229–1231). -/
def arcBendToDiagram {m : ℕ} (a b : Matching m) (D : Diagram P k Empty)
    (hD : D = arcRoundedDiagram P a b) :
    (((arc P hT).disk m).Hom ((arc P hT).web a) ((arc P hT).web b)).H ≃ₗ[k]
      D.linkComplex.H := by
  subst D
  exact MatchingModel.arcBendHomology P hT (arcGenerator P a) (arcGenerator P b)

/-- The constructed disk bend has the precise homogeneous shift minus m
(F l.1229–1231). -/
theorem arcBendToDiagram_grade {m : ℕ} (a b : Matching m) (D : Diagram P k Empty)
    (hD : D = arcRoundedDiagram P a b) (h q : ℤ) :
    ((((arc P hT).disk m).Hom ((arc P hT).web a) ((arc P hT).web b)).Hdeg h q).map
      (arcBendToDiagram P hT a b D hD).toLinearMap =
        D.linkComplex.Hdeg h (q + arcRoundShift a b) := by
  subst D
  change ((Arc₀.homComplex hT (arcGenerator P a) (arcGenerator P b)).Hdeg h q).map
    (MatchingModel.arcBendHomology P hT (arcGenerator P a) (arcGenerator P b)).toLinearMap =
      (arcRoundedDiagram P a b).linkComplex.Hdeg h (q + arcRoundShift a b)
  simpa only [arcRoundedDiagram, Matching.card_evens a, arcRoundShift, sub_eq_add_neg] using
    MatchingModel.arcBendHomology_grade P hT (arcGenerator P a) (arcGenerator P b) h q

end ExoticS4.Gl2DiskTheory

namespace ExoticS4.FunctorialGl2Theory
open Gl2 Gl2.Tangle Movie
universe u v w
variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  (P : Pigments R) (hT : Transcendental k P.teeVal)
  {Label : Type} (templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label)
  (closedBoundary : DiagramBoundary Empty)
  (realizesLink : SphericalLinkRealization P k closedBoundary)
  (spherical : SphericalMovieGeometry templates closedBoundary realizesLink)
  (signedMovies : SignedSphericalMovies spherical)

local notation "T" => ofArc P hT templates closedBoundary realizesLink spherical signedMovies

/-- The `bend` field for the movie extension of the arc theory, conditional
on its rounded-link diagram being the flat relative matching
(F l.1201–1211, 1229–1231). -/
def ofArc_bend {m : ℕ} (a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) :
    (((T).disk m).Hom ((T).web a) ((T).web b)).H ≃ₗ[k] (T).linkHomology ℓ :=
  Gl2DiskTheory.arcBendToDiagram P hT a b _ hD

/-- The `bend_grade` field for `ofArc`, with the constructed `roundShift = −m`
(F l.1229–1231). -/
theorem ofArc_bend_grade {m : ℕ} (a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) (h q : ℤ) :
    ((((T).disk m).Hom ((T).web a) ((T).web b)).Hdeg h q).map
      (ofArc_bend P hT templates closedBoundary realizesLink spherical signedMovies
        a b ℓ hD).toLinearMap =
        ((T).linkComplex ℓ).Hdeg h (q + Gl2DiskTheory.arcRoundShift a b) :=
  Gl2DiskTheory.arcBendToDiagram_grade P hT a b _ hD h q

end ExoticS4.FunctorialGl2Theory
