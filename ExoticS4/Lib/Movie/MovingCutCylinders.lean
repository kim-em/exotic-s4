module

public import ExoticS4.Lib.Movie.MovingTraceRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutGeometry

/-!
# Signed cylinders of moving planar cuts

F l.582–601 and 1272–1283. Once the decorated stills on a placed planar
track come with finite recut programs based at a common reference, the
relative programs between cut levels compose exactly. Comparing a
geometric evaluator on each planar clip then proves subdivision
invariance of its signed homotopy class.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PlacedPlanarTrack

open CategoryTheory Gl2.Tangle

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k Label : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : ℝ} {C : Set V} {G : MovieTrace T V}
  {motion : SpatialTransport V a C} {profile : SurfaceData V}
  (track : PlacedPlanarTrack G B motion profile)
  {reference : Diagram P k C₀}
  (anchor : ∀ t, MovieTool.Recut reference (track.diagram t).diagram)

/-- The finite cylinder from one moving cut to another, using the
existing reverse and composition programs. Its geometric witness
is the chosen actual clip on that subband (F l.582–601). -/
def cutCylinder {l r : ℝ} (h : l ≤ r) :
    PlanarRecut T B (track.diagram l) (track.diagram r) where
  algebra := (anchor l).reverse.then (anchor r)
  geometry := track.clip l r h

/-- Recutting an interval at a new moving decorated still leaves the
signed evaluated cylinder unchanged (F l.582–601). -/
theorem cutCylinder_comp {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r) :
    (track.cutCylinder anchor hl).algebra.iso.hom ≫ (track.cutCylinder anchor hr).algebra.iso.hom =
      (track.cutCylinder anchor (hl.trans hr)).algebra.iso.hom := by
  simp [cutCylinder, MovieTool.Recut.iso, Category.assoc]

/-- Geometric evaluation agrees up to homotopy with the one finite
cylinder for any finite partition of the calibrated track. The
calibration is per planar clip in the original evaluator
(F l.582–601 and 1272–1283). -/
theorem rawMap_readCuts_homotopic
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    (calibrated : ∀ (l r : ℝ) (h : l ≤ r),
      Cx.Homotopic ((track.read h).rawMap eventMap) (track.cutCylinder anchor h).algebra.iso.hom)
    {l r : ℝ} (cuts : FramedMovie.ProductCuts l r) :
    Cx.Homotopic ((track.readCuts cuts).rawMap eventMap)
      (track.cutCylinder anchor cuts.ordered).algebra.iso.hom := by
  induction cuts with
  | single h => exact calibrated _ _ h
  | split left right hl hr =>
    rw [readCuts, FramedMovie.rawMap_then]
    exact ((hl.comp_left ((track.readCuts right).rawMap eventMap)).trans
      (Cx.Homotopic.comp_right _ hr)).trans
      (Cx.Homotopic.of_eq (track.cutCylinder_comp anchor left.ordered right.ordered))

/-- Two arbitrary finite subdivisions of the same calibrated planar
track determine the same signed homotopy class (F l.582–601). -/
theorem signedClass_eq_of_partitions
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    (calibrated : ∀ (l r : ℝ) (h : l ≤ r),
      Cx.Homotopic ((track.read h).rawMap eventMap) (track.cutCylinder anchor h).algebra.iso.hom)
    {l r : ℝ} (left right : FramedMovie.ProductCuts l r) :
    Quot.mk Cx.Homotopic ((track.readCuts left).rawMap eventMap) =
      Quot.mk Cx.Homotopic ((track.readCuts right).rawMap eventMap) :=
  Quot.sound ((track.rawMap_readCuts_homotopic anchor eventMap calibrated left).trans
    (track.rawMap_readCuts_homotopic anchor eventMap calibrated right).symm)

end ExoticS4.Movie.PlacedPlanarTrack
