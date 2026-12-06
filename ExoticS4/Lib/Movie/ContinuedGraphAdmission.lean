module

public import ExoticS4.Lib.Movie.GraphEndpointAdmission

/-!
# Ordinary admission from an actual graph continuation

F l.587–598. The graph describes the continued zero sheet near the entire
punctured carrier. Project that compact carrier to the two graph coordinates
to obtain the exact ordinary reading core, with the original filling and collars.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BallReadingContext

open Filter Set
open scoped ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax (Filling H X o c)}

/-- F l.587–598. An actual local graph description of the continued zero
sheet gives ordinary admission. Compactness and the exact in-ball graph
core follow from the original framed filling, with the ordered defining
map from its reading chart. -/
theorem admissible_of_continuedReadingGraph (b : BallReadingContext S)
    {F : Filling H X o c} (compatible : b.compatible F) (products : b.HasProductCollars F)
    {hole : Set E4} (C : RegularContinuation (readingSurface b.chart.val F) hole)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (graph : ∀ᶠ z in 𝓝ˢ (readingSurface b.chart.val F).carrier,
      z ∈ C.sheet.carrier ↔ ballFlagCoordinates z ∈ range (readingGraph planar depth)) :
    b.admissible F :=
  let project : FlagAmbientSpace → FlagSourcePlane := fun p => (p.1.1, p.1.2.2)
  let coordinates := project ∘ ballFlagEquiv
  let K := coordinates '' (readingSurface b.chart.val F).carrier
  have hproject : Continuous project := continuous_fst.fst.prodMk continuous_fst.snd.snd
  have hK : IsCompact K :=
    (isCompact_readingSurface b.chart.property F).image (hproject.comp ballFlagEquiv.continuous)
  have core : readingGraph planar depth '' K =
      ballFlagCoordinates '' (readingSurface b.chart.val F).carrier :=
    (image_image _ _ _).trans <| Set.image_congr fun z hz =>
      let hC := (C.carrier_iff z).mp hz
      let hzGraph := ((eventually_nhdsSet_iff_forall.mp graph z hz).self_of_nhds).mp
        (show z ∈ C.sheet.carrier from ⟨hC.1, hC.2.1⟩)
      hzGraph.elim fun q hq =>
        calc
          readingGraph planar depth (coordinates z) =
              readingGraph planar depth (project (ballFlagCoordinates z)) := rfl
          _ = readingGraph planar depth (project (readingGraph planar depth q)) :=
            congrArg (readingGraph planar depth ∘ project) hq.symm
          _ = readingGraph planar depth q := rfl
          _ = ballFlagCoordinates z := hq
  b.admissible_of_readingGraph compatible products hK hp hd core

end ExoticS4.Movie.BallReadingContext
