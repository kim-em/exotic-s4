module

public import ExoticS4.Lib.Movie.WhitneyEndNormalization

/-! # Ball admission with the normalized ends frozen

F l.587–601. The existential representative of a filling is chosen by a
collar-fixed motion. A reading must use that representative's actual ordinary
slice with the raw Whitney rank. Interior ordinary cuts continue to use
`OrdinaryBallSlice`.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Metric TauCeti
open scoped Manifold ContDiff

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- A slice that can be frozen for a relative Whitney perturbation (F l.587–601). -/
def OrdinaryBallSlice.WhitneyNormalized {β : E4 → X} {F : Filling H X o c}
    (g : OrdinaryBallSlice β F) : Prop :=
  @FlagFamily.WhitneyEnd _ g.topology g.charts g.family g.time

namespace BallReadingContext

variable (b : BallReadingContext S)

/-- Choose a normalized ordinary representative by an actual relative
motion before the parameter ends are fixed (F l.587–601). -/
def normalizedAdmissible (F : Filling H X o c) : Prop :=
  b.compatible F ∧ b.HasProductCollars F ∧
    ∃ G, RelativeBallIsotopic b.chart.val b.collars F G ∧ b.HasProductCollars G ∧
      ∃ g : OrdinaryBallSlice b.chart.val G, g.WhitneyNormalized

/-- Test the rank on the slice used by this particular endpoint reading
(F l.587–601). -/
def normalizedRepresentsRel (m : S.Presentation) (F : Filling H X o c) : Prop :=
  b.HasProductCollars F ∧ ∃ G, RelativeBallIsotopic b.chart.val b.collars F G ∧
    ∃ g : OrdinaryBallSlice b.chart.val G, g.WhitneyNormalized ∧ b.reads m G g

/-- The fixed-chart syntax used when the Whitney jet will be frozen (F l.587–601). -/
abbrev normalizedSyntax := S.relativeRestriction b.normalizedAdmissible b.adapted
  b.normalizedRepresentsRel b.localStep

/-- A supported coordinate straightening passing the two tests on the same
transported slice gives admission for the original filling (F l.587–601). -/
theorem normalizedAdmissible_of_coordinate_normalization {F : Filling H X o c}
    (compatible : b.compatible F) (products : b.HasProductCollars F)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (compact : IsCompact K)
    (inside : K ⊆ ball 0 1) (fixed : ∀ t z, z ∉ K → Λ (t, z) = z)
    (protect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' K))
    (tubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' K))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M)
    (carrier : A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    (ordinary : RegularFlagSlice (A.transportReading Λ.final) 0)
    (rank : (A.transportReading Λ.final).WhitneyEnd 0) : b.normalizedAdmissible F :=
  let ⟨G, motion, prod, eqn⟩ :=
    b.exists_coordinate_representative products Λ compact inside fixed protect tubes
  let g : OrdinaryBallSlice b.chart.val G := {
    Source := M
    family := A.transportReading Λ.final
    time := 0
    time_mem := ⟨le_rfl, zero_le_one⟩
    carrier := (A.transportReading_carrier _ carrier).trans
      (congrArg (ballFlagCoordinates '' ·) eqn)
    regular := ordinary
    nonexceptional := fun q heq => (ne_of_gt q.active.1) heq }
  ⟨compatible, products, G, motion, prod, g, rank⟩

/-- The collared comparison starts and ends at the normalized representatives
of the two supplied readings and fixes the same exterior throughout (F l.587–601). -/
theorem exists_normalized_collared_comparison {m n : S.Presentation} {F G : Filling H X o c}
    (hm : b.normalizedRepresentsRel m F) (hn : b.normalizedRepresentsRel n G)
    (hFG : RelativeBallIsotopic b.chart.val b.collars F G) :
    ∃ (F' G' : Filling H X o c) (p : OrdinaryBallSlice b.chart.val F')
      (q : OrdinaryBallSlice b.chart.val G'), p.WhitneyNormalized ∧ q.WhitneyNormalized ∧
      b.reads m F' p ∧ b.reads n G' q ∧
      ∃ (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F'.n ≃ Fin G'.n),
        RealizesMotion F' G' Φ e ∧ Φ.IsCollared ∧
          (∀ t, ∀ x ∉ b.chart.val '' ball 0 1, Φ (t, x) = x) ∧
          ∀ t, ∀ x ∈ b.collars, Φ (t, x) = x :=
  let ⟨F', hF, p, wp, rp⟩ := hm.2
  let ⟨G', hG, q, wq, rq⟩ := hn.2
  ⟨F', G', p, q, wp, wq, rp, rq, hF.splice_endpoints hFG hG⟩

end BallReadingContext
end ExoticS4.Movie
