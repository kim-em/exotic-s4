module

public import ExoticS4.Lib.Movie.WhitneyEndAdmission
public import ExoticS4.Lib.Movie.RelativeShellIncrement

/-!
# Comparing two specified normalized ball readings

F l.587–601. Use the actual collared motion between the two chosen
representatives. Local finiteness, ordinary slices, time separation and
model charts are geometric requirements on its perturbation. The marked
reader supplies recuts and independently placed strips on the transported
filling. Neither input assumes a comparison of the original movies.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

namespace BallReadingContext

/-- A movie of an actual supported comparison of the two whole framed
fillings, with the continued compact sheet in the reading chart (F l.587–598). -/
structure PhysicalBallMovie (b : BallReadingContext S) (F G : Filling H X o c) where
  /-- Ambient diffeotopy transporting the initial filling. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- Bijection of labelled input balls at the endpoints. -/
  inputs : Fin F.n ≃ Fin G.n
  /-- Transport identifies the endpoint sheets, framings, balls and labels. -/
  realizes_motion : RealizesMotion F G motion inputs
  /-- The outer clock is stationary near both endpoints. -/
  collared : motion.IsCollared
  /-- Each time slice fixes the complement of the open reading ball. -/
  exterior : ∀ t, ∀ x ∉ b.chart.val '' ball 0 1, motion (t,x) = x
  /-- The same ambient motion fixes the prescribed collars pointwise. -/
  fixed : ∀ t, ∀ x ∈ b.collars, motion (t,x) = x
  /-- Boundaryless surface continuing the compact sheet being read. -/
  Source : Type
  /-- Topology on the continued surface. -/
  [topology : TopologicalSpace Source]
  /-- Two-dimensional source charts for the projection tests. -/
  [charts : ChartedSpace FlagSourcePlane Source]
  /-- Smooth compatibility of the source charts. -/
  [manifold : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source]
  /-- Time-dependent embedded sheet in the coordinates of the reading ball. -/
  family : FlagFamily Source
  /-- The compact core cuts out the transported sheet at every movie time. -/
  carrier : ∀ s ∈ Icc (0 : ℝ) 1, family.embed s '' family.core =
    ballFlagCoordinates '' (readingSurface b.chart.val (shellFilling F motion s)).carrier

attribute [local instance] PhysicalBallMovie.topology PhysicalBallMovie.charts
  PhysicalBallMovie.manifold

variable (b : BallReadingContext S) (catalogue : FlagModelCatalogue)

/-- Analytic local coverage of this physical movie. No presentations or
marked comparison steps occur in these fields (F l.587–601). -/
structure PhysicalBallMovie.Classified {F G : Filling H X o c} (D : PhysicalBallMovie b F G) :
    Prop where
  /-- Exceptional times are locally finite even at colliding source configurations. -/
  faces : ∀ (k : Fin 7) z, z ∈ configurationCore D.family k →
    ∃ U ∈ 𝓝 z, (exceptionalTimesIn D.family (k := k) U).Finite
  /-- A nonexceptional time gives an ordinary slice. -/
  slices : ∀ s ∈ Icc (0 : ℝ) 1, D.family.IsNonexceptional s → RegularFlagSlice D.family s
  /-- Two different exceptional configurations occur at different times. -/
  separated : Function.Injective (fun e : ExceptionalPoint D.family => e.parameter)
  /-- The actual exceptional germs fit the chosen model chambers. -/
  models : FlagModelLocalData catalogue D.family

/-- The existing analytic genericity and local chart interfaces suffice
for the geometric fields on a supplied physical movie (F l.587–601). -/
theorem PhysicalBallMovie.classified_of_generic {F G : Filling H X o c}
    (D : PhysicalBallMovie b F G) (generic : FlagGeneric D.family)
    (models : FlagModelLocalData catalogue D.family) : PhysicalBallMovie.Classified b catalogue D :=
  ⟨fun _ _ _ => ⟨univ, univ_mem, (generic.finite_exceptional.image
    (fun q : ExceptionalPoint D.family => q.parameter)).subset fun _ ⟨q,_,eq,_,_⟩ =>
      ⟨q,mem_univ _,eq⟩⟩, generic.ordinary_slice, generic.separated_exceptional_times, models⟩

/-- The outstanding geometric existence statement for normalized ends.
The finite-configuration test allows every partition of the participating
sources, including repeated-source faces (F l.587–601). -/
def ClassifiedBallMotions : Prop :=
  ∀ {F G : Filling H X o c}, b.HasProductCollars F → b.HasProductCollars G →
    ∀ (p : OrdinaryBallSlice b.chart.val F) (q : OrdinaryBallSlice b.chart.val G),
      p.WhitneyNormalized → q.WhitneyNormalized → RelativeBallIsotopic b.chart.val b.collars F G →
      ∃ D : PhysicalBallMovie b F G, PhysicalBallMovie.Classified b catalogue D

/-- The single marked input for a supplied physical movie. Each calibrated
cut represents the moving decorated filling. Endpoint recuts compare readings
of the normalized representatives, and the independent strips retain the
adapted relative step in the given language (PI-007, F l.582–601). -/
structure CalibratedMarkedReadings {F G : Filling H X o c} (D : PhysicalBallMovie b F G) where
  /-- Marked relative presentations at an individual cut of the moving shell. -/
  readsCut : ℝ → b.normalizedSyntax.Presentation → Prop
  /-- A marked cut presents the physical filling at that time. -/
  represents_cut : ∀ {s m}, readsCut s m → S.represents m.val (shellFilling F D.motion s)
  /-- Changes of presentation available at a regular marked cut. -/
  recut : b.normalizedSyntax.Presentation → b.normalizedSyntax.Presentation → Prop
  /-- Each recut is a step of the adapted relative language. -/
  recut_step : recut ≤ b.normalizedSyntax.step
  /-- Two marked readings of the same nonexceptional cut compare by recuts. -/
  same_cut : ∀ t, D.family.IsNonexceptional t → ∀ {m n}, readsCut t m → readsCut t n →
    Relation.EqvGen recut m n
  /-- Locally compatible readings on a regular strip. -/
  ordinary : ∀ {l r}, RegularFlagStrip D.family l r → RegularShellStripReading readsCut recut l r
  /-- Placed model comparison on one exceptional strip. -/
  exceptional : ∀ {l r} (strip : ExceptionalFlagStrip catalogue D.family l r),
    ExceptionalShellStripReading readsCut recut b.normalizedSyntax.step strip
  /-- Recut the supplied normalized initial presentation into the shell reading. -/
  initial : ∀ {m : b.normalizedSyntax.Presentation} {p : OrdinaryBallSlice b.chart.val F},
    p.WhitneyNormalized → b.reads m.val F p → ∃ m', readsCut 0 m' ∧ Relation.EqvGen recut m m'
  /-- Recut the terminal shell reading into the supplied normalized presentation. -/
  terminal : ∀ {n : b.normalizedSyntax.Presentation} {q : OrdinaryBallSlice b.chart.val G},
    q.WhitneyNormalized → b.reads n.val G q → ∃ n', readsCut 1 n' ∧ Relation.EqvGen recut n' n

/-- The exact normalized completeness field follows from classified physical
motions and a local marked calibration on each such movie (F l.587–601). -/
theorem normalized_complete_of_classified (geometric : b.ClassifiedBallMotions catalogue)
    (marked : ∀ {F G : Filling H X o c} (D : PhysicalBallMovie b F G),
      PhysicalBallMovie.Classified b catalogue D →
        Nonempty (b.CalibratedMarkedReadings catalogue D)) :
    b.normalizedSyntax.Complete
      (fun F G => RelativeBallIsotopic b.chart.val b.collars F.val G.val) :=
  fun m n _ _ hm hn motion => by
    obtain ⟨F,G,p,q,wp,wq,rm,rn,Φ,e,hΦ,_,outside,fixed⟩ :=
      b.exists_normalized_collared_comparison hm.2 hn.2 motion
    obtain ⟨D,classified⟩ := geometric rm.1 rn.1 p q wp wq
      ⟨Φ,e,hΦ,outside,fixed⟩
    obtain ⟨C⟩ := marked D classified
    obtain ⟨m',hm',left⟩ := C.initial (m := m) wp rm
    obtain ⟨n',hn',right⟩ := C.terminal (n := n) wq rn
    have start : D.family.IsNonexceptional 0 := fun e he => e.active.1.ne' he
    have finish : D.family.IsNonexceptional 1 := fun e he => e.active.2.ne he
    have mid := compare_decorated_of_collision_faces classified.faces classified.slices
      classified.separated classified.models C.recut_step
      C.same_cut C.ordinary C.exceptional le_rfl zero_le_one le_rfl start finish hm' hn'
    exact .trans m m' n (Relation.EqvGen.mono C.recut_step _ _ left)
      (.trans m' n' n mid (Relation.EqvGen.mono C.recut_step _ _ right))

end BallReadingContext
end ExoticS4.Movie
