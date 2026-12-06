module

public import ExoticS4.Lib.Movie.FiniteModelCover
public import ExoticS4.Lib.Movie.SlabPasting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reading a finite flag-model cover

F l.596–601 and 698–713. On a specified regular slice the collared reader
constructs one relative ambient realization on the original embedded band.
For an exceptional strip the two local readings compare to those of the
chosen member of a connected model family. A single reference move and the
regular-strip comparisons then suffice for finite assembly.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Gl2.Tangle
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}

/-- Slab coordinates for the flag embedding, with movie height first and the
omitted depth in the spatial factor. -/
def FlagFamily.slabEmbedding (A : FlagFamily M) (s : ℝ) (p : M) :
    SlabSpace FlagProjectionSpace :=
  let z := A.embed s p
  (z.1.2.2, (z.1.1, z.1.2.1, z.2))

section Slices

variable [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
  {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {G : MovieTrace T FlagProjectionSpace} {lo hi : ℝ} {D E : FramedDiagram P k B}
  {normal : SlabSpace FlagProjectionSpace → E2} {collars : Set FlagProjectionSpace}

/-- A supplied collared reading of a band on an actual regular flag slice.
The embedding and height come from the flag itself. The data retain the
original normal map and the geometry of every seam (F l.587–598). -/
structure CollaredFlagSlice (A : FlagFamily M) (s : ℝ)
    (G : MovieTrace T FlagProjectionSpace) (normal : SlabSpace FlagProjectionSpace → E2)
    (collars : Set FlagProjectionSpace) (lo hi : ℝ) (D E : FramedDiagram P k B) where
  regular : RegularFlagSlice A s
  nonexceptional : A.IsNonexceptional s
  /-- The actual relative slab reading, including its normal framing. -/
  adapted : AdaptedSurfaceMovie (M := M) (I := 𝓘(ℝ, FlagSourcePlane)) G lo hi B D E
  height_eq : adapted.height = A.height s
  embedding_eq : ∀ p, adapted.embedding p = A.slabEmbedding s p
  normal_eq : adapted.normal = normal
  collars_eq : adapted.collars = collars
  band_in_core : A.height s ⁻¹' Icc lo hi ⊆ A.core
  pasting : adapted.reading.HasCollaredPasting

namespace CollaredFlagSlice

variable {s : ℝ}

/-- Read the actual planar paths and decorated event templates of the slice. -/
def readMovie (g : CollaredFlagSlice A s G normal collars lo hi D E) : FramedMovie T D E :=
  g.adapted.reading.readMovie

/-- The slice reading realizes the actual flag embedding on the whole band,
with its original ordered defining map and protected spatial collars
(F l.596–601 and 698–713). -/
def realize (g : CollaredFlagSlice A s G normal collars lo hi D E) :
    CollaredSlabRealization (G.trace lo hi g.readMovie)
      (embeddedSlab (A.slabEmbedding s) normal (A.height s) lo hi) (univ ×ˢ collars) lo hi :=
  let target_eq := calc
    embeddedSlab g.adapted.embedding g.adapted.normal g.adapted.height lo hi =
        embeddedSlab (A.slabEmbedding s) g.adapted.normal (A.height s) lo hi :=
      congrArg₂ (fun e f => embeddedSlab e g.adapted.normal f lo hi)
        (funext g.embedding_eq) g.height_eq
    _ = embeddedSlab (A.slabEmbedding s) normal (A.height s) lo hi :=
      congrArg (fun n => embeddedSlab (A.slabEmbedding s) n (A.height s) lo hi) g.normal_eq
  cast (congrArg₂ (fun S C =>
    CollaredSlabRealization (G.trace lo hi g.readMovie) S (univ ×ˢ C) lo hi)
    target_eq g.collars_eq) (g.adapted.reading.realizeCollared g.pasting)

end CollaredFlagSlice
end Slices

section Comparisons

variable {Presentation : Type*} {recut step : Presentation → Presentation → Prop}
  {a b : ℝ}

/-- The geometric boundary-reading inputs at one chart. The normalized
boundary readings are compared by recuts and planar paths to the actual
ones. The only exceptional generator needed is the comparison at the
family's reference parameter, in its decorated exterior (F l.599–601). -/
structure ExceptionalStripReading (strip : ExceptionalFlagStrip catalogue A a b)
    (recut step : Presentation → Presentation → Prop)
    (reads : ExceptionalModel.Charts → Presentation × Presentation → Prop)
    (left right : Presentation) where
  /-- Read both decorated sides throughout the selected model family. -/
  boundary : ExceptionalModel.BoundaryReading
    (catalogue.family strip.chart.variant) recut reads
  /-- The two readings of the initial charts, in model clock order. -/
  actual : Presentation × Presentation
  /-- Local recuts along the chart's chamber deformation. -/
  deformation : ExceptionalModel.ChamberReading strip.chart.deformation recut reads actual
    (boundary.sides strip.chart.parameter)
  normalized :
    (strip.chart.clock a < strip.chart.clock b ∧
      ExceptionalModel.SameSides recut (left, right) actual) ∨
    (strip.chart.clock b < strip.chart.clock a ∧
      ExceptionalModel.SameSides recut (right, left) actual)
  reference : step (boundary.sides (catalogue.family strip.chart.variant).reference).1
    (boundary.sides (catalogue.family strip.chart.variant).reference).2

namespace ExceptionalStripReading

/-- Transport the reference generator along the connected family and
then across the actual chart's two boundary recuts. A reversed chart
uses the inverse comparison (F l.599–601). -/
theorem comparison {strip : ExceptionalFlagStrip catalogue A a b} {left right : Presentation}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    (reading : ExceptionalStripReading strip recut step reads left right)
    (hrecut : recut ≤ step) : Relation.EqvGen step left right := by
  have hreference := (ExceptionalModel.exceptional_germ_has_model reading.boundary
    strip.chart.parameter strip.chart.deformation reading.actual reading.deformation).2.2
  have compare (first last : Presentation)
      (h : ExceptionalModel.SameSides recut (first, last)
        reading.actual) :
      Relation.EqvGen step first last :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.mono hrecut _ _
      (Relation.EqvGen.trans _ _ _ h.1 hreference.1))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ reading.reference)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.mono hrecut _ _
          (Relation.EqvGen.trans _ _ _ h.2 hreference.2))))
  exact reading.normalized.elim (fun h => compare left right h.2)
    (fun h => Relation.EqvGen.symm _ _ (compare right left h.2))

end ExceptionalStripReading

/-- A regular strip reader need only compare nearby slices by planar moves
and recuts; connectedness gives the comparison across the entire strip
(F l.599–601). -/
theorem RegularFlagStrip.comparison (strip : RegularFlagStrip A a b)
    (read : (s : ℝ) → A.IsNonexceptional s → Presentation)
    (nearby : ∀ t : Icc a b, ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut
      (read u.val (strip.nonexceptional u.val u.property))
      (read t.val (strip.nonexceptional t.val t.property))) :
    Relation.EqvGen recut
      (read a (strip.nonexceptional a ⟨le_rfl, strip.ordered⟩))
      (read b (strip.nonexceptional b ⟨strip.ordered, le_rfl⟩)) := by
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f (t : Icc a b) : Quot recut :=
    Quot.mk recut (read t.val (strip.nonexceptional t.val t.property))
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr fun t =>
    (nearby t).mono fun _ h => Quot.eqvGen_sound h
  exact Quot.eqvGen_exact
    (hloc.apply_eq_of_preconnectedSpace ⟨a, le_rfl, strip.ordered⟩ ⟨b, strip.ordered, le_rfl⟩)

/-- Compare the readings at the two ends of a finite cover. Every join uses
the same reading at the common cut. Exceptional comparisons are obtained
from the reference generator and the connected-family argument above
(F l.599–601). -/
theorem FiniteModelCoverOn.compare {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b)
    (read : (s : ℝ) → A.IsNonexceptional s → Presentation)
    (hrecut : recut ≤ step)
    (regular : ∀ {a b : ℝ} (strip : RegularFlagStrip A a b), ∀ t : Icc a b,
      ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut
        (read u.val (strip.nonexceptional u.val u.property))
      (read t.val (strip.nonexceptional t.val t.property)))
    {reads : ∀ {a b : ℝ}, ExceptionalFlagStrip catalogue A a b →
      ExceptionalModel.Charts → Presentation × Presentation → Prop}
    (exceptional : ∀ {a b : ℝ} (strip : ExceptionalFlagStrip catalogue A a b),
      Nonempty (ExceptionalStripReading strip recut step (reads strip)
        (read a strip.left_nonexceptional) (read b strip.right_nonexceptional))) :
    Relation.EqvGen step (read a cover.left_nonexceptional) (read b cover.right_nonexceptional) :=
  match cover with
  | .regular strip => Relation.EqvGen.mono hrecut _ _ (strip.comparison read (regular strip))
  | .exceptional strip => (exceptional strip).elim fun reading => reading.comparison hrecut
  | .append left right => Relation.EqvGen.trans _ _ _
      (left.compare read hrecut regular exceptional) (right.compare read hrecut regular exceptional)

end Comparisons
end ExoticS4.Movie
