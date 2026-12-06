module

public import ExoticS4.Lib.Movie.DecoratedShellReading
public import ExoticS4.Lib.Movie.ExceptionalPlacement

/-!
# Reading a strip in its fixed decorated exterior

F l.582–586, 596–601. Local recuts with supported realizations can be placed
in a framed exterior throughout the chamber and model deformations. The
reference move is placed with its own physical realization. At the two cuts
the prescribed readings may be independently normalized.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set Gl2.Tangle
open scoped Manifold ContDiff Topology

/-- Construct a regular strip reader from marked cut germs. Each cut has
a locally extending calibration, and any two calibrations of the same
physical cut compare by recuts (F l.582–586, 596–601). -/
def RegularShellStripReading.of_cut_germs {P : Type*} {a b : ℝ}
    {realizes : ℝ → P → Prop} {recut : P → P → Prop}
    (germs : ∀ t : Icc a b, ∃ p, realizes t p ∧ ∀ᶠ u : Icc a b in 𝓝 t,
      ∃ q, realizes u q ∧ Relation.EqvGen recut q p)
    (shared : ∀ t : Icc a b, ∀ p q, realizes t p → realizes t q → Relation.EqvGen recut p q) :
    RegularShellStripReading realizes recut a b where
  read t := ⟨(germs t).choose, (germs t).choose_spec.1⟩
  nearby t := (germs t).choose_spec.2.mono fun u ⟨q, hq, path⟩ =>
    .trans _ _ _ (shared u _ q (germs u).choose_spec.1 hq) path

namespace ExceptionalStripReading

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue} {l r : ℝ}
  {strip : ExceptionalFlagStrip catalogue A l r}
  {P Q : Type*} {localRecut localStep : P → P → Prop} {recut step : Q → Q → Prop}
  {reads : ExceptionalModel.Charts → P × P → Prop} {p q : P}

/-- Lift both sides of the chart, including a reversed clock, to a marked
placement. The model-reading predicate on the target is prescribed and
must recognize the actual placed sides (F l.596–601). -/
def place (D : ExceptionalStripReading strip localRecut localStep reads p q) (f : P → Q)
    (transport : ∀ {u v}, Relation.EqvGen localRecut u v → Relation.EqvGen recut (f u) (f v))
    (reference : let m := D.boundary.sides (catalogue.family strip.chart.variant).reference
      step (f m.1) (f m.2))
    {readsPlaced : ExceptionalModel.Charts → Q × Q → Prop}
    (model : ∀ C sides, reads C sides → readsPlaced C (Prod.map f f sides)) :
    ExceptionalStripReading strip recut step readsPlaced (f p) (f q) :=
  let both {u v : P × P} (h : ExceptionalModel.SameSides localRecut u v) :
      ExceptionalModel.SameSides recut (Prod.map f f u) (Prod.map f f v) :=
    ⟨transport h.1, transport h.2⟩
  { boundary := {
      sides := fun t => Prod.map f f (D.boundary.sides t)
      realizes := fun t => model _ _ (D.boundary.realizes t)
      locally_same := fun t => (D.boundary.locally_same t).mono fun _ h => both h }
    actual := Prod.map f f D.actual
    deformation := {
      sides := fun t => Prod.map f f (D.deformation.sides t)
      realizes := fun t => model _ _ (D.deformation.realizes t)
      at_actual := congrArg (Prod.map f f) D.deformation.at_actual
      at_model := congrArg (Prod.map f f) D.deformation.at_model
      locally_same := fun t => (D.deformation.locally_same t).mono fun _ h => both h }
    normalized := D.normalized.elim (fun h => Or.inl ⟨h.1, both h.2⟩)
      (fun h => Or.inr ⟨h.1, both h.2⟩)
    reference := reference }

end ExceptionalStripReading

namespace MovieTrace.Templates

variable {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue} {l r : ℝ}
  {strip : ExceptionalFlagStrip catalogue A l r}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {S S' : Type} {B : DiagramBoundary S}
  {B' : DiagramBoundary S'} {D F : FramedDiagram P k B}

/-- Admission of a placed local comparison uses the trace of the actual
framed diagram in its fixed exterior, rel the full protected region (F l.596–601). -/
def AdmitsPlacedComparison (G : Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    (rel : FramedMovie T D F → FramedMovie T D F → Prop)
    (placed : FramedMovie T (H.plug D) (H.plug F) → FramedMovie T (H.plug D) (H.plug F) → Prop) :
    Prop :=
  let E := G.exterior a b H hH
  ∀ u v, rel u v → Nonempty (RelativeSlabRealization
    ((ofTemplates G).trace a b (.inContext H hH u)) ((ofTemplates G).trace a b (.inContext H hH v))
    (E.placement '' C ∪ (E.outerDomain : Set _))) → placed (.inContext H hH u) (.inContext H hH v)

/-- The exceptional shell reader in a specified physical framed exterior.
The same support and overlap rules place the local recuts and the central
reference move. Endpoint recuts can choose independent shell presentations.
Outer time `l,r` and the physical movie levels `a,b` are distinct (F l.596–601). -/
def placedShellStrip (G : Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    {localRecut localStep : FramedMovie T D F → FramedMovie T D F → Prop}
    {u v : FramedMovie T D F}
    {reads : ExceptionalModel.Charts → FramedMovie T D F × FramedMovie T D F → Prop}
    (localReading : ExceptionalStripReading strip (G.SupportedContextRecut a b H hH C localRecut)
      (G.SupportedContextRecut a b H hH C localStep) reads u v)
    {recut step : FramedMovie T (H.plug D) (H.plug F) → FramedMovie T (H.plug D) (H.plug F) → Prop}
    (admitRecut : G.AdmitsPlacedComparison a b H hH C localRecut recut)
    (admitStep : G.AdmitsPlacedComparison a b H hH C localStep step)
    {readsPlaced : ExceptionalModel.Charts →
      FramedMovie T (H.plug D) (H.plug F) × FramedMovie T (H.plug D) (H.plug F) → Prop}
    (model : ∀ chart sides, reads chart sides →
      readsPlaced chart (.inContext H hH sides.1, .inContext H hH sides.2))
    {realizes : ℝ → FramedMovie T (H.plug D) (H.plug F) → Prop}
    (left : {p // realizes l p}) (right : {p // realizes r p})
    (hl : Relation.EqvGen recut left.val (.inContext H hH u))
    (hr : Relation.EqvGen recut right.val (.inContext H hH v)) :
    ExceptionalShellStripReading realizes recut step strip :=
  let f := fun w : FramedMovie T D F => w.inContext H hH
  let m := localReading.boundary.sides (catalogue.family strip.chart.variant).reference
  let ref := localReading.reference
  have placed : step (f m.1) (f m.2) :=
    let ⟨motion, room, source, target⟩ := ref.2
    admitStep _ _ ref.1 ⟨G.realizeInContext a b H hH _ _ motion source target room⟩
  let reading := localReading.place f
    (fun path => G.comparePlacedRecuts a b H hH admitRecut path) placed model
  ⟨left, right, readsPlaced, reading.recutEnds hl hr⟩

end MovieTrace.Templates
end ExoticS4.Movie
