module

public import ExoticS4.Lib.Movie.FlagChange

/-!
# Independent decorated readings of a transition shell

F l.585–601. Each classified strip can be read in its own decorated placement.
At a shared cut, compare both readings in the actual enlarged shell slice
with its prescribed exterior, collars and labels. This supplies the coherent
strip comparisons consumed by the Design B flag-change theorem.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set TauCeti
open scoped Manifold ContDiff Topology

namespace ExceptionalStripReading

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue} {a b : ℝ}
  {Presentation : Type*} {recut step : Presentation → Presentation → Prop}
  {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
  {strip : ExceptionalFlagStrip catalogue A a b} {p q p' q' : Presentation}

/-- A chart comparison accepts independent endpoint recuts and retains
the same model family, chamber path and reference move (F l.599–601). -/
def recutEnds (r : ExceptionalStripReading strip recut step reads p q)
    (left : Relation.EqvGen recut p' p) (right : Relation.EqvGen recut q' q) :
    ExceptionalStripReading strip recut step reads p' q' where
  boundary := r.boundary
  actual := r.actual
  deformation := r.deformation
  normalized := r.normalized.elim
    (fun h => Or.inl ⟨h.1, .trans _ _ _ left h.2.1, .trans _ _ _ right h.2.2⟩)
    (fun h => Or.inr ⟨h.1, .trans _ _ _ right h.2.1, .trans _ _ _ left h.2.2⟩)
  reference := r.reference

end ExceptionalStripReading

variable {P : Type*} (realizes : ℝ → P → Prop) (recut : P → P → Prop)

/-- Independent decorated readings along a regular strip of the actual shell.
The cut-dependent realization keeps the entire enlarged shell slice (F l.596–601). -/
structure RegularShellStripReading (a b : ℝ) where
  /-- Strip-specific decorated presentation at each regular time. -/
  read : (t : Icc a b) → {p : P // realizes t p}
  nearby : ∀ t, ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut (read u).val (read t).val

variable {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}

/-- Two independently decorated global readings at an exceptional strip,
with the local chamber comparison in their actual exterior (F l.596–601). -/
structure ExceptionalShellStripReading (step : P → P → Prop) {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) where
  /-- The independently chosen reading at the lower parameter. -/
  left : {p : P // realizes a p}
  /-- The independently chosen reading at the upper parameter. -/
  right : {p : P // realizes b p}
  /-- Geometric interpretation of a charted model's two decorated sides. -/
  readsModel : ExceptionalModel.Charts → P × P → Prop
  /-- The charted comparison for these two actual presentations. -/
  comparison : ExceptionalStripReading strip recut step readsModel left.val right.val

universe v

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The actual labelled filling on a slice of the full shell motion,
using the same collared clock as the flag family (F l.589–598). -/
def shellFilling (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (s : ℝ) :
    Filling H X o c :=
  let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
  let φ := Φ.timeSlice t
  F.map φ (Φ.isOrientationPreservingAt_timeSlice (by simp) o t)
    (SurfaceData.isMapOf_of_compact c φ.toEquiv c)

/-- The sheet's defining map and carrier are exactly the ambient transport
on the collared clock (F l.589–598). -/
theorem shellFilling_surface (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (s : ℝ) :
    let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
    (shellFilling F Φ s).surface = F.surface.map (Φ.timeSlice t).toEquiv :=
  rfl

/-- The transported label keeps its original dependent link type
(F l.589–598). -/
theorem shellFilling_tag (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (s : ℝ) (i : Fin F.n) : (shellFilling F Φ s).tag i = F.tag i :=
  rfl

/-- Each input chart follows the actual ambient motion at the same time
as the shell surface (F l.589–598). -/
theorem shellFilling_chart (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (s : ℝ) (i : Fin F.n) (y : E4) :
    let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
    (shellFilling F Φ s).chart i y = Φ.timeSlice t (F.chart i y) :=
  rfl

/-- Inputs for comparing independently read strips of a physically realized
transition shell (F l.585–601). The realization predicate specifies the
global readings with this shell's exterior and dependent labels. The
shared-cut recut only concerns readings admitted by this predicate. -/
structure DecoratedShellReading (S : Syntax.{0, v} (Filling H X o c))
    (A : FlagFamily M) (catalogue : FlagModelCatalogue) (shell : ℝ → Filling H X o c) where
  generic : FlagGeneric A
  models : FlagModelLocalData catalogue A
  /-- Readings fitted to this cut's exterior, framing and dependent labels. -/
  realizes : ℝ → S.Presentation → Prop
  represents : ∀ {s p}, realizes s p → S.represents p (shell s)
  /-- A chosen global reading for use at a join of the finite cover. -/
  read : ∀ s, A.IsNonexceptional s → {p : S.Presentation // realizes s p}
  /-- The independent regular comparison rules in the global language. -/
  recut : S.Presentation → S.Presentation → Prop
  recut_step : recut ≤ S.step
  shared_cut : ∀ s, A.IsNonexceptional s → ∀ {p q},
    realizes s p → realizes s q → Relation.EqvGen recut p q
  /-- Each regular strip can choose its own local reading. -/
  regular : ∀ {a b : ℝ}, RegularFlagStrip A a b → RegularShellStripReading realizes recut a b
  /-- Each exceptional strip can choose its own calibrated ends. -/
  exceptional : ∀ {a b : ℝ} (strip : ExceptionalFlagStrip catalogue A a b),
    ExceptionalShellStripReading realizes recut S.step strip

namespace DecoratedShellReading

variable {S : Syntax.{0, v} (Filling H X o c)} {shell : ℝ → Filling H X o c}

/-- Supply the strip comparisons for the Design B flag-change theorem. At
each ordinary cut, recuts compare the selected global reading to the
independently chosen strip reading (F l.596–601). -/
def toFlagChangeReading (D : DecoratedShellReading S A catalogue shell) :
    FlagChangeReading S A catalogue where
  generic := D.generic
  models := D.models
  read := fun s h => (D.read s h).val
  recut := D.recut
  recut_step := D.recut_step
  nearby := fun strip t =>
    let r := D.regular strip
    (r.nearby t).mono fun u hu =>
      let uh := strip.nonexceptional u.val u.property
      let th := strip.nonexceptional t.val t.property
      .trans _ _ _ (D.shared_cut u.val uh (D.read u.val uh).property (r.read u).property)
        (.trans _ _ _ hu (D.shared_cut t.val th (r.read t).property (D.read t.val th).property))
  readsModel := fun strip => (D.exceptional strip).readsModel
  exceptional := fun strip =>
    let r := D.exceptional strip
    let hl := strip.left_nonexceptional
    let hr := strip.right_nonexceptional
    ⟨r.comparison.recutEnds
      (D.shared_cut _ hl (D.read _ hl).property r.left.property)
      (D.shared_cut _ hr (D.read _ hr).property r.right.property)⟩

/-- Every chosen cut reading realizes the actual global shell filling.
The same proof applies to the presentation returned by the flag-change
adapter (F l.596–601). -/
theorem read_represents (D : DecoratedShellReading S A catalogue shell)
    (s : ℝ) (h : A.IsNonexceptional s) :
    S.represents (D.toFlagChangeReading.read s h) (shell s) :=
  D.represents (D.read s h).property

/-- The classified source gives an ordinary slice in the enlarged physical
chart. Its exact carrier equality includes the annulus as well as the
rigid inner region (F l.585–601). -/
def ordinarySlice [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (D : DecoratedShellReading S A catalogue shell) {β : E4 → X}
    (s : ℝ) (hs : s ∈ Icc 0 1) (h : A.IsNonexceptional s)
    (carrier : A.embed s '' A.core =
      ballFlagCoordinates '' (readingSurface β (shell s)).carrier) :
    OrdinaryBallSlice β (shell s) where
  Source := M
  family := A
  time := s
  time_mem := hs
  carrier := carrier
  regular := D.generic.ordinary_slice s hs h
  nonexceptional := h

/-- Join the independently read strips at their actual shared cuts. The
comparison applies to a finite cover of the enlarged shell, with the
ordinary and exceptional data from that same source (F l.596–601). -/
theorem compare (D : DecoratedShellReading S A catalogue shell)
    {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b) :
    Relation.EqvGen S.step
      (D.read a cover.left_nonexceptional).val (D.read b cover.right_nonexceptional).val :=
  let r := D.toFlagChangeReading
  cover.compare r.read r.recut_step r.nearby r.exceptional

end DecoratedShellReading
end ExoticS4.Movie
