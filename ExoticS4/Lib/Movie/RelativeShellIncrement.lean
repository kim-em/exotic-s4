module

public import ExoticS4.Lib.Movie.CollisionSubdivision
public import ExoticS4.Lib.Movie.DecoratedShellReading
public import ExoticS4.Lib.Movie.TimeSubdivision
public import ExoticS4.Lib.Movie.RelativeEndpointSplice

/-!
# Decorated ball comparisons on a subinterval

F l.589–601. The motion from one actual decorated cut to another is the
time increment on the collared clock. This gives the geometric comparison
even when the local chart or the framed reading at either end was chosen
independently and is identified by its full germ.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped ContDiff Manifold Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

private def shellTime (s : ℝ) : unitInterval :=
  ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩

/-- The quotient of the two time slices transports all input charts,
dependent tags and both defining functions between the cuts (F l.596–601). -/
theorem realizesMotion_shellIncrement (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (a b : ℝ) :
    RealizesMotion (shellFilling F Φ a) (shellFilling F Φ b)
      (timeIncrement Φ ⟨_, collaredSmoothTransition_mem a⟩ ⟨_, collaredSmoothTransition_mem b⟩)
      (Equiv.refl _) := by
  let φ := Φ.timeSlice (shellTime a)
  let ψ := Φ.timeSlice (shellTime b)
  let Δ := timeIncrement Φ (shellTime a) (shellTime b)
  have he : Δ.final = φ.symm.trans ψ := timeIncrement_final _ _ _
  refine ⟨⟨univ, isCompact_univ, fun _ _ hx => (hx trivial).elim⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · exact fun i => Eventually.of_forall fun y =>
      (congrArg ψ (φ.symm_apply_apply (F.chart i y))).symm.trans
        (congrArg (fun d : Diffeomorph (𝓡 4) (𝓡 4) X X ∞ => d (φ (F.chart i y))) he.symm)
  · change ψ '' F.surface.carrier = Δ.final '' (φ '' F.surface.carrier)
    simp [he, image_image, Function.comp_def]
  · exact Eventually.of_forall fun x => congrArg F.surface.f
      (show ψ.symm (Δ.final x) = φ.symm x by rw [he]; exact ψ.symm_apply_apply _)

/-- Every subinterval inherits the same protected collars and exterior.
The input labels are identified by their original indices at both cuts
(F l.596–601). -/
theorem relativeBallIsotopic_shellIncrement {β : E4 → X} {collars : Set X}
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (outside : ∀ t x, x ∉ β '' ball 0 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ collars → Φ (t, x) = x) (a b : ℝ) :
    RelativeBallIsotopic β collars (shellFilling F Φ a) (shellFilling F Φ b) :=
  ⟨_, _, realizesMotion_shellIncrement F Φ a b,
    fun t x hx => timeIncrement_fix Φ _ _ (fun u => outside u x hx) t,
    fun t x hx => timeIncrement_fix Φ _ _ (fun u => fixed u x hx) t⟩

/-- Compare independently normalized endpoint fillings in the same decorated
ball. The endpoint motions may reindex labelled inputs. Their composite
with the actual increment has stationary end collars (F l.589–601). -/
theorem exists_collared_shell_comparison {β : E4 → X} {collars : Set X}
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (outside : ∀ t x, x ∉ β '' ball 0 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ collars → Φ (t, x) = x) {a b : ℝ} {G K : Filling H X o c}
    (left : RelativeBallIsotopic β collars (shellFilling F Φ a) G)
    (right : RelativeBallIsotopic β collars (shellFilling F Φ b) K) :
    ∃ (Ψ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G.n ≃ Fin K.n),
      RealizesMotion G K Ψ e ∧ Ψ.IsCollared ∧
      (∀ t x, x ∉ β '' ball 0 1 → Ψ (t, x) = x) ∧
      ∀ t x, x ∈ collars → Ψ (t, x) = x :=
  left.splice_endpoints (relativeBallIsotopic_shellIncrement F Φ outside fixed a b) right

section Readings

variable {P : Type*} {realizes : ℝ → P → Prop} {recut step : P → P → Prop}
  {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}

/-- A regular strip's own two readings are related by finite recuts.
Only their local constancy modulo recuts is needed (F l.596–601). -/
theorem RegularShellStripReading.compare {a b : ℝ}
    (r : RegularShellStripReading realizes recut a b) (hab : a ≤ b) :
    Relation.EqvGen recut (r.read ⟨a, le_rfl, hab⟩).val (r.read ⟨b, hab, le_rfl⟩).val :=
  letI : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f (t : Icc a b) := Quot.mk recut (r.read t).val
  have h : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr fun t =>
    (r.nearby t).mono fun _ he => Quot.eqvGen_sound he
  Quot.eqvGen_exact (h.apply_eq_of_preconnectedSpace ⟨a, le_rfl, hab⟩ ⟨b, hab, le_rfl⟩)

/-- Glue independent decorated readings on a finite cover. The cut relation
can be indexed by the actual shell filling and its collars. The presentation
type may itself be the subtype of adapted presentations. No global choice of
a reading at every nonexceptional time is needed (F l.599–601). -/
theorem FiniteModelCoverOn.compare_independent {a b : ℝ}
    (cover : FiniteModelCoverOn catalogue A a b) (hr : recut ≤ step)
    (join : ∀ t, A.IsNonexceptional t → ∀ {p q}, realizes t p → realizes t q →
      Relation.EqvGen recut p q)
    (ordinary : ∀ {l r : ℝ}, RegularFlagStrip A l r → RegularShellStripReading realizes recut l r)
    (exceptional : ∀ {l r : ℝ} (strip : ExceptionalFlagStrip catalogue A l r),
      ExceptionalShellStripReading realizes recut step strip) :
    ∃ p q, realizes a p ∧ realizes b q ∧ Relation.EqvGen step p q :=
  match cover with
  | .regular s =>
    let r := ordinary s
    ⟨_, _, (r.read ⟨_, le_rfl, s.ordered⟩).property, (r.read ⟨_, s.ordered, le_rfl⟩).property,
      Relation.EqvGen.mono hr _ _ (r.compare s.ordered)⟩
  | .exceptional s =>
    let r := exceptional s
    ⟨_, _, r.left.property, r.right.property, r.comparison.comparison hr⟩
  | .append l r =>
    let ⟨p, _, hp, hq, hl⟩ := l.compare_independent hr join ordinary exceptional
    let ⟨_, v, hu, hv, ht⟩ := r.compare_independent hr join ordinary exceptional
    ⟨p, v, hp, hv, .trans _ _ _ hl (.trans _ _ _
      (Relation.EqvGen.mono hr _ _ (join _ l.right_nonexceptional hq hu)) ht)⟩

/-- From the local collision and decorated strip checks obtain a finite
comparison of the two *specified* readings at prescribed cuts. All joins
and both endpoint recuts use the same cut-dependent realization predicate
(F l.596–601). -/
theorem compare_decorated_of_collision_faces
    (faces : ∀ (k : Fin 7) z, z ∈ configurationCore A k →
      ∃ U ∈ 𝓝 z, (exceptionalTimesIn A (k := k) U).Finite)
    (slices : ∀ s ∈ Icc (0 : ℝ) 1, A.IsNonexceptional s → RegularFlagSlice A s)
    (separated : Function.Injective (fun q : ExceptionalPoint A => q.parameter))
    (models : FlagModelLocalData catalogue A)
    (hr : recut ≤ step) (join : ∀ t, A.IsNonexceptional t → ∀ {p q},
      realizes t p → realizes t q → Relation.EqvGen recut p q)
    (ordinary : ∀ {l r : ℝ}, RegularFlagStrip A l r → RegularShellStripReading realizes recut l r)
    (exceptional : ∀ {l r : ℝ} (strip : ExceptionalFlagStrip catalogue A l r),
      ExceptionalShellStripReading realizes recut step strip)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b)
    {p q : P} (hp : realizes a p) (hq : realizes b q) : Relation.EqvGen step p q :=
  let ⟨cover⟩ := exists_finite_model_cover_of_collision_faces faces slices separated models
    ha hab hb hna hnb
  let ⟨_, _, hl, hu, chain⟩ := cover.compare_independent hr join ordinary exceptional
  .trans _ _ _ (Relation.EqvGen.mono hr _ _ (join a hna hp hl))
    (.trans _ _ _ chain (Relation.EqvGen.mono hr _ _ (join b hnb hu hq)))

end Readings

end ExoticS4.Movie
