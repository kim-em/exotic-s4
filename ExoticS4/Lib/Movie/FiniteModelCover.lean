module

public import ExoticS4.Lib.Movie.ExceptionalModelFamily
public import Mathlib.Data.Finset.Order
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Finite subdivision into regular and exceptional flag strips

F l.587–601 and Astra's GM.3 plan, step 6. The cover is ordered in outer
isotopy time. Its regular pieces carry incidence tests for the actual family.
Its exceptional pieces carry charts of the participating sheets and cut times
in the open chart window. The movie reader and move comparisons enter only
after this geometric subdivision.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M}

/-- An outer time with no exceptional configurations on the compact source
core. An ordinary Morse, branch, R2 or R3 event in movie height is allowed. -/
def FlagFamily.IsNonexceptional (A : FlagFamily M) (s : ℝ) : Prop :=
  ∀ q : ExceptionalPoint A, q.parameter ≠ s

/-- The incidence tests a regular reading uses on a fixed outer-time slice
(F l.587–601). The double strata have regular time coordinates, and their
height has only ordinary critical points. Their charts live in the actual
distinct-source incidence set. -/
structure RegularFlagSlice (A : FlagFamily M) (s : ℝ) : Prop where
  single : ∀ p ∈ A.core, A.IsBranch s p ∨ A.IsHeightCritical s p →
    FlagConfiguration.regularSingle (A := A) s p
  double : ∀ q : A.multiple 2, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
    (∀ i, ¬ A.IsBranch s (q.val.2 i) ∧ ¬ A.IsHeightCritical s (q.val.2 i)) ∧
    ∃ d : FlagDoubleTimeChart A q,
      deriv (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0 ∨
        iteratedDeriv 2 (fun r => d.chart.height A 0 (0, r)) 0 ≠ 0
  triple : ∀ q : A.multiple 3, q.val.1 = s → (∀ i, q.val.2 i ∈ A.core) →
    (∀ i, ¬ A.IsBranch s (q.val.2 i) ∧ ¬ A.IsHeightCritical s (q.val.2 i)) ∧
    ∃ d : FlagStratumChart (A.multiple 3) q ℝ, deriv d.time 0 ≠ 0
  no_quadruple : ∀ q : A.multiple 4, q.val.1 = s → ¬ ∀ i, q.val.2 i ∈ A.core
  distinct_heights : ∀ c d : FlagConfiguration A,
    c.parameter = s → d.parameter = s → c.IsOrdinary → d.IsOrdinary →
    c.height = d.height → c.sources = d.sources

/-- A closed outer-time strip on which all slices are regular (F l.599–601). -/
structure RegularFlagStrip (A : FlagFamily M) (a b : ℝ) : Prop where
  ordered : a ≤ b
  regular : ∀ s ∈ Icc a b, RegularFlagSlice A s
  nonexceptional : ∀ s ∈ Icc a b, A.IsNonexceptional s

/-- The discrete decorated variants of each exceptional kind and their
explicit connected model families. Continuous moduli are retained within
each family, as for the quadruple-point slope (F l.599–601). -/
structure FlagModelCatalogue where
  /-- The possible discrete decorations for each exceptional kind. -/
  Variant : ExceptionalKind → Type
  finite : ∀ kind, Finite (Variant kind)
  /-- The explicit model family for a fixed decorated variant. -/
  family : {kind : ExceptionalKind} → Variant kind → ExceptionalModel.Family

/-- A local comparison with an explicit representative of the appropriate
exceptional kind. The common ambient chart compares the lifted sheets.
On their track it descends through projection, movie height and outer time.
The projection and height maps are local homeomorphisms on the corresponding
tracks. The clock may reverse outer time, as allowed by the symmetric move
relation. A full normal-germ comparison for a given framing and a geometric
exterior realizing the chart must still be supplied by the relative reader
(F l.596–601). -/
structure FlagModelChart (catalogue : FlagModelCatalogue)
    {A : FlagFamily M} (q : ExceptionalPoint A) where
  /-- The discrete model variant selected by this chart. -/
  variant : catalogue.Variant q.kind
  /-- The member of the model family selected by the geometric normalization. -/
  parameter : (catalogue.family variant).Parameter
  /-- The change from actual outer time to the model's outer time. -/
  clock : OpenPartialHomeomorph ℝ ℝ
  time_mem : q.parameter ∈ clock.source
  time_center : clock q.parameter = 0
  clock_order : StrictMonoOn clock clock.source ∨ StrictAntiOn clock clock.source
  /-- Source coordinates for each participating sheet, including outer time. -/
  source : Fin ((catalogue.family variant).charts parameter).count →
    OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × M)
  source_origin : ∀ i, (0, 0) ∈ (source i).source
  /-- The coordinate origins list exactly the sources at the exceptional time. -/
  source_center : q.toFlagConfiguration.lists (fun i => (source i (0, 0)).2)
  source_time : ∀ i z, z ∈ (source i).source →
    (source i z).1 ∈ clock.source ∧ clock (source i z).1 = z.1
  source_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × FlagSourcePlane)
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane)) ∞ (source i) (source i).source
  source_symm_smooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
    𝓘(ℝ, ℝ × FlagSourcePlane) ∞ (source i).symm (source i).target
  /-- The intervals of actual time used by the cover must stay in this window. -/
  window : Set ℝ
  open_window : IsOpen window
  mem_window : q.parameter ∈ window
  in_clock : window ⊆ clock.source
  active_source : ∀ s ∈ window, ∀ i, (clock s, 0) ∈ (source i).source
  /-- The ambient coordinate change on the space-time track. -/
  ambient : OpenPartialHomeomorph (ℝ × FlagAmbientSpace) (ℝ × FlagAmbientSpace)
  ambient_smooth : ContDiffOn ℝ ∞ ambient ambient.source
  ambient_symm_smooth : ContDiffOn ℝ ∞ ambient.symm ambient.target
  /-- The induced coordinate change on projected sheet points along the track. -/
  projected : OpenPartialHomeomorph (ℝ × FlagProjectionSpace) (ℝ × FlagProjectionSpace)
  /-- The induced change of movie height along the track. -/
  height : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  height_order : ∀ s, StrictMonoOn (fun t => (height (s, t)).2) {t | (s, t) ∈ height.source} ∨
    StrictAntiOn (fun t => (height (s, t)).2) {t | (s, t) ∈ height.source}
  /-- Commutation with the flag and equality with the explicit model on the
  open source patches. The coordinates of stills can depend on both times. -/
  realizes : ∀ i z, z ∈ (source i).source →
    let p := source i z
    let x := A.embed p.1 p.2
    let y := ((catalogue.family variant).charts parameter).sheet z.1 i z.2
    (p.1, x) ∈ ambient.source ∧ ambient (p.1, x) = (z.1, y) ∧
    (p.1, x.1) ∈ projected.source ∧ projected (p.1, x.1) = (z.1, y.1) ∧
    (p.1, x.1.2.2) ∈ height.source ∧ height (p.1, x.1.2.2) = (z.1, y.1.2.2)

/-- An exceptional chart cut at regular times on either side. Only its central
event can occur between the cuts (F l.599–601). -/
structure ExceptionalFlagStrip (catalogue : FlagModelCatalogue) (A : FlagFamily M)
    (a b : ℝ) where
  /-- The unique exceptional configuration in this strip. -/
  event : ExceptionalPoint A
  /-- The actual local chart containing the strip. -/
  chart : FlagModelChart catalogue event
  inside : event.parameter ∈ Ioo a b
  in_window : Icc a b ⊆ chart.window
  unique_event : ∀ q : ExceptionalPoint A, q.parameter ∈ Icc a b → q = event

/-- A finite ordered interval cover. Appending two covers identifies their
cut exactly. Every exceptional chart and every regular strip is on the
original family. There are no movie comparisons among the fields. -/
inductive FiniteModelCoverOn (catalogue : FlagModelCatalogue) (A : FlagFamily M) :
    ℝ → ℝ → Type _
  | regular {a b} : RegularFlagStrip A a b → FiniteModelCoverOn catalogue A a b
  | exceptional {a b} : ExceptionalFlagStrip catalogue A a b → FiniteModelCoverOn catalogue A a b
  | append {a b c} :
      FiniteModelCoverOn catalogue A a b → FiniteModelCoverOn catalogue A b c →
        FiniteModelCoverOn catalogue A a c

/-- A finite cover of the full outer isotopy interval (F l.599–601). -/
abbrev FiniteModelCover (catalogue : FlagModelCatalogue) (A : FlagFamily M) :=
  FiniteModelCoverOn catalogue A 0 1

/-- The pieces of local analysis that the current `FlagGeneric` interface
does not yet produce. Finiteness and separation are consumed directly from
`FlagGeneric`. Local existence here makes no assertion about any movie
comparison (F l.599–601). -/
structure FlagModelLocalData (catalogue : FlagModelCatalogue) (A : FlagFamily M) : Prop where
  regular : ∀ s ∈ Icc (0 : ℝ) 1, A.IsNonexceptional s → RegularFlagSlice A s
  exceptional : ∀ q : ExceptionalPoint A, Nonempty (FlagModelChart catalogue q)

variable {catalogue : FlagModelCatalogue}

namespace ExceptionalFlagStrip

variable {a b : ℝ}

private theorem nonexceptional_of_ne (strip : ExceptionalFlagStrip catalogue A a b)
    {t : ℝ} (ht : t ∈ Icc a b) (hne : strip.event.parameter ≠ t) : A.IsNonexceptional t :=
  fun q h => hne ((congrArg (fun p : ExceptionalPoint A => p.parameter)
    (strip.unique_event q (h.symm ▸ ht))).symm.trans h)

theorem left_nonexceptional (strip : ExceptionalFlagStrip catalogue A a b) :
    A.IsNonexceptional a :=
  strip.nonexceptional_of_ne ⟨le_rfl, (strip.inside.1.trans strip.inside.2).le⟩ strip.inside.1.ne'

theorem right_nonexceptional (strip : ExceptionalFlagStrip catalogue A a b) :
    A.IsNonexceptional b :=
  strip.nonexceptional_of_ne ⟨(strip.inside.1.trans strip.inside.2).le, le_rfl⟩ strip.inside.2.ne

end ExceptionalFlagStrip

namespace FiniteModelCoverOn

/-- The exceptional configurations visited by the subdivision, in time order. -/
def events {a b : ℝ} : FiniteModelCoverOn catalogue A a b → List (ExceptionalPoint A)
  | .regular _ => []
  | .exceptional strip => [strip.event]
  | .append left right => left.events ++ right.events

theorem ordered {a b : ℝ} : FiniteModelCoverOn catalogue A a b → a ≤ b
  | .regular strip => strip.ordered
  | .exceptional strip => (strip.inside.1.trans strip.inside.2).le
  | .append left right => left.ordered.trans right.ordered

theorem left_nonexceptional {a b : ℝ} : FiniteModelCoverOn catalogue A a b →
    A.IsNonexceptional a
  | .regular strip => strip.nonexceptional a ⟨le_rfl, strip.ordered⟩
  | .exceptional strip => strip.left_nonexceptional
  | .append left _ => left.left_nonexceptional

theorem right_nonexceptional {a b : ℝ} : FiniteModelCoverOn catalogue A a b →
    A.IsNonexceptional b
  | .regular strip => strip.nonexceptional b ⟨strip.ordered, le_rfl⟩
  | .exceptional strip => strip.right_nonexceptional
  | .append _ right => right.right_nonexceptional

/-- Every exceptional configuration in the interval belongs to its cover
(F l.599–601). Conversely, all recorded events lie inside the covered interval. -/
theorem mem_events_iff {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b)
    (q : ExceptionalPoint A) : q ∈ cover.events ↔ q.parameter ∈ Icc a b :=
  match cover with
  | .regular strip => by
      simpa [events] using fun h => strip.nonexceptional q.parameter h q rfl
  | .exceptional strip => by
      simpa [events] using Iff.intro
        (fun h : q = strip.event => h.symm ▸ Ioo_subset_Icc_self strip.inside)
        (strip.unique_event q)
  | .append left right => by
      rw [events, List.mem_append, left.mem_events_iff q, right.mem_events_iff q,
        ← mem_union, Icc_union_Icc_eq_Icc left.ordered right.ordered]

end FiniteModelCoverOn

private theorem exists_isolating_cuts (hA : FlagGeneric A) (q : ExceptionalPoint A)
    (chart : FlagModelChart catalogue q) {a b : ℝ} (ha : a < q.parameter) (hb : q.parameter < b) :
    ∃ l r, a < l ∧ r < b ∧ q.parameter ∈ Ioo l r ∧ Icc l r ⊆ chart.window ∧
      ∀ p : ExceptionalPoint A, p.parameter ∈ Icc l r → p = q := by
  let other := (fun p : ExceptionalPoint A => p.parameter) '' {p | p ≠ q}
  have hfinite : other.Finite :=
    (hA.finite_exceptional.subset (subset_univ _)).image _
  have hq : q.parameter ∉ other :=
    fun ⟨p, hp, heq⟩ => hp (hA.separated_exceptional_times heq)
  have hopen : IsOpen ((chart.window ∩ Ioo a b) ∩ otherᶜ) :=
    (chart.open_window.inter isOpen_Ioo).inter hfinite.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen q.parameter
    ⟨⟨chart.mem_window, ha, hb⟩, hq⟩
  let l := q.parameter - ε / 2
  let r := q.parameter + ε / 2
  have hsub : Icc l r ⊆ Metric.ball q.parameter ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change q.parameter - ε / 2 ≤ t ∧ t ≤ q.parameter + ε / 2 at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  refine ⟨l, r, (hball (hsub ⟨le_rfl, hlr⟩)).1.2.1, (hball (hsub ⟨hlr, le_rfl⟩)).1.2.2,
    ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩,
    fun _ ht => (hball (hsub ht)).1.1, fun p hp => ?_⟩
  by_contra h
  exact (hball (hsub hp)).2 ⟨p, h, rfl⟩

private theorem coverOn_of_events (hA : FlagGeneric A) (localData : FlagModelLocalData catalogue A)
    (events : Finset (ExceptionalPoint A)) :
    ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → A.IsNonexceptional a → A.IsNonexceptional b →
      (∀ q : ExceptionalPoint A, q.parameter ∈ Icc a b → q ∈ events) →
      Nonempty (FiniteModelCoverOn catalogue A a b) := by
  classical
  induction events using Finset.induction_on with
  | empty =>
    intro a b ha hab hb _ _ hevents
    have hnon (t : ℝ) (ht : t ∈ Icc a b) : A.IsNonexceptional t :=
      fun q hq => Finset.notMem_empty q (hevents q (hq.symm ▸ ht))
    exact ⟨.regular ⟨hab, fun t ht => localData.regular t
      ⟨ha.trans ht.1, ht.2.trans hb⟩ (hnon t ht), hnon⟩⟩
  | @insert q events _ ih =>
    intro a b ha hab hb hna hnb hevents
    by_cases hq : q.parameter ∈ Icc a b
    · have haq : a < q.parameter := lt_of_le_of_ne hq.1 (Ne.symm (hna q))
      have hqb : q.parameter < b := lt_of_le_of_ne hq.2 (hnb q)
      obtain ⟨chart⟩ := localData.exceptional q
      obtain ⟨l, r, hl, hr, hq', hwindow, huniq⟩ := exists_isolating_cuts hA q chart haq hqb
      have hlr : l ≤ r := (hq'.1.trans hq'.2).le
      let strip : ExceptionalFlagStrip catalogue A l r := ⟨q, chart, hq', hwindow, huniq⟩
      obtain ⟨left⟩ := ih ha hl.le (hlr.trans (hr.le.trans hb)) hna
        strip.left_nonexceptional fun p hp =>
          (Finset.mem_insert.mp (hevents p ⟨hp.1, hp.2.trans (hlr.trans hr.le)⟩)).resolve_left
            fun he => (not_le_of_gt hq'.1) (he ▸ hp.2)
      obtain ⟨right⟩ := ih (ha.trans (hl.le.trans hlr)) hr.le hb
        strip.right_nonexceptional hnb fun p hp =>
          (Finset.mem_insert.mp (hevents p ⟨(hl.le.trans hlr).trans hp.1, hp.2⟩)).resolve_left
            fun he => (not_le_of_gt hq'.2) (he ▸ hp.1)
      exact ⟨left.append ((FiniteModelCoverOn.exceptional strip).append right)⟩
    · exact ih ha hab hb hna hnb fun p hp =>
        (Finset.mem_insert.mp (hevents p hp)).resolve_left fun he => hq (he ▸ hp)

/-- GM.3 step 6, F l.599–601. The finite exceptional set and separated times
of `FlagGeneric` suffice for the subdivision once ordinary-slice regularity
and the local chart existence theorems are available. The cut times are
chosen within the supplied charts and avoid all exceptional times. -/
theorem exists_finite_model_cover (hA : FlagGeneric A)
    (localData : FlagModelLocalData catalogue A) :
    Nonempty (FiniteModelCover catalogue A) := by
  classical
  exact coverOn_of_events hA localData hA.finite_exceptional.toFinset le_rfl zero_le_one le_rfl
    (fun q => q.active.1.ne') (fun q => q.active.2.ne)
    (fun q _ => hA.finite_exceptional.mem_toFinset.mpr (mem_univ q))

end ExoticS4.Movie
