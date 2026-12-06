module

public import ExoticS4.Lib.Movie.FiniteModelCover
import Mathlib.Data.Set.Card

/-!
# Compactness across collision faces

F l.587–601. Ordered source tuples may limit to a repeated tuple, even when
the limiting tuple is not an event. Count near all of the compact product,
including such diagonals, core edges and the two end bands. The bound on
the number of coordinates follows from the actual event predicates.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set
open scoped Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M}

private theorem lists_card {c : FlagConfiguration A} {k : ℕ} {x : Fin k → M}
    (h : c.lists x) : c.sources.card = k := by
  simpa [h.1, ncard_range_of_injective h.2] using
    (show c.sources.card = (c.sources : Set M).ncard from (Set.ncard_coe_finset _).symm)

private theorem single_card {c : FlagConfiguration A} {p : M}
    (h : (c.sources : Set M) = {p}) : c.sources.card = 1 := by
  simpa [h] using (Set.ncard_coe_finset c.sources).symm

private theorem pair_card {c : FlagConfiguration A} {p q : M}
    (h : (c.sources : Set M) = {p, q}) (hne : p ≠ q) : c.sources.card = 2 := by
  simpa [h, ncard_pair hne] using (Set.ncard_coe_finset c.sources).symm

private theorem ordinary_card {c : FlagConfiguration A} (hc : c.IsOrdinary) :
    c.sources.card ≤ 3 :=
  hc.elim (fun ⟨_, he, _⟩ => (single_card he).trans_le (by decide))
    (fun h => h.elim (fun ⟨_, _, hl, _⟩ => (lists_card hl).trans_le (by decide))
      (fun ⟨_, _, hl, _⟩ => (lists_card hl).le))

private theorem mixed_card {c : FlagConfiguration A} {b : Bool}
    {P : (FlagSourcePlane → ℝ) → FlagSourcePlane → Prop} (h : c.mixedMorse b P) :
    c.sources.card ≤ 6 :=
  let ⟨_, _, _, hs⟩ := h
  match b with
  | true => (single_card hs.1).trans_le (by decide)
  | false => let ⟨_, he, hn, _⟩ := hs; (pair_card he hn).trans_le (by decide)

/-- Even a distant exchange has at most six sources, two ordinary triples
(F l.599–601). The estimate also includes exchanges involving Morse or R1 sites. -/
theorem ExceptionalPoint.card_sources_le_six (q : ExceptionalPoint A) : q.sources.card ≤ 6 :=
  match q with
  | ⟨_, _, .branchConfluenceElliptic, ⟨_, he, _⟩⟩
  | ⟨_, _, .branchConfluenceHyperbolic, ⟨_, he, _⟩⟩
    => (single_card he).trans_le (by decide)
  | ⟨c, _, .horizontalBranch, h⟩ =>
    have hs : ∃ p, (c.sources : Set M) = {p} := by
      grind [FlagConfiguration.IsExceptional, FlagConfiguration.branchKind]
    let ⟨_, he⟩ := hs
    (single_card he).trans_le (by decide)
  | ⟨_, _, .doubleConfluenceElliptic, ⟨_, _, hl, _⟩⟩
  | ⟨_, _, .doubleConfluenceHyperbolic, ⟨_, _, hl, _⟩⟩
  | ⟨_, _, .tripleConfluence, ⟨_, _, hl, _⟩⟩ | ⟨_, _, .tripleAtDoubleExtremum, ⟨_, _, hl, _⟩⟩
  | ⟨_, _, .doubleHeightCusp, ⟨_, _, hl, _⟩⟩ | ⟨_, _, .quadruple, ⟨_, _, hl, _⟩⟩ =>
    (lists_card hl).trans_le (by decide)
  | ⟨_, _, .branchThroughSheet, ⟨_, _, he, hn, _⟩⟩ => (pair_card he hn).trans_le (by decide)
  | ⟨_, _, .heightBirthDeath, ⟨_, he, _⟩⟩ => (single_card he).trans_le (by decide)
  | ⟨_, _, .branchAtHeightExtremum, h⟩ | ⟨_, _, .branchAtHeightSaddle, h⟩
  | ⟨_, _, .sheetAtHeightExtremum, h⟩ | ⟨_, _, .sheetAtHeightSaddle, h⟩ => mixed_card h
  | ⟨c, _, .distantExchange, ⟨a, b, hr, _, he, _⟩⟩ =>
    let h := hr.self_of_nhds
    calc
      c.sources.card = (c.sources : Set M).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := he ▸ ncard_union_le _ _
      _ ≤ 6 := by simpa using Nat.add_le_add (ordinary_card h.2.2.1) (ordinary_card h.2.2.2)

/-- The outer times of actual events witnessed by an ordered tuple in a
given region of configuration space (F l.599–601). -/
def exceptionalTimesIn (A : FlagFamily M) {k : ℕ} (U : Set (ℝ × (Fin k → M))) : Set ℝ :=
  {s | ∃ (q : ExceptionalPoint A) (x : Fin k → M),
    q.parameter = s ∧ q.toFlagConfiguration.lists x ∧ (s, x) ∈ U}

/-- If the chosen source patches contain every counted sheet over one
projected site, a single space-time neighbourhood excludes all additional
core sheets. The statement also applies on the core edge and end collars
(F l.587–601). -/
theorem FlagFamily.eventually_sources_in_patches (A : FlagFamily M) {s : ℝ}
    {y : FlagProjectionSpace} {patches : Set M} (ho : IsOpen patches)
    (covers : ∀ p ∈ A.core, A.projection s p = y → p ∈ patches) :
    ∀ᶠ z : ℝ × FlagProjectionSpace in 𝓝 (s, y), z.1 ∈ Icc (0 : ℝ) 1 →
      ∀ p ∈ A.core, A.projection z.1 p = z.2 → p ∈ patches := by
  let track (z : ℝ × M) := (z.1, A.projection z.1 z.2)
  have hc : Continuous track := continuous_fst.prodMk A.smooth.continuous.fst
  let outside := Icc (0 : ℝ) 1 ×ˢ (A.core ∩ patchesᶜ)
  have compact : IsCompact outside :=
    isCompact_Icc.prod (A.compact_core.inter_right ho.isClosed_compl)
  have hmiss : (s, y) ∉ track '' outside :=
    fun ⟨z, hz, he⟩ => hz.2.2 (covers _ hz.2.1
      ((show z.1 = s from congrArg Prod.fst he) ▸ (show A.projection z.1 z.2 = y from
        congrArg Prod.snd he)))
  have near : ∀ᶠ z in 𝓝 (s, y), z ∉ track '' outside :=
    (compact.image hc).isClosed.isOpen_compl.mem_nhds hmiss
  exact near.mono
    fun z hz ht p hp he => by
      by_contra hn
      exact hz ⟨(z.1, p), ⟨ht, hp, hn⟩, Prod.ext rfl he⟩

/-- Compact product of the time interval and the counted source core,
including every collision diagonal (F l.587–601). -/
def configurationCore (A : FlagFamily M) (k : ℕ) : Set (ℝ × (Fin k → M)) :=
  Icc 0 1 ×ˢ Set.pi univ (fun _ => A.core)

private theorem finite_times_on_core (k : ℕ)
    (h : ∀ z ∈ configurationCore A k, ∃ U ∈ 𝓝 z, (exceptionalTimesIn A U).Finite) :
    (exceptionalTimesIn A (configurationCore A k)).Finite :=
  let compact := isCompact_Icc.prod (isCompact_univ_pi (fun _ : Fin k => A.compact_core))
  compact.induction_on (p := fun U => (exceptionalTimesIn A U).Finite)
    (finite_empty.subset fun _ ⟨_, _, _, _, hm⟩ => hm)
    (fun {_ _} sub ht => ht.subset fun _ ⟨q, x, he, hl, hm⟩ => ⟨q, x, he, hl, sub hm⟩)
    (fun {_ _} h₁ h₂ => (h₁.union h₂).subset fun _ ⟨q, x, he, hl, hm⟩ =>
      hm.elim (fun hy => Or.inl ⟨q, x, he, hl, hy⟩) fun hy => Or.inr ⟨q, x, he, hl, hy⟩)
    (fun z hz => let ⟨U, hU, hf⟩ := h z hz; ⟨U, mem_nhdsWithin_of_mem_nhds hU, hf⟩)

/-- Local checks on at most six source slots give finiteness for the *whole*
analytic exceptional-time set. No enumeration of exceptional points or
closedness of individual strata is an input (F l.599–601). -/
theorem finite_exceptional_times_of_collision_faces
    (faces : ∀ (k : Fin 7) z, z ∈ configurationCore A k →
      ∃ U ∈ 𝓝 z, (exceptionalTimesIn A (k := k) U).Finite) :
    (range (fun q : ExceptionalPoint A => q.parameter)).Finite := by
  classical
  let times (k : Fin 7) := exceptionalTimesIn A (configurationCore A k)
  have hall : (⋃ k, times k).Finite := finite_iUnion fun k => finite_times_on_core k (faces k)
  refine hall.subset ?_
  rintro _ ⟨q, rfl⟩
  let k : Fin 7 := ⟨q.sources.card, Nat.lt_succ_of_le q.card_sources_le_six⟩
  let e : Fin k ≃ q.sources := q.sources.equivFin.symm
  let x (i : Fin k) : M := e i
  have hr : (q.sources : Set M) = range x := Set.ext fun p =>
    ⟨fun hp => ⟨e.symm ⟨p, hp⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨i, hi⟩ => hi ▸ (e i).property⟩
  exact mem_iUnion.mpr ⟨k, q, x, rfl, ⟨hr, Subtype.val_injective.comp e.injective⟩,
    Ioo_subset_Icc_self q.active, fun i _ => q.in_core (e i).property⟩

/-- Relative subdivision after checking the limiting germs on the compact
continuation, ordinary slices, separated times and exceptional model charts.
The two prescribed ordinary cuts are retained (F l.599–601). -/
theorem exists_finite_model_cover_of_collision_faces {catalogue : FlagModelCatalogue}
    (faces : ∀ (k : Fin 7) z, z ∈ configurationCore A k →
      ∃ U ∈ 𝓝 z, (exceptionalTimesIn A (k := k) U).Finite)
    (ordinary : ∀ s ∈ Icc (0 : ℝ) 1, A.IsNonexceptional s → RegularFlagSlice A s)
    (separated : Injective (fun q : ExceptionalPoint A => q.parameter))
    (models : FlagModelLocalData catalogue A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b) :
    Nonempty (FiniteModelCoverOn catalogue A a b) :=
  let finiteTimes := finite_exceptional_times_of_collision_faces faces
  exists_finite_model_cover_on ordinary
    (finiteTimes.of_injOn (fun q _ => mem_range_self q) separated.injOn)
    separated models ha hab hb hna hnb

end ExoticS4.Movie
