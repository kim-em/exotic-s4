module

public import ExoticS4.Lib.Movie.ProjectionCrossingReading
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# The three physical crossings at an ordinary triple event

F l.587–601. Index the three pairs by their omitted sheet. Each nearby
still has an actual source pair, depth order, and oriented crossing sign.
At fixed outer time, triple rank precludes another concurrence of these
pairs at any nearby movie height.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M}

/-- Label the pair of sheets remaining after omitting one member of the
actual triple (F l.587–601). -/
def triplePair (q : A.multiple 3) (i : Fin 3) : A.multiple 2 :=
  ⟨(q.val.1, q.val.2 ∘ i.succAboveEmb),
    q.property.1.comp i.succAboveEmb.injective,
    fun j k => q.property.2 (i.succAbove j) (i.succAbove k)⟩

@[simp] theorem triplePair_point (q : A.multiple 3) (i : Fin 3) (j : Fin 2) :
    (A.triplePair q i).val.2 j = q.val.2 (i.succAbove j) := rfl

/-- The three local crossing charts in the original sheets of a triple
(F l.587–601). -/
structure TripleCrossingReading (q : A.multiple 3) where
  /-- Pairwise transversality in the still at the centre of the triple. -/
  transverse : ∀ i, A.IsTransverseStillPair q.val.1 (A.triplePair q i).val.2
  /-- The three actual pairs in nearby stills, labelled by omitted sheet. -/
  pair : ∀ i, A.StillCrossingReading (A.triplePair q i)

/-- Read all three pairs from their actual still ranks (F l.587–601). -/
theorem exists_tripleCrossingReading [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (q : A.multiple 3) (h : ∀ i, A.IsTransverseStillPair q.val.1 (A.triplePair q i).val.2) :
    Nonempty (A.TripleCrossingReading q) :=
  ⟨⟨h, fun i => Classical.choice (A.exists_stillCrossingReading (A.triplePair q i) (h i))⟩⟩

namespace TripleCrossingReading

variable {q : A.multiple 3} (R : A.TripleCrossingReading q)

/-- The actual movie height of the triple event (F l.587–601). -/
def eventHeight (q : A.multiple 3) : ℝ :=
  A.height q.val.1 (q.val.2 0)

private theorem height_pair (i : Fin 3) :
    A.height (A.triplePair q i).val.1 ((A.triplePair q i).val.2 0) = eventHeight q :=
  congrArg (fun p : FlagProjectionSpace => p.2.2) (q.property.2 _ _)

/-- The source coordinates of the labelled crossing at actual movie height
`t` with outer time fixed at the event (F l.587–601). -/
def coordinates (i : Fin 3) (t : ℝ) : Fin 2 → FlagSourcePlane :=
  (R.pair i).coordinates (q.val.1, t)

@[simp] theorem coordinates_center (i : Fin 3) :
    R.coordinates i (eventHeight q) = sourceChartCenter (A.triplePair q i).val.2 := by
  rw [← height_pair (q := q) i]
  exact (R.pair i).center

theorem continuousAt_coordinates (i : Fin 3) :
    ContinuousAt (R.coordinates i) (eventHeight q) := by
  rw [← height_pair (q := q) i]
  exact (R.pair i).smooth.continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt

/-- The common projection of the actual two lifted crossing points
(F l.587–601). -/
def crossing (i : Fin 3) (t : ℝ) : FlagProjectionSpace :=
  A.projectionInSourceCharts (A.triplePair q i).val.2 (q.val.1, R.coordinates i t) 0

/-- Each pair's points lie at the stated crossing in the still of height `t`
and their signs come from the actual oriented lift (F l.587–601). -/
theorem eventually_decorated_crossings [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (o : Fin 3 → Bool) :
    ∀ᶠ t in 𝓝 (eventHeight q), ∀ i,
      (∀ j, A.projectionInSourceCharts (A.triplePair q i).val.2
        (q.val.1, R.coordinates i t) j = R.crossing i t) ∧
      (R.crossing i t).2.2 = t ∧
      ((0 < (R.pair i).crossingDet (o ∘ i.succAboveEmb) (q.val.1, t)) ↔
        0 < (R.pair i).crossingDet (o ∘ i.succAboveEmb) (q.val.1, eventHeight q)) ∧
      (R.pair i).crossingDet (o ∘ i.succAboveEmb) (q.val.1, t) ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (Prod.mk q.val.1 : ℝ → ℝ × ℝ) :=
    continuous_const.prodMk continuous_id
  have ht : Tendsto (Prod.mk q.val.1) (𝓝 (eventHeight q))
      (𝓝 ((A.triplePair q i).val.1,
        A.height (A.triplePair q i).val.1 ((A.triplePair q i).val.2 0))) := by
    rw [height_pair (q := q) i]
    exact hc.tendsto (eventHeight q)
  filter_upwards [ht.eventually (R.pair i).eventually_reads,
    ht.eventually ((R.pair i).eventually_sign (R.transverse i) (o ∘ i.succAboveEmb))] with t h hsign
  refine ⟨fun j => h.1.2 j 0, h.2.1 0, ?_, hsign.2⟩
  have htime : (A.triplePair q i).val.1 = q.val.1 := rfl
  have hh : A.height q.val.1 ((A.triplePair q i).val.2 0) = eventHeight q := height_pair (q := q) i
  simpa only [htime, hh] using hsign.1

/-- The triple coincidence equation is locally injective at fixed outer
time, by fixed-time rank and equality of its source and target dimensions
(F l.587–601). -/
theorem exists_injOn_fixedTriple [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (h : A.IsRegularTripleAtTime q.val.1 q.val.2) :
    ∃ U ∈ 𝓝 (sourceChartCenter q.val.2),
      InjOn (fun z => A.multipleDifference q.val.2 (q.val.1, z)) U := by
  let F := fun z => A.multipleDifference q.val.2 (q.val.1, z)
  let c := sourceChartCenter q.val.2
  have hs : ContDiffAt ℝ ∞ F c :=
    (A.contDiffAt_multipleDifference q.val.1 q.val.2).comp c
      (f := Prod.mk q.val.1) (contDiffAt_const.prodMk contDiffAt_id)
  have hi : (fderiv ℝ F c).IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      (by simp [Module.finrank_pi_fintype, Module.finrank_prod, FlagSourcePlane,
        FlagProjectionSpace])).mpr h
  exact hs.exists_mem_nhds_injOn (by simp) hi

/-- At a nearby height different from the event height, all three physical
crossing positions differ. A coincidence of two labelled pairs would give
a triple in the actual source charts at that other height (F l.587–601). -/
theorem eventually_distinct_crossings [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (h : A.IsRegularTripleAtTime q.val.1 q.val.2) :
    ∀ᶠ t in 𝓝 (eventHeight q), t ≠ eventHeight q → Injective (R.crossing · t) := by
  obtain ⟨U, hU, hinj⟩ := exists_injOn_fixedTriple h
  let c := sourceChartCenter q.val.2
  have hc : A.multipleDifference q.val.2 (q.val.1, c) = 0 := funext fun i =>
    sub_eq_zero.mpr (by
      simpa only [c, sourceChartCenter,
        (chartAt FlagSourcePlane _).left_inv (mem_chart_source _ _)] using q.property.2 i.succ 0)
  have hsep (i j : Fin 3) : ∀ᶠ t in 𝓝 (eventHeight q),
      t ≠ eventHeight q → R.crossing i t = R.crossing j t → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ => hij
    let pick (a b : Fin 3) (ha : b ≠ a) := Classical.choose (Fin.exists_succAbove_eq ha)
    have hPick (a b : Fin 3) (ha : b ≠ a) : a.succAbove (pick a b ha) = b :=
      Classical.choose_spec (Fin.exists_succAbove_eq ha)
    let D (t : ℝ) (k : Fin 3) : FlagSourcePlane :=
      if hk : k ≠ i then R.coordinates i t (pick i k hk)
      else R.coordinates j t (pick j i hij)
    have hD0 : D (eventHeight q) = c := by
      funext k
      by_cases hk : k ≠ i
      · simp only [D, dite_eq_left hk, R.coordinates_center, sourceChartCenter, triplePair_point,
          hPick, c]
      · have hk' : k = i := not_not.mp hk
        subst k
        simp only [D, dite_eq_right hk, R.coordinates_center, sourceChartCenter, triplePair_point,
          hPick, c]
    have hD : ContinuousAt D (eventHeight q) := by
      refine continuousAt_pi.mpr fun k => ?_
      by_cases hk : k ≠ i
      · simpa only [D, dite_eq_left hk, Function.comp_def] using
          (continuous_apply (pick i k hk)).continuousAt.comp (R.continuousAt_coordinates i)
      · simpa only [D, dite_eq_right hk, Function.comp_def] using
          (continuous_apply (pick j i hij)).continuousAt.comp (R.continuousAt_coordinates j)
    have hDU : ∀ᶠ t in 𝓝 (eventHeight q), D t ∈ U :=
      hD.eventually (hD0.symm ▸ hU)
    filter_upwards [hDU, R.eventually_decorated_crossings (fun _ => true)] with t ht hread hne heq
    have hproj (k : Fin 3) :
        A.projectionInSourceCharts q.val.2 (q.val.1, D t) k = R.crossing i t := by
      by_cases hk : k ≠ i
      · simpa only [projectionInSourceCharts, D, dite_eq_left hk, triplePair_point, hPick] using
          (hread i).1 (pick i k hk)
      · have hk' : k = i := not_not.mp hk
        subst k
        simpa only [projectionInSourceCharts, D, dite_eq_right hk, triplePair_point, hPick, ← heq] using
          (hread j).1 (pick j i hij)
    have hzero : A.multipleDifference q.val.2 (q.val.1, D t) = 0 := funext fun l =>
      sub_eq_zero.mpr ((hproj l.succ).trans (hproj 0).symm)
    have hDc : D t = c := hinj ht (mem_of_mem_nhds hU) (hzero.trans hc.symm)
    have hheight := congrArg (fun x : FlagProjectionSpace => x.2.2) (hproj 0)
    have he : (A.projectionInSourceCharts q.val.2 (q.val.1, c) 0).2.2 = eventHeight q := by
      simp only [c, sourceChartCenter, projectionInSourceCharts, eventHeight, height,
        (chartAt FlagSourcePlane _).left_inv (mem_chart_source _ _)]
    exact (hne ((hread i).2.1.symm.trans (hDc ▸ hheight).symm |>.trans he)).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => hsep i j] with t ht hn
  exact fun i j he => ht i j hn he

end TripleCrossingReading

end ExoticS4.Movie.FlagFamily
