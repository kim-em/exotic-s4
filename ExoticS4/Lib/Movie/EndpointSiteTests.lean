module

public import ExoticS4.Lib.Movie.EndpointMorseHeight
public import ExoticS4.Lib.Movie.RelativeOrdinaryNormalization
import ExoticS4.Lib.Movie.FlagAdaptedSource

/-!
# Simultaneous fixed-time tests on the two endpoint projections

F l.596–601. At a prescribed endpoint the source tuple has no outer-time
direction. Apply the corresponding codimension bound before freezing, using
one supported spatial motion for both ends.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MixedFlagSites

open Function Filter Set MeasureTheory TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "A" => FlagAmbientSpace
local notation "Q" => FlagProjectionSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  {ι : Type*} [Fintype ι] {d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "P" => (Fin 3 → FlagPolynomialCoefficients ι d)

/-- Compare all position partitions and disjoint first-derivative marks at one
prescribed time, including ties between different projected sites (F l.596–601). -/
def EndpointSiteTests (project : M → Q) (core : Set M) (active : M → Prop) (d : ℕ) : Prop :=
  ∀ k : ℕ, 1 + 2 * k ≤ d → ∀ nB nH : ℕ, ∀ g : ProjectionAnchors (k + 1),
    (∀ j i, g j (g j i) = g j i) → ∀ mark : (Fin nB ⊕ Fin nH) ↪ Fin (k + 1),
    MixedSiteBoundAt 0 project core active (projectionRows g) mark

private def commonSite (k : ℕ) : ProjectionAnchors (k + 1) := fun _ _ => 0

private theorem commonSite_zero {k : ℕ} {v : Fin (k + 1) → Q} (same : ∀ i j, v i = v j) :
    projectionRows (commonSite k) v = 0 :=
  ((commonSite k).rows_eq_zero_iff v).mpr fun j i => congrArg (flagCoordinate j) (same i _)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- The no-quadruple test of an ordinary slice holds on the active compact
endpoint. Four distinct sheets give nine rows in eight variables (F l.596–601). -/
theorem EndpointSiteTests.no_quadruple {F : FlagFamily M} {s : ℝ} {active : M → Prop}
    (h : EndpointSiteTests (F.projection s) F.core active d) (budget : 7 ≤ d)
    (q : F.multiple 4) (hs : q.val.1 = s) (act : ∀ i, active (q.val.2 i)) :
    ¬∀ i, q.val.2 i ∈ F.core := fun core =>
  let mark : (Fin 0 ⊕ Fin 0) ↪ Fin 4 := ⟨isEmptyElim, isEmptyElim⟩
  have rows := commonSite_zero (k := 3) (v := F.projection s ∘ q.val.2)
    (fun i j => hs ▸ q.property.2 i j)
  have dim := h 3 budget 0 0 (commonSite 3) (fun _ _ => rfl) mark q.val.2 q.property.1
    core act (fun i => i.elim0) (fun i => i.elim0) rows
  have size : Fintype.card (commonSite 3).Row = 9 := by decide
  by simp [size] at dim

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- At an active endpoint double point neither source is a branch or a height
critical point. Either derivative mark adds two conditions to the three
projection differences on four source coordinates (F l.596–601). -/
theorem EndpointSiteTests.regular_double_sources {F : FlagFamily M} {s : ℝ} {active : M → Prop}
    (h : EndpointSiteTests (F.projection s) F.core active d) (budget : 3 ≤ d)
    (q : F.multiple 2) (hs : q.val.1 = s) (core : ∀ i, q.val.2 i ∈ F.core)
    (act : ∀ i, active (q.val.2 i)) (i : Fin 2) :
    ¬ F.IsBranch s (q.val.2 i) ∧ ¬ F.IsHeightCritical s (q.val.2 i) :=
  let left : (Fin 1 ⊕ Fin 0) ↪ Fin 2 := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let right : (Fin 0 ⊕ Fin 1) ↪ Fin 2 := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have rows := commonSite_zero (k := 1) (v := F.projection s ∘ q.val.2)
    (fun j l => hs ▸ q.property.2 j l)
  have size : Fintype.card (commonSite 1).Row = 3 := by decide
  ⟨fun br => by simpa [size] using (h 1 budget 1 0 (commonSite 1) (fun _ _ => rfl)
      left q.val.2 q.property.1 core act (fun _ => br) (fun j => j.elim0) rows),
   fun cr => by simpa [size] using (h 1 budget 0 1 (commonSite 1) (fun _ _ => rfl)
      right q.val.2 q.property.1 core act (fun j => j.elim0) (fun _ => cr) rows)⟩

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
private theorem projected_eq_on_closure {F : FlagFamily M} {k : ℕ} {z : ℝ × (Fin k → M)}
    (limit : z ∈ closure (F.multiple k)) (i j : Fin k) :
    F.projection z.1 (z.2 i) = F.projection z.1 (z.2 j) :=
  let pr (l : Fin k) (w : ℝ × (Fin k → M)) := F.projection w.1 (w.2 l)
  have cont (l : Fin k) : Continuous (pr l) := continuous_fst.comp (F.smooth.continuous.comp
    (continuous_fst.prodMk ((continuous_apply l).comp continuous_snd)))
  closure_minimal (s := F.multiple k) (fun _ h => h.2 i j) (isClosed_eq (cont i) (cont j)) limit

/-- At a normalized endpoint with active sites, a distinct-source projection
fiber cannot limit to a repeated pair and a different surviving source.
The limit in the full time/source product forces a branch on an actual
fixed-time double (F l.596–601). -/
theorem EndpointSiteTests.exclude_pair_with_separate_source {F : FlagFamily M} {s : ℝ}
    {active : M → Prop} (h : EndpointSiteTests (F.projection s) F.core active d)
    (budget : 3 ≤ d) {n : ℕ} {x : Fin n → M} {i j l : Fin n} (ij : i ≠ j)
    (collision : x i = x j) (separate : x i ≠ x l)
    (core : x i ∈ F.core ∧ x l ∈ F.core) (act : active (x i) ∧ active (x l)) :
    (s, x) ∉ closure (F.multiple n) := fun limit =>
  have br := F.isBranch_of_mem_closure_multiple_of_collision limit ij collision
  have eqn := projected_eq_on_closure limit i l
  let pair : Fin 2 → M := ![x i, x l]
  have inj : Injective pair := Function.injective_iff_pairwise_ne.mpr (by
    intro a b ne
    fin_cases a <;> fin_cases b <;>
      first | exact separate | exact separate.symm | exact (ne rfl).elim)
  let q : F.multiple 2 := ⟨(s, pair), inj, fun a b => by
    fin_cases a <;> fin_cases b <;> first | rfl | exact eqn | exact eqn.symm⟩
  (h.regular_double_sources budget q rfl (fun a => by fin_cases a <;> tauto)
    (fun a => by fin_cases a <;> tauto) 0).1 br

/-- In the moving family a coalescing pair can meet one other active sheet
(MM8). It cannot meet two other distinct active sheets. Here the limiting
branch and its two companions would impose eight conditions in seven
variables, including outer time (F l.596–601). -/
theorem MixedComparisons.exclude_pair_with_two_separate_sources {F : FlagFamily M}
    {active : ℝ → M → Prop} (h : MixedComparisons F.projection F.core active d)
    (budget : 5 ≤ d) {n : ℕ} {s : ℝ} {x : Fin n → M} (pick : Fin 3 → Fin n)
    (distinct : Injective (x ∘ pick)) {j : Fin n} (ne : pick 0 ≠ j) (collision : x (pick 0) = x j)
    (core : ∀ i, x (pick i) ∈ F.core) (act : ∀ i, active s (x (pick i))) :
    (s, x) ∉ closure (F.multiple n) := fun limit =>
  have br := F.isBranch_of_mem_closure_multiple_of_collision limit ne collision
  let mark : (Fin 1 ⊕ Fin 0) ↪ Fin 3 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  have rows := commonSite_zero (k := 2) (v := F.projection s ∘ (x ∘ pick))
    (fun a b => projected_eq_on_closure limit (pick a) (pick b))
  have dim := h 2 budget 1 0 (commonSite 2) (fun _ _ => rfl) mark s (x ∘ pick)
    distinct core act (fun _ => br) (fun i => i.elim0) rows
  have size : Fintype.card (commonSite 2).Row = 6 := by decide
  by simp [size] at dim

private theorem ae_endpointSiteTests (F : FlagFamily M) (s : ℝ) (e : (ℝ × A) ≃L[ℝ] E)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ a : P ∂Measure.addHaar, EndpointSiteTests (displaced F e b a s) F.core
      (fun p => b (e (s, F.embed s p)) ≠ 0) d :=
  ae_all_iff.mpr fun _k => ae_all_iff.mpr fun budget => ae_all_iff.mpr fun _nB =>
    ae_all_iff.mpr fun _nH => ae_all_iff.mpr fun g => ae_all_iff.mpr fun idem =>
    ae_all_iff.mpr fun mark => ae_mixedSiteBound_at_time s F e hb budget (projectionRows g)
      (fun y => let ⟨w, hw, _⟩ := g.exists_row_lift idem y; ⟨w, hw⟩) mark

private def stationary (F : FlagFamily M) (s : ℝ) : FlagFamily M where
  embed _ := F.embed s
  smooth := F.smooth.comp (contMDiff_const.prodMk contMDiff_snd)
  embedding _ := F.embedding s
  immersion _ := F.immersion s
  core := F.core
  compact_core := F.compact_core

private def spatial (e : (ℝ × A) ≃L[ℝ] E) (b : E → ℝ) (y : E4) : P →L[ℝ] E4 :=
  let v : Fin 3 → A := ![((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0)]
  ∑ i, (toSpanSingleton ℝ (ballFlagEquiv.symm (v i))).comp
    ((flagPolynomialEval d b (e (0, ballFlagEquiv y))).comp (proj i))

private theorem smooth_spatial (e : (ℝ × A) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (spatial (d := d) e b) := by
  exact ContDiff.sum fun i _ => contDiff_const.clm_comp
    (((contDiff_flagPolynomialEval d hb).comp
      (e.contDiff.comp (contDiff_const.prodMk ballFlagEquiv.contDiff))).clm_comp contDiff_const)

private theorem spatial_eq (e : (ℝ × A) ≃L[ℝ] E) (b : E → ℝ) (a : P) (y : A) :
    ballFlagEquiv (spatial e b (ballFlagEquiv.symm y) a) =
      projectedPolynomialMotion e b a (0, y) := by
  simp [spatial, projectedPolynomialMotion, Fin.sum_univ_three, -ballFlagEquiv_apply]

/-- At a fixed time every active height-critical point has immersive projection
(F l.596–601). Both derivatives are taken on the same source. -/
def CriticalSourcesImmersed (project : M → Q) (core : Set M) (active : M → Prop) : Prop :=
  ∀ p ∈ core, active p → mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (fun q => (project q).2.2) p = 0 →
    Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Q) project p)

/-- Even a single coalescing pair cannot limit to an active height-critical
endpoint. This uses the projection branch forced by the full spacetime closure
of the distinct-source locus (F l.596–601). -/
theorem CriticalSourcesImmersed.exclude_critical_collision {F : FlagFamily M} {s : ℝ}
    {active : M → Prop} (h : CriticalSourcesImmersed (F.projection s) F.core active)
    {n : ℕ} {x : Fin n → M} {i j : Fin n} (ne : i ≠ j) (same : x i = x j)
    (core : x i ∈ F.core) (act : active (x i)) (crit : F.IsHeightCritical s (x i)) :
    (s,x) ∉ closure (F.multiple n) := fun limit =>
  F.isBranch_of_mem_closure_multiple_of_collision limit ne same (h _ core act crit)

/-- One common spatial diffeotopy imposes the active fixed-time incidence tests
and excludes branch points at active height-critical sources. It makes height
Morse on both endpoint cores whenever the frozen
heights are Morse and the coefficient budget contains linear terms (F l.596–601). -/
theorem exists_endpointSiteTests_critical_morse (F : FlagFamily M)
    {W : Set E4} (ho : IsOpen W) (hc : IsCompact (closure W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      (∀ i ≤ 5, ∀ y, ‖iteratedFDeriv ℝ i (fun z => Φ.final z - z) y‖ < ε) ∧
      ∀ s ∈ ({0, 1} : Set ℝ), (EndpointSiteTests ((F.transportReading Φ.final).projection s)
        F.core (fun p => ballFlagEquiv.symm (F.embed s p) ∈ W) d ∧
        (1 ≤ d → CriticalSourcesImmersed ((F.transportReading Φ.final).projection s) F.core
          (fun p => ballFlagEquiv.symm (F.embed s p) ∈ W))) ∧
        (1 ≤ d → IsMorseOn 𝓘(ℝ, V) (F.height s)
          {p ∈ F.core | ballFlagEquiv.symm (F.embed s p) ∉ W} →
          IsMorseOn 𝓘(ℝ, V) ((F.transportReading Φ.final).height s) F.core) :=
  let I := Fin (Module.finrank ℝ (ℝ × A))
  let e := (Module.finBasis ℝ (ℝ × A)).equivFunL.trans (EuclideanSpace.equiv I ℝ).symm
  let ⟨cut, supp, smooth, flat⟩ := exists_flat_flag_cutoff ho
  let b (w : EuclideanSpace ℝ I) := cut (ballFlagEquiv.symm (e.symm w).2)
  have hb : ContDiff ℝ ∞ b := smooth.comp (ballFlagEquiv.symm.contDiff.comp e.symm.contDiff.snd)
  let g := spatial (d := d) e b
  have sg : ContDiff ℝ ∞ g := smooth_spatial e hb
  have off (y : E4) (hy : y ∉ W) : g y = 0 :=
    have zero : cut y = 0 := notMem_support.mp (supp.symm ▸ hy)
    by simp [g, spatial, flagPolynomialEval, b, zero, -ballFlagEquiv_apply]
  have compact : HasCompactSupport g :=
    hc.of_isClosed_subset isClosed_closure
      (closure_mono fun y hy => by_contra fun h => hy (off y h))
  let sites (s : ℝ) (a : Fin 3 → FlagPolynomialCoefficients I d) :=
    EndpointSiteTests (displaced (stationary F s) e b a 0) F.core
      (fun p => ballFlagEquiv.symm (F.embed s p) ∈ W) d ∧
      (1 ≤ d → CriticalSourcesImmersed (displaced (stationary F s) e b a 0) F.core
        (fun p => ballFlagEquiv.symm (F.embed s p) ∈ W))
  let test (s : ℝ) (a : Fin 3 → FlagPolynomialCoefficients I d) :=
    sites s a ∧ (1 ≤ d → IsMorseOn 𝓘(ℝ, V) (F.height s)
      {p ∈ F.core | ballFlagEquiv.symm (F.embed s p) ∉ W} →
      IsMorseOn 𝓘(ℝ, V) (EndpointMorseHeight.height F s 0 e b a) F.core)
  have ae (s : ℝ) : ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients I d ∂Measure.addHaar, test s a := by
    apply Filter.Eventually.and
    · apply Filter.Eventually.and
      · simpa only [b, e.symm_apply_apply, ← supp, mem_support, stationary] using
          ae_endpointSiteTests (stationary F s) 0 e hb (d := d)
      · by_cases degree : 1 ≤ d
        · apply (ae_no_criticalBranch_at_time 0 (stationary F s) e hb degree).mono
          intro a ha _
          simpa only [CriticalSourcesImmersed, b, e.symm_apply_apply, ← supp, mem_support,
            stationary] using ha
        · exact .of_forall fun _ hd => (degree hd).elim
    · by_cases budget : 1 ≤ d
      · by_cases frozen : IsMorseOn 𝓘(ℝ, V) (F.height s)
            {p ∈ F.core | ballFlagEquiv.symm (F.embed s p) ∉ W}
        · have hj (p : M) (_ : p ∈ F.core) (zero : b (e (0, F.embed s p)) = 0) :
              SameJetAt ℝ 2 (e (0, F.embed s p)) b (fun _ => 0) := by
            let z (w : EuclideanSpace ℝ I) := ballFlagEquiv.symm (e.symm w).2
            have sz : ContDiff ℝ 2 z := ballFlagEquiv.symm.contDiff.comp
              e.symm.contDiff.snd
            have outside : z (e (0, F.embed s p)) ∉ W := supp ▸ notMem_support.mpr zero
            exact (SameJetAt.refl z _).comp (flat _ outside 2) sz.contDiffAt sz.contDiffAt
              (smooth.of_le (by simp)).contDiffAt contDiffAt_const
          apply (EndpointMorseHeight.ae_morseOn F s 0 e hb budget hj ?_).mono
          · exact fun _ h _ _ => h
          · simpa only [b, e.symm_apply_apply, ← supp, mem_support, not_not] using frozen
        · exact .of_forall fun _ _ f => (frozen f).elim
      · exact .of_forall fun _ h => (budget h).elim
  have dense : Dense {a : Fin 3 → FlagPolynomialCoefficients I d | test 0 a ∧ test 1 a} :=
    Measure.dense_of_ae ((ae 0).and (ae 1))
  let ⟨a, ⟨bound, L, lip, small⟩, good⟩ :=
    ((eventually_small_spatial_displacement 5 sg compact hε).and_frequently
      (mem_closure_iff_frequently.mp (dense 0))).exists
  have sm : ContDiff ℝ ∞ (fun y => g y a) := sg.clm_apply contDiff_const
  let Φ := smallDisplacementMotion sm lip small
  have eqn (s : ℝ) : (F.transportReading Φ.final).projection s =
      displaced (stationary F s) e b a 0 := funext fun p =>
    congrArg Prod.fst (show ballFlagEquiv (Φ.final (ballFlagEquiv.symm (F.embed s p))) =
      F.embed s p + projectedPolynomialMotion e b a (0, F.embed s p) from by
        simp only [Φ, smallDisplacementMotion_final, map_add, g, spatial_eq,
          ballFlagEquiv.apply_symm_apply])
  ⟨Φ, fun t y hy => smallDisplacementMotion_fix sm lip small
      (show g y a = 0 from by rw [off y hy]; rfl) t,
    (show (fun z => Φ.final z - z) = fun z => g z a from funext fun _ => by simp [Φ]).symm ▸ bound,
    fun s hs => by
      have h : test s a := (Set.mem_insert_iff.mp hs).elim
        (fun t => t.symm ▸ good.1) (fun t => (Set.mem_singleton_iff.mp t).symm ▸ good.2)
      refine ⟨(eqn s).symm ▸ h.1, fun budget frozen => ?_⟩
      have heightEq : (F.transportReading Φ.final).height s =
          EndpointMorseHeight.height F s 0 e b a := by
        funext p
        change ((F.transportReading Φ.final).projection s p).2.2 = _
        rw [eqn]
        simp [displaced, stationary, FlagFamily.height, FlagFamily.projection,
          EndpointMorseHeight.height, projectedPolynomialMotion, Fin.sum_univ_three]
      exact heightEq.symm ▸ h.2 budget frozen⟩

/-- One common spatial diffeotopy imposes the active fixed-time incidence tests
and makes the physical height Morse on both endpoint cores whenever the frozen
heights are Morse and the coefficient budget contains linear terms (F l.596–601). -/
theorem exists_endpointSiteTests_morse (F : FlagFamily M)
    {W : Set E4} (ho : IsOpen W) (hc : IsCompact (closure W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      (∀ i ≤ 5, ∀ y, ‖iteratedFDeriv ℝ i (fun z => Φ.final z - z) y‖ < ε) ∧
      ∀ s ∈ ({0, 1} : Set ℝ), EndpointSiteTests ((F.transportReading Φ.final).projection s)
        F.core (fun p => ballFlagEquiv.symm (F.embed s p) ∈ W) d ∧
        (1 ≤ d → IsMorseOn 𝓘(ℝ, V) (F.height s)
          {p ∈ F.core | ballFlagEquiv.symm (F.embed s p) ∉ W} →
          IsMorseOn 𝓘(ℝ, V) ((F.transportReading Φ.final).height s) F.core) := by
  obtain ⟨Φ, fixed, small, tests⟩ := exists_endpointSiteTests_critical_morse (d := d) F ho hc hε
  exact ⟨Φ, fixed, small, fun s hs => ⟨(tests s hs).1.1, (tests s hs).2⟩⟩

/-- One arbitrarily small spatial diffeotopy imposes the fixed-time position and
mixed critical/branch bounds at both physical endpoints. All partitions and
markings within the degree budget share its final map. The exterior is fixed
throughout the motion, also on the frontier of the active open set (F l.596–601). -/
theorem exists_endpointSiteTests (F : FlagFamily M)
    {W : Set E4} (ho : IsOpen W) (hc : IsCompact (closure W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      (∀ i ≤ 5, ∀ y, ‖iteratedFDeriv ℝ i (fun z => Φ.final z - z) y‖ < ε) ∧
      ∀ s ∈ ({0, 1} : Set ℝ), EndpointSiteTests ((F.transportReading Φ.final).projection s)
        F.core (fun p => ballFlagEquiv.symm (F.embed s p) ∈ W) d := by
  obtain ⟨Φ, fixed, small, tests⟩ := exists_endpointSiteTests_morse (d := d) F ho hc hε
  exact ⟨Φ, fixed, small, fun s hs => (tests s hs).1⟩

end ExoticS4.Movie.MixedFlagSites
