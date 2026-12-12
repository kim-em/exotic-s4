/-
Unified assembly of projection genericity, flag singularities, local branch/triple/Morse-sheet
readings, MM10 exceptional quadruple realization, and protected-collar mixed-graph compatibility
(Paper F §2 l.587–601; Bar-Natan Fig. 12 l.1285–1291, 1313–1319; Blueprint GM.3).
-/
module

public import ExoticS4.Lib.Movie.ConfluenceIncidenceRank
public import ExoticS4.Lib.Movie.ConfluenceRankGerms
public import ExoticS4.Lib.Movie.CriticalBranchJet
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleClips
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleDeformation
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleDepthStills
public import ExoticS4.Lib.Movie.ExceptionalQuadrupleSideTransition
public import ExoticS4.Lib.Movie.FlagCylinder
public import ExoticS4.Lib.Movie.FlagImplicitJets
public import ExoticS4.Lib.Movie.FlagMixedBoundaryJets
public import ExoticS4.Lib.Movie.FlagMixedGraphMotion
public import ExoticS4.Lib.Movie.FlagMorseSheetCollision
public import ExoticS4.Lib.Movie.FlagQuadrupleDepthNormalization
public import ExoticS4.Lib.Movie.FlagQuadrupleTangentOrder
public import ExoticS4.Lib.Movie.FrozenBranchEnd
public import ExoticS4.Lib.Movie.FrozenProjectionSites
public import ExoticS4.Lib.Movie.ProjectionBranchReading
public import ExoticS4.Lib.Movie.ProjectionFrameReading
public import ExoticS4.Lib.Movie.ProjectionTieFiniteness
public import ExoticS4.Lib.Movie.ProjectionTripleReading
public import ExoticS4.Lib.Movie.QuadrupleFlagModelChart
public import ExoticS4.Lib.Movie.WhitneyCubicHeight

/-!
# Unified projection genericity and MM10 realization assembly (GM.3)

This module unifies the projection-genericity, flag-singularity, local reading, MM10 quadruple
chart, and protected-collar mixed-graph libraries for Paper F §2 (l.587–601, Blueprint GM.3):

1. **`GenericFlagProjectionData` & finite-tie certification:**
   Packages `FlagFamily` regularity (`CriticalBranchJet`), frozen-site transversality
   (`FrozenProjectionSites`), compact tie finiteness (`ProjectionTieFiniteness`), and
   frozen-end Whitney repair versus obstruction (`FrozenBranchEnd`). In particular,
   `ProjectionAnchors.finite_occurrences_with_ordinary_frozen_sites` extends compact tie
   finiteness from all-active non-anchor slots to configurations admitting up to two transverse
   frozen sheets at every projected site.

2. **Local branch, triple & Morse-sheet reading bridge (`LocalProjectionEventAtlas`):**
   Unifies `ProjectionBranchReading`, `ProjectionTripleReading`, `ProjectionFrameReading`,
   `ConfluenceIncidenceRank`, `ConfluenceRankGerms`, and `FlagMorseSheetCollision` into a
   local event atlas classifying ordinary R1 branches, ordinary R3 triples, framed sheet
   readouts, and finite MM14/15 Morse-sheet collisions.

3. **Complete MM10 exceptional quadruple realization (`ExceptionalQuadrupleRealization`):**
   Assembles `FlagQuadrupleTangentModel`, `FlagQuadrupleDepthNormalization`,
   `FlagQuadrupleTangentOrder`, `QuadrupleFlagModelChart`, `ExceptionalQuadrupleClips`,
   `ExceptionalQuadrupleDeformation`, `ExceptionalQuadrupleDepthStills`, and
   `ExceptionalQuadrupleSideTransition` into physical chamber R3 charts, spectator-free height
   bands, physical depth-ordered framed stills with blackboard transport, and smooth quadratic
   reference-word boundary transitions.

4. **Mixed-graph & protected-collar compatibility (`ProtectedCollarCompatibility`):**
   Unifies `FlagCylinder`, `FlagImplicitJets`, `FlagMixedBoundaryJets`, `FlagMixedGraphMotion`,
   and `WhitneyCubicHeight` into relative genericity preserving fixed boundary stills and
   protected cylindrical collars.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology unitInterval

/-! ### Section 1: `GenericFlagProjectionData` & finite-tie certification -/

section GenericFlagProjection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Unified relative projection-genericity certificate on a flagged family `A` relative to a
reference family `reference`, with active spacetime locus `active` and polynomial degree budget
`d` (Paper F §2 l.587–601, GM.3). -/
structure GenericFlagProjectionData (A reference : FlagFamily M)
    (active : ℝ → M → Prop) (d : ℕ) : Prop where
  /-- Regularity of all coordinate-partition ties using frozen sheet tangents up to degree `d`. -/
  ties : RegularProjectionTiesWithTangents A.projection A.core active d
  /-- Non-null height Hessian along every spatial projection kernel on the active core. -/
  kernelRegular : ∀ s p, p ∈ A.core → active s p → A.IsHeightCritical s p →
    A.MorseBranchKernelRegular s p
  /-- Mixed-site branch/height comparisons on the active core. -/
  mixedComparisons : MixedFlagSites.MixedComparisons A.projection A.core active d
  /-- Critical-height comparisons on the active core. -/
  criticalHeights : CriticalHeightComparisons A.height A.core active
  /-- The projected spatial derivative agrees with `reference` outside the active locus. -/
  frozenDerivative : ∀ s p, ¬active s p →
    mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p =
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (reference.projection s) p

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- A `GenericFlagProjectionData` certificate implies standard non-anchor tie regularity
`RegularProjectionTies` (F l.599–601). -/
theorem GenericFlagProjectionData.toRegularProjectionTies {A reference : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (H : GenericFlagProjectionData A reference active d) :
    RegularProjectionTies A.projection A.core active d :=
  H.ties.toRegularProjectionTies

/-- **Compact tie finiteness with ordinary frozen sites (F l.599–601, GM.3):**
a square system of coordinate-partition equations (`1 + 2k = |Row|`) has finitely many
distinct-source solutions on any compact region `K`, even when every projected site contains
up to two transverse frozen sheets from a reference family, provided every repeated limiting
zero on `K` lies on a cleared, Whitney-triple, or resolved branch face. -/
theorem ProjectionAnchors.finite_occurrences_with_ordinary_frozen_sites {k d : ℕ}
    (g : ProjectionAnchors k) {A reference : FlagFamily M} {active : ℝ → M → Prop}
    (regular : RegularProjectionTiesWithTangents A.projection A.core active d)
    (hk : 0 < k) (budget : k ≤ d + 1) (hg : ∀ c i, g c (g c i) = g c i)
    (dim : 1 + 2 * k = Fintype.card g.Row) {S : Type*} (site : Fin k → S)
    (localRows : ∀ c i, c ≠ 2 → site (g c i) = site i)
    {K : Set (ℝ × (Fin k → M))} (compact : IsCompact K)
    (core : ∀ z ∈ K, ∀ i, z.2 i ∈ A.core)
    (ordinary : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      Injective z.2 →
      ∀ a, OrdinaryFrozenSite reference z.1 z.2 {i | site i = a ∧ ¬active z.1 (z.2 i)})
    (same : ∀ z ∈ K, ∀ i, ¬active z.1 (z.2 i) →
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection z.1) (z.2 i) =
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (reference.projection z.1) (z.2 i))
    (faces : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      ¬Injective z.2 → (g.ClearedFace A z.1 z.2 ∨ g.WhitneyTripleFace A z.1 z.2) ∨
        g.ResolvedBranchFace A z.1 z.2) :
    {z ∈ K | Injective z.2 ∧ projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0}.Finite := by
  classical
  let eqn (z : ℝ × (Fin k → M)) := projectionRows g (fun i => A.projection z.1 (z.2 i))
  have cont : Continuous eqn := (projectionRows g).continuous.comp (continuous_pi fun i =>
    A.smooth.continuous.fst.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  have isolated (z) (hz : z ∈ K) : ∀ᶠ w in 𝓝 z, Injective w.2 → eqn w = 0 → w = z :=
    if hit : eqn z = 0 then
      if inj : Injective z.2 then
        let reg := regular.of_ordinary_frozen_sites hk budget g hg inj (core z hz) site localRows
          (ordinary z hz hit inj) (same z hz)
        ((reg hit).2 (dim.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)).1.mono
          fun _ h _ => h
      else
        let excluded := (faces z hz hit inj).elim
          (Or.elim · ProjectionAnchors.ClearedFace.eventually_excluded
            ProjectionAnchors.WhitneyTripleFace.eventually_excluded)
          ProjectionAnchors.ResolvedBranchFace.eventually_excluded
        excluded.mono fun _ h hw hzero => (h hw hzero).elim
    else (cont.continuousAt.eventually_ne hit).mono fun _ he _ hzero => (he hzero).elim
  exact finite_of_locally_finite_on_compact compact (fun _ h => h.1) fun z hz =>
    ⟨_, isolated z hz, (finite_singleton z).subset fun _ ⟨⟨_, inj, hit⟩, hu⟩ => hu inj hit⟩

/-- Compact tie finiteness directly from a `GenericFlagProjectionData` certificate, allowing
ordinary transverse frozen pairs at every projected site (F l.599–601). -/
theorem GenericFlagProjectionData.finite_occurrences {k d : ℕ}
    {A reference : FlagFamily M} {active : ℝ → M → Prop}
    (H : GenericFlagProjectionData A reference active d) (g : ProjectionAnchors k)
    (hk : 0 < k) (budget : k ≤ d + 1) (hg : ∀ c i, g c (g c i) = g c i)
    (dim : 1 + 2 * k = Fintype.card g.Row) {S : Type*} (site : Fin k → S)
    (localRows : ∀ c i, c ≠ 2 → site (g c i) = site i)
    {K : Set (ℝ × (Fin k → M))} (compact : IsCompact K)
    (core : ∀ z ∈ K, ∀ i, z.2 i ∈ A.core)
    (ordinary : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      Injective z.2 →
      ∀ a, OrdinaryFrozenSite reference z.1 z.2 {i | site i = a ∧ ¬active z.1 (z.2 i)})
    (faces : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      ¬Injective z.2 → (g.ClearedFace A z.1 z.2 ∨ g.WhitneyTripleFace A z.1 z.2) ∨
        g.ResolvedBranchFace A z.1 z.2) :
    {z ∈ K | Injective z.2 ∧ projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0}.Finite :=
  g.finite_occurrences_with_ordinary_frozen_sites H.ties hk budget hg dim site localRows compact
    core ordinary (fun z _ i hi => H.frozenDerivative z.1 (z.2 i) hi) faces

/-- Exclusion of simultaneous disjoint quadruples under a `GenericFlagProjectionData`
certificate, even when each quadruple contains up to two transverse frozen sheets
(F l.599–601). -/
theorem GenericFlagProjectionData.no_two_quadruples {d : ℕ}
    {A reference : FlagFamily M} {active : ℝ → M → Prop}
    (H : GenericFlagProjectionData A reference active d) (budget : 8 ≤ d + 1)
    {s : ℝ} {x : Fin 8 → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (ordinary : ∀ j : Bool,
      OrdinaryFrozenSite reference s x {i | decide (i < 4) = j ∧ ¬active s (x i)})
    (incident : ∀ i, A.projection s (x i) = A.projection s (x (if i < 4 then 0 else 4))) :
    False := by
  have reg := H.ties.of_ordinary_frozen_sites (by decide) budget .twoQuadruples (by decide)
    inj core (fun i => decide (i < 4)) (by decide) ordinary
    (fun i hi => H.frozenDerivative s (x i) hi)
  have zero := (ProjectionAnchors.rows_eq_zero_iff .twoQuadruples _).mpr
    (fun j i => congrArg (flagCoordinate j) (incident i))
  have bound := (reg zero).1
  rw [Module.finrank_fintype_fun_eq_card] at bound
  exact (by decide : ¬Fintype.card ProjectionAnchors.twoQuadruples.Row ≤ 1 + 2 * 8) bound

/-- Local isolation of equal-height triple exchanges under `GenericFlagProjectionData`,
allowing up to two transverse frozen sheets at each of the two triple sites (F l.599–601). -/
theorem GenericFlagProjectionData.isolated_triple_exchange {d : ℕ}
    {A reference : FlagFamily M} {active : ℝ → M → Prop}
    (H : GenericFlagProjectionData A reference active d) (budget : 6 ≤ d + 1)
    {s : ℝ} {x : Fin 6 → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (ordinary : ∀ j : Bool,
      OrdinaryFrozenSite reference s x {i | decide (i < 3) = j ∧ ¬active s (x i)}) :
    let eqn (q : ℝ × (Fin 6 → M)) :=
      projectionRows .tiedTriples (fun i => A.projection q.1 (q.2 i))
    eqn (s, x) = 0 → ∀ᶠ q in 𝓝 (s, x), eqn q = 0 → q = (s, x) := fun zero =>
  ((H.ties.of_ordinary_frozen_sites (by decide) budget .tiedTriples (by decide) inj core
    (fun i => decide (i < 3)) (by decide) ordinary
    (fun i hi => H.frozenDerivative s (x i) hi) zero).2
    (by rw [Module.finrank_fintype_fun_eq_card]; decide)).1

/-- **Global compact finiteness of tied triple exchanges (F l.599–601):**
specialization of `GenericFlagProjectionData.finite_occurrences` to `ProjectionAnchors.tiedTriples`
(`1 + 2 * 6 = 13 = |Row|`), certifying finitely many ordered equal-height triple pairs on any
compact region `K` with ordinary frozen pairs at each site. -/
theorem GenericFlagProjectionData.finite_triple_exchanges {d : ℕ}
    {A reference : FlagFamily M} {active : ℝ → M → Prop}
    (H : GenericFlagProjectionData A reference active d) (budget : 6 ≤ d + 1)
    {K : Set (ℝ × (Fin 6 → M))} (compact : IsCompact K)
    (core : ∀ z ∈ K, ∀ i, z.2 i ∈ A.core)
    (ordinary : ∀ z ∈ K,
      projectionRows .tiedTriples (fun i => A.projection z.1 (z.2 i)) = 0 → Injective z.2 →
      ∀ j : Bool, OrdinaryFrozenSite reference z.1 z.2
        {i | decide (i < 3) = j ∧ ¬active z.1 (z.2 i)})
    (faces : ∀ z ∈ K,
      projectionRows .tiedTriples (fun i => A.projection z.1 (z.2 i)) = 0 → ¬Injective z.2 →
      (ProjectionAnchors.tiedTriples.ClearedFace A z.1 z.2 ∨
          ProjectionAnchors.tiedTriples.WhitneyTripleFace A z.1 z.2) ∨
        ProjectionAnchors.tiedTriples.ResolvedBranchFace A z.1 z.2) :
    {z ∈ K | Injective z.2 ∧
      projectionRows .tiedTriples (fun i => A.projection z.1 (z.2 i)) = 0}.Finite :=
  H.finite_occurrences .tiedTriples (by decide) budget (by decide) (by decide)
    (fun i => decide (i < 3)) (by decide) compact core ordinary faces

/-- **Relative existence of `GenericFlagProjectionData` (Paper F §2 l.587–601, GM.3):**
given any `FlagFamily M`, a countable family of regular `FlagJetChart`s with centers in an open
relatively compact spacetime window `W ⊆ (0, 1) × univ`, degree budget `7 ≤ d`, and `ε > 0`,
there exists a `C⁵`-small supported polynomial displacement producing a new `FlagFamily M` `F'`
equipped with a full `GenericFlagProjectionData F' F` certificate, passing the entire regular
atlas, fixing the complement of `W`, and preserving open collars around the endpoints `0` and `1`.
-/
theorem exists_genericFlagProjectionData
    {ι : Type*} [Fintype ι] {J : Type*} [Countable J] {r d : ℕ}
    (F : FlagFamily M) (C : J → FlagJetChart ι r d 3) (budget : 7 ≤ d)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : EuclideanSpace ℝ ι → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d)
      (F' : FlagFamily M),
      GenericFlagProjectionData F' F (fun s p => (s, F.embed s p) ∈ W) d ∧
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      F'.core = F.core ∧
      (∀ s p, F'.embed s p = F.embed s p + projectedPolynomialMotion e b a (s, F.embed s p)) ∧
      (∀ s p, (s, F.embed s p) ∉ W → F'.embed s p = F.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, F'.embed s = F.embed s := by
  obtain ⟨b, a, F', hker, hmix, hcrit, hatlas, hties, hfrozen, hsmall, hcore, hembed, hfixed,
    hcollar⟩ :=
    CriticalBranchJet.exists_relative_kernel_family F C budget e ho hc hend hW hR hε
  exact ⟨b, a, F', ⟨hties, hker, hmix, hcrit, hfrozen⟩, hatlas, hsmall, hcore, hembed, hfixed,
    hcollar⟩

/-- **Frozen-end Whitney obstruction and pre-freezing shear repair (F l.587–601):**
there exists a stationary ordinary slice `A` with an interior branch `0 ∈ interior A.core` such
that:
1. freezing `A.embed 0` makes raw Whitney transversality `IsTransverseHeightBranch 0 0` impossible
   for every family `B` agreeing with `A` at `s = 0`;
2. yet for every `ε > 0`, the explicit ambient shear `FrozenBranchEnd.shear ε` carries `A` to a
   repaired family `Aε` that preserves the exact distinct-double locus (`multiple 2`), remains an
   ordinary `RegularFlagSlice` with the same reduced branch coordinates, and achieves raw Whitney
   transversality `IsTransverseHeightBranch 0 0`. -/
theorem exists_frozenEnd_whitney_obstruction_and_repair :
    ∃ A : FlagFamily FlagSourcePlane,
      (0 : FlagSourcePlane) ∈ interior A.core ∧
      RegularFlagSlice A 0 ∧
      A.IsBranch 0 0 ∧
      (∀ B : FlagFamily FlagSourcePlane, B.embed 0 = A.embed 0 →
        ¬B.IsTransverseHeightBranch 0 0) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ Aε : FlagFamily FlagSourcePlane,
          (∀ s p, FrozenBranchEnd.shear ε (A.embed s p) = Aε.embed s p) ∧
          Aε.multiple 2 = A.multiple 2 ∧
          RegularFlagSlice Aε 0 ∧
          (∃ b : FlagBranchChart Aε 0 0, b.reduced.time = Prod.fst ∧ b.reduced.height = Prod.snd) ∧
          Aε.IsTransverseHeightBranch 0 0 := by
  let K : Set FlagSourcePlane := Metric.closedBall (0 : FlagSourcePlane) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨FrozenBranchEnd.family 0 K hK,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one),
    FrozenBranchEnd.regularSlice (le_refl 0),
    ?_, fun _ h => FrozenBranchEnd.not_transverse_of_frozen h, fun ε hε => ?_⟩
  · intro hinj
    have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : FlagSourcePlane))
    have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : FlagSourcePlane))
    have hD : HasFDerivAt (FrozenBranchEnd.project 0) _ (0 : FlagSourcePlane) :=
      ((hy.pow 4).add ((hy.pow 2).const_mul (0 : ℝ))).prodMk
        ((hy.mul (hx.sub (hy.pow 2))).prodMk hx)
    have hfderiv : fderiv ℝ (FrozenBranchEnd.project 0) (0 : FlagSourcePlane) (0, 1) = 0 := by
      rw [hD.fderiv]
      simp
    have hmv : mvfderiv 𝓘(ℝ, FlagSourcePlane)
        ((FrozenBranchEnd.family 0 K hK).projection 0) (0 : FlagSourcePlane)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : FlagSourcePlane)).symm (0, 1)) = 0 := by
      change mvfderiv 𝓘(ℝ, FlagSourcePlane) (FrozenBranchEnd.project 0) (0 : FlagSourcePlane) _ = 0
      rw [mvfderiv_eq_fderiv]
      simpa using hfderiv
    have hzero := (injective_mvfderiv_iff.mpr hinj) (hmv.trans (map_zero _).symm)
    have hpair := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : FlagSourcePlane)) hzero
    simp at hpair
  · refine ⟨FrozenBranchEnd.family ε K hK,
      fun s p => FrozenBranchEnd.shear_embed ε s hK p,
      (FrozenBranchEnd.multiple_eq_image hε.le).trans
        (FrozenBranchEnd.multiple_eq_image (le_refl 0)).symm,
      FrozenBranchEnd.regularSlice hε.le,
      FrozenBranchEnd.exists_branch_chart hε.le,
      (FrozenBranchEnd.transverse_iff ε 0).mpr hε.ne'⟩

end GenericFlagProjection

/-! ### Section 2: Local branch, triple & Morse-sheet reading bridge -/

section LocalEventAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Local R1 branch reading atlas at an ordinary branch chart `b`, certifying both the
positive-side distinct crossings at exact `(time, height)` and local `±`-reflection uniqueness
(Paper F §2 l.587–601, S8 §3). -/
structure BranchEventAtlas {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) where
  /-- Local inverse of the reduced time–height flag. -/
  crossingChart : b.CrossingChart
  /-- Positive squared separation produces an actual distinct crossing at exact `(t.1, t.2)`. -/
  eventuallyReads : ∀ᶠ t in 𝓝 (s, A.height s p),
    0 < (crossingChart.chart.symm t).2 →
      crossingChart.configuration t ∈ A.multiple 2 ∧
      (crossingChart.configuration t).1 = t.1 ∧
      (∀ i, A.height t.1 ((crossingChart.configuration t).2 i) = t.2)
  /-- In a neighborhood of `0`, equal reduced `(time, height)` identifies precisely `z` and
  its reflection `(z.1, -z.2)`. -/
  readsUnique : ∃ U ∈ 𝓝 (0 : FlagSourcePlane), ∀ z ∈ U, ∀ w ∈ U,
    (b.signed.time z, b.signed.height A 0 z) = (b.signed.time w, b.signed.height A 0 w) ↔
      w = z ∨ w = (z.1, -z.2)

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Construct a `BranchEventAtlas` from a nonzero reduced branch Jacobian (F l.587–601). -/
theorem exists_branchEventAtlas {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (hjac : b.reduced.jacobian 0 ≠ 0) :
    Nonempty (BranchEventAtlas b) := by
  obtain ⟨C⟩ := b.exists_crossingChart hjac
  exact ⟨⟨C, C.eventually_reads, C.eventually_reads_unique⟩⟩

/-- Local R3 triple reading atlas at a regular fixed-time triple `q : A.multiple 3`, bundling
all three labelled crossing charts, simultaneous oriented sign persistence, and pairwise
separation of the three crossing positions away from the triple height (F l.587–601). -/
structure TripleEventAtlas {A : FlagFamily M} (q : A.multiple 3) where
  /-- The three local still crossing charts indexed by omitted sheet. -/
  reading : A.TripleCrossingReading q
  /-- For every strand orientation `o`, nearby heights carry decorated crossings with persistent
  signs and pairwise distinct positions away from `eventHeight q`. -/
  decoratedAndSeparated : ∀ o : Fin 3 → Bool,
    ∀ᶠ t in 𝓝 (FlagFamily.TripleCrossingReading.eventHeight q),
      (∀ i,
        (∀ j, A.projectionInSourceCharts (A.triplePair q i).val.2
          (q.val.1, reading.coordinates i t) j = reading.crossing i t) ∧
        (reading.crossing i t).2.2 = t ∧
        ((0 < (reading.pair i).crossingDet (o ∘ i.succAboveEmb) (q.val.1, t)) ↔
          0 < (reading.pair i).crossingDet (o ∘ i.succAboveEmb)
            (q.val.1, FlagFamily.TripleCrossingReading.eventHeight q)) ∧
        (reading.pair i).crossingDet (o ∘ i.succAboveEmb) (q.val.1, t) ≠ 0) ∧
      (t ≠ FlagFamily.TripleCrossingReading.eventHeight q → Injective (reading.crossing · t))

/-- Construct a `TripleEventAtlas` from pairwise still transversality and fixed-time triple
regularity (F l.587–601). -/
theorem exists_tripleEventAtlas {A : FlagFamily M} (q : A.multiple 3)
    (hpair : ∀ i, A.IsTransverseStillPair q.val.1 (A.triplePair q i).val.2)
    (htriple : A.IsRegularTripleAtTime q.val.1 q.val.2) :
    Nonempty (TripleEventAtlas q) := by
  obtain ⟨R⟩ := A.exists_tripleCrossingReading q hpair
  exact ⟨⟨R, fun o => (R.eventually_decorated_crossings o).and
    (R.eventually_distinct_crossings htriple)⟩⟩

/-- **Confluence graph-difference & triple-residual rank bridge (F l.587–601, MM3–MM5):**
1. Every regular immersed height-regular multiple point `q` admits a common height-axis `c` and
   smooth lateral graphs whose differences have surjective differential at the event.
2. Any smooth full-rank `G : FlagSourcePlane × ℝ → FlagSourcePlane` with transverse still pair
   solves implicitly for the still coordinate `X` and yields a submersion for the third residual.
-/
theorem confluence_incidence_and_triple_residual_bridge {A : FlagFamily M} {k : ℕ}
    {q : A.multiple (k + 1)} (hr : A.IsRegularMultiple q)
    (sheets : ∀ i, ¬A.IsBranch q.val.1 (q.val.2 i) ∧ ¬A.IsHeightCritical q.val.1 (q.val.2 i))
    {G : FlagSourcePlane × ℝ → FlagSourcePlane} {p : FlagSourcePlane} {r : ℝ}
    (hG : ContDiffAt ℝ ∞ G (p, r)) (h0 : (G (p, r)).1 = 0)
    (hGr : Surjective (fderiv ℝ G (p, r))) (hGp : (fderiv ℝ G (p, r) (0, 1)).1 ≠ 0) :
    (let z := (q.val.1, FlagFamily.sourceChartCenter q.val.2)
      let P (i) (w) := A.projectionInSourceCharts q.val.2 w i
      ∃ (c : ℝ) (g : Fin (k + 1) → ℝ × FlagSourcePlane → ℝ),
        let base (i) (w) := (w.1, FlagFamily.heightAxis c (P i w))
        (∀ i, ContDiff ℝ ∞ (g i)) ∧
        (∀ i, g i ∘ base i =ᶠ[𝓝 z] fun w => (P i w).2.1) ∧
        Surjective (fderiv ℝ (fun u j => g (Fin.succ j) u - g 0 u) (base 0 z))) ∧
    (∃ X : FlagSourcePlane → ℝ, X p = r ∧ ContDiffAt ℝ ∞ X p ∧
      (∀ᶠ z in 𝓝 (p, r), (G z).1 = 0 ↔ z.2 = X z.1) ∧
      Surjective (fderiv ℝ (fun u => (G (u, X u)).2) p)) :=
  ⟨hr.exists_ranked_graphs sheets, FlagFamily.exists_triple_residual hG h0 hGr hGp⟩

/-- **Confluence-germ wall-crossing diagnostics (F l.587–601, MM1/2/4/5):**
summarizes how the scalar jet parameter `δ` controls raw Whitney branch rank, MM4 saddle R2
births, and MM5 still-pair transversality while preserving the solved confluence locus. -/
theorem confluence_germ_rank_summary (a b δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ s t ξ, ConfluenceRankGerms.divided a b δ (s, t, ξ) = 0 ↔ s = a * t ^ 2 + b * ξ) ∧
    (Surjective (fderiv ℝ (fun z : FlagSourcePlane × ℝ =>
      (2 * z.2, deriv (ConfluenceRankGerms.lateral a b δ z.1.1 z.1.2) z.2)) 0) ↔ δ ≠ 0) ∧
    (∀ s t x, ConfluenceRankGerms.saddleTime 0 t x = s →
      deriv (ConfluenceRankGerms.saddleTime 0 t) x = 0 → s = 0) ∧
    (∀ s t x, (x = 0 ∧ ConfluenceRankGerms.third δ s t x = 0) ↔ (x = 0 ∧ s = t ^ 2)) ∧
    deriv (ConfluenceRankGerms.third δ 0 0) 0 = δ :=
  ⟨fun _ _ _ => ConfluenceRankGerms.divided_zero_iff hδ,
    ConfluenceRankGerms.branch_rank_iff a b δ,
    fun _ _ _ hs hc => ConfluenceRankGerms.null_saddle_no_R2 hs hc,
    fun s t x => ConfluenceRankGerms.triple_iff δ s t x,
    ConfluenceRankGerms.third_slope δ⟩

/-- **Local framed sheet chart with exact zero-section placement (F l.587–598, 698–713):**
constructs a `FramedProjectionChart` inside a prescribed open window `W`, certifying both that
its placed zero section agrees with `S` on the entire chart and that its inverse zero section
recovers the prescribed linear readout and carrier membership. -/
theorem exists_placed_framedProjectionChart {S : SurfaceData FlagAmbientSpace}
    {read : FlagAmbientSpace →L[ℝ] FlagSourcePlane} {x : FlagAmbientSpace}
    {W : Set FlagAmbientSpace} (hW : IsOpen W) (hx : x ∈ W)
    (hn : ContDiffOn ℝ ∞ S.f W) (hr : Surjective (fderiv ℝ S.f x))
    (hzero : ∀ y ∈ W, y ∈ S.carrier ↔ S.f y = 0)
    {e : FlagSourcePlane → FlagAmbientSpace} {a : FlagSourcePlane}
    (he : e a = x) (hs : ContDiffAt ℝ ∞ e a) (hcarrier : S.f ∘ e =ᶠ[𝓝 a] 0)
    (hread : Surjective (fderiv ℝ (read ∘ e) a)) :
    ∃ C : FramedProjectionChart S read x,
      C.chart.source ⊆ W ∧
      AgreeOn C.placed S C.chart.source ∧
      ∀ u : FlagSourcePlane, (u, (0 : E2)) ∈ C.chart.target →
        read (C.chart.symm (u, 0)) = u ∧ C.chart.symm (u, 0) ∈ S.carrier := by
  obtain ⟨C, hCW⟩ := exists_framedProjectionChart hW hx hn hr hzero he hs hcarrier hread
  exact ⟨C, hCW, C.placed_agrees, fun _ hu => C.inverse_zeroSection hu⟩

/-- **MM14/15 Morse-sheet finiteness from `GenericFlagProjectionData` (F l.599–601):**
when `GenericFlagProjectionData` is active on `[0, 1] × A.core` and distinct mixed
critical-sheet incidences satisfy `IsRegularMorseSheetPassage`, both the ordered distinct
Morse-sheet incidences on `[0, 1] × A.core²` and the unordered MM14/15 exceptional points
(`sheetAtHeightExtremum` and `sheetAtHeightSaddle`) are finite. -/
theorem GenericFlagProjectionData.finite_morseSheet_events {d : ℕ}
    {A reference : FlagFamily M} {active : ℝ → M → Prop}
    (H : GenericFlagProjectionData A reference active d)
    (hact : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, active s p)
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → M, (∀ i, x i ∈ A.core) →
      A.projection s (x 1) = A.projection s (x 0) → A.IsHeightCritical s (x 0) →
      x 1 ≠ x 0 → A.IsRegularMorseSheetPassage s x) :
    {q ∈ Icc (0 : ℝ) 1 ×ˢ univ.pi (fun _ : Fin 2 => A.core) |
      q ∈ A.morseSheetIncidence ∧ q.2 1 ≠ q.2 0}.Finite ∧
    {e : ExceptionalPoint A |
      e.kind = .sheetAtHeightExtremum ∨ e.kind = .sheetAtHeightSaddle}.Finite := by
  have hker : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, A.IsBranch s p → A.IsHeightCritical s p →
      A.MorseBranchKernelRegular s p :=
    fun s hs p hp _ hcrit => H.kernelRegular s p hp (hact s hs p hp) hcrit
  refine ⟨A.finite_distinct_morseSheetIncidence
      (isCompact_Icc.prod (isCompact_univ_pi fun _ => A.compact_core))
      (fun q hq hm hne => hr q.1 hq.1 q.2 (fun i => hq.2 i (mem_univ _)) hm.1 hm.2 hne)
      (fun q hq _ hbr hcr => hker q.1 hq.1 (q.2 0) (hq.2 0 (mem_univ _)) hbr hcr),
    A.finite_mixedMorse_exceptionalPoints hr hker⟩

/-- Unified local projection event atlas on a flagged family `A`, pairing a local R1 branch
reading, a local R3 triple reading, a framed sheet readout, and global MM14/15 mixed
Morse-sheet finiteness (Paper F §2 l.587–601, GM.3). -/
structure LocalProjectionEventAtlas (A : FlagFamily M)
    {sB : ℝ} {pB : M} (b : FlagBranchChart A sB pB) (qT : A.multiple 3)
    (S : SurfaceData FlagAmbientSpace) (read : FlagAmbientSpace →L[ℝ] FlagSourcePlane)
    (xS : FlagAmbientSpace) where
  /-- Ordinary R1 branch crossing reading with reflection uniqueness. -/
  branch : BranchEventAtlas b
  /-- Ordinary R3 triple crossing reading with persistent signs and punctured separation. -/
  triple : TripleEventAtlas qT
  /-- Framed local projection chart recovering the original defining map on its domain. -/
  framedSheet : FramedProjectionChart S read xS
  /-- Finiteness of unordered MM14/15 mixed critical-sheet exceptional points on `[0, 1]`. -/
  finiteMorseSheet :
    {e : ExceptionalPoint A |
      e.kind = .sheetAtHeightExtremum ∨ e.kind = .sheetAtHeightSaddle}.Finite

/-- Assemble a `LocalProjectionEventAtlas` from a `GenericFlagProjectionData` certificate and
local branch, triple, framed-sheet, and MM14/15 regularity hypotheses (F l.587–601). -/
theorem exists_localProjectionEventAtlas {d : ℕ} {A reference : FlagFamily M}
    {active : ℝ → M → Prop} (H : GenericFlagProjectionData A reference active d)
    (hact : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A.core, active s p)
    (hmorse : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → M, (∀ i, x i ∈ A.core) →
      A.projection s (x 1) = A.projection s (x 0) → A.IsHeightCritical s (x 0) →
      x 1 ≠ x 0 → A.IsRegularMorseSheetPassage s x)
    {sB : ℝ} {pB : M} (b : FlagBranchChart A sB pB) (hjac : b.reduced.jacobian 0 ≠ 0)
    (qT : A.multiple 3)
    (hpair : ∀ i, A.IsTransverseStillPair qT.val.1 (A.triplePair qT i).val.2)
    (htriple : A.IsRegularTripleAtTime qT.val.1 qT.val.2)
    {S : SurfaceData FlagAmbientSpace} {read : FlagAmbientSpace →L[ℝ] FlagSourcePlane}
    {xS : FlagAmbientSpace} {W : Set FlagAmbientSpace} (hW : IsOpen W) (hx : xS ∈ W)
    (hn : ContDiffOn ℝ ∞ S.f W) (hr : Surjective (fderiv ℝ S.f xS))
    (hzero : ∀ y ∈ W, y ∈ S.carrier ↔ S.f y = 0)
    {e : FlagSourcePlane → FlagAmbientSpace} {a : FlagSourcePlane}
    (he : e a = xS) (hs : ContDiffAt ℝ ∞ e a) (hcarrier : S.f ∘ e =ᶠ[𝓝 a] 0)
    (hread : Surjective (fderiv ℝ (read ∘ e) a)) :
    Nonempty (LocalProjectionEventAtlas A b qT S read xS) := by
  obtain ⟨B⟩ := exists_branchEventAtlas b hjac
  obtain ⟨T⟩ := exists_tripleEventAtlas qT hpair htriple
  obtain ⟨C, _⟩ := exists_framedProjectionChart hW hx hn hr hzero he hs hcarrier hread
  exact ⟨⟨B, T, C, (H.finite_morseSheet_events hact hmorse).2⟩⟩

end LocalEventAtlas

/-! ### Section 3: Complete MM10 exceptional quadruple realization -/

section ExceptionalQuadrupleAssembly

open ExceptionalQuadruple ExceptionalQuadruple.Tangent ExceptionalQuadruple.Depth
open FlagFamily.QuadrupleGraphPatch

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- Complete physical MM10 quadruple realization at a generic four-sheet coincidence
`q : A.multiple 4`, assembling the common braid graph patch, affine tangent model chart in the
positive chamber `(1 < m, 0 < r)`, ambient four-sheet depth flattening, and compactly supported
deformation with uniform R3 event-height ordering on both sides (Paper F §2 l.596–601;
Bar-Natan Fig. 12). -/
structure ExceptionalQuadrupleRealization (A : FlagFamily M) (q : A.multiple 4)
    (U : Set Base) (Uamb : Set (Base × ℝ)) where
  /-- Common braid-axis slope. -/
  axis : ℝ
  /-- Lifted four-sheet graph patch in physical braid coordinates. -/
  patch : FlagFamily.QuadrupleGraphPatch A q axis
  /-- Invertible linear map matching the four tangent sheet equations. -/
  tangentMap : Space ≃ₗ[ℝ] Rows
  /-- Identification of `tangentMap` with `patch.tangentRows`. -/
  tangentMapEq : ∀ v, tangentMap v = patch.tangentRows v
  /-- Affine catalogue chart with positive chamber moduli `1 < m`, `0 < r`. -/
  modelChart : ModelChart tangentMap outerRef heightRef
  /-- Compactly supported ambient four-sheet depth flattening inside `Uamb`. -/
  depthFlattening : Flattening (fun z : Base × ℝ => patch.depths z.1) Uamb
  /-- Compactly supported deformation cutoff inside `U`. -/
  cutoff : Base → ℝ
  /-- Four `C²` implicit R3 triple tracks parameterized by outer time. -/
  tracks : Fin 4 → ℝ → Plane
  /-- Smoothness of the deformation cutoff. -/
  cutoffSmooth : ContDiff ℝ ∞ cutoff
  /-- Compact support of the deformation cutoff. -/
  cutoffCompact : IsCompact (tsupport cutoff)
  /-- Support containment in the prescribed base neighborhood `U`. -/
  cutoffSubset : tsupport cutoff ⊆ U
  /-- Outside the cutoff support, the deformed graph equals the original physical graph. -/
  cutoffFixedOutside : ∀ z ∉ tsupport cutoff, ∀ u,
    ExceptionalGraphDeformation.supported cutoff patch.graph u z = patch.graph z
  /-- Each implicit R3 track is `C²` and passes through the origin. -/
  tracksRegular : ∀ i, ContDiff ℝ 2 (tracks i) ∧ tracks i 0 = 0
  /-- The four measured triple height slopes are pairwise distinct. -/
  slopesInjective : Injective (slope tangentMap outerRef heightRef)
  /-- Near the quadruple point, triple coincidence along the deformation is cut out by the
  rescaled tracks uniformly in `u ∈ [0, 1]`. -/
  tripleTrackCharacterization : ∀ᶠ z : Base in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
    ExceptionalGraphDeformation.tripleDifference i
      (ExceptionalGraphDeformation.supported cutoff patch.graph u z) = 0 ↔
      z.2 = ExceptionalGraphDeformation.rescale (tracks i) (1 - u) z.1
  /-- Uniform height ordering of the four R3 events on positive outer times and its exact
  reversal on negative outer times, throughout `u ∈ [0, 1]`. -/
  uniformSideOrder : ∀ᶠ s : ℝ in 𝓝 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 4,
    slope tangentMap outerRef heightRef i < slope tangentMap outerRef heightRef j →
    (0 < s →
      (ExceptionalGraphDeformation.rescale (tracks i) (1 - u) s).1 <
        (ExceptionalGraphDeformation.rescale (tracks j) (1 - u) s).1) ∧
    (s < 0 →
      (ExceptionalGraphDeformation.rescale (tracks j) (1 - u) s).1 <
        (ExceptionalGraphDeformation.rescale (tracks i) (1 - u) s).1)

/-- **Master MM10 physical quadruple realization theorem (Paper F §2 l.596–601):**
every physical quadruple `q : A.multiple 4` in a `FlagGeneric` family `A` over `[0, 1] × A.core`
admits a complete `ExceptionalQuadrupleRealization` inside any prescribed open neighborhoods
`U ∋ 0` and `Uamb ∋ 0`. -/
theorem exists_exceptionalQuadrupleRealization {A : FlagFamily M}
    (h : FlagGeneric A) (q : A.multiple 4) (hs : q.val.1 ∈ Icc (0 : ℝ) 1)
    (hq : ∀ i, q.val.2 i ∈ A.core) {U : Set Base} (hU : IsOpen U) (hU0 : 0 ∈ U)
    {Uamb : Set (Base × ℝ)} (hUamb : IsOpen Uamb) (hUamb0 : 0 ∈ Uamb) :
    Nonempty (ExceptionalQuadrupleRealization A q U Uamb) := by
  obtain ⟨c, P, F, hF, ⟨MC⟩⟩ := exists_physical_tangent_model h q hs hq
  obtain ⟨DF⟩ := P.exists_ambient_depth_flattening hUamb hUamb0
  obtain ⟨χ, g, hχ, hK, hKU, hout, hg, hinj, hchar, hord⟩ :=
    P.exists_supported_ordered_tracks h hs hq F hF hU hU0
  exact ⟨⟨c, P, F, hF, MC, DF, χ, g, hχ, hK, hKU, hout, hg, hinj, hchar, hord⟩⟩

namespace ExceptionalQuadrupleRealization

variable {A : FlagFamily M} {q : A.multiple 4} {U : Set Base} {Uamb : Set (Base × ℝ)}
  (R : ExceptionalQuadrupleRealization A q U Uamb)

/-- Promote the physical MM10 quadruple realization directly into a `FlagModelChart` for a
finite flag cover whenever the catalogue entry admits the affine tangent jet (F l.596–601). -/
theorem exists_flagModelChart {catalogue : FlagModelCatalogue} {event : ExceptionalPoint A}
    (ht : q.val.1 = event.parameter) (hq : event.toFlagConfiguration.lists q.val.2)
    (variant : catalogue.Variant event.kind)
    (parameter : (catalogue.family variant).Parameter)
    (hend : (catalogue.family variant).charts parameter =
      ExceptionalGraphDeformation.charts
        (fun z => R.patch.graph 0 + fderiv ℝ R.patch.graph 0 z))
    (hchamber : ∀ D, ExceptionalGraphDeformation.SameJet R.patch.graph D →
      catalogue.chamber variant D) :
    Nonempty (FlagModelChart catalogue event) :=
  R.patch.exists_flagModelChart ht hq variant parameter hend hchamber

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- **Chamber R3 local charts, normal pullbacks, spectator-free neighborhoods, isolating height
bands, and side height ordering (F l.596–601, Bar-Natan Fig. 12):**
at every nonzero outer time `s ≠ 0` in the positive chamber `(R.modelChart.m, R.modelChart.r)`,
each of the four omitted-sheet R3 events admits a smooth global `r3Chart` with increasing height,
exact active-strand and depth-normal pullbacks, an open spectator-free neighborhood, and an
isolating height band, with all four triple heights strictly ordered on `s > 0` and reversed on
`s < 0`. -/
theorem exists_r3Side_charts_and_bands {s : ℝ} (hs : s ≠ 0) :
    let m := R.modelChart.m
    let r := R.modelChart.r
    let hm := R.modelChart.chamber.1
    let hr := R.modelChart.chamber.2
    (∀ i : Fin 4,
      ContDiff ℝ ∞ (r3Chart hm hr s i) ∧
      ContDiff ℝ ∞ (r3Chart hm hr s i).symm ∧
      (∃ a > (0 : ℝ), ∀ z : ℝ × Plane,
        (r3Chart hm hr s i z).1 = a * (z.1 - heightSlopeTriple m r s i)) ∧
      (∀ (j : Fin 3) (z : (ℝ × Plane) × ℝ),
        let w := r3Chart hm hr s i z.1
        let N := affineMM10Normal m r s (r3Active i j) z
        (ordinaryR3Equation w.1 j w.2, z.2 - ((r3Active i j).val : ℝ)) =
          (r3NormalScale m i j * N.1, N.2)) ∧
      (∃ W : Set (ℝ × Plane), IsOpen W ∧
        (heightSlopeTriple m r s i, heightSlopePoint m r s i) ∈ W ∧
        ∀ z ∈ W, ¬∃ x, (heightSlopeSheet m r s i (x, z.1)).1.1 = z.2) ∧
      (∃ ε > (0 : ℝ), ∀ j : Fin 4,
        heightSlopeTriple m r s j ∈ Metric.ball (heightSlopeTriple m r s i) ε ↔ j = i)) ∧
    Injective (heightSlopeTriple m r s) ∧
    (0 < s →
      heightSlopeTriple m r s 3 < heightSlopeTriple m r s 1 ∧
      heightSlopeTriple m r s 1 < heightSlopeTriple m r s 0 ∧
      heightSlopeTriple m r s 0 < heightSlopeTriple m r s 2) ∧
    (s < 0 →
      heightSlopeTriple m r s 2 < heightSlopeTriple m r s 0 ∧
      heightSlopeTriple m r s 0 < heightSlopeTriple m r s 1 ∧
      heightSlopeTriple m r s 1 < heightSlopeTriple m r s 3) := by
  have hm := R.modelChart.chamber.1
  have hr := R.modelChart.chamber.2
  refine ⟨fun i => ⟨(smooth_r3Chart hm hr s i).1, (smooth_r3Chart hm hr s i).2,
    r3Chart_height hm hr s i, fun j z => r3Chart_normal hm hr s i j z,
    exists_r3Neighborhood hm hr hs i, exists_r3HeightBand hm hr hs i⟩,
    injective_heightSlopeTriple hm hr hs,
    fun hp => heightSlope_order_pos hm hr hp,
    fun hn => heightSlope_order_neg hm hr hn⟩

/-- Physical depth-ordered framed tangle diagram at any of the ten MM10 reference cuts
`(side, stage)` using the true central depths `R.patch.depths 0` (F l.596–601, 1272–1276). -/
def depthFramedStill {R₀ : Type} [CommRing R₀] {P : Gl2.Pigments R₀} {k : Type}
    (side : Bool) (stage : Fin 5) (ref : Fin 4 → ℤ) :
    FramedDiagram P k ReferenceWord.Placed.boundary :=
  framedStill (R.patch.depths 0) side stage ref

/-- Canonical blackboard transport between any two physical depth-ordered MM10 reference cuts
`(p, i)` and `(q', j)` (F l.596–601, 1272–1276). -/
def depthBlackboardTransport {R₀ : Type} [CommRing R₀] {P : Gl2.Pigments R₀} {k : Type}
    (p q' : Bool) (i j : Fin 5) (ref : Fin 4 → ℤ) :
    BlackboardTransport (R.depthFramedStill (P := P) (k := k) p i ref)
      (R.depthFramedStill (P := P) (k := k) q' j ref) :=
  Depth.transport R.patch.injective_depths p q' i j ref

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Every physical depth-ordered MM10 still has strictly ordered over/under depths, zero
self-writhe on every sheet, and crossing signs matching the oriented tangent determinant
throughout the chamber (F l.596–601, 1272–1276). -/
theorem depthFramedStill_properties {R₀ : Type} [CommRing R₀] {P : Gl2.Pigments R₀} {k : Type}
    (side : Bool) (stage : Fin 5) (ref : Fin 4 → ℤ) :
    (∀ x : Fin (R.depthFramedStill (P := P) (k := k) side stage ref).diagram.crossings,
      R.patch.depths 0
        ((R.depthFramedStill (P := P) (k := k) side stage ref).decoration.underComponent x) <
      R.patch.depths 0
        ((R.depthFramedStill (P := P) (k := k) side stage ref).decoration.overComponent x)) ∧
    (∀ i : Fin 4,
      (R.depthFramedStill (P := P) (k := k) side stage ref).decoration.selfWrithe i = 0) ∧
    (∀ (a : Fin 6) (s t x y : ℝ),
      positive (R.patch.depths 0) a = true ↔
        0 < planarDet
          (deriv (fun z => (heightSlopeSheet R.modelChart.m R.modelChart.r s
            (overUnder (R.patch.depths 0) a).1 (z, t)).1.1) y)
          (deriv (fun z => (heightSlopeSheet R.modelChart.m R.modelChart.r s
            (overUnder (R.patch.depths 0) a).2 (z, t)).1.1) x)) :=
  ⟨fun x => framedStill_over R.patch.injective_depths side stage ref x,
    fun i => framedStill_writhe R.patch.injective_depths side stage ref i,
    fun a s t x y => positive_iff (R.patch.depths 0) a R.modelChart.chamber.1
      R.modelChart.r s t x y⟩

end ExceptionalQuadrupleRealization

/-- **Smooth quadratic chamber & reference-word boundary transitions (F l.596–601, 692–700;
Bar-Natan Fig. 12):**
for any nonzero `s` with `|s| < 1 / 36` and deformation parameter `u ∈ [0, 1]`:
1. there is a smooth ambient transition straightening all four quadratic chamber sheets and
   their full ordered normal equations on `boundarySource s`, with strictly monotone physical
   height and jointly smooth unique preimage cuts `quadraticCut`;
2. there is a smooth expanded ambient transition whose target contains all ten scaled reference-
   word stills (`positive : Bool`, `stage : Fin 5`). -/
theorem exists_quadratic_chamber_and_referenceWord_transitions
    {s : ℝ} (hs : s ≠ 0) (hsmall : |s| < 1 / 36) (u : I) :
    let h := (1 - (u : ℝ)) * s
    (∃ e : OpenPartialHomeomorph Ambient Ambient,
      e.source = boundarySource s ∧ e.target = boundaryTarget h s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, (e p).1.2 = s * boundaryHeight h (p.1.2 / s) ∧ (e p).2 = p.2) ∧
      (∀ v ∈ Ioo (-2 : ℝ) 2, ∀ x i, e (quadraticSheet u s i (x, s * v)) =
        sheet 2 s i (x / boundaryFactor h v, s * boundaryHeight h v)) ∧
      ∀ p ∈ e.source, ∀ i,
        (sheetEquation 2 s (e p).1.2 i (e p).1.1, (e p).2 - (i.val : ℝ)) =
          quadraticBoundaryNormal u s i p) ∧
    (∃ e' : OpenPartialHomeomorph Ambient Ambient,
      (e' : Ambient → Ambient) = straightenBoundary h s ∧
      ContDiffOn ℝ ∞ e' e'.source ∧ ContDiffOn ℝ ∞ e'.symm e'.target ∧
      ∀ (positive : Bool) (stage : Fin 5) (p : Ambient),
        p.1.2 / s = gapHeight 2 1 (ReferenceWord.time positive) stage /
          ReferenceWord.time positive → p ∈ e'.target) ∧
    StrictMonoOn (fun t : ℝ => s * boundaryHeight h (t / s))
      ((fun t : ℝ => t / s) ⁻¹' Icc (-2 : ℝ) 2) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => quadraticCut s p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) ∧
    (∀ w ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
      quadraticCut s u w / s ∈ Ioo (-2 : ℝ) 2 ∧
        s * boundaryHeight h (quadraticCut s u w / s) = s * w) := by
  have h16 : |s| < 1 / 16 := lt_trans hsmall (by norm_num)
  have hh16 : |(1 - (u : ℝ)) * s| < 1 / 16 := abs_boundaryParameter h16 u
  exact ⟨exists_quadraticBoundaryTransition hs h16 u,
    exists_referenceWordBoundaryTransition hs hsmall u,
    strictMonoOn_physicalBoundaryHeight hh16 hs,
    contDiffOn_quadraticCut h16,
    fun w hw => quadraticCut_spec hs h16 u hw⟩

/-- **MM10 first-jet deformation persistence and `r = 0` chamber-wall obstruction (F l.599–601):**
1. Two smooth incidence equations sharing value `0` and first derivative at `0` with invertible
   transverse derivative have implicit graphs sharing the same first jet at `0`.
2. Strictly ordered track slopes over a compact deformation interval `u ∈ [0, 1]` persist on
   a common punctured time window and reverse across `s = 0`.
3. On the chamber boundary wall `r = 0`, the third triple event (`i = 2`) never occurs at any
   nonzero outer time `s ≠ 0`, confirming why `0 < r` is essential beyond quadruple rank. -/
theorem quadruple_deformation_firstJet_and_wall_obstruction
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {actual model : P × E → F}
    (ha : ContDiffAt ℝ ∞ actual 0) (hm : ContDiffAt ℝ ∞ model 0)
    (ha₀ : actual 0 = 0) (hm₀ : model 0 = 0)
    (hjet : fderiv ℝ actual 0 = fderiv ℝ model 0)
    (hinv : (fderiv ℝ model 0 ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ u ∈ I, f (u, 0) = g (u, 0))
    (hslope : ∀ u ∈ I, deriv (fun s => f (u, s)) 0 < deriv (fun s => g (u, s)) 0) :
    (∃ a b : P → E, a 0 = 0 ∧ b 0 = 0 ∧ ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ z : P × E in 𝓝 0, actual z = 0 ↔ a z.1 = z.2) ∧
      (∀ᶠ z : P × E in 𝓝 0, model z = 0 ↔ b z.1 = z.2) ∧
      fderiv ℝ a 0 = fderiv ℝ b 0) ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ I,
      (0 < s → f (u, s) < g (u, s)) ∧ (s < 0 → g (u, s) < f (u, s))) ∧
    (∀ m s t : ℝ, s ≠ 0 → ∀ p : Plane,
      ¬∀ j : Fin 4, j ≠ 2 → heightSlopeEquation m 0 s t j p = 0) :=
  ⟨exists_implicitGraphs_sameJet ha hm ha₀ hm₀ hjet hinv,
    eventually_orderedTracks hf hg hzero hslope,
    fun m s t hs p => heightSlope_zero_no_triple₂ m s t hs p⟩

end ExceptionalQuadrupleAssembly

/-! ### Section 4: Mixed-graph & protected-collar compatibility -/

section ProtectedCollarAndMixedGraph

/-- **Protected cylindrical collar rigidity and depth-reversal obstruction (F l.589–601):**
for every positive cylinder radius `r > 0`:
1. `FlagCylinder.cylinder r` is a framed surface with exact product patches for both the
   identity and the two orientation-preserving half-turns `FlagCylinder.halfTurn c`;
2. any single protected product tube through `0` forces the height axis to lie on the cylinder
   axis, ruling out any `ReadingRotation` reversing height through protected product tubes;
3. any `ReadingRotation` reversing depth develops an entire vertical generator along which the
   rotated depth vector lies in the kernel of both normal differentials. -/
theorem protected_cylinder_collar_rigidity {r : ℝ} (hr : 0 < r) :
    IsFramedSurface (FlagCylinder.cylinder r) ∅ ∧
    (FlagCylinder.patch r).Agrees id (FlagCylinder.cylinder r) ∧
    (∀ c : Bool,
      (LinearEquiv.det (FlagCylinder.halfTurn c).toLinearEquiv : ℝ) = 1 ∧
      (FlagCylinder.reversedPatch r).Agrees (FlagCylinder.halfTurn c)
        (FlagCylinder.cylinder r)) ∧
    (∀ R : ReadingRotation, R.frame 1 FlagCylinder.heightAxis = -FlagCylinder.heightAxis →
      ¬∀ s ∈ Icc (0 : ℝ) 1, ∃ P : BallProductPatch,
        (0 : E4) ∈ P.tube ∧ P.Agrees (R.frame s) (FlagCylinder.cylinder r)) ∧
    (∀ R : ReadingRotation,
      R.frame 1 (EuclideanSpace.single 3 1) = -EuclideanSpace.single 3 1 →
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ A B : ℝ, A ^ 2 + B ^ 2 = 1 ∧
        ∀ h : ℝ, let z := FlagCylinder.generator r A B h
          z ∈ (FlagCylinder.cylinder r).carrier ∧
          ∀ i : Fin 2, fderiv ℝ (fun x => (FlagCylinder.cylinder r).f x i) z
            (R.frame s (EuclideanSpace.single 3 1)) = 0) :=
  ⟨FlagCylinder.framed_cylinder hr,
    FlagCylinder.patch_agrees r,
    fun c => ⟨FlagCylinder.halfTurn_det c, FlagCylinder.reversedPatch_agrees r c⟩,
    fun R hend => FlagCylinder.no_product_path_to_reversed_height r R hend,
    fun R hend => FlagCylinder.exists_edge_on_normal_kernel r R hend⟩

/-- **Implicit-graph jet stability and fifth-order divided-difference response
(F l.599–601; S8 §§3, 5.1):**
1. Equal `n`-jets of regular implicit equations with injective transverse differential yield
   equal `n`-jets of their implicit graphs, while agreeing through order `n - 1` determines the
   highest-order graph jet difference linearly from the equation `n`-jet difference.
2. Adding a fifth-order normal monomial `z.2 ^ 5 • v` perturbs the divided difference by
   `(5 m^4 + 10 m^2 u^2 + u^4) • v`, giving `u^4 • v` at `m = 0` and `5 m^4 • v` on `u = 0`. -/
theorem implicitGraph_jet_stability_and_fifth_order_response
    {B W P : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} (hn : 0 < n) {G₀ G₁ : B × ℝ → W} {q₀ q₁ : ℝ → B}
    (hG₀ : ContDiffAt ℝ ∞ G₀ (q₀ 0, 0)) (hG₁ : ContDiffAt ℝ ∞ G₁ (q₀ 0, 0))
    (hq₀ : ContDiffAt ℝ ∞ q₀ 0) (hq₁ : ContDiffAt ℝ ∞ q₁ 0)
    (hzero₀ : (fun u => G₀ (q₀ u, u)) =ᶠ[𝓝 0] 0)
    (hzero₁ : (fun u => G₁ (q₁ u, u)) =ᶠ[𝓝 0] 0)
    (he : q₁ 0 = q₀ 0) (hout : SameJetAt ℝ (n - 1) (q₀ 0, 0) G₁ G₀)
    (hD : Injective (fderiv ℝ (fun b => G₀ (b, 0)) (q₀ 0)))
    {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f) (v : W) (p : P) (m u : ℝ) :
    SameJetAt ℝ (n - 1) 0 q₁ q₀ ∧
    (fderiv ℝ (fun b => G₀ (b, 0)) (q₀ 0)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n q₁ 0 - iteratedFDeriv ℝ n q₀ 0) =
      -ContinuousMultilinearMap.compContinuousLinearMap
        (iteratedFDeriv ℝ n G₁ (q₀ 0, 0) - iteratedFDeriv ℝ n G₀ (q₀ 0, 0))
        (fun _ => fderiv ℝ (fun t => (q₁ t, t)) 0) ∧
    ProjectionDividedDifference.dividedDifference (fun z : P × ℝ => f z + z.2 ^ 5 • v)
        ((p, m), u) =
      ProjectionDividedDifference.dividedDifference f ((p, m), u) +
        (5 * m ^ 4 + 10 * m ^ 2 * u ^ 2 + u ^ 4) • v ∧
    ProjectionDividedDifference.dividedDifference (fun z : P × ℝ => f z + z.2 ^ 5 • v)
        ((p, 0), u) =
      ProjectionDividedDifference.dividedDifference f ((p, 0), u) + u ^ 4 • v ∧
    ProjectionDividedDifference.dividedDifference (fun z : P × ℝ => f z + z.2 ^ 5 • v)
        ((p, m), 0) =
      ProjectionDividedDifference.dividedDifference f ((p, m), 0) + (5 * m ^ 4) • v := by
  have hlow : SameJetAt ℝ (n - 1) 0 q₁ q₀ :=
    sameJetAt_implicitGraph hG₀ hG₁ hq₀ hq₁ hzero₀ hzero₁ he hout hD
  refine ⟨hlow,
    iteratedFDeriv_implicitGraph_sub hn hG₀ hG₁ hq₀ hq₁ hzero₀ hzero₁ hout hlow,
    ProjectionDividedDifference.dividedDifference_add_fifth hf v p m u, ?_, ?_⟩
  · simpa using ProjectionDividedDifference.dividedDifference_add_fifth hf v p 0 u
  · simpa using ProjectionDividedDifference.dividedDifference_add_fifth hf v p m 0

/-- **Separate-sheet boundary-jet prescription on a resolved branch partial diagonal
(F l.599–601, S8 l.158):**
with the paired branch projection fixed and regular outer time on the branch, an affine
separate-sheet perturbation prescribes both central vanishing and any desired first
differential of the boundary incidence map. -/
theorem exists_separateSheet_boundary_prescription
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (q : M) {γ : FlagSourcePlane → FlagProjectionSpace}
    (hγ : ContDiffAt ℝ ∞ γ 0) (ht : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0)
    (D : (ℝ × FlagSourcePlane) →L[ℝ] FlagProjectionSpace) :
    let inc (z : ℝ × FlagSourcePlane) := b.sheetIncidence q γ (z, 0)
    let C (z : ℝ × FlagSourcePlane) :=
      (b.reduced.time (z.1, 0), chartAt FlagSourcePlane q q + z.2)
    ∃ (v : FlagProjectionSpace) (a : (ℝ × FlagSourcePlane) →L[ℝ] FlagProjectionSpace),
      let η (z : ℝ × FlagSourcePlane) := inc z - (v + a (C z - C 0))
      η 0 = 0 ∧ fderiv ℝ η 0 = D :=
  b.exists_affine_boundaryIncidence q hγ ht D

/-- **Protected-collar relative mixed-graph genericity (F l.599–601):**
given a smooth mixed graph `(H, D)` over a compact core `K` whose track lies inside an open
active region `O ⊆ (0, 1) × univ` disjoint from a protected region `Z` (such as a protected
collar or boundary sheet), there exists a `C⁵`-small supported ambient isotopy `Φ` that:
1. fixes planar coordinates and depth everywhere,
2. fixes every boundary still `s ∉ (0, 1)` and every point of `Z` identically (`Φ s w = w`),
3. achieves full rank for `MixedGraph.fullEquation H'` and non-vanishing double-height
   curvature `iteratedDeriv 2` on all critical mixed jets in `K`. -/
theorem exists_protected_mixedGraph_genericity
    {H D : MixedGraph.SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H) (hD : ContDiff ℝ ∞ D)
    {K : Set MixedGraph.SheetParameters} (hK : IsCompact K)
    {O Z : Set (ℝ × FlagAmbientSpace)} (hO : IsOpen O)
    (hKO : MapsTo (MixedGraph.graphTrack H D) K O)
    (ht : O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (hdisj : Disjoint O Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ × FlagAmbientSpace → FlagAmbientSpace)
      (Φ : ℝ → FlagAmbientSpace
        ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯ FlagAmbientSpace),
      HasCompactSupport u ∧ tsupport u ⊆ O ∧
      (∀ k ≤ 5, ∀ w, ‖iteratedFDeriv ℝ k u w‖ < ε) ∧
      (∀ s w, Φ s w = w + u (s, w)) ∧
      (∀ s w, (Φ s w).1.1 = w.1.1 ∧ (Φ s w).1.2.1 = w.1.2.1 ∧ (Φ s w).2 = w.2) ∧
      (∀ s w, (s, w) ∈ Z → Φ s w = w) ∧
      (∀ s ∉ Ioo (0 : ℝ) 1, ∀ w, Φ s w = w) ∧
      ContDiff ℝ ∞ (fun w : ℝ × FlagAmbientSpace => Φ w.1 w.2) ∧
      let H' (z : MixedGraph.SheetParameters) :=
        (Φ z.1.1 (MixedGraph.graphTrack H D z).2).1.2.2
      ∀ p : MixedGraph.DoubleParameters, (p, 0) ∈ K → (MixedGraph.mixedJets H' p).1 = 0 →
        Surjective (fderiv ℝ (MixedGraph.fullEquation H') (p, 0, p.2, H' (p, 0))) ∧
        iteratedDeriv 2 (fun x => H' ((p.1, x), 0)) p.2 ≠ 0 := by
  obtain ⟨u, Φ, hcomp, hsupp, hsmall, hΦ, hcoords, hsm, hreg⟩ :=
    MixedGraph.exists_supported_mixedGraphMotion hH hD hK hO hKO ht hε
  have hzero_outside : ∀ z ∉ O, u z = 0 := fun z hz => by
    by_contra hnz
    exact hz (hsupp (subset_tsupport u hnz))
  refine ⟨u, Φ, hcomp, hsupp, hsmall, hΦ, hcoords,
    fun s w hsw => by rw [hΦ, hzero_outside (s, w) (Set.disjoint_right.mp hdisj hsw), add_zero],
    fun s hs w => by rw [hΦ, hzero_outside (s, w) (fun hmem => hs (ht hmem).1), add_zero],
    hsm, hreg⟩

/-- **Small Whitney cubic depth-shear regularization of inward double-height slope
(F l.596–601):**
at a centered fixed-time Whitney branch graph `f`, an arbitrarily small cubic ambient depth
shear preserves height, depth, and the central Whitney derivative while realizing a smooth
resolved double-curve parameterization `ψ` with nonzero inward height slope
`deriv (fun ξ => (ψ ξ).1) 0 ≠ 0`. -/
theorem exists_small_whitney_cubic_height_regularization
    (f : (ℝ × ℝ) → (ℝ × ℝ)) (hf : ContDiff ℝ ∞ f)
    (branch : fderiv ℝ f 0 (0, 1) = 0)
    (whitney : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0).IsInvertible)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (a : ℝ × ℝ) (ψ : ℝ → ℝ × ℝ),
      ‖a‖ < ε ∧
      (∀ y : ℝ × ℝ,
        ProjectionDividedDifference.cubicDepthShear a (((f y).1, (f y).2, y.1), y.2) =
          (((ProjectionDividedDifference.cubicLateral f a y).1,
            (ProjectionDividedDifference.cubicLateral f a y).2, y.1), y.2)) ∧
      ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      deriv (fun ξ => (ψ ξ).1) 0 ≠ 0 ∧
      ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 0, z.2 ≠ 0 →
        (ProjectionDividedDifference.cubicLateral f a (z.1.1, z.1.2 + z.2) =
          ProjectionDividedDifference.cubicLateral f a (z.1.1, z.1.2 - z.2) ↔
          ψ (z.2 ^ 2) = z.1) := by
  obtain ⟨a, ψ, hnorm, h0, hψ, hderiv, heqn⟩ :=
    ProjectionDividedDifference.exists_small_cubicLateral_regular_height f hf branch whitney pos
  exact ⟨a, ψ, hnorm, fun y => ProjectionDividedDifference.cubicDepthShear_apply_graph f a y,
    h0, hψ, hderiv, heqn⟩

/-- Unified package recording relative mixed-graph genericity preserving a protected region and
boundary stills together with Whitney cubic inward-height regularization and protected cylinder
rigidity (Paper F §2 l.589–601, GM.3). -/
structure ProtectedCollarCompatibility
    (H D : MixedGraph.SheetParameters → ℝ) (K : Set MixedGraph.SheetParameters)
    (O Z : Set (ℝ × FlagAmbientSpace)) (ε : ℝ) where
  /-- Supported ambient displacement vector field. -/
  displacement : ℝ × FlagAmbientSpace → FlagAmbientSpace
  /-- Smooth time-dependent ambient diffeomorphism realizing the height tilt. -/
  isotopy : ℝ → FlagAmbientSpace
    ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯ FlagAmbientSpace
  /-- Compact support of the displacement. -/
  compactSupport : HasCompactSupport displacement
  /-- Support contained inside the active window `O`. -/
  supportSubset : tsupport displacement ⊆ O
  /-- `C⁵`-smallness bound `< ε`. -/
  smallBound : ∀ k ≤ 5, ∀ w, ‖iteratedFDeriv ℝ k displacement w‖ < ε
  /-- Additive formula for the ambient isotopy. -/
  isotopyApply : ∀ s w, isotopy s w = w + displacement (s, w)
  /-- Preservation of planar coordinates and depth everywhere. -/
  preservesPlanarAndDepth : ∀ s w,
    (isotopy s w).1.1 = w.1.1 ∧ (isotopy s w).1.2.1 = w.1.2.1 ∧ (isotopy s w).2 = w.2
  /-- Pointwise fixation of the protected collar/sheet `Z`. -/
  fixesProtected : ∀ s w, (s, w) ∈ Z → isotopy s w = w
  /-- Pointwise fixation of all boundary stills outside `(0, 1)`. -/
  fixesBoundaryStills : ∀ s ∉ Ioo (0 : ℝ) 1, ∀ w, isotopy s w = w
  /-- Joint smoothness of the isotopy. -/
  smoothIsotopy : ContDiff ℝ ∞ (fun w : ℝ × FlagAmbientSpace => isotopy w.1 w.2)
  /-- Regularity of the full MM14/15 equation and non-null double curvature on `K`. -/
  regularMixedJets :
    let H' (z : MixedGraph.SheetParameters) :=
      (isotopy z.1.1 (MixedGraph.graphTrack H D z).2).1.2.2
    ∀ p : MixedGraph.DoubleParameters, (p, 0) ∈ K → (MixedGraph.mixedJets H' p).1 = 0 →
      Surjective (fderiv ℝ (MixedGraph.fullEquation H') (p, 0, p.2, H' (p, 0))) ∧
      iteratedDeriv 2 (fun x => H' ((p.1, x), 0)) p.2 ≠ 0

/-- Construct a `ProtectedCollarCompatibility` witness from smooth mixed-graph data over a
compact core disjoint from a protected region `Z` (F l.599–601). -/
theorem exists_protectedCollarCompatibility
    {H D : MixedGraph.SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H) (hD : ContDiff ℝ ∞ D)
    {K : Set MixedGraph.SheetParameters} (hK : IsCompact K)
    {O Z : Set (ℝ × FlagAmbientSpace)} (hO : IsOpen O)
    (hKO : MapsTo (MixedGraph.graphTrack H D) K O)
    (ht : O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (hdisj : Disjoint O Z)
    {ε : ℝ} (hε : 0 < ε) :
    Nonempty (ProtectedCollarCompatibility H D K O Z ε) := by
  obtain ⟨u, Φ, hcomp, hsupp, hsmall, hΦ, hcoords, hfixZ, hfixB, hsm, hreg⟩ :=
    exists_protected_mixedGraph_genericity hH hD hK hO hKO ht hdisj hε
  exact ⟨⟨u, Φ, hcomp, hsupp, hsmall, hΦ, hcoords, hfixZ, hfixB, hsm, hreg⟩⟩

end ProtectedCollarAndMixedGraph

end ExoticS4.Movie
