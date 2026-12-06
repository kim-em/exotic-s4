module

public import ExoticS4.Lib.Movie.DistantProjectionSites
public import ExoticS4.Lib.Movie.FlagQuadrupleAxis

/-!
# Common-height projection tests with frozen crossings

F l.587–601. Each projected site can contain one frozen height-regular sheet
or two frozen sheets crossing transversally in the still. A separate horizontal
translation at each site adjusts a normal-row lift without changing any height,
including the heights tied between different sites.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {k d : ℕ}

/-- The frozen slots in one site lie on a single regular-height sheet or on
a transverse still pair. A site without frozen slots is allowed (F l.587–601). -/
def OrdinaryFrozenSite (A : FlagFamily M) (s : ℝ) (x : Fin k → M) (F : Set (Fin k)) : Prop :=
  F = ∅ ∨ (∃ i, F ⊆ {i} ∧ ¬ A.IsHeightCritical s (x i)) ∨
    ∃ pair : Fin 2 → Fin k, F ⊆ range pair ∧ A.IsTransverseStillPair s (x ∘ pair)

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem projected_derivative_eq (A : FlagFamily M) (s : ℝ) (p : M) :
    A.projectedSheetDerivative s p = mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p :=
  fderiv_comp_chartAt_symm (g := A.projection s) (z := p)

private theorem OrdinaryFrozenSite.horizontal_shift {A : FlagFamily M} {s : ℝ}
    {x : Fin k → M} {F : Set (Fin k)} (site : OrdinaryFrozenSite A s x F)
    (w : Fin k → FlagProjectionSpace) :
    ∃ t : FlagProjectionSpace, t.2.2 = 0 ∧
      ∀ i ∈ F, w i + t ∈ (mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) (x i)).range :=
  let D i := mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) (x i)
  site.elim (fun empty => ⟨0, rfl, fun _ hi => (empty ▸ hi : _ ∈ (∅ : Set (Fin k))).elim⟩)
    (fun rest => rest.elim (fun ⟨j, alone, reg⟩ =>
      have hP : MDifferentiableAt 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
          (A.projection s) (x j) :=
        (contDiff_fst.contMDiff.contMDiffAt.comp _ (A.smooth.contMDiffAt.comp _
          (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
      let L := (flagCoordinate 2).comp (D j)
      have dh : mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.height s) (x j) = L :=
        ((flagCoordinate 2).hasMFDerivAt.comp (x j) hP.hasMFDerivAt).mfderiv
      have nonzero : L.toLinearMap ≠ 0 := fun hz =>
        reg (dh.trans (ContinuousLinearMap.coe_injective hz))
      let ⟨v, hv⟩ := LinearMap.surjective nonzero (w j).2.2
      ⟨D j v - w j, sub_eq_zero.mpr hv, fun i hi =>
        have eq : i = j := alone hi
        eq ▸ ⟨v, by abel⟩⟩)
    (fun ⟨pair, cover, cross⟩ =>
      let ⟨v, hits⟩ := cross.surjective_tangents
        (fun _ => w (pair 1) - w (pair 0), (w (pair 0)).2.2)
      have val (l : Fin 2) : D (pair l) (v l) =
          A.projectedSheetDerivative s (x (pair l)) (v l) :=
        DFunLike.congr_fun (projected_derivative_eq A s (x (pair l))).symm (v l)
      have delta : D (pair 1) (v 1) - D (pair 0) (v 0) = w (pair 1) - w (pair 0) := by
        rw [val 0, val 1]
        exact congrFun (congrArg Prod.fst hits) (0 : Fin 1)
      have height : (D (pair 0) (v 0)).2.2 = (w (pair 0)).2.2 := by
        rw [val 0]
        exact congrArg (fun z : (Fin 1 → FlagProjectionSpace) × ℝ => z.2) hits
      ⟨D (pair 0) (v 0) - w (pair 0), sub_eq_zero.mpr height, fun i hi =>
        let ⟨l, hl⟩ := cover hi
        hl ▸ (show w (pair l) + _ ∈ (D (pair l)).range from by
          fin_cases l
          · refine ⟨v 0, ?_⟩
            change D (pair 0) (v 0) = w (pair 0) + (D (pair 0) (v 0) - w (pair 0))
            abel
          · refine ⟨v 1, ?_⟩
            change D (pair 1) (v 1) = w (pair 1) + (D (pair 0) (v 0) - w (pair 0))
            rw [eq_add_of_sub_eq delta]
            abel)⟩))

/-- F l.599–601. At every site one may keep two transverse frozen strands
while testing the same coordinate partition and distant height ties on the
chosen embedded family. Square systems isolate their actual configurations,
and excess rows rule them out. -/
theorem RegularProjectionTiesWithTangents.of_ordinary_frozen_sites {A : FlagFamily M}
    {active : ℝ → M → Prop}
    (regular : RegularProjectionTiesWithTangents A.projection A.core active d)
    (hk : 0 < k) (budget : k ≤ d + 1) (g : ProjectionAnchors k) (hg : ∀ c i, g c (g c i) = g c i)
    {s : ℝ} {x : Fin k → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    {S : Type*} (site : Fin k → S) (localRows : ∀ c i, c ≠ 2 → site (g c i) = site i)
    {reference : FlagFamily M}
    (ordinary : ∀ a, OrdinaryFrozenSite reference s x {i | site i = a ∧ ¬ active s (x i)})
    (same : ∀ i, ¬ active s (x i) →
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) (x i) =
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (reference.projection s) (x i)) :
    ProjectionFiberRegular (fun q : ℝ × (Fin k → M) =>
      projectionRows g (fun i => A.projection q.1 (q.2 i))) Prod.fst (s, x) (1 + 2 * k) :=
  regular k hk budget g s x inj core fun y =>
    let ⟨w, hw, _⟩ := g.exists_row_lift hg y
    let shift a := ((ordinary a).horizontal_shift w).choose
    have spec a := ((ordinary a).horizontal_shift w).choose_spec
    let t (i : Fin k) := shift (site i)
    have zero : projectionRows g t = 0 := (g.rows_eq_zero_iff t).mpr fun c i =>
      if h : c = 2 then h ▸ (show (shift (site i)).2.2 = (shift (site (g 2 i))).2.2 from
        (spec _).1.trans (spec _).1.symm)
      else congrArg (fun a => flagCoordinate c (shift a)) (localRows c i h).symm
    ⟨w + t, ((projectionRows g).map_add w t).trans (by rw [hw, zero, add_zero]),
      fun i hi => (same i hi).symm ▸ (spec (site i)).2 i ⟨rfl, hi⟩⟩

/-- F l.599–601. Two simultaneous disjoint quadruples are excluded even
when each contains two frozen sheets crossing transversally in the still. -/
theorem RegularProjectionTiesWithTangents.no_two_quadruples {A : FlagFamily M}
    {active : ℝ → M → Prop} (h : RegularProjectionTiesWithTangents A.projection A.core active d)
    (budget : 8 ≤ d + 1) {s : ℝ} {x : Fin 8 → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (ordinary : ∀ j : Bool, OrdinaryFrozenSite A s x {i | decide (i < 4) = j ∧ ¬ active s (x i)})
    (incident : ∀ i, A.projection s (x i) = A.projection s (x (if i < 4 then 0 else 4))) :
    False := by
  have reg := h.of_ordinary_frozen_sites (by decide) budget .twoQuadruples (by decide)
    inj core (fun i => decide (i < 4)) (by decide) ordinary (fun _ _ => rfl)
  have zero := (ProjectionAnchors.rows_eq_zero_iff .twoQuadruples _).mpr
    (fun j i => congrArg (flagCoordinate j) (incident i))
  have bound := (reg zero).1
  rw [Module.finrank_fintype_fun_eq_card] at bound
  exact (by decide : ¬ Fintype.card ProjectionAnchors.twoQuadruples.Row ≤ 1 + 2 * 8) bound

/-- Two ordinary triple sites have locally isolated equal-height configurations,
including two frozen sheets at each site (F l.599–601). -/
theorem RegularProjectionTiesWithTangents.isolated_triple_exchange {A : FlagFamily M}
    {active : ℝ → M → Prop} (h : RegularProjectionTiesWithTangents A.projection A.core active d)
    (budget : 6 ≤ d + 1) {s : ℝ} {x : Fin 6 → M} (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (ordinary : ∀ j : Bool, OrdinaryFrozenSite A s x {i | decide (i < 3) = j ∧ ¬ active s (x i)}) :
    let eqn (q : ℝ × (Fin 6 → M)) :=
      projectionRows .tiedTriples (fun i => A.projection q.1 (q.2 i))
    eqn (s, x) = 0 → ∀ᶠ q in 𝓝 (s, x), eqn q = 0 → q = (s, x) := fun zero =>
  ((h.of_ordinary_frozen_sites (by decide) budget .tiedTriples (by decide) inj core
    (fun i => decide (i < 3)) (by decide) ordinary (fun _ _ => rfl) zero).2
    (by rw [Module.finrank_fintype_fun_eq_card]; decide)).1

end ExoticS4.Movie
