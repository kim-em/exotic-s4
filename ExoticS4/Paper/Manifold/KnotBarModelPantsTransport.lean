import ExoticS4.Paper.Manifold.KnotBarModelPants
import ExoticS4.Paper.Manifold.KnotBarPantsRealization

/-! # Transfer of the C7 model surface coordinates

A supplied diffeomorphism from the smooth model surface to an actual splitting
surface carries all annular coordinates and complementary pants, including
all leg parametrizations, to that surface (X 1489–1496, 1512–1522). This
module proves that transfer; it asserts no existence of the diffeomorphism.
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.Pants

variable {H : CollaredGenusTwoEnd} {n : ℕ}
  (S : BarHeegaardSurface H (genus n))
  (f : ModelSurface n ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S.carrier)

/-- The parametrized model cuffs on the supplied actual surface
(X 1490–1496). -/
noncomputable def transportedCuff (r : Fin (3 * genus n - 3)) : C(Circle, S.carrier) :=
  ⟨fun u => f (ModelPants.markedCuff (indexedCuffSideEquiv n) r u),
    f.contMDiff.continuous.comp
      (ModelPants.markedCuff (indexedCuffSideEquiv n) r).continuous⟩

private noncomputable def transportedCollar (r : Fin (3 * genus n - 3)) :
    OpenPartialHomeomorph (Circle × ℝ) S.carrier :=
  (ModelPants.markedCuffCollar (indexedCuffSideEquiv n) r).trans
    f.toHomeomorph.toOpenPartialHomeomorph

private noncomputable def transportedChart (P : Fin (2 * genus n - 2)) :
    OpenPartialHomeomorph S.carrier ℂ :=
  f.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (ModelPants.markedPantsChart (indexedCuffSideEquiv n) P)

private theorem transportedCollar_source (r : Fin (3 * genus n - 3)) :
    (transportedCollar S f r).source = univ := by
  simp [transportedCollar, ModelPants.markedCuffCollar]

private theorem transportedCollar_target (r : Fin (3 * genus n - 3)) :
    (transportedCollar S f r).target =
      f.symm ⁻¹' (ModelPants.markedCuffCollar (indexedCuffSideEquiv n) r).target := by
  simp [transportedCollar]

private theorem transportedChart_source (P : Fin (2 * genus n - 2)) :
    (transportedChart S f P).source =
      f.symm ⁻¹' (ModelPants.markedPantsChart (indexedCuffSideEquiv n) P).source := by
  simp [transportedChart]

private theorem transportedChart_target (P : Fin (2 * genus n - 2)) :
    (transportedChart S f P).target = PantsShear.pants := by
  simp [transportedChart, ModelPants.markedPantsChart_target]

/-- Disjoint smooth annuli and complementary pants on the supplied surface,
with the exact C7 leg incidence and parameters (X 1490–1496, 1512–1522). -/
noncomputable def transportedComplement :
    BarPantsComplement S (indexedPants n) (transportedCuff S f) where
  cuffCollar := transportedCollar S f
  collar_source := transportedCollar_source S f
  collar_zero _ _ := rfl
  collar_smooth r := by
    apply f.contMDiff.comp_contMDiffOn
    exact (ModelPants.cuffInclusion_smooth (indexedCuffSideEquiv n) r).contMDiffOn
  collar_symm_smooth r := by
    apply (ModelPants.markedCuffCollar_symm_smooth (indexedCuffSideEquiv n) r).comp
      f.symm.contMDiff.contMDiffOn
    intro x hx
    exact (Set.ext_iff.mp (transportedCollar_target S f r) x).mp hx
  collars_disjoint := by
    intro r s hrs
    rw [transportedCollar_target, transportedCollar_target]
    exact (ModelPants.disjoint_cuffCollars (indexedCuffSideEquiv n) hrs).preimage f.symm
  chart := transportedChart S f
  chart_target := transportedChart_target S f
  chart_smooth P := by
    apply (ModelPants.markedPantsChart_smooth (indexedCuffSideEquiv n) P).comp
      f.symm.contMDiff.contMDiffOn
    intro x hx
    exact (Set.ext_iff.mp (transportedChart_source S f P) x).mp hx
  chart_symm_smooth P := by
    apply f.contMDiff.comp_contMDiffOn
    apply (ModelPants.markedPantsChart_symm_smooth (indexedCuffSideEquiv n) P).mono
    rw [transportedChart_target, ModelPants.markedPantsChart_target]
  charts_disjoint := by
    intro P Q hPQ
    rw [transportedChart_source, transportedChart_source]
    exact (ModelPants.disjoint_pantsCharts (indexedCuffSideEquiv n) hPQ).preimage f.symm
  complement_eq := by
    ext x
    have h := Set.ext_iff.mp (ModelPants.pantsCharts_complement (indexedCuffSideEquiv n))
      (f.symm x)
    simp only [mem_iUnion, mem_compl_iff, mem_range] at h ⊢
    have heq (r : Fin (3 * genus n - 3)) (u : Circle) :
        ModelPants.markedCuff (indexedCuffSideEquiv n) r u = f.symm x ↔
          transportedCuff S f r u = x := by
      constructor
      · intro hu
        change f _ = x
        rw [hu]
        exact f.apply_symm_apply x
      · intro hu
        exact f.injective (hu.trans (f.apply_symm_apply x).symm)
    simpa only [transportedChart_source, mem_preimage, heq] using h

  side P r := (indexedCuffSideEquiv n (P, r)).2
  reversed P r := (indexedCuffSideEquiv n (P, r)).2
  leg_collar P r t := by
    exact congrArg f (ModelPants.pantsChart_leg (indexedCuffSideEquiv n) P r t)
  both_sides r b := by
    obtain ⟨p, hp⟩ := (indexedCuffSideEquiv n).surjective (r, b)
    refine ⟨p, ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, ?_⟩
    intro q hq
    apply (indexedCuffSideEquiv n).injective
    exact (Prod.ext hq.1 hq.2).trans hp.symm

/-- Choose ambient basing paths after transferring the model coordinates
(X 1493–1496). These paths prescribe no cuff word. -/
noncomputable def transportedDecomposition : BarPantsDecomposition S (indexedPants n) := by
  let : LocallyPathConnectedSpace H.carrier :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ℝ) H.carrier
  let : PathConnectedSpace H.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  exact (transportedComplement S f).complete
    { cuff := transportedCuff S f
      tail := fun r => PathConnectedSpace.somePath H.basepoint
        (S.incl (transportedCuff S f r 1)) }

end ExoticS4.KnotBar.Pants
