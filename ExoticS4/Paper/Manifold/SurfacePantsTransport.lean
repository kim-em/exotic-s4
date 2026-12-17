import ExoticS4.Paper.Manifold.SurfacePantsComplement

/-! # Transfer of all pants coordinates along a surface diffeomorphism

For X 1490–1496 and 1512–1522 this transports the whole annulus and pants
system, including both side labels and every parametrized leg equation.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar

variable {E E' U U' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace U']
  {I : ModelWithCorners ℝ E U} {J : ModelWithCorners ℝ E' U'}
  [TopologicalSpace M] [ChartedSpace U M]
  [TopologicalSpace N] [ChartedSpace U' N]
  {g : ℕ} {legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)}
  {cuff : Fin (3 * g - 3) → C(Circle, M)}

/-- Transfer all annuli and complementary pants with their original
parameters and incidence (X 1490–1496, 1512–1522). -/
def SurfacePantsComplement.transfer (D : SurfacePantsComplement I M legs cuff)
    (f : M ≃ₘ⟮I, J⟯ N) :
    SurfacePantsComplement J N legs
      (fun e => f.toHomeomorph.toContinuousMap.comp (cuff e)) where
  cuffCollar e := (D.cuffCollar e).transHomeomorph f.toHomeomorph
  collar_source := D.collar_source
  collar_zero e u := congrArg f (D.collar_zero e u)
  collar_smooth e := f.contMDiff.comp_contMDiffOn (D.collar_smooth e)
  collar_symm_smooth e := (D.collar_symm_smooth e).comp
    f.symm.contMDiff.contMDiffOn (fun _ hx => hx)
  collars_disjoint := fun _ _ h => (D.collars_disjoint h).preimage f.symm
  chart P := ((D.chart P).symm.transHomeomorph f.toHomeomorph).symm
  chart_target := D.chart_target
  chart_smooth P := (D.chart_smooth P).comp
    f.symm.contMDiff.contMDiffOn (fun _ hx => hx)
  chart_symm_smooth P := f.contMDiff.comp_contMDiffOn (D.chart_symm_smooth P)
  charts_disjoint := fun _ _ h => (D.charts_disjoint h).preimage f.symm
  complement_eq := by
    simpa only [Set.preimage_iUnion, Set.preimage_compl,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.symm_target, Set.range_comp, ContinuousMap.coe_comp,
      Homeomorph.coe_toContinuousMap,
      Homeomorph.preimage_symm] using congrArg (Set.preimage f.toHomeomorph.symm) D.complement_eq
  side := D.side
  reversed := D.reversed
  leg_collar P r t := congrArg f (D.leg_collar P r t)
  both_sides := D.both_sides

end ExoticS4.KnotBar
