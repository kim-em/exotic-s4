module

public import ExoticS4.Paper.Manifold.KnotBarPiece

/-! # Annuli and complementary pants on a smooth surface

The geometric data of X 1490–1496 depend on the surface and its cuff maps,
independently of its embedding into a bar. This permits transfer from the
intrinsic boundary of a smooth handlebody along its boundary diffeomorphism.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- Disjoint annuli, complementary smooth pants, and their parametrized legs
on a surface (X 1490–1496). The model is allowed to differ from `ℂ`, as on
the intrinsic boundary of the explicit smooth planar handlebody. -/
structure SurfacePantsComplement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Type*} [TopologicalSpace U] (I : ModelWithCorners ℝ E U)
    (M : Type*) [TopologicalSpace M] [ChartedSpace U M]
    {g : ℕ} (legs : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3))
    (cuff : Fin (3 * g - 3) → C(Circle, M)) where
  /-- Disjoint smooth annular neighborhoods of the cuffs. -/
  cuffCollar : Fin (3 * g - 3) → OpenPartialHomeomorph (Circle × ℝ) M
  collar_source : ∀ e, (cuffCollar e).source = univ
  collar_zero : ∀ e u, cuffCollar e (u, 0) = cuff e u
  collar_smooth : ∀ e, ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞
    (cuffCollar e) (cuffCollar e).source
  collar_symm_smooth : ∀ e, ContMDiffOn I ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (cuffCollar e).symm (cuffCollar e).target
  collars_disjoint : Pairwise fun e f ↦ Disjoint (cuffCollar e).target (cuffCollar f).target
  /-- The parametrizations of the complementary open pants. -/
  chart : Fin (2 * g - 2) → OpenPartialHomeomorph M ℂ
  chart_target : ∀ P, (chart P).target = PantsShear.pants
  chart_smooth : ∀ P, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (chart P) (chart P).source
  chart_symm_smooth : ∀ P, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (chart P).symm (chart P).target
  charts_disjoint : Pairwise fun P Q ↦ Disjoint (chart P).source (chart Q).source
  complement_eq : (⋃ P, (chart P).source) = (⋃ e, range (cuff e))ᶜ
  /-- The positive or negative side of the collar used by each leg. -/
  side : Fin (2 * g - 2) → Fin 3 → Bool
  /-- Whether the leg parameter runs opposite to the cuff parameter. -/
  reversed : Fin (2 * g - 2) → Fin 3 → Bool
  leg_collar : ∀ P r t, (chart P).symm (PantsShear.legLoop r t) =
    cuffCollar (legs P r)
      ((if reversed P r then Circle.expLoop.symm t else Circle.expLoop t),
        (if side P r then 1 else -1 : ℝ))
  both_sides : ∀ e b, ∃! p : Fin (2 * g - 2) × Fin 3, legs p.1 p.2 = e ∧ side p.1 p.2 = b

end ExoticS4.KnotBar
