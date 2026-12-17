import ExoticS4.Paper.Manifold.PlanarHandlebodyFunction
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation
import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An explicit smooth thickening of the disk with finitely many holes

For X 1489–1496 the equation `expNegInvGlue (t²-1) - planar g z = 0`
rounds the horizontal faces while retaining the vertical circular walls.
Its regular sublevel is a compact oriented smooth three-manifold with boundary.
No identification with the specified C7 handle attachments or marked pants is
asserted here.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- A smooth equation retaining the central vertical annuli (X 1489–1496). -/
def equation (g : ℕ) (x : ℂ × ℝ) : ℝ := expNegInvGlue (x.2 ^ 2 - 1) - planar g x.1

/-- Smoothness of the explicit thickening equation (X 1489–1496). -/
theorem equation_smooth (g : ℕ) : ContDiff ℝ ∞ (equation g) :=
  (expNegInvGlue.contDiff.comp ((contDiff_snd.pow 2).sub contDiff_const)).sub
    ((planar_smooth g).comp contDiff_fst)

private theorem negPlanar_regular (g : ℕ) :
    IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun z ↦ -planar g z) 0 := by
  exact (isRegularValue_neg_iff (g := planar g) (c := 0)).mpr (by simpa using planar_regular g)

/-- The entire rounded boundary is regular, including the junctions with the
retained vertical walls (X 1489–1496). -/
theorem equation_regular (g : ℕ) : IsRegularValue 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ) (equation g) 0 := by
  rw [isRegularValue_iff]
  rintro ⟨z, t⟩ ht
  have hd := (equation_smooth g).contMDiff.mdifferentiableAt (x := (z, t)) (by simp : (∞ : ℕ∞ω) ≠ 0)
  by_cases h : t ^ 2 - 1 ≤ 0
  · have hz : planar g z = 0 := by
      simpa only [equation, expNegInvGlue.zero_of_nonpos h, zero_sub, neg_eq_zero] using ht
    have hr : IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ)
        (equation g ∘ fun u : ℂ ↦ (u, t)) z := by
      simpa only [Function.comp_def, equation, expNegInvGlue.zero_of_nonpos h, zero_sub]
        using (negPlanar_regular g).isRegularPoint (neg_eq_zero.mpr hz)
    exact hr.of_comp hd ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt
      (n := ∞) (by simp))
  · have hp : 0 < t ^ 2 - 1 := lt_of_not_ge h
    have hdg (v : ℝ) : HasDerivAt expNegInvGlue (v⁻¹ ^ 2 * expNegInvGlue v) v := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) v
    have hdt : HasDerivAt (equation g ∘ fun s : ℝ ↦ (z, s))
        (((t ^ 2 - 1)⁻¹ ^ 2 * expNegInvGlue (t ^ 2 - 1)) * (2 * t)) t := by
      simpa [equation, Function.comp_def] using
        (((hdg _).comp t (((hasDerivAt_id t).pow 2).sub_const 1)).sub_const (planar g z))
    have hr : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (equation g ∘ fun s : ℝ ↦ (z, s)) t :=
      isRegularPoint_iff.mpr ((hdt.isInvertible_mfderiv (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.ne')) (expNegInvGlue.pos_of_pos hp).ne')
        (mul_ne_zero (by norm_num) (by intro ht; subst t; norm_num at hp)))).surjective)
    exact hr.of_comp hd ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt
      (n := ∞) (by simp))

/-- The explicit smooth thickening (X 1489–1496). -/
def Solid (g : ℕ) : Set (ℂ × ℝ) := {x | equation g x ≤ 0}

/-- Every point of the sublevel lies above the compact planar region and has
height in `[-2,2]` (X 1489–1496). -/
theorem equation_nonpos_bounds {g : ℕ} {z : ℂ} {t : ℝ} (h : equation g (z, t) ≤ 0) :
    z ∈ Region g ∧ t ∈ Icc (-2 : ℝ) 2 := by
  have hp := (planar_nonneg g z).mp
    ((expNegInvGlue.nonneg _).trans (sub_nonpos.mp h))
  have hb : (1 : ℝ) / 2 < expNegInvGlue 3 := by
    norm_num [expNegInvGlue]
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 3)]
  have he : t ^ 2 - 1 < 3 := lt_of_not_ge fun hn ↦
    (not_lt_of_ge ((expNegInvGlue.monotone hn).trans (sub_nonpos.mp h)))
      ((planar_lt_half hp).trans hb)
  exact ⟨hp, ⟨by nlinarith [sq_nonneg (t + 2)], by nlinarith [sq_nonneg (t - 2)]⟩⟩

private theorem dim : Module.finrank ℝ (ℂ × ℝ) = 2 + 1 := by
  simp [Module.finrank_prod]

instance (g : ℕ) : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Solid g) :=
  scalarRegularSublevelChartedSpace ((equation_smooth g).contMDiff.of_le (by simp))
    (equation_regular g) dim

instance (g : ℕ) : IsManifold (𝓡∂ (2 + 1)) ∞ (Solid g) :=
  isManifold_scalarRegularSublevel (equation_regular g) dim (by simp)
    (equation_smooth g).contMDiff

instance (g : ℕ) : CompactSpace (Solid g) :=
  (isCompact_iff_compactSpace (s := Solid g)).mp
    (((isCompact_region g).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
      (isClosed_le (equation_smooth g).continuous continuous_const)
      (fun _ hx ↦ equation_nonpos_bounds hx))

/-- The intrinsic boundary consists exactly of the zeros of the defining
equation (X 1489–1496). -/
theorem mem_boundary_iff (g : ℕ) (x : Solid g) :
    x ∈ (𝓡∂ (2 + 1)).boundary (Solid g) ↔ equation g x.val = 0 := by
  exact Iff.of_eq (congrArg (fun s : Set (Solid g) ↦ x ∈ s)
    (boundary_scalarRegularSublevel (equation_regular g) dim (by simp)
      (equation_smooth g).contMDiff))

/-- The actual smooth boundary is the regular zero set (X 1489–1496). -/
def boundaryHomeomorph (g : ℕ) :
    (𝓡∂ (2 + 1)).boundary (Solid g) ≃ₜ {x : ℂ × ℝ // equation g x = 0} :=
  scalarRegularSublevelBoundaryHomeomorph ((equation_smooth g).contMDiff.of_le (by simp))
    (equation_regular g) dim

/-- The thickening has the orientation induced from standard real three-space
(X 1489–1496). -/
def solidOrientation (g : ℕ) : TauCeti.Manifold.Orientation (𝓡∂ (2 + 1)) (Solid g) (Fin 3) :=
  (TauCeti.Manifold.Orientation.model
    (((Complex.basisOneI.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv).orientation) (by simp [Module.finrank_prod])).scalarRegularSublevel
        ((equation_smooth g).contMDiff.of_le (by simp)) (equation_regular g) dim

/-- The boundary has its outward-normal-first orientation (X 1489–1496). -/
def boundaryOrientation (g : ℕ) :
    TauCeti.Manifold.Orientation (𝓡 2) ((𝓡∂ (2 + 1)).boundary (Solid g)) (Fin 2) :=
  TauCeti.boundaryOrientation (solidOrientation g)

/-- Smooth identification of the manifold boundary with the regular level,
using the atlases induced by this very equation (X 1489–1496). This is not the
outstanding diffeomorphism from the C7 pants surface. -/
def boundaryDiffeomorph (g : ℕ) :
    letI := regularLevelChartedSpace
      (fun _ _ ↦ (equation_smooth g).contMDiff.of_le (by simp) |>.contMDiffAt)
      (equation_regular g) (finrank_sub_finrank_real_eq dim)
    (𝓡∂ (2 + 1)).boundary (Solid g) ≃ₘ⟮𝓡 2, 𝓘(ℝ, Fin 2 → ℝ)⟯
      {x : ℂ × ℝ // equation g x = 0} :=
  scalarRegularSublevelBoundaryDiffeomorph ((equation_smooth g).contMDiff.of_le (by simp))
    (equation_regular g) dim ∞

end ExoticS4.KnotBar.PlanarHandlebody
