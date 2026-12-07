module

public import ExoticS4.Lib.Movie.FlagSquaredSeparation
public import ExoticS4.Lib.Movie.FlagImplicitBranch
public import ExoticS4.Lib.Movie.FlagGeneric

/-!
# Inward height slope on the actual Whitney double

F l.596–601. In height and depth coordinates, a cubic lateral displacement
fixes the Whitney derivative at the center and varies the first derivative
of the resolved pair with respect to squared separation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionDividedDifference

open Function Filter Set TauCeti ContinuousLinearMap
open scoped ContDiff Topology Manifold

local notation "V" => (ℝ × ℝ)

/-- Add a lateral displacement cubic in the physical depth, preserving
height and depth in the lifted graph (F l.596–601). -/
def cubicLateral (f : V → V) (a : V) (y : V) : V := f y + y.2 ^ 3 • a

/-- The local perturbation is an ambient shear of the physical lift, fixing
its height and depth. Its inverse subtracts the same cubic (F l.596–601). -/
def cubicDepthShear (a : V) : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace),
    𝓘(ℝ, FlagAmbientSpace)⟯ FlagAmbientSpace where
  toFun w := ((w.1.1 + w.2 ^ 3 * a.1, w.1.2.1 + w.2 ^ 3 * a.2, w.1.2.2), w.2)
  invFun w := ((w.1.1 - w.2 ^ 3 * a.1, w.1.2.1 - w.2 ^ 3 * a.2, w.1.2.2), w.2)
  left_inv w := by simp
  right_inv w := by simp
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun w : FlagAmbientSpace =>
    ((w.1.1 + w.2 ^ 3 * a.1, w.1.2.1 + w.2 ^ 3 * a.2, w.1.2.2), w.2)) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun w : FlagAmbientSpace =>
    ((w.1.1 - w.2 ^ 3 * a.1, w.1.2.1 - w.2 ^ 3 * a.2, w.1.2.2), w.2)) by fun_prop).contMDiff

/-- Action of the physical shear on a height-depth graph (F l.596–601). -/
theorem cubicDepthShear_apply_graph (f : V → V) (a y : V) :
    cubicDepthShear a (((f y).1, (f y).2, y.1), y.2) =
      (((cubicLateral f a y).1, (cubicLateral f a y).2, y.1), y.2) := rfl

private theorem cubic_difference (f : V → V) (a : V) (y : V) (u : ℝ) :
    centeredDifference (cubicLateral f a) (y, u) = centeredDifference f (y, u) +
      (2 * u) • ((3 * y.2 ^ 2 + u ^ 2) • a) := by
  have eq : (y.2 + u) ^ 3 - (y.2 - u) ^ 3 = 2 * u * (3 * y.2 ^ 2 + u ^ 2) := by ring
  simp only [centeredDifference, cubicLateral, smul_smul, ← eq, sub_smul]
  abel

/-- For a centered fixed-time graph with invertible Whitney derivative, one
physical cubic coefficient prescribes both the height and midpoint slopes of
its actual double curve. The coefficient is linear in the change from the
original slope, so arbitrarily small height-slope changes are realized.
The free coordinate is the squared half-separation (F l.596–601). -/
theorem exists_cubicLateral_double_slope (f : V → V) (hf : ContDiff ℝ ∞ f)
    (branch : fderiv ℝ f 0 (0, 1) = 0)
    (whitney : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0).IsInvertible) :
    let L := fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0
    ∃ initial : V, ∀ slope : V, ∃ ψ : ℝ → V,
      ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧ HasDerivAt ψ slope 0 ∧
      ∀ᶠ z : V × ℝ in 𝓝 0, z.2 ≠ 0 →
        (cubicLateral f (L (initial - slope)) (z.1.1, z.1.2 + z.2) =
         cubicLateral f (L (initial - slope)) (z.1.1, z.1.2 - z.2) ↔ ψ (z.2 ^ 2) = z.1) := by
  let L := fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0
  obtain ⟨H, hH, agree⟩ := exists_smooth_squareSeparation_of_even_germ
    (p := (0 : V)) isOpen_univ (mem_univ _) (smooth_dividedDifference hf).contDiffOn
    (.of_forall fun z => dividedDifference_even hf z.1.1 z.1.2 z.2)
  have diagonal : (fun y : V => H (y, 0)) =ᶠ[𝓝 0] (fun y => fderiv ℝ f y (0, 1)) := by
    have near := (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt
      (x := (0 : V))
    filter_upwards [near.tendsto.eventually agree] with y hy
    exact (by simpa only [id_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        using hy :
      H (y, 0) = dividedDifference f (y, 0)).trans (dividedDifference_diagonal f _ _)
  have center : H 0 = 0 := diagonal.self_of_nhds.trans branch
  let K := fderiv ℝ H 0 (0, 1)
  obtain ⟨initial, hinit⟩ := whitney.surjective (-K)
  refine ⟨initial, fun slope => ?_⟩
  let a := L (initial - slope)
  let G (z : ℝ × V) := H (z.2, z.1) + (3 * z.2.2 ^ 2 + z.1) • a
  have smooth : ContDiff ℝ ∞ G := by dsimp only [G]; fun_prop
  have zero : G 0 = 0 := by simpa [G] using (show H ((0 : V), 0) = 0 from center)
  have dg := (smooth.differentiable (by simp)) (0 : ℝ × V)
  have rightH : HasFDerivAt (fun y : V => H (y, 0)) L 0 := by
    have h : DifferentiableAt ℝ (fun y : V => H (y, 0)) 0 :=
      (hH.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by simp)
    rw [← (show fderiv ℝ (fun y : V => H (y, 0)) 0 = L from diagonal.fderiv_eq)]
    exact h.hasFDerivAt
  have second := (snd ℝ ℝ ℝ).hasFDerivAt (x := (0 : V))
  have squareDerivative : HasFDerivAt (𝕜 := ℝ) (fun y : V => (3 * y.2 ^ 2) • a) 0 0 := by
    simpa [pow_two, smul_eq_mul] using (((second.mul second).const_smul (3 : ℝ)).smul_const a)
  have right : (fderiv ℝ G 0).comp (inr ℝ ℝ V) = L := by
    refine (fderiv_slice_right dg).symm.trans ?_
    simpa [G, Pi.add_def] using (rightH.add squareDerivative).fderiv
  have inv : ((fderiv ℝ G 0).comp (inr ℝ ℝ V)).IsInvertible := right.symm ▸ whitney
  let ψ := smooth.contDiffAt.implicitFunction (by simp) inv
  have at0 : ψ 0 = 0 := smooth.contDiffAt.implicitFunction_apply_self (by simp) inv
  have hψ : ContDiffAt ℝ ∞ ψ 0 := smooth.contDiffAt.contDiffAt_implicitFunction (by simp) inv
  have graph : ∀ᶠ z in 𝓝 (0 : ℝ × V), G z = 0 ↔ ψ z.1 = z.2 :=
    zero ▸ smooth.contDiffAt.eventually_apply_eq_iff_implicitFunction (by simp) inv
  have sol : (fun w => G (w, ψ w)) =ᶠ[𝓝 0] (fun _ => 0) :=
    zero ▸ smooth.contDiffAt.eventually_apply_implicitFunction (by simp) inv
  have dp := (hψ.differentiableAt (by simp)).hasDerivAt
  have raw : HasDerivAt (fun w => G (w, ψ w)) (fderiv ℝ G 0 (1, deriv ψ 0)) 0 :=
    dg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).prodMk dp)
    (show (0 : ℝ × V) = (id (0 : ℝ), ψ 0) by simp [at0, Prod.mk_zero_zero])
  have line : HasDerivAt (fun w : ℝ => H (0, w)) K 0 :=
    (hH.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : V)).prodMk (hasDerivAt_id (0 : ℝ)))
  have left : fderiv ℝ G 0 (1, 0) = K + a := by
    have h := dg.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : V)))
    apply h.unique
    simpa [G, Pi.add_def, Function.comp_def, Function.id_def] using
      (line.add ((hasDerivAt_id (0 : ℝ)).smul_const a))
  have eqD : fderiv ℝ G 0 (1, deriv ψ 0) = 0 :=
    raw.unique ((hasDerivAt_const 0 (0 : V)).congr_of_eventuallyEq sol)
  have rD : fderiv ℝ G 0 (0, deriv ψ 0) = L (deriv ψ 0) := DFunLike.congr_fun right _
  rw [show ((1, deriv ψ 0) : ℝ × V) = (1, 0) + (0, deriv ψ 0) by simp,
    map_add, left, rD] at eqD
  have dslope : deriv ψ 0 = slope := by
    apply whitney.injective
    change L (deriv ψ 0) = L slope
    change L initial = -K at hinit
    simp only [a, map_sub, hinit] at eqD
    exact sub_eq_zero.mp ((show L (deriv ψ 0) - L slope =
      K + (-K - L slope) + L (deriv ψ 0) by abel).trans eqD)
  refine ⟨ψ, at0, hψ, dslope ▸ dp, ?_⟩
  have toGraph : Tendsto (fun z : V × ℝ => (z.2 ^ 2, z.1)) (𝓝 0) (𝓝 0) := by
    simpa [Prod.mk_zero_zero] using ((continuous_snd.pow 2).prodMk continuous_fst).continuousAt
      (x := (0 : V × ℝ)) |>.tendsto
  filter_upwards [agree, toGraph.eventually graph] with z ha hg hu
  have eqn := cubic_difference f a z.1 z.2
  rw [centeredDifference_eq hf, ← ha, ← smul_add] at eqn
  change _ ↔ ψ (z.2 ^ 2) = z.1
  rw [← hg, ← sub_eq_zero]
  change centeredDifference (cubicLateral f a) z = 0 ↔ G (z.2 ^ 2, z.1) = 0
  rw [eqn]
  change (2 * z.2) • G (z.2 ^ 2, z.1) = 0 ↔ _
  exact ⟨fun h => (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hu),
    fun h => by rw [h, smul_zero]⟩

/-- An arbitrarily small cubic shear makes the fixed-time double height
regular in the inward coordinate at this Whitney source (F l.596–601). -/
theorem exists_small_cubicLateral_regular_height (f : V → V) (hf : ContDiff ℝ ∞ f)
    (branch : fderiv ℝ f 0 (0, 1) = 0)
    (whitney : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0).IsInvertible)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (a : V) (ψ : ℝ → V), ‖a‖ < ε ∧ ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      deriv (fun ξ => (ψ ξ).1) 0 ≠ 0 ∧ ∀ᶠ z : V × ℝ in 𝓝 0, z.2 ≠ 0 →
        (cubicLateral f a (z.1.1, z.1.2 + z.2) = cubicLateral f a (z.1.1, z.1.2 - z.2) ↔
          ψ (z.2 ^ 2) = z.1) := by
  let L := fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) 0
  obtain ⟨initial, solve⟩ := exists_cubicLateral_double_slope f hf branch whitney
  let slope (t : ℝ) := initial + (t, 0)
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ‖L (initial - slope t)‖ < ε := by
    have cont : Continuous (fun t => ‖L (initial - slope t)‖) :=
      (L.continuous.comp (continuous_const.sub
        (continuous_const.add (continuous_id.prodMk continuous_const)))).norm
    exact cont.continuousAt.eventually_lt continuousAt_const
      (by simpa [slope, Prod.mk_zero_zero] using pos)
  have dense : ∃ᶠ t in 𝓝 (0 : ℝ), t ≠ -initial.1 :=
    mem_closure_iff_frequently.mp (dense_compl_singleton (-initial.1) 0)
  obtain ⟨t, small, ne⟩ := (near.and_frequently dense).exists
  obtain ⟨ψ, h0, hψ, d, eqn⟩ := solve (slope t)
  refine ⟨_, ψ, small, h0, hψ, ?_, eqn⟩
  have dheight : HasDerivAt (fun w => (ψ w).1) (slope t).1 0 :=
    (fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  rw [dheight.deriv]
  change initial.1 + t ≠ 0
  intro h
  exact ne (by linarith)

end ExoticS4.Movie.ProjectionDividedDifference
