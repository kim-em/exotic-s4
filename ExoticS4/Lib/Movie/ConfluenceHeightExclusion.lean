module

public import ExoticS4.Lib.Movie.ProjectionTangencyReading
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local height separation at MM1–MM5

F l.587–601. Read the physical height on the signed branch boundary and on the
actual multiple-point strata. On the double surface the stationary points of
height on time fibers satisfy a Lagrange multiplier equation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set
open scoped ContDiff Manifold Topology

private theorem injOn_of_height_velocity {H : ℝ → ℝ}
    (hH : ContDiffAt ℝ ∞ H 0) (hv : deriv H 0 ≠ 0) :
    ∃ V ∈ 𝓝 (0 : ℝ), InjOn H V :=
  let h := (hH.hasStrictDerivAt_deriv (by simp)).eventually_left_inverse hv
  ⟨_, h, fun _ hx _ hy he => hx.symm.trans ((congrArg _ he).trans hy)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M}

/-- The two boundary points of an MM1/2 fold have different actual R1 heights
in one neighborhood, for either sign of the fold (F l.587–601). -/
theorem FlagBranchChart.injOn_boundary_height {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (h : b.reduced.IsBranchFold) :
    ∃ V ∈ 𝓝 (0 : ℝ), InjOn (fun t : ℝ => b.signed.height A 0 (t, 0)) V :=
  let H (t : ℝ) := b.reduced.height (t, 0)
  have hH : ContDiffAt ℝ ∞ H 0 :=
    b.reduced.smooth_height.comp (f := fun t : ℝ => (t, 0)) 0
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd : deriv H 0 = fderiv ℝ b.reduced.height 0 (1, 0) :=
    ((b.reduced.smooth_height.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t, 0)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0))).deriv
  have hv : deriv H 0 ≠ 0 := fun he => h.2.2 (by
    simp [ReducedBranchFlag.jacobian, h.1, hd.symm.trans he])
  have agree : (fun t : ℝ => b.signed.height A 0 (t, 0)) =ᶠ[𝓝 0] H :=
    ((continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt.eventually
      b.realizes).mono fun _ he => by simpa [H] using he.2
  let ⟨V, hV, hi⟩ := injOn_of_height_velocity hH hv
  ⟨_, inter_mem hV agree, fun _ hx _ hy he => hi hx.1 hy.1 (hx.2.symm.trans (he.trans hy.2))⟩

/-- On the actual triple track, the nonzero height velocity at an MM5 fold
separates all nearby R3 heights, on either side (F l.587–601). -/
theorem FlagStratumChart.injOn_triple_height [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 3} (d : FlagStratumChart (A.multiple 3) q ℝ)
    (hv : deriv (d.height A 0) 0 ≠ 0) :
    ∃ V ∈ 𝓝 (0 : ℝ), InjOn (d.height A 0) V :=
  injOn_of_height_velocity (d.contDiffAt_height 0) hv

/-- The bordered Hessian for the double confluence is the actual derivative
of height and the stationary equation. It is invertible if time is critical,
height is regular, and the time Hessian is non-null on the height tangent
(F l.599–601, MM3/4). -/
theorem confluence_bordered_rank {S H : FlagSourcePlane → ℝ}
    (hs : ContDiffAt ℝ ∞ S 0) (hh : ContDiffAt ℝ ∞ H 0)
    (hH : fderiv ℝ H 0 ≠ 0)
    (hn : ∀ v ≠ 0, fderiv ℝ H 0 v = 0 → flagHessian S 0 v ≠ 0) :
    let G (z : FlagSourcePlane × ℝ) :=
      (H z.1, fderiv ℝ S z.1 - z.2 • fderiv ℝ H z.1)
    (fderiv ℝ G 0).IsInvertible :=
  let E := FlagSourcePlane
  let L := fderiv ℝ H 0
  let B := fderiv ℝ (fderiv ℝ S) 0
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let r := ContinuousLinearMap.snd ℝ E ℝ
  let G (z : FlagSourcePlane × ℝ) := (H z.1, fderiv ℝ S z.1 - z.2 • fderiv ℝ H z.1)
  have hs' := hs.fderiv_right (m := ∞) (by simp)
  have hh' := hh.fderiv_right (m := ∞) (by simp)
  have dg : HasFDerivAt G ((L.comp p).prod (B.comp p - r.smulRight L)) 0 := by
    simpa [G, L, B, p, r] using
      (((hh.differentiableAt (by simp)).hasFDerivAt.comp (0 : E × ℝ) p.hasFDerivAt).prodMk
        (((hs'.differentiableAt (by simp)).hasFDerivAt.comp (0 : E × ℝ) p.hasFDerivAt).sub
          (r.hasFDerivAt.smul ((hh'.differentiableAt (by simp)).hasFDerivAt.comp
            (0 : E × ℝ) p.hasFDerivAt))))
  have dim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ (ℝ × (E →L[ℝ] ℝ)) := by
    simp [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, add_comm]
  (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq dim).2
    ((injective_iff_map_eq_zero _).2 fun z hz =>
      have zero : (L z.1, B z.1 - z.2 • L) = 0 :=
        (DFunLike.congr_fun dg.fderiv z).symm.trans hz
      have htan : L z.1 = 0 := congrArg Prod.fst zero
      have eqn : B z.1 = z.2 • L := sub_eq_zero.mp (congrArg Prod.snd zero)
      have null : flagHessian S 0 z.1 = 0 := by
        simpa [flagHessian, iteratedFDeriv_two_apply, B, htan] using
          DFunLike.congr_fun eqn z.1
      have vz := not_not.mp (fun hv => hn z.1 hv htan null)
      have mult : z.2 • L = 0 := eqn.symm.trans (vz ▸ B.map_zero)
      Prod.ext vz ((smul_eq_zero.mp mult).resolve_right hH))

private theorem stationary_normal {S H : FlagSourcePlane → ℝ} {z w : FlagSourcePlane}
    (hs : ContDiffAt ℝ 1 S z) (hh : ContDiffAt ℝ 1 H z) (hw : fderiv ℝ H z w ≠ 0)
    (he : IsLocalExtrOn H {x | S x = S z} z) :
    fderiv ℝ S z - (fderiv ℝ S z w / fderiv ℝ H z w) • fderiv ℝ H z = 0 :=
  let ⟨a, b, hab, eqn⟩ := he.exists_multipliers_of_hasStrictFDerivAt_1d
    (hs.hasStrictFDerivAt_fderiv one_ne_zero) (hh.hasStrictFDerivAt_fderiv one_ne_zero)
  have e (v) : a * fderiv ℝ S z v + b * fderiv ℝ H z v = 0 := DFunLike.congr_fun eqn v
  have ha : a ≠ 0 := fun haz => hab (Prod.ext haz ((mul_eq_zero.mp
    (show b * fderiv ℝ H z w = 0 by simpa [haz] using e w)).resolve_right hw))
  sub_eq_zero.mpr (ContinuousLinearMap.ext fun v =>
    show fderiv ℝ S z v = fderiv ℝ S z w / fderiv ℝ H z w * fderiv ℝ H z v from
      by
        field_simp [hw]
        exact (mul_left_cancel₀ ha) (by
          linear_combination (fderiv ℝ H z w) * e v - (fderiv ℝ H z v) * e w))

/-- On an actual MM3/4 double chart, physical height separates all nearby
fiberwise local extrema. Each extremum may be taken on its own time fiber.
The multiplier is recovered from the derivatives in the chart (F l.599–601). -/
theorem FlagStratumChart.injOn_double_extremum_height [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 2} (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane)
    (hS : fderiv ℝ d.time 0 = 0) (hH : fderiv ℝ (d.height A 0) 0 ≠ 0)
    (hn : ∀ v ≠ 0, fderiv ℝ (d.height A 0) 0 v = 0 → flagHessian d.time 0 v ≠ 0) :
    ∃ V ∈ 𝓝 (0 : FlagSourcePlane), InjOn (d.height A 0)
      {z ∈ V | IsLocalExtrOn (d.height A 0) {x | d.time x = d.time z} z} :=
  let S := d.time
  let H := d.height A 0
  have hs : ContDiffAt ℝ ∞ S 0 := d.smooth.fst
  have hh := d.contDiffAt_height 0
  let G (z : FlagSourcePlane × ℝ) := (H z.1, fderiv ℝ S z.1 - z.2 • fderiv ℝ H z.1)
  have hs' := hs.fderiv_right (m := ∞) (by simp)
  have hh' := hh.fderiv_right (m := ∞) (by simp)
  have lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : FlagSourcePlane → F}
      (hf : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ ∞ (fun z : FlagSourcePlane × ℝ => f z.1) 0 :=
    hf.comp (f := Prod.fst) (0 : FlagSourcePlane × ℝ) contDiffAt_fst
  have smooth : ContDiffAt ℝ ∞ G 0 :=
    (lift hh).prodMk ((lift hs').sub (contDiffAt_snd.smul (lift hh')))
  let ⟨U, hU, hGU⟩ := smooth.exists_mem_nhds_injOn (by simp)
    (confluence_bordered_rank hs hh hH hn)
  have ex : ∃ w, fderiv ℝ H 0 w ≠ 0 := by
    exact not_forall.mp (fun he => hH (ContinuousLinearMap.ext he))
  let ⟨w, hw⟩ := ex
  let m (z : FlagSourcePlane) := fderiv ℝ S z w / fderiv ℝ H z w
  have read := (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt (x := fderiv ℝ H 0)
  have hden := read.comp hh'.continuousAt
  have hm : ContinuousAt m 0 :=
    (((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt).comp hs'.continuousAt).div hden hw
  have base : m 0 = 0 := by simp [m, S, hS]
  have near : Tendsto (fun z => (z, m z)) (𝓝 0) (𝓝 0) := by
    simpa [base, Prod.mk_zero_zero] using continuousAt_id.prodMk hm |>.tendsto
  have good := (near.eventually hU).and ((hden.eventually_ne hw).and
    (((hs.of_le (m := 1) (by simp)).eventually (by simp)).and
      ((hh.of_le (m := 1) (by simp)).eventually (by simp))))
  ⟨_, good, fun x hx y hy he =>
    have norm {z} (hz : (z, m z) ∈ U ∧ fderiv ℝ H z w ≠ 0 ∧
        ContDiffAt ℝ 1 S z ∧ ContDiffAt ℝ 1 H z)
        (extremum : IsLocalExtrOn H {a | S a = S z} z) : (G (z, m z)).2 = 0 :=
      stationary_normal hz.2.2.1 hz.2.2.2 hz.2.1 extremum
    congrArg Prod.fst (hGU hx.1.1 hy.1.1 (Prod.ext he
      ((norm hx.1 hx.2).trans (norm hy.1 hy.2).symm)))⟩

/-- An R2 from an independently centered time chart is a physical height extremum
on the same fiber in the confluence chart. Only the topology of the transition
is needed (F l.587–601). -/
theorem FlagStratumChart.isLocalExtrOn_of_regularDouble [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 2} (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane)
    {z : FlagSourcePlane} (hz : z ∈ d.chart.source)
    (hr : FlagConfiguration.regularDouble (d.chart z)) :
    IsLocalExtrOn (d.height A 0) {x | d.time x = d.time z} z :=
  let ⟨_, T, hcrit, hfold⟩ := hr
  let f (r : ℝ) := T.chart.height A 0 (0, r)
  have hc : ContinuousAt f 0 := T.contDiffAt_height.continuousAt.comp (f := fun r : ℝ => (0, r))
    (continuous_const.prodMk continuous_id).continuousAt
  have hn : deriv (deriv f) 0 ≠ 0 := by simpa [f, iteratedDeriv_succ] using hfold
  have ext : IsLocalExtr f 0 := hn.lt_or_gt.elim
    (fun h => Or.inr (isLocalMax_of_deriv_deriv_neg h hcrit hc))
    (fun h => Or.inl (isLocalMin_of_deriv_deriv_pos h hcrit hc))
  let g (x : FlagSourcePlane) := T.chart.chart.symm (d.chart x)
  have target : d.chart z ∈ T.chart.chart.target :=
    by simpa only [T.chart.centered] using T.chart.chart.map_source T.chart.zero_mem
  have gz : g z = 0 := (congrArg T.chart.chart.symm T.chart.centered).symm.trans
    (T.chart.chart.left_inv T.chart.zero_mem)
  have cd := d.chart.continuousAt hz
  have cg : ContinuousAt g z := (T.chart.chart.symm.continuousAt target).comp cd
  have near : Tendsto g (𝓝 z) (𝓝 0) := gz ▸ cg.tendsto
  have right := cd.eventually (T.chart.chart.open_target.mem_nhds target)
  have hfib : (fun x => f (g x).2) =ᶠ[𝓝[{x | d.time x = d.time z}] z] d.height A 0 :=
    ((right.and (near.eventually T.time_eq)).filter_mono nhdsWithin_le_nhds |>.and
      self_mem_nhdsWithin).mono fun x ⟨⟨ht, htime⟩, hx⟩ =>
        have inv : T.chart.chart (g x) = d.chart x := T.chart.chart.right_inv ht
        have ht' : T.chart.time (g x) = d.time x := congrArg (fun c => c.val.1) inv
        have hz' : (g x).1 = 0 := by
          linarith only [htime, ht', show d.time x = d.time z from hx,
            show (d.chart z).val.1 = d.time z from rfl]
        have same : ((0 : ℝ), (g x).2) = g x := Prod.ext hz'.symm rfl
        show T.chart.height A 0 (0, (g x).2) = d.height A 0 x by
          simp only [same, FlagStratumChart.height, ht', inv]
  have pull : IsExtrFilter f (𝓝 0) (g z).2 := gz ▸ ext
  have he := pull.comp_of_tendsto (g := fun x => (g x).2) (b := z)
    ((continuous_snd.continuousAt.tendsto.comp near).mono_left
      (nhdsWithin_le_nhds (s := {x | d.time x = d.time z})))
  he.congr hfib (hfib.eq_of_nhdsWithin rfl)

/-- A single neighborhood of the MM3/4 chart excludes every tie between
two distinct ordinary R2 events on its ordered sheets (F l.599–601). -/
theorem FlagStratumChart.injOn_regularDouble_height [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 2} (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane)
    (hS : fderiv ℝ d.time 0 = 0) (hH : fderiv ℝ (d.height A 0) 0 ≠ 0)
    (hn : ∀ v ≠ 0, fderiv ℝ (d.height A 0) 0 v = 0 → flagHessian d.time 0 v ≠ 0) :
    ∃ V ∈ 𝓝 (0 : FlagSourcePlane), InjOn (d.height A 0)
      {z ∈ V | FlagConfiguration.regularDouble (d.chart z)} :=
  let ⟨V, hV, hi⟩ := d.injOn_double_extremum_height hS hH hn
  ⟨V ∩ d.chart.source, inter_mem hV (d.chart.open_source.mem_nhds d.zero_mem),
    fun _ hx _ hy => hi ⟨hx.1.1, d.isLocalExtrOn_of_regularDouble hx.1.2 hx.2⟩
      ⟨hy.1.1, d.isLocalExtrOn_of_regularDouble hy.1.2 hy.2⟩⟩

end ExoticS4.Movie
