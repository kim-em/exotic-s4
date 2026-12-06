module

public import ExoticS4.Lib.Movie.MorseCollisionHeights
public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-! # Physical time fibers at a horizontal branch

F l.599–601. Reparametrize the resolved double by elapsed time and squared
separation. This fixes the boundary and preserves the physical half-ray.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ReducedBranchFlag

open Filter
open scoped ContDiff Topology

private theorem coordinates (L : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) :=
  have e : (a, b) = a • ((1, 0) : ℝ × ℝ) + b • (0, 1) := by simp
  (congrArg L e).trans (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul])

private theorem exists_time_graph (b : ReducedBranchFlag) (ht : fderiv ℝ b.time 0 (1, 0) ≠ 0) :
    ∃ u : ℝ × ℝ → ℝ, u 0 = 0 ∧ ContDiffAt ℝ ∞ u 0 ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0, b.time (u z, z.2) = b.time 0 + z.1) ∧
      ∀ᶠ w : (ℝ × ℝ) × ℝ in 𝓝 0, b.time (w.2, w.1.2) = b.time 0 + w.1.1 → w.2 = u w.1 :=
  let F (w : (ℝ × ℝ) × ℝ) := b.time (w.2, w.1.2) - (b.time 0 + w.1.1)
  have hF : ContDiffAt ℝ ∞ F 0 :=
    (b.smooth_time.comp (f := fun w : (ℝ × ℝ) × ℝ => (w.2, w.1.2)) 0
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)).sub
      (contDiffAt_const.add contDiffAt_fst.fst)
  have dt := (b.smooth_time.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (t, (0 : ℝ))) 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))
  have line : HasDerivAt (fun t => F (0, t)) (fderiv ℝ b.time 0 (1, 0)) 0 :=
    dt.sub_const (b.time 0 + (0 : ℝ))
  let ⟨u, h0, hu, eqn, unique⟩ := hF.exists_contDiffAt_zero_continuation (by simp)
    (show F (0, 0) = 0 by simp [F, Prod.mk_zero_zero]) line.hasFDerivAt
    (ContinuousLinearMap.isInvertible_toSpanSingleton_iff.mpr ht)
  ⟨u, h0, hu, (eqn.mono fun _ he => sub_eq_zero.mp he),
    unique.mono fun _ h e => h (sub_eq_zero.mpr e)⟩

/-- The three derivatives of normalized height are read from the original
reduced Jacobian. The central zero removes derivatives of the time pivot
(F l.599–601, MM7). -/
private theorem normalized_minors (b : ReducedBranchFlag) (h : b.IsHorizontal)
    {u : ℝ × ℝ → ℝ} (hu0 : u 0 = 0) (hu : ContDiffAt ℝ ∞ u 0)
    (ht : ∀ᶠ z : ℝ × ℝ in 𝓝 0, b.time (u z, z.2) = b.time 0 + z.1) :
    let H (z : ℝ × ℝ) := b.height (u z, z.2)
    FlagConfiguration.IsMorseDoubleHeight H ∧
      deriv (fun s => deriv (fun x => H (s, x)) 0) 0 ≠ 0 :=
  let φ (z : ℝ × ℝ) := (u z, z.2)
  have hφ0 : φ 0 = 0 := Prod.ext hu0 rfl
  have hφ : ContDiffAt ℝ ∞ φ 0 := hu.prodMk contDiffAt_snd
  have tφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [hφ0] using hφ.continuousAt.tendsto
  let H := b.height ∘ φ
  let G (z : ℝ × ℝ) := deriv (fun x => H (z.1, x)) z.2
  let T := fderiv ℝ b.time 0
  let J := fderiv ℝ b.jacobian 0
  let P (z : ℝ × ℝ) := fderiv ℝ b.time (φ z) (1, 0)
  have Hsm : ContDiffAt ℝ ∞ H 0 := (hφ0.symm ▸ b.smooth_height).comp 0 hφ
  have DG : DifferentiableAt ℝ G 0 :=
    (Hsm.contDiffAt_deriv_snd (m := ∞) (by simp)).differentiableAt (by simp)
  have DP : DifferentiableAt ℝ P 0 := (((hφ0.symm ▸ b.smooth_timeDerivative).comp 0 hφ
    |>.clm_apply contDiffAt_const).differentiableAt (by simp))
  have htime : b.time ∘ φ =ᶠ[𝓝 0] fun z => b.time 0 + z.1 := ht
  have ident : (fun z => G z * P z) =ᶠ[𝓝 0] b.jacobian ∘ φ :=
    ((hu.eventually_differentiableAt (by simp)).and ((tφ.eventually
      (b.smooth_time.eventually_differentiableAt (by simp))).and ((tφ.eventually
      (b.smooth_height.eventually_differentiableAt (by simp))).and htime.eventuallyEq_nhds))).mono
      fun z ⟨du, dt, dh, et⟩ =>
        let dx := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
        let k := fderiv ℝ u z (0, 1)
        have line : HasDerivAt (fun x => φ (z.1, x)) (k, 1) z.2 :=
          (du.hasFDerivAt.comp_hasDerivAt z.2 dx).prodMk (hasDerivAt_id z.2)
        have eqt : (fun x => b.time (φ (z.1, x))) =ᶠ[𝓝 z.2] fun _ => b.time 0 + z.1 :=
          et.comp_tendsto (g := fun x : ℝ => (z.1, x))
            (continuousAt_const.prodMk continuousAt_id).tendsto
        have out : fderiv ℝ b.time (φ z) (k, 1) = 0 :=
          ((dt.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => φ (z.1, x)) z.2 line)
            |>.congr_of_eventuallyEq eqt.symm).unique
            (hasDerivAt_const z.2 (b.time 0 + z.1))
        have dg : G z = fderiv ℝ b.height (φ z) (k, 1) :=
          (dh.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => φ (z.1, x)) z.2 line).deriv
        by change G z * P z = b.jacobian (φ z); rw [dg, coordinates _ k 1]; unfold P jacobian
           linear_combination fderiv ℝ b.height (φ z) (1, 0) * ((coordinates _ k 1).symm.trans out)
  have p0 : P 0 ≠ 0 := by simpa only [P, hφ0] using h.1
  have g0 : G 0 = 0 := (mul_eq_zero.mp (ident.self_of_nhds.trans
    (by simpa only [Function.comp_apply, hφ0] using h.2.1))).resolve_right p0
  have Dφ := (hu.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
  have DT := ((hφ0.symm ▸ (b.smooth_time.differentiableAt (by simp)).hasFDerivAt).comp 0 Dφ)
    |>.congr_of_eventuallyEq htime.symm
  have DJ := ((hφ0.symm ▸ (b.smooth_jacobian.differentiableAt (by simp)).hasFDerivAt).comp 0 Dφ)
    |>.congr_of_eventuallyEq ident
  have time (d : ℝ × ℝ) : T (fderiv ℝ u 0 d, d.2) = d.1 := by
    simpa [T, φ, hu0, Prod.mk_zero_zero] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L d)
      (DT.unique ((hasFDerivAt_const (b.time 0) (0 : ℝ × ℝ)).add hasFDerivAt_fst))
  have slope (d : ℝ × ℝ) : fderiv ℝ G 0 d * P 0 = J (fderiv ℝ u 0 d, d.2) := by
    simpa [J, φ, hu0, Prod.mk_zero_zero, g0, mul_comm] using
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L d) ((DG.hasFDerivAt.mul DP.hasFDerivAt).unique DJ)
  have tang (d : ℝ × ℝ) : fderiv ℝ G 0 d * P 0 * T (1, 0) =
      d.1 * J (1, 0) + d.2 * J (-(T (0, 1)), T (1, 0)) := by
    rw [slope, coordinates J, coordinates J (-(T (0, 1)))]
    linear_combination J (1, 0) * ((coordinates T _ _).symm.trans (time d))
  have nzs : fderiv ℝ G 0 (1, 0) ≠ 0 := fun hz => h.2.2.1 (by simpa [hz, eq_comm] using tang (1, 0))
  have nzx : fderiv ℝ G 0 (0, 1) ≠ 0 := fun hz => h.2.2.2 (by simpa [hz, eq_comm] using tang (0, 1))
  have xx := DG.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((0 : ℝ), x)) 0
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have sx := DG.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  ⟨⟨g0, by simpa [G, H, φ, Function.comp_def, iteratedDeriv_succ] using xx.deriv.trans_ne nzx⟩,
    sx.deriv.trans_ne nzs⟩

/-- The actual reduced flag has a unique moving R2 in elapsed time, immersed
through the boundary in squared separation. Its height on the physical side
differs from the R1 height at the same time (F l.599–601, MM7). -/
theorem IsHorizontal.exists_time_height_gap {b : ReducedBranchFlag} (h : b.IsHorizontal) :
    ∃ (u : ℝ × ℝ → ℝ) (a : ℝ → ℝ), u 0 = 0 ∧ ContDiffAt ℝ ∞ u 0 ∧ a 0 = 0 ∧
      deriv a 0 ≠ 0 ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0, b.time (u z, z.2) = b.time 0 + z.1) ∧
      (∀ᶠ w : (ℝ × ℝ) × ℝ in 𝓝 0, b.time (w.2, w.1.2) = b.time 0 + w.1.1 → w.2 = u w.1) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0, deriv (fun x => b.height (u (z.1, x), x)) z.2 = 0 ↔ z.2 = a z.1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), b.height (u (s, 0), 0) = b.height (u (s, a s), a s) → s = 0 :=
  let ⟨u, h0, hu, ht, inverse⟩ := exists_time_graph b h.1
  let ⟨hm, hp⟩ := normalized_minors b h h0 hu ht
  let ⟨a, ha, unique, gap, speed⟩ := exists_boundary_critical_gap
    (H := fun z => b.height (u z, z.2))
    (((show (u 0, (0 : ℝ)) = 0 from Prod.ext h0 rfl).symm ▸ b.smooth_height).comp
      (f := fun z : ℝ × ℝ => (u z, z.2)) 0
      (hu.prodMk contDiffAt_snd)) hm hp
  ⟨u, a, h0, hu, ha, speed, ht, inverse, unique, gap⟩

end ExoticS4.Movie.ReducedBranchFlag

namespace ExoticS4.Movie.FlagBranchChart

open Filter
open scoped Topology ContDiff

/-- On the physical side of MM7 the signed chart gives two distinct actual
sources and one boundary source, with common elapsed time and unequal movie
heights. Negative squared separation supplies no source pair (F l.599–601). -/
theorem exists_signed_height_gap {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {s₀ : ℝ} {p : M} (b : FlagBranchChart A s₀ p) (h : b.reduced.IsHorizontal) :
    ∃ (u : ℝ × ℝ → ℝ) (a : ℝ → ℝ), a 0 = 0 ∧ deriv a 0 ≠ 0 ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0,
        deriv (fun x => b.reduced.height (u (z.1, x), x)) z.2 = 0 ↔ z.2 = a z.1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), 0 < a s →
        let l := (u (s, 0), (0 : ℝ))
        let r := (u (s, a s), √(a s))
        b.signed.time l = s₀ + s ∧ b.signed.time r = s₀ + s ∧
        (b.signed.chart l).val.2 0 = (b.signed.chart l).val.2 1 ∧
        (b.signed.chart r).val.2 0 ≠ (b.signed.chart r).val.2 1 ∧
        b.signed.height A 0 l ≠ b.signed.height A 0 r :=
  let ⟨u, a, hu0, hu, ha, speed, ht, _, unique, gap⟩ := h.exists_time_height_gap
  have ca := (differentiableAt_of_deriv_ne_zero speed).continuousAt
  have ta : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [ha] using ca.tendsto
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu0] using hu.continuousAt.tendsto
  have tz : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tr : Tendsto (fun s => (s, a s)) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds ta
  have sq : Tendsto (fun s => √(a s)) (𝓝 0) (𝓝 0) := by
    simpa [ha, Function.comp_def] using (Real.continuous_sqrt.continuousAt.comp ca).tendsto
  have base : b.reduced.time 0 = s₀ :=
    (by simpa [FlagStratumChart.time, b.signed.centered, Prod.mk_zero_zero] using
      b.realizes.self_of_nhds.1.symm : b.reduced.time 0 = s₀)
  have c0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝 0) (𝓝 0) := tendsto_const_nhds
  have left := ((tu.comp tz).prodMk_nhds c0).eventually
    (b.realizes.and b.boundary)
  have right := ((tu.comp tr).prodMk_nhds sq).eventually (b.realizes.and b.boundary)
  ⟨u, a, ha, speed, unique, (left.and (right.and ((tz.eventually ht).and
    ((tr.eventually ht).and gap)))).mono fun s ⟨⟨⟨lt,lh⟩,lb⟩, ⟨⟨rt,rh⟩,rb⟩, t₁,t₂,g⟩ hs =>
      have rsq := Real.sq_sqrt hs.le
      have ht₁ : b.signed.time (u (s, 0), 0) = b.reduced.time (u (s, 0), 0) := by
        simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0)] using lt
      have ht₂ : b.signed.time (u (s, a s), √(a s)) = b.reduced.time (u (s, a s), a s) := by
        simpa only [Function.comp_apply, rsq] using rt
      ⟨ht₁.trans (t₁.trans (congrArg (· + s) base)), ht₂.trans (t₂.trans (congrArg (· + s) base)),
        lb.mpr rfl, fun e => (Real.sqrt_pos.mpr hs).ne' (rb.mp e),
        fun e => hs.ne' ((congrArg a (g (by
          simpa only [Function.comp_apply, rsq, zero_pow (by decide : 2 ≠ 0)] using
            lh.symm.trans (e.trans rh)))).trans ha)⟩⟩

end ExoticS4.Movie.FlagBranchChart
