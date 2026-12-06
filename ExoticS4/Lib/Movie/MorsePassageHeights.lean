module

public import ExoticS4.Lib.Movie.MorseCollisionHeights
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # Moving branch and double sites at a Morse passage

F l.599–601. With a physical planar pivot x and vertical source coordinate v,
the projection is `(x,Y,H)`. Its branch equations are `Y_v = H_v = 0`.
For a straightened second sheet `x = 0`, the critical double equations are
`x = H_v = 0`. Both charts therefore compare a source critical point to a
site cut out by one additional equation B together with the vertical slope.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseCollision

open Filter Set Function TauCeti
open scoped Topology ContDiff

/-- Use the fixed-time and spacetime rank tests on the unsolved equations.
The implicit function theorem constructs the moving constrained point.
Every nearby constrained point and every source critical point are accounted
for, with different physical heights at noncentral times (F l.599–601).
For MM12/13 use `B = Y_v`. For MM14/15 use `B = x`. -/
theorem exists_tracks_of_passage {B H : (ℝ × ℝ) × ℝ → ℝ}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0) (hHW : ContDiffOn ℝ ∞ H W)
    (hB : ContDiffAt ℝ ∞ B 0) (hb : B 0 = 0) (hx : xSlope H 0 = 0) (hv : vSlope H 0 = 0)
    (hpiv : iteratedDeriv 2 (fun v : ℝ => H (0, v)) 0 ≠ 0) (hdet : minor H (0, 1) ≠ 0)
    (hfixed : Surjective (fderiv ℝ (fun w : ℝ × ℝ =>
      (B ((0, w.1), w.2), vSlope H ((0, w.1), w.2))) 0))
    (hpass : Surjective (fderiv ℝ (fun z => (B z, xSlope H z, vSlope H z)) 0)) :
    ∃ (u : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (q : ℝ → ℝ × ℝ), a 0 = 0 ∧ u 0 = 0 ∧ q 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), B z = 0 ∧ vSlope H z = 0 ↔ (z.1.2, z.2) = q z.1.1) ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), xSlope H z = 0 ∧ vSlope H z = 0 ↔
        z.1.2 = a z.1.1 ∧ z.2 = u z.1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), H ((s, (q s).1), (q s).2) = H ((s, a s), u (s, a s)) → s = 0 :=
  let X := xSlope H
  let V := vSlope H
  let N (w : ℝ × (ℝ × ℝ)) := (B ((w.1, w.2.1), w.2.2), V ((w.1, w.2.1), w.2.2))
  have hH := hHW.contDiffAt hW
  have hX : ContDiffAt ℝ ∞ X 0 := (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hV : ContDiffAt ℝ ∞ V 0 := hH.contDiffAt_deriv_snd (m := ∞) (by simp)
  have hN : ContDiffAt ℝ ∞ N 0 := (hB.prodMk hV).comp
    (f := fun w : ℝ × (ℝ × ℝ) => ((w.1, w.2.1), w.2.2)) 0
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  have hd := (hN.comp (f := fun w : ℝ × ℝ => ((0 : ℝ), w)) 0
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  let ⟨q, hq0, hq, zero, unique⟩ := hN.exists_contDiffAt_zero_continuation (by simp)
    (Prod.ext hb hv) hd.hasFDerivAt
      ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl).mpr hfixed)
  let path (s : ℝ) := ((s, (q s).1), (q s).2)
  have path0 : path 0 = 0 := by simp [path, hq0, Prod.mk_zero_zero]
  have dq := (hq.differentiableAt (by simp)).hasDerivAt
  have dp : HasDerivAt path ((1, (deriv q 0).1), (deriv q 0).2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).prodMk dq.fst).prodMk dq.snd
  have tp : Tendsto path (𝓝 0) (𝓝 0) := by simpa only [path0] using dp.continuousAt.tendsto
  have bz : B ∘ path =ᶠ[𝓝 0] fun _ => 0 := zero.mono fun _ hz => congrArg Prod.fst hz
  have vz : V ∘ path =ᶠ[𝓝 0] fun _ => 0 := zero.mono fun _ hz => congrArg Prod.snd hz
  have rank := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (by simp [Module.finrank_prod])).mpr hpass
  let L (z : (ℝ × ℝ) × ℝ) := (B z, X z, V z)
  have dL := ((hB.prodMk (hX.prodMk hV)).differentiableAt (by simp)).hasFDerivAt
  have sp : deriv (X ∘ path) 0 ≠ 0 := fun hz =>
    have dx := (hX.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (f := path) 0 dp path0.symm
    have scalar : HasDerivAt (X ∘ path) 0 0 := dx.congr_deriv (dx.deriv.symm.trans hz)
    have zd : HasDerivAt (L ∘ path) 0 0 :=
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq bz).prodMk
        (scalar.prodMk ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq vz))
    have vzero := (dL.comp_hasDerivAt_of_eq (f := path) 0 dp path0.symm).unique zd
    have wrong := rank.injective (vzero.trans (map_zero _).symm)
    one_ne_zero (congrArg (fun w : (ℝ × ℝ) × ℝ => w.1.1) wrong)
  let ⟨u, hu0, hu, ug, uslope, minors⟩ := exists_critical_reduction hW hHW hv hpiv
  let g (z : ℝ × ℝ) := H (z, u z)
  let G (z : ℝ × ℝ) := deriv (fun x => g (z.1, x)) z.2
  have hg : ContDiffAt ℝ ∞ g 0 :=
    ((show (0, u 0) = (0 : (ℝ × ℝ) × ℝ) from Prod.ext rfl hu0).symm ▸ hH).comp
      (f := fun z : ℝ × ℝ => (z, u z)) 0 (contDiffAt_id.prodMk hu)
  have DG := (hg.contDiffAt_deriv_snd (m := ∞) (by simp)).differentiableAt (by simp)
  have xx := DG.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((0 : ℝ), x)) 0
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have nz : fderiv ℝ G 0 (0, 1) ≠ 0 :=
    fun hz => hdet ((minors (0, 1)).symm.trans (by rw [hz, zero_mul]))
  have hm : FlagConfiguration.IsMorseDoubleHeight g :=
    ⟨uslope.self_of_nhds.trans (by simpa [hu0, Prod.mk_zero_zero] using hx),
      by simpa [iteratedDeriv_succ, G, Function.comp_def] using xx.deriv.trans_ne nz⟩
  let r (s : ℝ) := (q s).1
  have tr : Tendsto (fun s => (s, r s)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa [r, hq0] using hq.fst.continuousAt.tendsto)
  have ongraph : ∀ᶠ s in 𝓝 (0 : ℝ), (q s).2 = u (s, r s) :=
    ((tp.eventually ug).and vz).mono fun _ ⟨hh, z⟩ => hh.mp z
  have eqs : (fun s => G (s, r s)) =ᶠ[𝓝 0] X ∘ path :=
    ((tr.eventually uslope).and ongraph).mono fun s ⟨hs, huq⟩ =>
      hs.trans (congrArg (fun v => X ((s, r s), v)) huq.symm)
  let ⟨c, hc, hr, ha, uniq⟩ := exists_mm6Chart_of_passage hg hq.fst (by simp [hq0]) hm
    (eqs.deriv_eq.trans_ne sp)
  have reorder : Tendsto (fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2, z.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousAt.tendsto
  have eqBranch := (reorder.eventually unique).and
    (continuous_fst.fst.continuousAt.tendsto.eventually zero)
  have eqMorse := ug.and ((continuous_fst.continuousAt.tendsto.eventually uslope).and
    (continuous_fst.continuousAt.tendsto.eventually uniq))
  ⟨u, c.pair, q, ha, hu0, hq0, eqBranch.mono fun z ⟨uniqB, eqQ⟩ =>
    ⟨fun ⟨b0,v0⟩ => uniqB (Prod.ext b0 v0), fun he =>
      have en : N (z.1.1, z.1.2, z.2) = 0 := he.symm ▸ eqQ
      ⟨congrArg Prod.fst en, congrArg Prod.snd en⟩⟩,
    eqMorse.mono fun z ⟨vu, eqG, uq⟩ =>
      have eqX (hv' : z.2 = u z.1) : (X z = 0 ↔ z.1.2 = c.pair z.1.1)  :=
        have h₁ : X z = G z.1 :=
          (congrArg (fun v => X (z.1, v)) hv').trans eqG.symm
        (congrArg (· = 0) h₁).to_iff.trans (by simpa only [hc] using uq)
      ⟨fun ⟨x0,v0⟩ => ⟨(eqX (vu.mp v0)).mp x0, vu.mp v0⟩,
        fun ⟨xa,vu'⟩ => ⟨(eqX vu').mpr xa, vu.mpr vu'⟩⟩,
    (ongraph.and c.eventually_height_eq_imp).mono fun s ⟨eqQ,gap⟩ hEq =>
      gap (by simpa only [hc, hr, g, ← eqQ, r] using hEq)⟩

end ExoticS4.Movie.MorseCollision
