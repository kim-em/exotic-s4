module

public import ExoticS4.Lib.Movie.MM8GeometricIncidence
public import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Prod
import all TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric

/-!
# Relative avoidance of a mixed horizontal branch

At τ = v = 0 the two equations for a mixed horizontal branch are B = Bξ = 0.
A linear and a cubic change of the actual projected lateral coordinate vary
these two jets independently. F l.587–601, S3-01b/c.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM8Germ

open Filter MeasureTheory Set ProjectionDividedDifference
open scoped ContDiff Topology

/-- A time cutoff freezes every source point on the prescribed time collars. -/
def tilt (B : Equation) (χ : ℝ → ℝ) (a : ℝ × ℝ) : Equation :=
  fun z => B z + χ z.1.1 * (a.1 + a.2 * z.1.2)

/-- This perturbation of the odd equation is realized by adding linear and
cubic signed-depth terms to the lateral coordinate on the actual branch. -/
def tiltLateral (Y : Coordinates → ℝ) (χ : ℝ → ℝ) (a : ℝ × ℝ) : Coordinates → ℝ :=
  fun z => Y z + z.2 * (χ z.1.1 * (a.1 + a.2 * z.2 ^ 2))

/-- The physical secant of the perturbed sheet, including its signed factor.
A cutoff equal to zero on an end collar leaves the original sheet there. -/
theorem tiltLateral_sub (Y : Coordinates → ℝ) (χ : ℝ → ℝ) (a : ℝ × ℝ) (z : Coordinates) :
    tiltLateral Y χ a z - tiltLateral Y χ a (z.1, -z.2) =
      Y z - Y (z.1, -z.2) + (2 * z.2) * (χ z.1.1 * (a.1 + a.2 * z.2 ^ 2)) := by
  simp [tiltLateral]; ring

/-- The sheet perturbation gives exactly the proposed odd equation on both
the physical pairs and the branch boundary (F l.587–601). -/
theorem IsOddEquation.of_lateral_tilt {Y : Coordinates → ℝ} (hY : ContDiff ℝ ∞ Y)
    {B : Equation} (h : IsOddEquation Y B) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (a : ℝ × ℝ) :
    IsOddEquation (tiltLateral Y χ a) (tilt B χ a) :=
  have hT : ContDiff ℝ ∞ (tiltLateral Y χ a) := hY.add (contDiff_snd.mul
    ((hc.comp contDiff_fst.fst).mul (contDiff_const.add (contDiff_const.mul (contDiff_snd.pow 2)))))
  h.mono fun z hz =>
    have hD (p : ℝ × ℝ) (v : ℝ) (hv : v ≠ 0) :
        dividedDifference (tiltLateral Y χ a) ((p, 0), v) =
          dividedDifference Y ((p, 0), v) + χ p.1 * (a.1 + a.2 * v ^ 2) :=
      have sec (G : Coordinates → ℝ) (hG : ContDiff ℝ ∞ G) :
          G (p, v) - G (p, -v) = (2 * v) * dividedDifference G ((p, 0), v) := by
        simpa [centeredDifference] using centeredDifference_eq hG p 0 v
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hv)
        (by linarith only [sec _ hT, sec _ hY, tiltLateral_sub Y χ a (p, v)])
    have allv (p : ℝ × ℝ) :
        (fun v => dividedDifference (tiltLateral Y χ a) ((p, 0), v)) =
          fun v => dividedDifference Y ((p, 0), v) + χ p.1 * (a.1 + a.2 * v ^ 2) :=
      funext fun x => Set.EqOn.closure (s := {(0 : ℝ)}ᶜ) (fun {v} hv => hD p v hv)
        ((smooth_dividedDifference hT).continuous.comp (continuous_const.prodMk continuous_id))
        (((smooth_dividedDifference hY).continuous.comp (continuous_const.prodMk continuous_id)).add
          (continuous_const.mul
            (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))))
        (dense_compl_singleton (0 : ℝ) x)
    (congrArg (· + χ z.1.1 * (a.1 + a.2 * z.2 ^ 2)) hz).trans (congrFun (allv z.1) z.2).symm

/-- The candidate branch-through-sheet at zero normalized height and separation. -/
def edge (s : ℝ) : Coordinates := ((s, 0), 0)

private theorem tilt_inward {B : Equation} (hB : ContDiff ℝ ∞ B)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a : ℝ × ℝ) (s : ℝ) :
    fderiv ℝ (tilt B χ a) (edge s) ((0, 1), 0) =
      fderiv ℝ B (edge s) ((0, 1), 0) + χ s * a.2 :=
  let atEdge (x : ℝ) : Coordinates := ((s, x), 0)
  have hLine : HasDerivAt atEdge ((0, 1), 0) 0 :=
    ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 0)
  have hSmooth : ContDiff ℝ ∞ (tilt B χ a) :=
    hB.add ((hχ.comp contDiff_fst.fst).mul
      (contDiff_const.add (contDiff_const.mul contDiff_fst.snd)))
  have hl := (hSmooth.differentiable (by simp) (edge s)).hasFDerivAt.comp_hasDerivAt
    (f := atEdge) 0 hLine
  have hb := (hB.differentiable (by simp) (edge s)).hasFDerivAt.comp_hasDerivAt
    (f := atEdge) 0 hLine
  hl.unique (hb.add (by
    simpa using (((hasDerivAt_id 0).const_mul a.2).const_add a.1).const_mul (χ s)))

/-- The Whitney height minor is unchanged at every candidate in the chart. -/
theorem tilt_height_minor {B : Equation} (hB : ContDiff ℝ ∞ B)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (a : ℝ × ℝ) (s : ℝ) :
    fderiv ℝ (tilt B χ a) (edge s) (0, 1) = fderiv ℝ B (edge s) (0, 1) :=
  let line (t : ℝ) : Coordinates := ((s, 0), t)
  have hl : HasDerivAt line (0, 1) 0 := (hasDerivAt_const 0 (s, 0)).prodMk (hasDerivAt_id 0)
  have hT : ContDiff ℝ ∞ (tilt B χ a) := hB.add ((hc.comp contDiff_fst.fst).mul
    (contDiff_const.add (contDiff_const.mul contDiff_fst.snd)))
  have lhs := (hT.differentiable (by simp) (edge s)).hasFDerivAt.comp_hasDerivAt (f := line) 0 hl
  have rhs := (hB.differentiable (by simp) (edge s)).hasFDerivAt.comp_hasDerivAt (f := line) 0 hl
  lhs.unique (rhs.add_const (χ s * (a.1 + a.2 * 0)))

/-- A cutoff may vanish on an arbitrary protected set. Everywhere it is
nonzero, the bad coefficient pairs lie in the image of a single smooth-time
curve. This includes the transition region of the cutoff. -/
private theorem ae_avoid_pair {f g χ : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hc : Differentiable ℝ χ) :
    ∀ᵐ a : ℝ × ℝ ∂Measure.addHaar, ∀ s, χ s ≠ 0 →
      f s + χ s * a.1 = 0 → g s + χ s * a.2 ≠ 0 :=
  let U := {s | χ s ≠ 0}
  let bad (s : ℝ) := (-f s / χ s, -g s / χ s)
  have hd : DifferentiableOn ℝ bad U :=
    (hf.neg.differentiableOn.div hc.differentiableOn fun _ hs => hs).prodMk
      (hg.neg.differentiableOn.div hc.differentiableOn fun _ hs => hs)
  have hnull := hd.addHaar_image_eq_zero_of_finrank_lt_finrank Measure.addHaar
    (by simp [Module.finrank_prod])
  (show ∀ᵐ a ∂Measure.addHaar, a ∉ bad '' U from measure_eq_zero_iff_ae_notMem.mp hnull).mono
    fun a ha s hs h₁ h₂ => ha ⟨s, hs, Prod.ext
      ((div_eq_iff hs).mpr (by linarith : -f s = a.1 * χ s))
      ((div_eq_iff hs).mpr (by linarith : -g s = a.2 * χ s))⟩

private theorem ae_boundary_passage {f χ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) :
    ∀ᵐ a : ℝ × ℝ ∂Measure.addHaar, ∀ s, χ s ≠ 0 → f s + χ s * a.1 = 0 →
      deriv (fun r => f r + χ r * a.1) s ≠ 0 :=
  let F (z : ℝ × (ℝ × ℝ)) := f z.1 + χ z.1 * z.2.1
  have hF : ContDiff ℝ ∞ F := (hf.comp contDiff_fst).add
    ((hc.comp contDiff_fst).mul contDiff_snd.fst)
  have htotal (z : ℝ × (ℝ × ℝ)) (hz : χ z.1 ≠ 0) : Function.Surjective (fderiv ℝ F z) :=
    let L := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hd : HasFDerivAt (fun a => F (z.1, a)) (χ z.1 • L) z.2 :=
      (L.hasFDerivAt.const_smul (χ z.1)).const_add (f z.1)
    have hs := TauCeti.fderiv_slice_right (hF.differentiable (by simp) z)
    fun y => ⟨(0, (y / χ z.1, 0)), (DFunLike.congr_fun (hs.symm.trans hd.fderiv)
      (y / χ z.1, 0)).trans (by simp [L, field])⟩
  have reg := TauCeti.ae_isRegularParameterOn Measure.addHaar (f := F)
    (U := {z | χ z.1 ≠ 0}) (c := 0) (fun _ _ _ => hF.contDiffAt)
    (fun z hz _ => htotal z hz) (by simp)
  reg.mono fun a ha s hs hzero hflat =>
    let ⟨x, hx⟩ := ha s hs hzero 1
    have hd := TauCeti.fderiv_slice_left (hF.differentiable (by simp) (s, a))
    have hOne : fderiv ℝ (fun r => F (r, a)) s x = 1 := (DFunLike.congr_fun hd x).trans hx
    have hDer : deriv (fun r => F (r, a)) s = 0 := hflat
    by simp [hDer] at hOne

/-- For almost every pair of supported coefficients every mixed incidence
has transverse boundary passage, ordinary branch height and nonzero inward
slope. At times frozen by the cutoff we assume the boundary misses the
separate sheet. The Whitney height minor is unchanged by the perturbation. -/
theorem ae_relative_mixed_minors {B : Equation} (hB : ContDiff ℝ ∞ B)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (e : ℝ)
    (hfixed : ∀ s, χ s = 0 → B (edge s) ≠ 0) :
    ∀ᵐ a : ℝ × ℝ ∂Measure.addHaar, ∀ s, tilt B χ a (edge s) = 0 →
      deriv (fun r => tilt B χ a (edge r)) s ≠ 0 ∧
      fderiv ℝ (tilt B χ a) (edge s) ((0, 1), 0) ≠ 0 ∧
      fderiv ℝ (tilt B χ a) (edge s) ((0, 1), 0) ≠ e * fderiv ℝ (tilt B χ a) (edge s) (0, 1) :=
  let f := B ∘ edge
  let jet (v : Coordinates) (s : ℝ) := fderiv ℝ B (edge s) v
  have he : ContDiff ℝ ∞ edge := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  have hf := hB.comp he
  have hj (v : Coordinates) : Differentiable ℝ (jet v) :=
    ((((hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp he).differentiable
      (by simp))
  have h₁ := ae_avoid_pair (hf.differentiable (by simp)) (hj ((0, 1), 0))
    (hc.differentiable (by simp))
  have h₂ := ae_avoid_pair (hf.differentiable (by simp))
    ((hj ((0, 1), 0)).sub ((hj (0, 1)).const_mul e)) (hc.differentiable (by simp))
  ((ae_boundary_passage hf hc).and (h₁.and h₂)).mono fun a ⟨hb, h, h'⟩ s hz =>
    have heq (r : ℝ) : tilt B χ a (edge r) = f r + χ r * a.1 := by simp [tilt, edge, f]
    have hzero := (heq s).symm.trans hz
    have hn : χ s ≠ 0 := fun hχ => hfixed s hχ (by simpa [hχ, f] using hzero)
    have hgap := h' s hn hzero
    ⟨(funext heq) ▸ hb s hn hzero, (tilt_inward hB χ hc a s) ▸ h s hn hzero,
      fun hbad => hgap (by
        change jet ((0, 1), 0) s - e * jet (0, 1) s + χ s * a.2 = 0
        linarith only [hbad, tilt_inward hB χ hc a s,
          congrArg (e * ·) (tilt_height_minor hB hc a s)])⟩

end ExoticS4.Movie.MM8Germ
