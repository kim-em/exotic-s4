module

public import ExoticS4.Lib.Annular.DirectionBlowup
public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Coordinate changes at a moving exceptional sphere

In the radial chart of F l.386–393 the centre, radius and direction can all vary. The
divided displacement of a nonlinear chart change extends across radius zero by its
derivative. The radial and angular coordinates below use the same signed extension on
the doubled radius line, so smoothness there also controls the one-sided collar.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace ExoticS4.Annular

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- F l.387–390. The derivative gives the value of the divided displacement on the
exceptional sphere. The other branch uses only the two chart values. -/
def radialSecant (f : E → F) (c : E) (r : ℝ) (u : E) : F :=
  if r = 0 then fderiv ℝ f c u else r⁻¹ • (f (c + r • u) - f c)

@[simp] theorem radialSecant_zero (f : E → F) (c u : E) :
    radialSecant f c 0 u = fderiv ℝ f c u := ite_eq_left rfl

/-- The divided displacement reconstructs the original change of coordinates (F l.388–390). -/
theorem smul_radialSecant (f : E → F) (c : E) (r : ℝ) (u : E) :
    r • radialSecant f c r u = f (c + r • u) - f c := by
  by_cases h : r = 0 <;> simp [radialSecant, h]

/-- The Hadamard factor computes the same displacement for all signed radii. -/
private theorem radialSecant_eq_hadamard [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (c : E) (r : ℝ) (u : E) :
    radialSecant f c r u = hadamardFactor f c (c + r • u) u := by
  by_cases h : r = 0
  · simp [h]
  · simp [radialSecant, h,
      ContDiff.sub_eq_hadamardFactor_apply f (hf.of_le (by simp)) c (c + r • u)]

/-- For a global smooth chart representative, division costs one derivative and extends
smoothly in the centre, radius and (unnormalized) direction, including at radius zero. -/
private theorem contDiff_radialSecant [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E × ℝ × E => radialSecant f p.1 p.2.1 p.2.2) := by
  simpa only [radialSecant_eq_hadamard hf, Function.comp_apply] using
    (((ContDiff.contDiff_hadamardFactor_uncurry f hf).comp
      (show ContDiff ℝ ∞ (fun p : E × ℝ × E => (p.1, p.1 + p.2.1 • p.2.2)) by fun_prop)
      ).clm_apply (contDiff_snd.comp contDiff_snd))

/-- The formula depends only on the germ of a chart change at the centre, for all
sufficiently nearby triples at an exceptional direction. -/
private theorem eventuallyEq_radialSecant {f g : E → F} {c : E} (h : f =ᶠ[𝓝 c] g) (u : E) :
    (fun p : E × ℝ × E => radialSecant f p.1 p.2.1 p.2.2) =ᶠ[𝓝 (c, 0, u)]
      fun p => radialSecant g p.1 p.2.1 p.2.2 := by
  have he : Tendsto (fun p : E × ℝ × E => p.1 + p.2.1 • p.2.2) (𝓝 (c, 0, u)) (𝓝 c) := by
    simpa using (show Continuous (fun p : E × ℝ × E => p.1 + p.2.1 • p.2.2) by fun_prop).tendsto
      (c, 0, u)
  filter_upwards [he.eventually h, (continuous_fst.tendsto (c, (0 : ℝ), u)).eventually h,
    (continuous_fst.tendsto (c, (0 : ℝ), u)).eventually (h.fderiv (𝕜 := ℝ))] with p hp hc hd
  simp only [radialSecant, hd, hp, hc]

/-- F l.387–390. On an open chart domain, the two endpoints suffice for smoothness
of the divided displacement. The centre and direction vary jointly through radius zero. -/
theorem contDiffAt_radialSecant [FiniteDimensional ℝ E] [CompleteSpace F]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {c : E} {r : ℝ} {u : E} (hc : c ∈ s) (he : c + r • u ∈ s) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ × E => radialSecant f p.1 p.2.1 p.2.2) (c, r, u) := by
  by_cases hr : r = 0
  · obtain ⟨g, hg, -, hgf⟩ := hf.exists_contDiff_eventuallyEq_of_finiteDimensional (hs.mem_nhds hc)
    exact hr ▸ (contDiff_radialSecant hg).contDiffAt.congr_of_eventuallyEq
      (eventuallyEq_radialSecant hgf.symm u)
  · have hdiff : ContDiffAt ℝ ∞ (fun p : E × ℝ × E =>
        p.2.1⁻¹ • (f (p.1 + p.2.1 • p.2.2) - f p.1)) (c, r, u) :=
      by
        have h₁ := (hf _ hc).contDiffAt (hs.mem_nhds hc)
        have h₂ := (hf _ he).contDiffAt (hs.mem_nhds he)
        fun_prop (disch := assumption)
    exact hdiff.congr_of_eventuallyEq
      (((continuous_fst.comp continuous_snd).tendsto (c, r, u)).eventually
        (eventually_ne_nhds hr) |>.mono fun p hp => ite_eq_right hp)

/-- F l.388–390. A chart change in doubled polar coordinates. For a unit input direction
and nonzero secant, the output direction is again a unit vector. -/
def polarChange (f : E → F) (p : E × ℝ × E) : F × ℝ × F :=
  let v := radialSecant f p.1 p.2.1 p.2.2
  (f p.1, p.2.1 * ‖v‖, ‖v‖⁻¹ • v)

theorem radialSecant_ne_zero {s : Set E} {f : E → F} (hi : InjOn f s)
    {c u : E} {r : ℝ} (hc : c ∈ s) (he : c + r • u ∈ s) (hu : u ≠ 0)
    (hd : Function.Injective (fderiv ℝ f c)) : radialSecant f c r u ≠ 0 := by
  by_cases hr : r = 0
  · simpa [hr] using hd.ne (a₁ := u) (a₂ := 0) hu
  · have hn : c + r • u ≠ c := by simp [hr, hu]
    simpa [radialSecant, hr] using sub_ne_zero.mpr (fun h => hn (hi he hc h))

/-- The lifted transition commutes with blowing down. -/
theorem polarChange_blowdown (f : E → F) (c : E) (r : ℝ) (u : E) :
    (polarChange f (c, r, u)).1 + (polarChange f (c, r, u)).2.1 •
      (polarChange f (c, r, u)).2.2 = f (c + r • u) := by
  by_cases h : radialSecant f c r u = 0
  · simpa [polarChange, h] using
      congrArg (f c + ·) (smul_radialSecant f c r u)
  · simpa [polarChange, smul_smul, mul_assoc, norm_ne_zero_iff.mpr h] using
      congrArg (f c + ·) (smul_radialSecant f c r u)

@[simp] theorem polarChange_zero (f : E → F) (c u : E) :
    polarChange f (c, 0, u) = (f c, 0, ‖fderiv ℝ f c u‖⁻¹ • fderiv ℝ f c u) := by
  simp [polarChange]

/-- At a chart overlap the signed polar formula is smooth at every radius including zero.
The derivative of this smooth map also transports tangent representatives of normal frames. -/
theorem contDiffAt_polarChange {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [FiniteDimensional ℝ E] {f : E → G} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {c u : E} {r : ℝ}
    (hc : c ∈ s) (he : c + r • u ∈ s) (hv : radialSecant f c r u ≠ 0) :
    ContDiffAt ℝ ∞ (polarChange f) (c, r, u) := by
  have h := contDiffAt_radialSecant hs hf hc he
  exact (((hf c hc).contDiffAt (hs.mem_nhds hc)).comp _ contDiffAt_fst).prodMk
    ((contDiffAt_fst.comp _ contDiffAt_snd |>.mul (h.norm ℝ hv)).prodMk
      (((h.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul h))

private theorem radialSecant_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {c u : E} {r : ℝ} (hf : DifferentiableAt ℝ f c)
    (hg : DifferentiableAt ℝ g (f c)) (hv : radialSecant f c r u ≠ 0) :
    radialSecant g (f c) (polarChange f (c, r, u)).2.1 (polarChange f (c, r, u)).2.2 =
      ‖radialSecant f c r u‖⁻¹ • radialSecant (g ∘ f) c r u := by
  by_cases hr : r = 0
  · simp [hr, fderiv_comp c hg hf]
  · have hR : (polarChange f (c, r, u)).2.1 ≠ 0 := mul_ne_zero hr (norm_ne_zero_iff.mpr hv)
    have hbase := polarChange_blowdown f c r u
    change f c + _ = _ at hbase
    simp only [radialSecant, ite_eq_right hR, ite_eq_right hr, hbase, Function.comp_apply,
      smul_smul]
    simp [polarChange, radialSecant, hr]

/-- F l.388–390. The radial formulas satisfy the transition cocycle, also on the
exceptional face where it is the chain rule on directions. -/
theorem polarChange_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {c u : E} {r : ℝ} (hf : DifferentiableAt ℝ f c)
    (hg : DifferentiableAt ℝ g (f c)) (hv : radialSecant f c r u ≠ 0) :
    polarChange g (polarChange f (c, r, u)) = polarChange (g ∘ f) (c, r, u) := by
  let a := ‖radialSecant f c r u‖
  let w := radialSecant (g ∘ f) c r u
  have ha : 0 < a := norm_pos_iff.mpr hv
  have h := radialSecant_comp hf hg hv
  change (g (f c), r * a * ‖radialSecant g _ _ _‖, _) = (g (f c), r * ‖w‖, ‖w‖⁻¹ • w)
  change radialSecant g (polarChange f (c, r, u)).1 _ _ = a⁻¹ • w at h
  simp [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), smul_smul, mul_assoc, ha.ne']

/-- The identity transition fixes every signed radius and every unit direction. -/
theorem polarChange_id (c : E) (r : ℝ) {u : E} (hu : ‖u‖ = 1) :
    polarChange id (c, r, u) = (c, r, u) := by
  by_cases hr : r = 0 <;> simp [polarChange, radialSecant, hr, hu]

/-- Only the germ at the centre and the value at the second endpoint enter the lift. -/
theorem polarChange_congr {f g : E → F} {c u : E} {r : ℝ}
    (hc : f =ᶠ[𝓝 c] g) (he : f (c + r • u) = g (c + r • u)) :
    polarChange f (c, r, u) = polarChange g (c, r, u) := by
  simp only [polarChange, radialSecant, hc.eq_of_nhds, hc.fderiv_eq, he]

/-- F l.388–393. The inverse chart change recovers the signed radius and original unit
direction over every moving centre in the overlap, including its exceptional sphere. -/
theorem polarChange_left_inv (e : OpenPartialHomeomorph E F) {c u : E} {r : ℝ}
    (hc : c ∈ e.source) (he : c + r • u ∈ e.source) (hu : ‖u‖ = 1)
    (hf : DifferentiableAt ℝ e c) (hg : DifferentiableAt ℝ e.symm (e c)) :
    polarChange e.symm (polarChange e (c, r, u)) = (c, r, u) := by
  have hid : (⇑e.symm ∘ ⇑e) =ᶠ[𝓝 c] id :=
    Filter.mem_of_superset (e.open_source.mem_nhds hc) (fun _ hx => e.left_inv hx)
  have hderiv : (fderiv ℝ e.symm (e c)).comp (fderiv ℝ e c) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp c hg hf, hid.fderiv_eq, fderiv_id]
  have hd : Function.LeftInverse (fderiv ℝ e.symm (e c)) (fderiv ℝ e c) :=
    fun x => DFunLike.congr_fun hderiv x
  exact (polarChange_comp hf hg (radialSecant_ne_zero e.injOn hc he
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) hd.injective)).trans
    ((polarChange_congr hid (e.left_inv he)).trans (polarChange_id c r hu))

end ExoticS4.Annular
