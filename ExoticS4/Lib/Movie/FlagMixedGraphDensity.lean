module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import all TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-! # Generic mixed Morse passage at a vertical second sheet

F l.599–601, MM14/15. In projected coordinates the active sheet has height
`H(s,x,y)` and the other sheet is `y=0`. A height tilt and one quadratic
term prescribe both spatial derivatives and the double-curve Hessian.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MixedGraph

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

/-- Outer time and the first planar coordinate of the active sheet. -/
abbrev DoubleParameters := ℝ × ℝ
/-- A spacetime source coordinate `((s,x),y)`. -/
abbrev SheetParameters := DoubleParameters × ℝ
/-- The two height tilts and the quadratic coefficient. -/
abbrev Coefficients := (ℝ × ℝ) × ℝ

private def xDir : SheetParameters := ((0, 1), 0)
private def yDir : SheetParameters := ((0, 0), 1)
private def along (v : SheetParameters) (H : SheetParameters → ℝ) (z : SheetParameters) :=
  fderiv ℝ H z v

private theorem smooth_along {H : SheetParameters → ℝ} (h : ContDiff ℝ ∞ H) (v : SheetParameters) :
    ContDiff ℝ ∞ (along v H) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The two actual critical equations and the second height derivative along
the fixed-time projected double curve `y=0` (F l.599–601). -/
def mixedJets (H : SheetParameters → ℝ) (p : DoubleParameters) : Coefficients :=
  let vx : SheetParameters := ((0, 1), 0)
  let vy : SheetParameters := ((0, 0), 1)
  ((fderiv ℝ H (p, 0) vx, fderiv ℝ H (p, 0) vy),
    fderiv ℝ (fun z => fderiv ℝ H z vx) (p, 0) vx)

/-- The local height perturbation of the active graph (F l.599–601, MM14/15).
The straightened second sheet is kept fixed. -/
def tiltHeight (H : SheetParameters → ℝ) (a : Coefficients) (z : SheetParameters) : ℝ :=
  H z + a.1.1 * z.1.2 + a.1.2 * z.2 + a.2 / 2 * (z.1.2 * z.1.2)

private def px : SheetParameters →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ DoubleParameters ℝ)

private def py : SheetParameters →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ DoubleParameters ℝ

private theorem along_tiltHeight {H : SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H)
    (a : Coefficients) (z v : SheetParameters) :
    along v (tiltHeight H a) z =
      along v H z + (a.1.1 + a.2 * z.1.2) * v.1.2 + a.1.2 * v.2 := by
  have hx := px.hasFDerivAt (x := z)
  have hy := py.hasFDerivAt (x := z)
  have hd := (((hH.differentiable (by simp) z).hasFDerivAt.add
    (hx.const_mul a.1.1)).add (hy.const_mul a.1.2)).add ((hx.mul hx).const_mul (a.2 / 2))
  change fderiv ℝ (tiltHeight H a) z v = _
  rw [show fderiv ℝ (tiltHeight H a) z = _ from hd.fderiv]
  simp [along, px, py]
  ring

/-- The change of all three actual jets in one coefficient family. Values of
the quadratic coefficient are independent of the two gradients at any point. -/
theorem mixedJets_tiltHeight {H : SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H)
    (a : Coefficients) (p : DoubleParameters) :
    mixedJets (tiltHeight H a) p =
      mixedJets H p + ((a.1.1 + p.2 * a.2, a.1.2), a.2) := by
  have hx (z : SheetParameters) : along xDir (tiltHeight H a) z =
      along xDir H z + a.1.1 + a.2 * px z := by
    rw [along_tiltHeight hH]
    simp [xDir, px, add_assoc]
  have hy (z : SheetParameters) : along yDir (tiltHeight H a) z = along yDir H z + a.1.2 := by
    simp [along_tiltHeight hH, yDir]
  have hD := ((((smooth_along hH xDir).differentiable (by simp) (p, 0)).hasFDerivAt.add_const
    a.1.1).add (px.hasFDerivAt.const_mul a.2))
  have hxx : along xDir (along xDir (tiltHeight H a)) (p, 0) =
      along xDir (along xDir H) (p, 0) + a.2 := by
    rw [funext hx]
    change fderiv ℝ _ _ xDir = _
    rw [show fderiv ℝ (fun x => along xDir H x + a.1.1 + a.2 * px x) (p, 0) = _ from hD.fderiv]
    simp [along, xDir, px]
  exact Prod.ext (Prod.ext (by
    simpa [mixedJets, along, xDir, px, add_assoc, mul_comm] using hx (p, 0))
    (hy (p, 0))) hxx

/-- The mixed jets agree on a neighborhood of a double parameter when the
underlying spacetime heights agree as germs. This also transfers the derivative
of the two critical equations along the double parameters (F l.599–601). -/
theorem mixedJets_eventuallyEq {H G : SheetParameters → ℝ} {p : DoubleParameters}
    (h : H =ᶠ[𝓝 (p, 0)] G) : mixedJets H =ᶠ[𝓝 p] mixedJets G := by
  have hd (v : SheetParameters) : (fun z => fderiv ℝ H z v) =ᶠ[𝓝 (p, 0)] fun z => fderiv ℝ G z v :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ e => DFunLike.congr_fun e v
  have hxx := (hd ((0, 1), 0)).fderiv (𝕜 := ℝ)
  have hc : Tendsto (fun q : DoubleParameters => (q, (0 : ℝ))) (𝓝 p) (𝓝 (p, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hc.eventually (hd ((0, 1), 0)), hc.eventually (hd ((0, 0), 1)),
    hc.eventually hxx] with z hx hy h₂
  exact Prod.ext (Prod.ext hx hy) (DFunLike.congr_fun h₂ ((0, 1), 0))

private theorem smooth_mixedJets {H : SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (mixedJets H) :=
  (((smooth_along hH xDir).prodMk (smooth_along hH yDir)).prodMk
    (smooth_along (smooth_along hH xDir) xDir)).comp (contDiff_id.prodMk contDiff_const)

private def shear (x : ℝ) : Coefficients →L[ℝ] Coefficients :=
  let A := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let c := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp A + x • c).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp A)).prod c)

private theorem surjective_shear (x : ℝ) : Surjective (shear x) :=
  fun ⟨⟨u,v⟩,w⟩ => ⟨((u - x * w, v), w), Prod.ext (Prod.ext (sub_add_cancel _ _) rfl) rfl⟩

/-- Almost every height perturbation in the displayed three-parameter family
makes every mixed critical passage transverse and avoids the MM15 null wall,
simultaneously throughout the graph (F l.599–601). -/
theorem ae_regular_mixedJets_tiltHeight {H : SheetParameters → ℝ} (hH : ContDiff ℝ ∞ H) :
    ∀ᵐ a : Coefficients ∂Measure.addHaar, ∀ p : DoubleParameters,
      (mixedJets (tiltHeight H a) p).1 = 0 →
      Surjective (fderiv ℝ (fun q => (mixedJets (tiltHeight H a) q).1) p) ∧
        (mixedJets (tiltHeight H a) p).2 ≠ 0 := by
  let F (z : DoubleParameters × Coefficients) := mixedJets (tiltHeight H z.2) z.1
  let first := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  have hF : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞
      (fun z : DoubleParameters × Coefficients => mixedJets (tiltHeight H z.2) z.1)
    simp_rw [mixedJets_tiltHeight hH]
    exact ((smooth_mixedJets hH).comp contDiff_fst).add
      (((contDiff_snd.fst.fst.add (contDiff_fst.snd.mul contDiff_snd.snd)).prodMk
        contDiff_snd.fst.snd).prodMk contDiff_snd.snd)
  have hR (z : DoubleParameters × Coefficients) : Surjective (fderiv ℝ F z) := by
    have hd : HasFDerivAt (fun b => F (z.1, b)) (shear z.1.2) z.2 := by
      have he : (fun b => F (z.1, b)) = fun b => mixedJets H z.1 + shear z.1.2 b :=
        funext fun b => mixedJets_tiltHeight hH b z.1
      rw [he]
      exact (shear z.1.2).hasFDerivAt.const_add _
    have hs := fderiv_slice_right (hF.differentiable (by simp) z)
    exact Function.Surjective.of_comp (f := ⇑(fderiv ℝ F z)) (g := ⇑(ContinuousLinearMap.inr ℝ _ _))
      (show Surjective ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ _ _)) from
        (hd.fderiv.symm.trans hs) ▸ surjective_shear z.1.2)
  have hFirst : ContDiff ℝ ∞ (first ∘ F) := first.contDiff.comp hF
  have hp (z : DoubleParameters × Coefficients) : Surjective (fderiv ℝ (first ∘ F) z) := by
    rw [(first.hasFDerivAt.comp z (hF.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact (show Surjective first from fun w => ⟨(w, 0), rfl⟩).comp (hR z)
  have reg := ae_isRegularParameterOn Measure.addHaar (f := first ∘ F) (U := univ) (c := 0)
    (fun _ _ _ => hFirst.contDiffAt) (fun z _ _ => hp z) (by simp)
  have bad := ae_isRegularParameterOn Measure.addHaar (f := F) (U := univ) (c := 0)
    (fun _ _ _ => hF.contDiffAt) (fun z _ _ => hR z) (by simp)
  filter_upwards [reg, bad] with a ha hb
  intro p he
  have h₁ := ha p (mem_univ _) he
  have hslice := fderiv_slice_left (hFirst.differentiable (by simp) (p, a))
  refine ⟨hslice.symm ▸ h₁, fun hzero => ?_⟩
  have hs := hb p (mem_univ _) (Prod.ext he hzero)
  have dim := LinearMap.finrank_le_finrank_of_surjective
    (f := ((fderiv ℝ F (p, a)).comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap) hs
  simp [DoubleParameters, Coefficients, Module.finrank_prod] at dim

private theorem deriv_doubleLine {H : SheetParameters → ℝ} (h : ContDiff ℝ ∞ H) (s x : ℝ) :
    deriv (fun u => H ((s, u), 0)) x = along xDir H ((s, x), 0) :=
  ((h.differentiable (by simp) ((s, x), 0)).hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_const x s).prodMk (hasDerivAt_id x)).prodMk (hasDerivAt_const x (0 : ℝ)))).deriv

/-- The quadratic entry is the actual Hessian of height along the fixed-time
projected double curve (F l.599–601, MM15). -/
theorem mixedJets_hessian {H : SheetParameters → ℝ} (h : ContDiff ℝ ∞ H) (s x : ℝ) :
    (mixedJets H (s, x)).2 = iteratedDeriv 2 (fun u => H ((s, u), 0)) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_doubleLine h s),
    deriv_doubleLine (smooth_along h xDir) s x]
  rfl

/-- The five equations in the independent sheet coordinates
`((s,x),(y,(X,T)))`. The two graphs project to `(x,y,H)` and `(X,0,T)`.
The first two entries test criticality on the first sheet. -/
def fullEquation (H : SheetParameters → ℝ)
    (z : DoubleParameters × (ℝ × (ℝ × ℝ))) : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) :=
  let v := (z.1, z.2.1)
  ((fderiv ℝ H v ((0, 1), 0), fderiv ℝ H v ((0, 0), 1)),
    (z.2.1, z.2.2.1 - z.1.2, z.2.2.2 - H v))

/-- Regularity of the two reduced critical equations gives full rank of the
five actual equations at the corresponding two-sheet configuration (F l.599–601). -/
theorem surjective_fullEquation {H : SheetParameters → ℝ} (h : ContDiff ℝ ∞ H)
    {p : DoubleParameters} (hr : Surjective (fderiv ℝ (fun q => (mixedJets H q).1) p)) :
    Surjective (fderiv ℝ (fullEquation H) (p, 0, p.2, H (p, 0))) := by
  let N := ℝ × (ℝ × ℝ)
  let q₀ := (p, (0 : N))
  let src (z : DoubleParameters × N) : SheetParameters := (z.1, z.2.1)
  let grad (z : DoubleParameters × N) := (along xDir H (src z), along yDir H (src z))
  let e (z : DoubleParameters × N) := (z.1, z.2.1, z.1.2 + z.2.2.1, H (src z) + z.2.2.2)
  have hsrc : ContDiff ℝ ∞ src := contDiff_fst.prodMk contDiff_snd.fst
  have hgrad : ContDiff ℝ ∞ grad :=
    ((smooth_along h xDir).prodMk (smooth_along h yDir)).comp hsrc
  have hF : ContDiff ℝ ∞ (fullEquation H) := hgrad.prodMk
    (contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.sub contDiff_fst.snd).prodMk
      (contDiff_snd.snd.snd.sub (h.comp hsrc))))
  have he : ContDiff ℝ ∞ e := contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    ((contDiff_fst.snd.add contDiff_snd.snd.fst).prodMk ((h.comp hsrc).add contDiff_snd.snd.snd)))
  have hcomp : fullEquation H ∘ e = fun z => (grad z, z.2) := by
    funext z
    simp [fullEquation, e, src, grad, xDir, yDir, along]
  have htotal : Surjective (fderiv ℝ (fullEquation H ∘ e) q₀) := by
    rw [hcomp, ((hgrad.differentiable (by simp) q₀).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
    intro w
    obtain ⟨v,hv⟩ := hr (w.1 - fderiv ℝ (fun n => grad (p, n)) 0 w.2)
    refine ⟨(v, w.2), Prod.ext ?_ rfl⟩
    change fderiv ℝ grad q₀ (v, w.2) = w.1
    rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
      (hgrad.differentiable (by simp) q₀)]
    exact sub_add_cancel w.1 _ ▸ congrArg (fun u => u + fderiv ℝ (fun n => grad (p, n)) 0 w.2) hv
  rw [fderiv_comp q₀ (hF.differentiable (by simp) _) (he.differentiable (by simp) _)] at htotal
  have he₀ : e q₀ = (p, 0, p.2, H (p, 0)) := by simp [e, q₀, src, N]
  rw [← he₀]
  exact Function.Surjective.of_comp (f := ⇑(fderiv ℝ (fullEquation H) (e q₀)))
    (g := ⇑(fderiv ℝ e q₀)) htotal

/-- Conversely the five-equation physical passage forces full rank of the
gradient restricted to the double. An infinitesimal lift of an arbitrary
gradient with zero projection difference must have zero normal velocity
on the first sheet (F l.599–601, MM14/15). -/
theorem surjective_fullEquation_iff {H : SheetParameters → ℝ} (h : ContDiff ℝ ∞ H)
    (p : DoubleParameters) :
    Surjective (fderiv ℝ (fullEquation H) (p, 0, p.2, H (p, 0))) ↔
      Surjective (fderiv ℝ (fun q => (mixedJets H q).1) p) :=
  let N := ℝ × (ℝ × ℝ)
  let q : DoubleParameters × N := (p, 0, p.2, H (p, 0))
  let G (w : SheetParameters) := (along xDir H w, along yDir H w)
  have dG : HasFDerivAt G (fderiv ℝ G (p, 0)) (p, 0) :=
    (((smooth_along h xDir).prodMk (smooth_along h yDir)).differentiable
      (by simp) (p, 0)).hasFDerivAt
  have dS := (hasFDerivAt_fst (p := q) (𝕜 := ℝ)).prodMk
    (hasFDerivAt_snd (p := q) (𝕜 := ℝ)).fst
  have dF := (dG.comp q dS).prodMk ((hasFDerivAt_snd (p := q) (𝕜 := ℝ)).fst.prodMk
    (((hasFDerivAt_snd (p := q) (𝕜 := ℝ)).snd.fst.sub
      (hasFDerivAt_fst (p := q) (𝕜 := ℝ)).snd).prodMk
      ((hasFDerivAt_snd (p := q) (𝕜 := ℝ)).snd.snd.sub
        (((h.differentiable (by simp) (p, 0)).hasFDerivAt).comp q dS))))
  have dR := dG.comp (f := fun b : DoubleParameters => (b, (0 : ℝ))) p
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : ℝ) p))
  ⟨fun hr g =>
    let ⟨w, hw⟩ := hr (g, 0)
    have D : fderiv ℝ (fullEquation H) q = _ := dF.fderiv
    have R : fderiv ℝ (fun b => (mixedJets H b).1) p =
        (fderiv ℝ G (p, 0)).comp ((ContinuousLinearMap.id ℝ DoubleParameters).prod 0) := dR.fderiv
    have eqTot := (DFunLike.congr_fun D w).symm.trans hw
    have he : (fderiv ℝ G (p, 0)) (w.1, w.2.1) = g := by
      simpa using congrArg Prod.fst eqTot
    have hn : w.2.1 = 0 := by
      simpa using congrArg (fun z : DoubleParameters × N => z.2.1) eqTot
    ⟨w.1, (DFunLike.congr_fun R w.1).trans (by simpa [hn] using he)⟩,
    surjective_fullEquation h⟩

end ExoticS4.Movie.MixedGraph
