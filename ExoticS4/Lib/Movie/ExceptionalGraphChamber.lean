module

public import ExoticS4.Lib.Movie.ExceptionalGraphDeformation
public import ExoticS4.Lib.Movie.ExceptionalModelFamily

/-!
# An MM10 chamber path on common lifted graph charts

F lines 587–601 and Bar-Natan Fig. 12. The affine endpoint records the
actual first jet, including all depth offsets. At positive scale this path
is the original germ under a dilation of its graph coordinates.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalGraphDeformation

open Set Filter
open scoped ContDiff Topology unitInterval

/-- Four lifted graphs, each over the same outer time, height and braid
coordinate and with values in (lateral position, depth). -/
abbrev FourGraphs := ℝ × (ℝ × ℝ) → Fin 4 → ℝ × ℝ

/-- Insert the graph sheets in the order of the repository's projected flag. -/
def charts (f : FourGraphs) : ExceptionalModel.Charts :=
  ⟨4, fun s i p => (((f (s, p) i).1, p.2, p.1), (f (s, p) i).2)⟩

/-- Germs with a fixed lifted first jet. The rank and slope tests at the
central point are thus unchanged along a path in this chamber. -/
def SameJet (f : FourGraphs) (C : ExceptionalModel.Charts) : Prop :=
  ∃ g : FourGraphs, C = charts g ∧ ContDiff ℝ ∞ g ∧ g 0 = f 0 ∧
    fderiv ℝ g 0 = fderiv ℝ f 0

/-- The derivative of the averaged derivative contributes zero at the
center because it is evaluated on the zero displacement. -/
theorem rescale_fderiv_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (v : ℝ) :
    fderiv ℝ (rescale f v) 0 = fderiv ℝ f 0 := by
  have h : ContDiff ℝ ∞ (fun z : E => hadamardFactor f 0 (v • z)) :=
    (hf.contDiff_hadamardFactor f 0).comp (contDiff_const.smul contDiff_id)
  change fderiv ℝ (fun y => f 0 + hadamardFactor f 0 (v • y) y) 0 = _
  simpa using (((h.differentiable (by simp) 0).hasFDerivAt.clm_apply
    (hasFDerivAt_id (0 : E))).const_add (f 0)).fderiv

/-- The actual four graphs deform to their affine first jets in the given
sheet order. The supported representative below agrees on a common germ. -/
def tangentChamberPath (f : FourGraphs) (hf : ContDiff ℝ ∞ f) :
    ExceptionalModel.ChamberPath (SameJet f) (charts (fun z => f 0 + fderiv ℝ f 0 z)) where
  sheet u := (charts (rescale f (1 - (u : ℝ)))).sheet
  smooth u i := by
    have h := (smooth_rescale hf).comp
      (contDiff_const.prodMk (contDiff_id (E := ℝ × (ℝ × ℝ))) :
        ContDiff ℝ ∞ (fun z => (1 - (u : ℝ), z)))
    exact (((contDiff_apply ℝ _ i).comp h).fst.prodMk
      (contDiff_snd.snd.prodMk contDiff_snd.fst)).prodMk (((contDiff_apply ℝ _ i).comp h).snd)
  continuous i := by
    have h : Continuous (fun z : I × (ℝ × (ℝ × ℝ)) => rescale f (1 - (z.1 : ℝ)) z.2 i) :=
      (continuous_apply i).comp ((smooth_rescale hf).continuous.comp
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd))
    exact (h.fst.prodMk (continuous_snd.snd.snd.prodMk continuous_snd.snd.fst)).prodMk h.snd
  stays u := ⟨_, rfl, (smooth_rescale hf).comp (contDiff_const.prodMk contDiff_id),
    by simp [rescale], rescale_fderiv_zero hf _⟩
  at_model := by
    simp [charts]

/-- At deformation parameter zero the sheets are exactly the original lifts. -/
@[simp] theorem tangentChamberPath_initial (f : FourGraphs) (hf : ContDiff ℝ ∞ f) :
    (tangentChamberPath f hf).charts 0 = charts f := by
  simp [ExceptionalModel.ChamberPath.charts, tangentChamberPath, charts, rescale_one hf]

/-- For any prescribed open support the path of actual lifted charts has one
compactly supported representative, stationary on its exterior. Every sheet
agrees on the same open germ, uniformly in the deformation parameter. -/
theorem exists_supported_chamber_representative (f : FourGraphs) (hf : ContDiff ℝ ∞ f)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ χ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      (∀ z ∉ tsupport χ, ∀ u, supported χ f u z = f z) ∧
      ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 0, ∀ (u : I) (i : Fin 4),
        (charts (supported χ f u)).sheet z.1 i z.2 =
          ((tangentChamberPath f hf).charts u).sheet z.1 i z.2 := by
  obtain ⟨χ, hc, _, hK, hKU, hone, hout⟩ := exists_supported (F := Fin 4 → ℝ × ℝ) hU hU0
  exact ⟨χ, hc, hK, hKU, fun z hz => hout z hz f hf, hone.mono fun z hz u i =>
    congrArg (fun p : Fin 4 → ℝ × ℝ => (((p i).1, z.2.2, z.2.1), (p i).2)) (hz f u)⟩

end ExoticS4.Movie.ExceptionalGraphDeformation
