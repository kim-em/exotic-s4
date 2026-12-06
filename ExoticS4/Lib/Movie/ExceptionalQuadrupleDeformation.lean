module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleStills
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# The first jets of MM10 deformations

F l.599–601 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
Interpolation of lifted sheet charts retains the entire first jet at the
quadruple point. An implicit event with an invertible transverse derivative
inherits the first jet of the affine event. Strict inequalities between
first-order tracks persist on a common small time window.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Filter Set
open scoped ContDiff Topology unitInterval

/-- Interpolate from actual sheet charts to a first-order model. -/
def deformSheet {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (actual model : E → F) (u : ℝ) (z : E) : F :=
  actual z + u • (model z - actual z)

@[simp] theorem deformSheet_zero {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (actual model : E → F) (z : E) : deformSheet actual model 0 z = actual z := by
  simp [deformSheet]

@[simp] theorem deformSheet_one {E F : Type*} [AddCommGroup F] [Module ℝ F]
    (actual model : E → F) (z : E) : deformSheet actual model 1 z = model z := by
  simp [deformSheet, add_sub_cancel]

/-- The deformation is smooth jointly in the new and old parameters. -/
theorem smooth_deformSheet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {actual model : E → F} (ha : ContDiff ℝ ∞ actual) (hm : ContDiff ℝ ∞ model) :
    ContDiff ℝ ∞ (fun z : ℝ × E => deformSheet actual model z.1 z.2) := by
  fun_prop [deformSheet]

/-- A common derivative of the actual and affine sheets is unchanged
throughout the deformation. This applies also to coordinate projections. -/
theorem hasFDerivAt_deformSheet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {actual model : E → F} {L : E →L[ℝ] F} {z : E}
    (ha : HasFDerivAt actual L z) (hm : HasFDerivAt model L z) (u : ℝ) :
    HasFDerivAt (deformSheet actual model u) L z := by
  change HasFDerivAt (actual + u • (model - actual)) L z
  simpa only [sub_self, smul_zero, add_zero] using
    ha.add ((hm.sub ha).const_smul u)

/-- Equal sheet values at the quadruple point are retained, in particular
for the four projected sheets with distinct depths. -/
theorem deformSheet_eq_of_eq {E F : Type*} [AddCommGroup F] [Module ℝ F]
    {actual model : E → F} {z : E} (h : actual z = model z) (u : ℝ) :
    deformSheet actual model u z = model z := by
  simp [deformSheet, h]

/-- IFT comparison for two incidence equations with a common first jet.
The parameter `P` can include both outer time and chosen still height.
The two actual implicit solutions are unique as germs and have the same
first jet. -/
theorem exists_implicitGraphs_sameJet {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {actual model : P × E → F}
    (ha : ContDiffAt ℝ ∞ actual 0) (hm : ContDiffAt ℝ ∞ model 0)
    (ha₀ : actual 0 = 0) (hm₀ : model 0 = 0)
    (hjet : fderiv ℝ actual 0 = fderiv ℝ model 0)
    (hinv : (fderiv ℝ model 0 ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible) :
    ∃ a b : P → E, a 0 = 0 ∧ b 0 = 0 ∧ ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ z : P × E in 𝓝 0, actual z = 0 ↔ a z.1 = z.2) ∧
      (∀ᶠ z : P × E in 𝓝 0, model z = 0 ↔ b z.1 = z.2) ∧
      fderiv ℝ a 0 = fderiv ℝ b 0 := by
  have haInv : (fderiv ℝ actual 0 ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := hjet ▸ hinv
  let a := ha.implicitFunction (by simp) haInv
  let b := hm.implicitFunction (by simp) hinv
  refine ⟨a, b, ha.implicitFunction_apply_self (by simp) haInv,
    hm.implicitFunction_apply_self (by simp) hinv, ha.contDiffAt_implicitFunction (by simp) haInv,
    hm.contDiffAt_implicitFunction (by simp) hinv, ?_, ?_, ?_⟩
  · simpa only [ha₀] using ha.eventually_apply_eq_iff_implicitFunction (by simp) haInv
  · simpa only [hm₀] using hm.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  · calc
      fderiv ℝ a 0 = -(fderiv ℝ actual 0 ∘L ContinuousLinearMap.inr ℝ P E).inverse ∘L
          (fderiv ℝ actual 0 ∘L ContinuousLinearMap.inl ℝ P E) :=
        (ha.hasStrictFDerivAt_implicitFunction (by simp) haInv).hasFDerivAt.fderiv
      _ = _ := hjet ▸ (hm.hasStrictFDerivAt_implicitFunction (by simp) hinv).hasFDerivAt.fderiv.symm

/-- Strictly ordered slopes of coincident tracks persist on both sides of a
common small window for every member of a compact deformation interval.
Use the track difference for the height of two R3 events or for the source
coordinates of two crossings in a chosen still (F l.599–601). -/
theorem eventually_orderedTracks {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ u ∈ I, f (u, 0) = g (u, 0))
    (hslope : ∀ u ∈ I, deriv (fun s => f (u, s)) 0 < deriv (fun s => g (u, s)) 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ I,
      (0 < s → f (u, s) < g (u, s)) ∧ (s < 0 → g (u, s) < f (u, s)) := by
  let d (z : ℝ × ℝ) := g z - f z
  have hd : ContDiff ℝ ∞ d := hg.sub hf
  obtain ⟨D, hD, heq⟩ := ContDiff.exists_contDiff_sub_eq_smul (k := ⊤) (by simpa using hd)
  have hs (u : ℝ) : HasDerivAt (fun s => d (u, s) - d (u, 0)) (D (u, 0)) 0 := by
    have hslice (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
        DifferentiableAt ℝ (fun s => F (u, s)) 0 :=
      (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
    have hprod := (hasDerivAt_id (0 : ℝ)).mul (hslice D hD).hasDerivAt
    change HasDerivAt (fun s => s * D (u, s)) _ _ at hprod
    simpa only [heq, smul_eq_mul, id_eq, one_mul, zero_mul, add_zero] using hprod
  have hpos (u : ℝ) (hu : u ∈ I) : 0 < D (u, 0) := by
    have hslice (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
        DifferentiableAt ℝ (fun s => F (u, s)) 0 :=
      (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
    have hdu := hslice g hg
    have hfu := hslice f hf
    rw [(hs u).unique ((hdu.hasDerivAt.sub hfu.hasDerivAt).sub_const (d (u, 0)))]
    exact sub_pos.mpr (hslope u hu)
  have heventual : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ I, 0 < D (u, s) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      ((hD.continuous.comp continuous_swap).continuousAt (x := (0, u))).eventually
        (lt_mem_nhds (hpos u hu))
  filter_upwards [heventual] with s h u hu
  have hIdentity : g (u, s) - f (u, s) = s * D (u, s) := by
    simpa only [d, hzero u hu, sub_self, sub_zero, smul_eq_mul] using heq u s
  exact ⟨fun hp => sub_pos.mp (hIdentity.symm ▸ mul_pos hp (h u hu)),
    fun hn => sub_neg.mp (hIdentity.symm ▸ mul_neg_of_neg_of_pos hn (h u hu))⟩

/-- The spacetime quadruple rank test also holds at `r = 0`, where one
labelled R3 event is absent on both sides. Thus quadruple rank and pairwise
still transversality alone do not give the MM10 chamber (F l.599–601). -/
theorem heightSlope_zero_no_triple₂ (m s t : ℝ) (hs : s ≠ 0) (p : Plane) :
    ¬ ∀ j : Fin 4, j ≠ 2 → heightSlopeEquation m 0 s t j p = 0 := by
  intro h
  have hy := h 0 (by decide)
  have hx := h 1 (by decide)
  have hlast := h 3 (by decide)
  simp only [heightSlopeEquation, sheetEquation] at hx hy hlast
  rw [hx, hy] at hlast
  exact hs (by linarith)

end ExoticS4.Movie.ExceptionalQuadruple
