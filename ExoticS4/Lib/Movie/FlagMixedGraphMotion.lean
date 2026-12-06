module

public import ExoticS4.Lib.Movie.FlagMixedGraphDensity
public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.FlagMultijetPerturbation

/-! # Supported genericity for a compact mixed graph chart

F l.599–601. The MM14/15 height tilt is realized by a small ambient
diffeomorphism on every outer-time slice. All source and height derivatives
on the active core are those of the actual displaced graph.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MixedGraph

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

/-- The embedded active sheet with the original planar coordinates and depth. -/
def graphTrack (H D : SheetParameters → ℝ) (z : SheetParameters) : ℝ × FlagAmbientSpace :=
  (z.1.1, ((z.1.2, z.2, H z), D z))

private def weights (w : ℝ × FlagAmbientSpace) : Coefficients →L[ℝ] ℝ :=
  let A := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  w.2.1.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A +
    w.2.1.2.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp A +
    (w.2.1.1 * w.2.1.1 / 2) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ

private def liftHeight : ℝ →L[ℝ] FlagAmbientSpace :=
  ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1), 0)

private theorem smooth_weights : ContDiff ℝ ∞ weights :=
  ((contDiff_snd.fst.fst.smul contDiff_const).add
    (contDiff_snd.fst.snd.fst.smul contDiff_const)).add
    (((contDiff_snd.fst.fst.mul contDiff_snd.fst.fst).div_const 2).smul contDiff_const)

private theorem lift_weights (H D : SheetParameters → ℝ) (a : Coefficients) (z : SheetParameters) :
    (graphTrack H D z).2 + liftHeight (weights (graphTrack H D z) a) =
      (graphTrack (tiltHeight H a) D z).2 := by
  ext <;> simp [graphTrack, tiltHeight, liftHeight, weights]
  ring

/-- One supported ambient motion makes the actual MM14/15 equations regular
and excludes a null double tangent throughout the compact graph core. Choose
the open support disjoint from the protected sheet to keep that sheet fixed.
The source graph and its depth need only lie in this chart (F l.599–601). -/
theorem exists_supported_mixedGraphMotion {H D : SheetParameters → ℝ}
    (hH : ContDiff ℝ ∞ H) (hD : ContDiff ℝ ∞ D) {K : Set SheetParameters} (hK : IsCompact K)
    {O : Set (ℝ × FlagAmbientSpace)} (hO : IsOpen O) (hKO : MapsTo (graphTrack H D) K O)
    (ht : O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ × FlagAmbientSpace → FlagAmbientSpace)
      (Φ : ℝ → FlagAmbientSpace
        ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯ FlagAmbientSpace),
      HasCompactSupport u ∧ tsupport u ⊆ O ∧ (∀ k ≤ 5, ∀ w, ‖iteratedFDeriv ℝ k u w‖ < ε) ∧
      (∀ s w, Φ s w = w + u (s, w)) ∧
      (∀ s w, (Φ s w).1.1 = w.1.1 ∧ (Φ s w).1.2.1 = w.1.2.1 ∧ (Φ s w).2 = w.2) ∧
      ContDiff ℝ ∞ (fun w : ℝ × FlagAmbientSpace => Φ w.1 w.2) ∧
      let H' (z : SheetParameters) := (Φ z.1.1 (graphTrack H D z).2).1.2.2
      ∀ p : DoubleParameters, (p, 0) ∈ K → (mixedJets H' p).1 = 0 →
        Surjective (fderiv ℝ (fullEquation H') (p, 0, p.2, H' (p, 0))) ∧
          iteratedDeriv 2 (fun x => H' ((p.1, x), 0)) p.2 ≠ 0 := by
  have htrack : ContDiff ℝ ∞ (graphTrack H D) := contDiff_fst.fst.prodMk
    ((contDiff_fst.snd.prodMk (contDiff_snd.prodMk hH)).prodMk hD)
  obtain ⟨b, hb, -, hbone, hbc, hbs⟩ :=
    (hK.image htrack.continuous).exists_contDiff_cutoff_eventuallyEq_one
    hO (mapsTo_iff_image_subset.mp hKO)
  let g (w : ℝ × FlagAmbientSpace) := b w • liftHeight.comp (weights w)
  have hg : ContDiff ℝ ∞ g := hb.smul (contDiff_const.clm_comp smooth_weights)
  have hs : tsupport g ⊆ tsupport b := closure_mono fun w hw hz => hw (by simp [g, hz])
  have hsmall := eventually_relative_diffeomorphisms_of_linearFamily 5 hg
    (hbc.isCompact.of_isClosed_subset isClosed_closure hs) ((hs.trans hbs).trans ht) hε
  have hgood := ae_regular_mixedJets_tiltHeight hH
  have hdense := Measure.dense_of_ae (μ := (Measure.addHaar : Measure Coefficients)) hgood
  obtain ⟨a, ⟨hbudget, Φ, hΦ, -, hsm⟩, hreg⟩ :=
    (hsmall.and_frequently (mem_closure_iff_frequently.mp (hdense 0))).exists
  have hsupport : tsupport (fun w => g w a) ⊆ tsupport g :=
    closure_mono fun w hw hz => hw (by simp [hz])
  have hcompact := hbc.isCompact.of_isClosed_subset isClosed_closure (hsupport.trans hs)
  have hcoords (s : ℝ) (w : FlagAmbientSpace) :
      (Φ s w).1.1 = w.1.1 ∧ (Φ s w).1.2.1 = w.1.2.1 ∧ (Φ s w).2 = w.2 := by
    rw [hΦ]
    simp [g, liftHeight]
  refine ⟨fun w => g w a, Φ, hcompact, hsupport.trans (hs.trans hbs), hbudget,
    hΦ, hcoords, hsm, ?_⟩
  dsimp only
  intro p hp hzero
  have heq : (fun z => (Φ z.1.1 (graphTrack H D z).2).1.2.2) =ᶠ[𝓝 (p, 0)] tiltHeight H a := by
    filter_upwards [htrack.continuous.continuousAt.tendsto.eventually
      (hbone _ (mem_image_of_mem _ hp))] with z hz
    rw [hΦ]
    change ((graphTrack H D z).2 + g (graphTrack H D z) a).1.2.2 = _
    have he : (graphTrack H D z).2 + g (graphTrack H D z) a =
        (graphTrack (tiltHeight H a) D z).2 := by
      simpa only [g, hz, one_smul, ContinuousLinearMap.comp_apply] using lift_weights H D a z
    exact congrArg (fun w : FlagAmbientSpace => w.1.2.2) he
  have hjet := mixedJets_eventuallyEq heq
  have hfirst := hjet.fun_comp Prod.fst
  have h := hreg p (hfirst.self_of_nhds.symm.trans hzero)
  have hH' : ContDiff ℝ ∞ (fun z => (Φ z.1.1 (graphTrack H D z).2).1.2.2) :=
    (hsm.comp htrack).fst.snd.snd
  have hr := (hfirst.fderiv_eq (𝕜 := ℝ)).symm ▸ h.1
  exact ⟨surjective_fullEquation hH' hr, (mixedJets_hessian hH' p.1 p.2) ▸
    (congrArg Prod.snd hjet.self_of_nhds).symm ▸ h.2⟩

end ExoticS4.Movie.MixedGraph
