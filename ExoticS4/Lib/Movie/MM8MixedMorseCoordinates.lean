module

public import TauCeti.Analysis.Calculus.Morse.Splitting
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# A common movie height and signed coordinate for a mixed branch

F l.587–601, S3-01b/c. Pull the separate sheet's defining function back to
the branch in a physical height chart. The two mixed minors construct the
signed source coordinate and the new movie height used by the MM8 exclusion.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM8Germ

open Filter Set TauCeti
open scoped ContDiff Topology

/-- For an actual pullback F((s,t),y), a nonzero fiber Hessian constructs
the signed Morse coordinate and a nonzero physical-height derivative makes
its critical value a new height at fixed outer time. The chart and its inverse
are smooth on open domains. Its one-dimensional Euclidean coordinate is read
at index zero. Orienting the separate equation can make the height increasing. -/
theorem exists_mixedMorseCoordinates {F : (ℝ × ℝ) × ℝ → ℝ} {W : Set ((ℝ × ℝ) × ℝ)}
    (hW : W ∈ 𝓝 0) (hF : ContDiffOn ℝ ∞ F W) (h0 : F 0 = 0)
    (hc : deriv (fun y => F (0, y)) 0 = 0)
    (hm : iteratedDeriv 2 (fun y => F (0, y)) 0 ≠ 0)
    (ht : fderiv ℝ F 0 ((0, 1), 0) ≠ 0) :
    ∃ (ψ : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ)
        ((ℝ × ℝ) × EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ))))
      (τ : ℝ × ℝ → ℝ) (e : ℝ), (e = 1 ∨ e = -1) ∧ 0 ∈ ψ.source ∧ ψ 0 = 0 ∧
      (∀ z, (ψ z).1 = z.1) ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∃ U ∈ 𝓝 0, ContDiffOn ℝ ∞ τ U) ∧ τ 0 = 0 ∧
      fderiv ℝ τ 0 (0, 1) = fderiv ℝ F 0 ((0, 1), 0) ∧ fderiv ℝ τ 0 (0, 1) ≠ 0 ∧
      ∀ z ∈ ψ.source, F z = τ z.1 + e * (ψ z).2 ⟨0, by simp⟩ ^ 2 :=
  have hcrit : fderiv ℝ (fun y => F (0, y)) 0 = 0 :=
    ContinuousLinearMap.ext fun y => by simp [hc]
  have hH := isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero.mpr hm
  let ⟨b, U, hU, hU0, hb0, hb, hmem, hbc, _⟩ := exists_vertical_critical_section_of_contDiffOn
    (n := ∞) (f := F) (a := 0) (c := 0) hW (by simpa using hF) hcrit hH (by simp)
  have hH' : (fderiv ℝ (fderiv ℝ (fun y => F (0, y))) (b 0)).IsInvertible := hb0 ▸ hH
  have hW' : W ∈ 𝓝 ((0 : ℝ × ℝ), b 0) := by simpa [hb0, Prod.mk_zero_zero] using hW
  have hOrder : (∞ : ℕ∞ω) + 2 = ∞ := by simp [show (2 : ℕ∞ω) = 1 + 1 from rfl, ← add_assoc]
  have norm := exists_normalized_splitting_chart_of_contDiffOn (n := ⊤) hW'
    (by simpa only [hOrder] using hF) hU hU0 (by simpa only [hOrder] using hb) hbc hH' (by simp)
  let ⟨ψ, U', V, _, _, hU'0, hV0, _, hsrc, _, hbase, hcenter, _, hψ, hψi, hform⟩ := norm
  let τ (p : ℝ × ℝ) := F (p, b p)
  have hτ : ContDiffOn ℝ ∞ τ U := hF.comp (contDiffOn_id.prodMk hb) hmem
  have hFD := (hF.contDiffAt hW').differentiableAt (by simp)
  have hD := hFD.hasFDerivAt.comp_graph_of_fderiv_right_eq_zero
    ((hb.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)) (hbc 0 hU0)
  have ht' : fderiv ℝ τ 0 (0, 1) = fderiv ℝ F 0 ((0, 1), 0) := by
    simpa [hb0, Prod.mk_zero_zero] using DFunLike.congr_fun hD.fderiv (0, 1)
  let e : ℝ := if 0 < morseIndex (fun y => F (0, y)) (b 0) then -1 else 1
  have hes : e = 1 ∨ e = -1 := by grind
  have hψ0 : ψ 0 = 0 := by simpa [hb0, Prod.mk_zero_zero] using hcenter 0
  have hsource : 0 ∈ ψ.source := hsrc ▸ ⟨hU'0, by simpa [hb0] using hV0⟩
  letI : Unique (Fin (Module.finrank ℝ ℝ)) := by rw [Module.finrank_self]; infer_instance
  ⟨ψ, τ, e, hes, hsource, hψ0, hbase, hψ, hψi, ⟨U, hU.mem_nhds hU0, hτ⟩,
    by simpa [τ, hb0, Prod.mk_zero_zero] using h0, ht', ht'.trans_ne ht, fun z hz => by
      simpa only [Fintype.sum_unique, Subsingleton.elim (default : Fin (Module.finrank ℝ ℝ))
        ⟨0, by simp⟩, τ, e] using hform z hz⟩

end ExoticS4.Movie.MM8Germ
