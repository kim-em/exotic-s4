/-
Arbitrary ambient isotopies factor into ball-supported motions (F l.587-601).
-/
module
public import ExoticS4.Lib.Movie.FragmentationCover

/-!
# Fragmentation of an arbitrary ambient isotopy

Retiming gives a smooth real-parameter family. The finite spatial construction
then gives an open time-diagonal neighbourhood; finite subdivision and endpoint
telescoping assemble the exact supported factor list.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Movie
open Set Metric Function unitInterval
open scoped Manifold ContDiff Topology
variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Retiming supplies boundaryless smooth parameters without changing the endpoint. -/
theorem exists_real_quotient_family (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    ∃ (Ψ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
      (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X),
      Ψ.final = Φ.final ∧
      ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
        (fun q : FragmentParameter × X => R q.1 q.2) ∧
      (∀ t : ℝ, R (t, t) = Diffeomorph.refl (𝓡 4) X ∞) ∧
      (∀ a b : I, (timeIncrement Ψ a b).final = R ((a : ℝ), (b : ℝ))) ∧
      ∀ p x, (∀ t, Φ (t, x) = x) → R p x = x := by
  obtain ⟨ρ, c, hρ₀, hρ₁, -, hslice, hreal, hinv⟩ := Φ.exists_reparam_timeSlice_eq_comp le_rfl
  let R (p : FragmentParameter) := (Φ.timeSlice (c p.1)).symm.trans (Φ.timeSlice (c p.2))
  refine ⟨Φ.reparam ρ, R, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [TauCeti.Diffeotopy.final_reparam, hρ₀, hρ₁,
      TauCeti.Diffeotopy.timeSlice_zero, Diffeomorph.symm_refl,
      Diffeomorph.refl_trans, ← TauCeti.Diffeotopy.final_def]
  · have ha : ContMDiff (FragmentModel.prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun q : FragmentParameter × X => q.1.1) :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    have hb : ContMDiff (FragmentModel.prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        (fun q : FragmentParameter × X => q.1.2) :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    simpa only [R, Diffeomorph.coe_trans, comp_def, TauCeti.Diffeotopy.timeSlice_apply,
      TauCeti.Diffeotopy.symm_timeSlice_apply] using
      hreal.comp (hb.prodMk (hinv.comp (ha.prodMk contMDiff_snd)))
  · exact fun t => Diffeomorph.symm_trans_self _
  · exact fun a b => (timeIncrement_final (Φ.reparam ρ) a b).trans
      (congrArg₂ (fun d e : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X => d.symm.trans e) (hslice a) (hslice b))
  · exact fun p x hx => by
      simpa only [R, Diffeomorph.coe_trans, comp_apply, TauCeti.Diffeotopy.timeSlice_apply,
        TauCeti.Diffeotopy.symm_timeSlice_apply,
        Φ.symm_apply_eq_self_iff.mpr (hx (c p.1))] using hx (c p.2)

/-- Endpoints of supported lists compose in their actual application order. -/
theorem SupportedMotion.composite_append_final
    (L M : List (SupportedMotion X o)) :
    (SupportedMotion.composite (L ++ M)).final =
      (SupportedMotion.composite L).final.trans (SupportedMotion.composite M).final := by
  induction L with
  | nil => simp [SupportedMotion.composite]
  | cons a L ih => simp only [List.cons_append, SupportedMotion.composite,
      TauCeti.Diffeotopy.final_trans, ih, Diffeomorph.trans_assoc]

/-- Every ambient isotopy on the closed manifold has a finite supported factorization,
protecting every point which the supplied isotopy fixes throughout time. -/
theorem exists_supported_factorization (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    ∃ L : List (SupportedMotion X o),
      (SupportedMotion.composite L).final = Φ.final ∧
      ∀ x, (∀ t, Φ (t, x) = x) → ∀ a ∈ L, ∀ t, a.motion (t, x) = x := by
  obtain ⟨Ψ, R, hΨ, hR, hdiag, hinc, hfix⟩ := exists_real_quotient_family Φ
  obtain ⟨s, f, χ, -, hfo, hχ, hcompact, hcover⟩ :=
    exists_fragmentation_cover (o := o) (fun _ : X => univ)
      (fun _ => isOpen_univ) (fun _ => mem_univ _)
  let T : Set FragmentParameter := (fun t : I => ((t : ℝ), (t : ℝ))) '' univ
  have hT : IsCompact T := isCompact_univ.image
    (continuous_subtypeVal.prodMk continuous_subtypeVal)
  obtain ⟨U, L, hU, hTU, hfinal, hprotect, -⟩ :=
    exists_finite_factorization_near_stationary f hfo χ hχ hcompact hcover hT R hR
      (fun p ⟨t, _, ht⟩ => ht ▸ hdiag (t : ℝ))
  obtain ⟨N, τ, -, hzero, hmono, hone, hsmall⟩ := exists_time_subdivision
    (hU.preimage (show Continuous (fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) from
      (continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))
    (fun t => hTU ⟨t, mem_univ _, rfl⟩)
  have hLf (n : ℕ) :
      (SupportedMotion.composite (L ((τ n : ℝ), (τ (n + 1) : ℝ)))).final =
        (timeIncrement Ψ (τ n) (τ (n + 1))).final :=
    (hfinal _ (hsmall n (τ (n + 1)) ⟨hmono (Nat.le_succ n), le_rfl⟩)).trans
      (hinc _ _).symm
  let A (n : ℕ) := (List.range n).flatMap (fun k => L ((τ k : ℝ), (τ (k + 1) : ℝ)))
  have hAf (n : ℕ) : (SupportedMotion.composite (A n)).final = (timeComposite Ψ τ n).final := by
    induction n with
    | zero => simp [A, timeComposite, SupportedMotion.composite]
    | succ n ih =>
      simpa only [A, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SupportedMotion.composite_append_final,
        timeComposite, TauCeti.Diffeotopy.final_trans] using
        congrArg₂ Diffeomorph.trans ih (hLf n)
  refine ⟨A N, (hAf N).trans ((timeComposite_final Ψ τ hzero N).trans
    ((congrArg Ψ.timeSlice hone).trans (Ψ.final_def.symm.trans hΨ))), ?_⟩
  exact fun x hx a ha t => let ⟨n, _, hn⟩ := List.mem_flatMap.mp ha
                          hprotect _ x (hfix _ x hx) a hn t
end ExoticS4.Movie
