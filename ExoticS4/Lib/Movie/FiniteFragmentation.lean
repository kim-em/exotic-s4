/-
Finite-cover spatial fragmentation with successive residual control (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.ResidualStep

/-!
# Finite spatial fragmentation

The induction retains a smooth residual family and its exact recovery equation.
Each new correction protects every core already fixed by the previous residual.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Movie
open Set Metric Function
open scoped Manifold ContDiff Topology
variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Finite spatial correction, with fresh smoothness control at every stage.
No smallness estimate for a previous residual is assumed for its successor. -/
theorem exists_finite_residual
    {ι : Type*} (f : ι → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0)
    (χ : ι → E4 → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i))
    {T : Set FragmentParameter} (hT : IsCompact T)
    (indices : List ι)
    (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    (hstationary : ∀ p ∈ T, R p = Diffeomorph.refl (𝓡 4) X ∞) :
    ∃ (U : Set FragmentParameter)
      (S : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
      (L : FragmentParameter → List (SupportedMotion X o)),
      IsOpen U ∧ T ⊆ U ∧
      ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
        (fun q : FragmentParameter × X => S q.1 q.2) ∧
      (∀ p, (S p).trans (SupportedMotion.composite (L p)).final = R p) ∧
      (∀ p x, R p x = x → S p x = x ∧
        ∀ a ∈ L p, ∀ t, a.motion (t, x) = x) ∧
      (∀ p ∈ U, ∀ i ∈ indices, ∀ y, χ i y = 1 → S p (f i y) = f i y) ∧
      (∀ p, ∀ a ∈ L p, ∃ i ∈ indices, range a.chart ⊆ range (f i)) := by
  induction indices with
  | nil => exact ⟨univ, R, fun _ => [], isOpen_univ, subset_univ _, hR,
      fun _ => by simp [SupportedMotion.composite],
      fun _ _ hx => ⟨hx, by simp⟩, by simp, by simp⟩
  | cons i indices ih =>
    obtain ⟨U, S, L, hU, hTU, hS, hrecover, hprotect, hcores, hcharts⟩ := ih
    have hSid : ∀ p ∈ T, S p = Diffeomorph.refl (𝓡 4) X ∞ :=
      fun p hp => Diffeomorph.ext (fun x =>
        (hprotect p x (by simp only [hstationary p hp, Diffeomorph.coe_refl, id_eq])).1)
    obtain ⟨V, a, hV, hTV, ha, hachart, hagree, hafix⟩ :=
      exists_smooth_residual_step hS hT hSid (f i) (hfo i) (hχ i) (hcompact i)
    have hafinal (p x) (hx : S p x = x) : (a p).motion.final x = x := by
      simpa only [TauCeti.Diffeotopy.final_apply] using hafix p x hx 1
    refine ⟨U ∩ V, residualFamily S a, fun p => a p :: L p, hU.inter hV,
      fun p hp => ⟨hTU hp, hTV hp⟩, contMDiff_residualFamily hS ha, ?_, ?_, ?_, ?_⟩
    · exact fun p => by
        simpa only [SupportedMotion.composite, TauCeti.Diffeotopy.final_trans,
          ← Diffeomorph.trans_assoc, residualFamily_recover] using hrecover p
    · exact fun p x hx =>
        ⟨residualFamily_fix S a p (hprotect p x hx).1 (hafinal p x (hprotect p x hx).1),
          fun b hb t => (List.mem_cons.mp hb).elim
            (fun h => (congrArg (fun b : SupportedMotion X o => b.motion (t, x)) h).trans
              (hafix p x (hprotect p x hx).1 t))
            (fun hb => (hprotect p x hx).2 b hb t)⟩
    · intro p hp j hj y hy
      rcases List.mem_cons.mp hj with rfl | hj
      · exact residualFamily_fix_of_agree S a p (hagree p hp.2 y hy)
      · exact residualFamily_fix S a p (hcores p hp.1 j hj y hy)
          (hafinal p (f j y) (hcores p hp.1 j hj y hy))
    · exact fun p b hb => (List.mem_cons.mp hb).elim
        (fun h => ⟨i, List.mem_cons_self, by simpa only [h] using hachart p⟩)
        (fun hb => let ⟨j, hj, hjchart⟩ := hcharts p b hb
                   ⟨j, List.mem_cons_of_mem _ hj, hjchart⟩)

/-- A finite covering of spatial cores kills the terminal residual globally.
The supplied covering requires no disjointness and no residual smallness hypotheses. -/
theorem exists_finite_factorization_near_stationary
    {ι : Type*} [Finite ι]
    (f : ι → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0)
    (χ : ι → E4 → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i))
    (hcover : ∀ x : X, ∃ i y, χ i y = 1 ∧ f i y = x)
    {T : Set FragmentParameter} (hT : IsCompact T)
    (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    (hstationary : ∀ p ∈ T, R p = Diffeomorph.refl (𝓡 4) X ∞) :
    ∃ (U : Set FragmentParameter) (L : FragmentParameter → List (SupportedMotion X o)),
      IsOpen U ∧ T ⊆ U ∧
      (∀ p ∈ U, (SupportedMotion.composite (L p)).final = R p) ∧
      (∀ p x, R p x = x → ∀ a ∈ L p, ∀ t, a.motion (t, x) = x) ∧
      (∀ p, ∀ a ∈ L p, ∃ i, range a.chart ⊆ range (f i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨U, S, L, hU, hTU, -, hrecover, hprotect, hcores, hcharts⟩ :=
    exists_finite_residual f hfo χ hχ hcompact hT Finset.univ.toList R hR hstationary
  have hSid (p) (hp : p ∈ U) : S p = Diffeomorph.refl (𝓡 4) X ∞ :=
    Diffeomorph.ext fun x => let ⟨i, y, hy, hfy⟩ := hcover x
      by simpa only [hfy, Diffeomorph.coe_refl, id_eq] using hcores p hp i (by simp) y hy
  exact ⟨U, L, hU, hTU, fun p hp => by
      simpa only [hSid p hp, Diffeomorph.refl_trans] using hrecover p,
    fun p x hx => (hprotect p x hx).2,
    fun p a ha => let ⟨i, _, hi⟩ := hcharts p a ha; ⟨i, hi⟩⟩

end ExoticS4.Movie
