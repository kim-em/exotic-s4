/-
Finite height bands after a supplied small ambient Morse lift (F l.582-598).
-/
module

public import ExoticS4.Lib.Movie.EmbeddedPerturbation
public import ExoticS4.Lib.Movie.Height

/-!
# Finite bands on an ambient-isotopic embedded surface

A small compactly supported ambient scalar lift of a Morse height gives an actual
embedded surface with finite regular height bands, relative to the prescribed
exterior. The ambient lift and its Morse property are explicit hypotheses, not
consequences of scalar Morse approximation. Bands can contain multiple critical
points at one value and carry no projected event or product-slab classification.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- F l.582-598: a supplied small ambient Morse lift yields finite regular bands
for an actual relatively ambient-isotopic embedding. In ball/cut applications `U`
must avoid the protected collars. Extending a scalar perturbation from the surface
with this smallness, and projection genericity, remain construction obligations. -/
theorem exists_relativeEmbeddedHeightBands
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (height : V →L[ℝ] ℝ) (v : V) (hv : height v = 1)
    {δ : V → ℝ} (hδ : ContDiff ℝ ∞ δ) {k : ℝ≥0}
    (hlip : LipschitzWith k (fun x => δ x • v)) (hk : k < 1)
    (hcompact : HasCompactSupport δ) {U : Set V} (hU : IsOpen U)
    (hsupp : tsupport δ ⊆ U) (hm : IsMorse I (fun x => height (e x) + δ (e x))) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => Φ.final (e x)) ∧
      Nonempty (HeightBands I (fun x => height (Φ.final (e x)))) := by
  obtain ⟨Φ, K, hK, hout, hfix, hΦ⟩ := exists_relativeHeightPerturbation height v hv
    hδ hlip hk hcompact hU hsupp (isCompact_univ.image e.contMDiff.continuous)
  have hheight (x : M) : height (Φ.final (e x)) = height (e x) + δ (e x) := by
    simpa only [Diffeotopy.final_apply, Set.Icc.coe_one,
      unitInterval.smoothTransition_one, one_mul] using
        hΦ 1 (e x) ⟨x, mem_univ x, rfl⟩
  refine ⟨Φ, K, hK, hout, hfix, isSmoothEmbedding_diffeomorph_comp he Φ.final, ?_⟩
  exact nonempty_heightBands_of_isMorse ((funext hheight).symm ▸ hm)

end ExoticS4.Movie
