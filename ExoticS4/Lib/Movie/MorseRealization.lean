/-
Constructed ambient Morse heights for GM.2 (F l.587-598).
-/
module

public import ExoticS4.Lib.Movie.AmbientLift
public import ExoticS4.Lib.Movie.EmbeddedHeight

/-!
# Relative ambient realization of constructed Morse heights

For compact boundaryless embedded sources, construct the small supported ambient
height increment required by `exists_relativeEmbeddedHeightBands`. The whole
ambient motion fixes the protected exterior. The original height is required to
be Morse there, as any perturbation fixed there must retain its critical germs.

This gives genuine ambient-isotopic embeddings and finite regular height bands.
It does not separate critical values or construct projected movie events, product
slabs, boundary strata, label collars, or hierarchy-adapted presentations.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- F l.587-598: construct a relative ambient Morse perturbation and its finite
regular height bands, without assuming a supplied ambient lift. This theorem is
for compact boundaryless sources and a height already Morse on the protected
exterior. It does not assert the geometric movie theorem for ball/cut pieces. -/
theorem exists_relativeEmbeddedMorseHeightBands
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (height : V →L[ℝ] ℝ) (v : V) (hv : height v = 1)
    {U : Set V} (hU : IsOpen U)
    (hfC : IsMorseOn I (fun x => height (e x)) (e ⁻¹' U)ᶜ) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => Φ.final (e x)) ∧
      Nonempty (HeightBands I (fun x => height (Φ.final (e x)))) := by
  let J : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallRelativeAmbientMorse he
      ⟨fun x => height (e x), height.contDiff.contMDiff.comp e.contMDiff⟩
      hU hfC (‖J‖₊ + 1)⁻¹ (by positivity)
  have hbudget : (‖J‖₊ + 1) * k < 1 := (lt_inv_mul_iff₀ (by positivity : (0 : ℝ≥0) < ‖J‖₊ + 1)).mp
      (by simpa only [mul_one] using hk)
  have hsmall : ‖J‖₊ * k < 1 :=
    (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1)) (zero_le : 0 ≤ k)).trans_lt hbudget
  exact exists_relativeEmbeddedHeightBands e he height v hv hδ
    (by
      convert J.lipschitzWith.comp hδlip using 1
      exact funext fun x => by simp [J])
    hsmall hδc hU hδs hm

end ExoticS4.Movie
