/-
Regular levels for geometric movie subdivisions (F l.588, 692-700).
-/
module

public import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Choosing regular movie levels

This is an elementary leaf of K.12geo. Sard is already available in TauCeti; movie
presentation and completeness are separate obligations. The source is boundaryless:
for collared surfaces one applies this to the surface with its open collars attached.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set TauCeti
open scoped Manifold ContDiff Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ M] [LindelofSpace M]

/-- F l.698-700: countably many smooth height functions admit a dense set of common
regular levels. This uses nullity of critical values; intersecting dense sets alone
would not justify the claim. -/
theorem dense_commonRegularLevels {ι : Type} [Countable ι] (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (f i)) :
    Dense {t | ∀ i, IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (f i) t} := by
  simpa only [ofPred_forall, setOf_isRegularValue_eq_compl_image, compl_iUnion] using
    (TauCeti.IsNullSet.iUnion
      (fun i => (hf i).isNullSet_image_criticalPoints (by simp))).dense_compl

/-- F l.692-700: a smooth surface-height function has a regular level in every nonempty
interval, avoiding any prescribed finite set of event heights. This chooses a level;
it does not show that the surface between two regular levels is an isotopy trace. -/
theorem exists_regularLevel_avoiding (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ f) (forbidden : Finset ℝ)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ forbidden ∧ IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f t := by
  obtain ⟨t, ht, htab⟩ :=
    ((hf.dense_isRegularValue (by simp)).sdiff_finset forbidden).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨t, htab, ht.2, ht.1⟩

end ExoticS4.Movie
