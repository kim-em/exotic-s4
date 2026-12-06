module

public import ExoticS4.External.DiffTop
public import ExoticS4.Lib.Movie.Height

/-!
# Regular height bands between scalar critical-value exchanges

On a compact closed surface, a path of Morse heights with excellent ends
can be perturbed to have at most one critical point in each regular band
away from its finitely many critical-value exchanges.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- F 582–601. Perturb a smooth path of Morse heights, keeping its two given
excellent endpoints. Away from finitely many critical-value exchanges, the
regular cuts separate the actual critical points of each scalar height. -/
theorem exists_morseMovieBands
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), unitInterval × S; 𝓘(ℝ), ℝ⟯)
    (hf : ∀ t, IsMorse (𝓡 2) (fun x => f (t, x)))
    (hends : ∀ t : unitInterval, t = 0 ∨ t = 1 →
      ∀ x y, ¬ External.DiffTop.IsCriticalValueTie (fun z => f (t, z)) x y)
    {A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), unitInterval × S; 𝓘(ℝ), ℝ⟯}
    (hA : A ∈ 𝓝 f) :
    ∃ g ∈ A, (∀ t : unitInterval, t = 0 ∨ t = 1 → ∀ x, g (t, x) = f (t, x)) ∧
      ∃ T : Set unitInterval, T.Finite ∧
        ∀ t ∉ T, ∃ B : HeightBands (𝓡 2) (fun x => g (t, x)),
          ∀ i : Fin (B.count + 1),
            ({x ∈ criticalPoints (𝓡 2) (fun y => g (t, y)) |
              g (t, x) ∈ Icc (B.level i.castSucc) (B.level i.succ)} : Set S).Subsingleton := by
  obtain ⟨g, hg, hfix, hmorse, hfinite, -⟩ :=
    External.DiffTop.exists_morseCriticalValueCrossings f hf hends hA
  refine ⟨g, hg, hfix, _, hfinite, fun t ht => ?_⟩
  obtain ⟨B⟩ := nonempty_heightBands_of_isMorse (hmorse t)
  refine ⟨B, fun i x hx y hy => ?_⟩
  obtain ⟨c, _, hc⟩ := (B.band i).exists_mem_Ioo_forall_eq
  exact Classical.byContradiction fun hxy => ht ⟨x, y, hxy,
    mem_criticalPoints_iff_mfderiv_eq_zero.mp hx.1,
    mem_criticalPoints_iff_mfderiv_eq_zero.mp hy.1,
    (hc x hx.1 hx.2).trans (hc y hy.1 hy.2).symm⟩

end ExoticS4.Movie
