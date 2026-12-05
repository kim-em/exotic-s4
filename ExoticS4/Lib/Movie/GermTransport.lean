/-
Transport of the existing framed germs and filling isotopies (F l.596-601).
-/
module

public import ExoticS4.Lib.Movie.Germs
public import ExoticS4.Lib.Lasagna.Map

/-!
# Transported germs in the existing isotopy relation

Equality of the defining germs after an ambient motion is equality with the
push-forward `SurfaceData.map`. The comparison below keeps the existing compact
support, dependent tags and ball-chart germs verbatim; it introduces no equivalence
between unrelated normal framings or labels.
-/

@[expose] public section

namespace ExoticS4

open Set Filter
open scoped Manifold ContDiff Topology

namespace SurfaceData

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']

/-- F l.596-601: equality with the transported germ is precisely carrier transport
and equality of the full defining map after pulling back along the given motion. -/
theorem sameGerm_map_iff (S : SurfaceData W) (T : SurfaceData W') (φ : W ≃ₜ W') :
    T.SameGerm (S.map φ.toEquiv) ↔ T.carrier = φ '' S.carrier ∧
      ∀ᶠ x in 𝓝ˢ S.carrier, T.f (φ x) = S.f x := by
  constructor
  · rintro ⟨hc, hf⟩
    have hi : φ.symm '' T.carrier = S.carrier := by
      simpa [SurfaceData.map, Set.image_image] using congrArg (fun s => φ.symm '' s) hc
    have hm := eventually_nhdsSet_image_symm φ.symm
      (p := fun y => T.f y = (S.map φ.toEquiv).f y)
      (by simpa only [Filter.EventuallyEq] using hf)
    rw [hi] at hm
    exact ⟨hc, by simpa [SurfaceData.map] using hm⟩
  · rintro ⟨hc, hf⟩
    have hm := eventually_nhdsSet_image_symm φ hf
    rw [← hc] at hm
    exact ⟨hc, by simpa [Filter.EventuallyEq, SurfaceData.map] using hm⟩

end SurfaceData

namespace Filling

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- F l.596-601: the existing isotopy relation is exactly ambient transport of the
framed germ, with the original compact support, dependent tags and ball-chart germs.
No additional equivalence of labels or normal framings is imposed. -/
theorem isotopic_iff_exists_sameGerm (F G : Filling H W o c) : F.Isotopic G ↔
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ W) (e : Fin F.n ≃ Fin G.n),
      (∃ K : Set W, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ i, G.tag (e i) = F.tag i) ∧
      (∀ i, ∀ᶠ y in 𝓝ˢ (Metric.closedBall (0 : E4) 1),
        G.chart (e i) y = Φ.final (F.chart i y)) ∧
      G.surface.SameGerm (F.surface.map Φ.final.toEquiv) := by
  constructor
  · rintro ⟨Φ, e, hK, htag, hchart, hcarrier, hf⟩
    exact ⟨Φ, e, hK, htag, hchart,
      (SurfaceData.sameGerm_map_iff F.surface G.surface Φ.final.toHomeomorph).mpr
        ⟨hcarrier, hf⟩⟩
  · rintro ⟨Φ, e, hK, htag, hchart, hS⟩
    exact ⟨Φ, e, hK, htag, hchart,
      (SurfaceData.sameGerm_map_iff F.surface G.surface Φ.final.toHomeomorph).mp hS⟩

end Filling

end ExoticS4
