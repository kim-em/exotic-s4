/-
Framed product tubes from smooth normal-bundle coordinates (F l.596-598).
-/
module

public import ExoticS4.Lib.Movie.TubeGerm
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Existence of framed tubes

TauCeti's tubular-neighbourhood theorem identifies the intrinsic normal bundle
with an ambient open neighbourhood. A supplied smooth normal-bundle framing then
gives the product tube used by the converse germ construction. The source here is
boundaryless; extending a collared surface through its boundary remains separate.
The product tube carries its own normal coordinates. Comparison of their
differential with an independently prescribed linear normal framing is not asserted
here; the whole-bundle tubular theorem includes a fibre compression.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Bundle TauCeti
open scoped Manifold ContDiff Topology

variable {W M : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [T2Space W] [SecondCountableTopology W]
  [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M]

/-- F l.596-598: a smooth framing of the intrinsic normal bundle supplies framed
product coordinates on an ambient neighbourhood. The zero section is the given
embedding. No ambient global defining function is assumed. -/
theorem exists_framedTube_of_normalCoordinates
    (ι : SmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ M W) :
    let := ι.instTopologicalSpaceNormalBundle (K := E2) (by simp)
    let := ι.normalSpaceFiberBundle (P := E2) (by simp) (by simp)
    ∀ (τ : TotalSpace E2 (fun x => ι.isImmersion.NormalSpace x (by simp)) ≃ₘ^∞⟮
        (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2),
        (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)⟯ (M × E2)),
      (∀ x, τ (zeroSection E2 (fun x => ι.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      Nonempty (FramedTube (ι : M → W)) := by
  let := ι.instTopologicalSpaceNormalBundle (K := E2) (by simp)
  let := ι.normalSpaceFiberBundle (P := E2) (by simp) (by simp)
  dsimp only
  intro τ hτ
  obtain ⟨U, _, Φ, hΦ, -⟩ := ι.exists_diffeomorph_normalBundle_subset (P := E2)
    (by simp) isOpen_univ (subset_univ _)
  refine ⟨⟨U, τ.symm.trans Φ, ?_⟩⟩
  exact fun x => (congrArg (fun p : M × E2 => ((τ.symm.trans Φ) p : W))
    (hτ x).symm).trans (by simpa using hΦ x)

end ExoticS4.Movie
