/- Collared spherical cobordisms as punctured balls, F l.582–601, 1294–1302. -/
module

public import ExoticS4.Lib.Lasagna.Filling

/-!
# Spherical link cobordisms

The shell from radius 1/2 to radius 1 in four-space models `S³ × I`. A cobordism
has a specified radial chart on the one input ball and the original full normal
germs at both ends. Isotopies are supported in the interior of the shell.
-/

@[expose] public section

namespace ExoticS4.Movie

open scoped Manifold ContDiff Topology
open Filter Metric

/-- An oriented normally framed surface in the spherical cylinder with radial end collars
(F l.582–601, 1294–1302). -/
structure SphericalCobordism (source target : FramedLink) where
  /-- The collared surface and its input sphere. -/
  filling : BallFilling (fun _ => Unit) target
  one : filling.n = 1
  input : filling.link ⟨0, by omega⟩ = source
  input_chart : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
    filling.chart ⟨0, by omega⟩ y = (1 / 2 : ℝ) • y
  /-- The outgoing collar already agrees with the radial cone inside radius one. -/
  inUnitBall : filling.IsInUnitBall

/-- Ambient isotopy relative to both full end collars (F l.582–601). -/
def SphericalCobordism.Isotopic {source target : FramedLink}
    (F G : SphericalCobordism source target) : Prop :=
  ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4) (e : Fin F.filling.n ≃ Fin G.filling.n),
    (∃ a b : ℝ, 1 / 2 < a ∧ b < 1 ∧ ∀ t y, (‖y‖ ≤ a ∨ b ≤ ‖y‖) → Φ (t, y) = y) ∧
    (∃ K : Set E4, IsCompact K ∧ ∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
    (∀ i, G.filling.tag (e i) = F.filling.tag i) ∧
    (∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      G.filling.chart (e i) y = Φ.final (F.filling.chart i y)) ∧
    G.filling.surface.carrier = Φ.final '' F.filling.surface.carrier ∧
    ∀ᶠ y in 𝓝ˢ F.filling.surface.carrier, G.filling.surface.f (Φ.final y) = F.filling.surface.f y

/-- The stationary motion is relative to both end collars. -/
theorem SphericalCobordism.Isotopic.refl {source target : FramedLink}
    (F : SphericalCobordism source target) : F.Isotopic F :=
  ⟨TauCeti.Diffeotopy.refl (𝓡 4) ∞ E4, Equiv.refl _,
    ⟨3 / 4, 3 / 4, by norm_num, by norm_num, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩,
    ⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩,
    fun _ => rfl, fun _ => .of_forall fun _ => by simp [TauCeti.Diffeotopy.final_refl],
    by simp [TauCeti.Diffeotopy.final_refl],
    .of_forall fun _ => by simp [TauCeti.Diffeotopy.final_refl]⟩

end ExoticS4.Movie
