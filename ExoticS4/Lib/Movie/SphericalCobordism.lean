/- Collared spherical cobordisms as punctured balls, F l.582–601, 1294–1302. -/
module

public import ExoticS4.Lib.Lasagna.Ball
public import ExoticS4.Lib.Movie.Motion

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

/-- A relative spherical isotopy is already one supported change in the unit
reading ball. The GM.3 comparison can use the original framed motion and
input chart, without fragmenting an unrestricted filling isotopy (F l.587–601). -/
theorem SphericalCobordism.Isotopic.ballSupportedChange {source target : FramedLink}
    {F G : SphericalCobordism source target} (h : F.Isotopic G) :
    BallSupportedChange F.filling G.filling := by
  obtain ⟨Φ, e, ⟨_, b, _, hb, hShell⟩, hK, hTag, hChart, hCarrier, hFrame⟩ := h
  refine ⟨(fun y => (1 : ℝ) • y), isBallChart_smul 1 one_pos, Φ, e,
    ⟨hK, hTag, hChart, hCarrier, hFrame⟩, ?_⟩
  intro t x hx
  have hx' : 1 ≤ ‖x‖ := le_of_not_gt fun hn => hx ⟨x, by simpa only [mem_ball,
    dist_zero_right] using hn, one_smul ℝ x⟩
  exact hShell t x (.inr (hb.le.trans hx'))

end ExoticS4.Movie
