/-
Exact labelled pole collars on the ordinary endpoints of Design B (F l.585–598).
-/
module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import ExoticS4.Lib.Movie.LabelPoleCollar

/-!
# Transport into a chosen reading

A relative reading in the atlas realizes an actual ordinary representative
of the raw filling. Its input labels have the original collar in the
transported coordinates. This conclusion uses the atlas's normalization
path, including the protected exterior and the dependent label pairing.
The reading also retains its shared height-product data on the protected collars.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BallReadingContext

open Set Metric TauCeti
open scoped Manifold ContDiff

universe v

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The normalized endpoint that this movie actually reads retains the specified
input pole and dependent label. The target chart agrees on a full strip with its
transport by the same path fixing the reading exterior and protected collars
(F l.585–598, Design B). -/
theorem exists_endpoint_poleCollar (b : BallReadingContext S)
    {m : S.Presentation} {F : Filling H X o c} (hm : b.representsRel m F)
    (i : Fin F.n) (p : LinkPole (F.link i)) :
    ∃ (G : Filling H X o c) (g : OrdinaryBallSlice b.chart.val G)
      (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n),
      b.reads m G g ∧ RealizesMotion F G Φ e ∧
      (∀ t, ∀ x ∉ b.chart.val '' ball 0 1, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∈ b.collars, Φ (t, x) = x) ∧ G.tag (e i) = F.tag i ∧
      ∃ J : Set ℝ, IsOpen J ∧ 1 ∈ J ∧
        ∀ (x : E3) (s : ℝ), s ∈ J →
          let y := poleProductChart p (G.chart (e i)) (x, s)
          y = Φ.final (poleProductChart p (F.chart i) (x, s)) ∧
            G.surface.f y = p.equation x ∧
            (1 ≤ s → (y ∈ G.surface.carrier ↔ x ∈ p.support)) := by
  obtain ⟨G, ⟨Φ, e, h, hOutside, hCollars⟩, g, hRead⟩ := hm.2
  exact ⟨G, g, Φ, e, hRead, h, hOutside, hCollars, h.exists_endpoint_poleCollar i p⟩

end ExoticS4.Movie.BallReadingContext
