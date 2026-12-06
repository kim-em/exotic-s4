/-
Smooth transport of the actual punctured carriers (F l.596-601).
-/
module

public import ExoticS4.Lib.Movie.PuncturedSurface

/-!
# Actual carrier transport for GM.3 and GM.6

The carrier of `SupportedMotion.transport`, and the endpoints in
`RelativeBallIsotopic`, carry the assembled half-space atlases. Restricting the
specified ambient diffeomorphism gives a diffeomorphism of these actual carriers,
without supplying a compatibility proof between their separately chosen atlases.
The existing germ transport retains the full normal differential and all labels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FillingCut

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W} (F G : Filling H W o c)
  (g : ∀ i, InputBallFunction (F.chart i)) (h : ∀ i, InputBallFunction (G.chart i))
  (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
  (D : RegularContinuation G.surface (⋃ i, G.chart i '' ball (0 : E4) 1))

/-- Ambient smoothness characterizes maps into the assembled carrier, at its
boundary as well as in its interior. -/
theorem contMDiff_iff_coe {E A X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace A] {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    (f : X → F.surface.carrier) : letI := chartedSpace F g C
    ContMDiff J (𝓡∂ 2) ∞ f ↔
      ContMDiff J (𝓡 4) ∞ ((Subtype.val : F.surface.carrier → W) ∘ f) := by
  simpa only [contMDiffOn_univ] using contMDiffOn_iff_coe F g C f Set.univ

/-- The specified ambient diffeomorphism restricts to a smooth diffeomorphism of
actual filling carriers, with their independently assembled atlases (F l.596-601). -/
def carrierDiffeomorph (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W)
    (hcarrier : G.surface.carrier = φ '' F.surface.carrier) :
    letI := chartedSpace F g C
    letI := chartedSpace G h D
    F.surface.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ G.surface.carrier := by
  let := chartedSpace F g C
  let := chartedSpace G h D
  have hmem (x : W) : x ∈ F.surface.carrier ↔ φ x ∈ G.surface.carrier := by
    simp [hcarrier]
  let e : F.surface.carrier ≃ₜ G.surface.carrier := φ.toHomeomorph.subtype hmem
  refine { toEquiv := e.toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · apply (contMDiff_iff_coe G h D e).mpr
    exact φ.contMDiff.comp (contMDiff_coe F g C)
  · apply (contMDiff_iff_coe F g C e.symm).mpr
    exact φ.symm.contMDiff.comp (contMDiff_coe G h D)

/-- The transport uses precisely the specified ambient points. -/
@[simp] theorem coe_carrierDiffeomorph_apply
    (φ : W ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ W)
    (hcarrier : G.surface.carrier = φ '' F.surface.carrier) (x : F.surface.carrier) :
    letI := chartedSpace F g C
    letI := chartedSpace G h D
    (carrierDiffeomorph F G g h C D φ hcarrier x : W) = φ x := rfl

end ExoticS4.Movie.FillingCut

namespace ExoticS4.Movie.RealizesMotion

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {F G : Filling H X o c}
  {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}

/-- GM.3 `RelativeBallIsotopic` and GM.6 `SupportedMotion.transport` already
provide `RealizesMotion`; its carrier transport is now a genuine smooth map of
surfaces with boundary, with no supplied atlas-compatibility input. -/
def carrierDiffeomorph (hFG : RealizesMotion F G Φ e)
    (g : ∀ i, InputBallFunction (F.chart i)) (h : ∀ i, InputBallFunction (G.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (D : RegularContinuation G.surface (⋃ i, G.chart i '' ball (0 : E4) 1)) :
    letI := FillingCut.chartedSpace F g C
    letI := FillingCut.chartedSpace G h D
    F.surface.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ G.surface.carrier :=
  FillingCut.carrierDiffeomorph F G g h C D Φ.final hFG.2.2.2.1

end ExoticS4.Movie.RealizesMotion
