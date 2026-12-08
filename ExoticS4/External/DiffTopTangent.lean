module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.Boundary.Model

/-!
# First tangent prolongation in the compact-open smooth topology

F l.391–398 uses the differential of an ambient motion to transport framed
strands. Only the mapping-space assertion for the ambient three-manifold is
an external input here.
-/

@[expose] public noncomputable section

namespace ExoticS4.External.DiffTop

open Manifold TauCeti
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N]

/-- The actual tangent map, bundled as a smooth map of tangent bundles. -/
def ambientTangentProlongation (f : C^∞⟮𝓡∂ 3, N; 𝓡∂ 3, N⟯) :
    C^∞⟮(𝓡∂ 3).tangent, TangentBundle (𝓡∂ 3) N;
      (𝓡∂ 3).tangent, TangentBundle (𝓡∂ 3) N⟯ :=
  ⟨tangentMap (𝓡∂ 3) (𝓡∂ 3) f, f.contMDiff.contMDiff_tangentMap (by simp)⟩

/-- F l.391–398. Schmeding, *An Introduction to Infinite-Dimensional
Differential Geometry*, Definition 2.1 and Remark 2.2(a–c), pp. 30–31.
In the iterated tangent description, the order-k test of Tf is exactly the
order-(k+1) test of f. On half-space charts these are the usual compact-open
derivative tests, with derivatives extended to the boundary. See also
Glöckner, *Completeness of infinite-dimensional Lie groups in their left
uniformity*, Lemmas 7.2 and 7.3, allowing manifolds with boundary.
The domain consists of smooth diffeomorphisms with the topology induced by
their underlying smooth maps. -/
theorem continuous_ambientTangentProlongation [CompactSpace N] [T2Space N]
    [SecondCountableTopology N] :
    Continuous (fun f : Set.range (fun e : N ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N => e.toContMDiffMap) =>
      ambientTangentProlongation f.val) := by
  -- BLOCKED (2026-12-07): the statement is the continuity of
  --   `f ↦ ⟨tangentMap (𝓡∂ 3) (𝓡∂ 3) f, _⟩` from the subtype of smooth diffeomorphisms (with the
  --   weak Whitney subspace topology inherited from `C^∞⟮𝓡∂ 3, N; 𝓡∂ 3, N⟯`) into
  --   `C^∞⟮(𝓡∂ 3).tangent, TangentBundle (𝓡∂ 3) N; (𝓡∂ 3).tangent, TangentBundle (𝓡∂ 3) N⟯`
  --   with the manifold weak Whitney topology.
  --
  -- Proof sketch (route found, not yet formalized):
  --   1. It suffices (and is equivalent, since the subtype map is the restriction) to prove
  --      `Continuous (fun f : C^∞⟮𝓡∂ 3, N; 𝓡∂ 3, N⟯ => ambientTangentProlongation f)`.
  --   2. Then use `ContMDiffMap.continuous_manifoldWeakWhitney_iff` and reduce, for a chart test
  --      `chartJetSet (x : TangentBundle (𝓡∂ 3) N) (y : TangentBundle (𝓡∂ 3) N) m K V`, to the
  --      continuity of the `m`-th coordinate derivative of `f ↦ tangentMap I I f`. By Faà di Bruno
  --      (`iteratedFDerivWithin_extChartAt_comp` + `Filter.Tendsto.taylorComp` in
  --      TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp) this derivative is a universal
  --      polynomial in the derivatives of orders `≤ m+1` of `f` read in the base charts of the
  --      source/target of the tangent-bundle charts, so it is continuous by
  --      `ContMDiffMap.continuous_chartIteratedFDeriv`.
  --
  -- Missing Lean ingredients (not present in the pinned Mathlib/TauCeti):
  --   * A coordinate formula for the extended chart of the tangent bundle
  --     `(extChartAt (𝓡∂ 3).tangent v) (f_* w)` in terms of the base extended chart and the
  --     `tangentCoordChange`/`tangentBundleCore` transition functions. The pieces exist
  --     (`FiberBundle.extChartAt`, `TangentBundle.chartAt`,
  --     `TangentBundle.coe_chartAt_snd`, `TangentBundle.trivializationAt_apply`,
  --     `tangentCoordChange`) but no lemma computes the iterated derivatives of
  --     `z ↦ extChartAt (𝓡∂ 3).tangent v ((tangentMap (𝓡∂ 3) (𝓡∂ 3) f) ((extChartAt (𝓡∂ 3).tangent v).symm z))`
  --     as a function of the iterated derivatives of `f`. In particular there is no
  --     `writtenInExtChartAt`-style rewriting lemma for the tangent bundle chart, and no
  --     `contDiffWithinAt_tangentBundleChart`/`iteratedFDerivWithin_tangentBundleChart` analogue
  --     of `writtenInExtChartAt`/`iteratedFDerivWithin_extChartAt`.
  --   * Joint continuity in `(f, z)` of those iterated derivatives on a compact set of the
  --     tangent-bundle chart target would then follow from Faà di Bruno as in
  --     `ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt`, but that proof does not apply
  --     verbatim: the source chart of the tangent bundle depends on `f` through `f`'s values
  --     on the base (the chart at `(f x, df_x v)`), so the "same chart for nearby maps" step
  --     needs the target chart of the test to be fixed at `(f₀ x, df₀ v)`, with the base chart
  --     trajectory controlled by continuity of `f` and `df` in `f`.
  --   * In short: one needs a "jet of the tangent map is a polynomial in the jet of the base
  --     map" lemma in charts, which does not exist in the libraries.
  --
  -- Suggested next step: prove, for `p : TangentBundle I M`, `q : TangentBundle I N`, that on the
  -- source of `extChartAt I.tangent p` the function
  --   `z ↦ extChartAt J.tangent q (tangentMap I J f ((extChartAt I.tangent p).symm z))`
  -- equals, on a neighbourhood of `z₀`, an explicit universal polynomial in
  --   `z ↦ extChartAt J (q.proj) (f ((extChartAt I p.proj).symm z.1))`,
  -- its derivatives, and the fixed tangent-coordinate-change derivatives of the two charts.
  -- Then `ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt` plus Faà di Bruno gives the
  -- continuity of every chart jet of `tangentMap I J f`, hence the claim by
  -- `ContMDiffMap.continuous_manifoldWeakWhitney_iff`.
  sorry

end ExoticS4.External.DiffTop
