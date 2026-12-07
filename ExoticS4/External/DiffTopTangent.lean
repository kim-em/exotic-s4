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
  sorry

end ExoticS4.External.DiffTop
