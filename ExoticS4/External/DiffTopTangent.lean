module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.Boundary.Model
import ExoticS4.Lib.Topology.TangentMap

/-!
# First tangent prolongation in the compact-open smooth topology

F l.391–398 uses the differential of an ambient motion to transport framed
strands. The mapping-space assertion for the ambient three-manifold follows from
`ExoticS4.continuous_smoothTangentMap`.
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

/-- F l.391–398. The tangent prolongation is continuous on diffeomorphisms, with the topology
induced by their underlying smooth maps. This is the restriction of
`ExoticS4.continuous_smoothTangentMap`, which holds for all smooth maps between manifolds with
corners. Compare Schmeding, *An Introduction to Infinite-Dimensional Differential Geometry*,
Definition 2.1 and Remark 2.2(a–c), pp. 30–31, and Glöckner, *Completeness of
infinite-dimensional Lie groups in their left uniformity*, Lemmas 7.2 and 7.3. -/
theorem continuous_ambientTangentProlongation :
    Continuous (fun f : Set.range (fun e : N ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N => e.toContMDiffMap) =>
      ambientTangentProlongation f.val) :=
  continuous_smoothTangentMap.comp continuous_subtypeVal

end ExoticS4.External.DiffTop
