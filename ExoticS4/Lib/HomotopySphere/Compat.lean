module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Compatibility shims for the ported recognition library

The files in this directory are ported from the OpenAI mathematics library
(https://github.com/openai/math, Apache 2.0), which was written against an older Mathlib.
This file restores, scoped to the namespace `OAI`, a coercion that Mathlib has since removed.
-/

@[expose] public section

namespace OAI

/-- The coercion from bundled continuous-map-like types to `C(X, Y)`. -/
scoped instance {F X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FunLike F X Y]
    [ContinuousMapClass F X Y] : CoeTC F C(X, Y) := ⟨ContinuousMap.ofClass⟩

end OAI
