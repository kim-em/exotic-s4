/-
A minimal torus ball-containment obstruction, alternative to the full lasagna endpoint.
-/
module

public import ExoticS4.Lib.Lasagna.Module

/-!
# A torus ball-containment obstruction

Astra critical-path analysis, Section 3 C; X l.62-64, 75-80. A fixed detector on `X` need only
separate the empty configuration from one oppositely oriented torus pair, and compress every
copy contained in an arbitrary smooth ball. No comparison between decompositions is assumed.

`detect (some cap)` is defined for **every** embedded framed torus cap in `X`; it evaluates
the pair at normal coordinates `(1, 0)` and `(2, 0)` used by `torusSurface cap.ι 1`.
`detect none` evaluates the empty configuration. Thus a pair described inside any ball still
has its class under the same detector on `X`. Compression is required for every such cap and
ball, including balls that cross all chosen gluing cuts. It is not restricted to the displayed
cap or to a movie chosen to stay in one cell.

This endpoint is additional to the ordinary lasagna route used by `Main.lean`. Constructing
its detector and arbitrary-ball compression law remains a separate obligation.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff
open Metric Set TauCeti.Manifold.Orientation

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]

/-- A fixed detection space separates the empty configuration and a distinguished torus pair,
while every embedded torus pair contained in any oriented smooth ball compresses to a scalar
multiple of the empty class (X l.62-64). The orientation of `X` is fixed; diffeomorphisms in the
conclusion need not preserve any preassigned orientation of `S⁴`. -/
structure TorusBallCompression (X : ClosedSmooth4) (V : Type) [AddCommGroup V] [Module k V]
    (v0 v1 : V) where
  /-- The orientation used for the ball charts. -/
  o : X.Orientation
  /-- The distinguished framed torus neighbourhood, containing the two opposite parallels. -/
  cap : TorusCap X
  /-- The detector on the empty configuration and all embedded copies of the torus pair. -/
  detect : Option (TorusCap X) → V
  empty_class : detect none = v0
  pair_class : detect (some cap) = v1
  independent : LinearIndependent k ![v0, v1]
  /-- Every containing ball is allowed, without any restriction relative to the fixed cuts. -/
  compress : ∀ (c : TorusCap X) (β : E4 → X), IsBallChart o β →
    (torusSurface c.ι 1).carrier ⊆ β '' ball (0 : E4) 1 →
      detect (some c) ∈ k ∙ v0

/-- If `X` is diffeomorphic to `S⁴`, a torus pair in `X` lies in an oriented smooth ball.
The pair misses a point by `Filling.exists_notMem`; use inverse stereographic projection on
`S⁴` (`exists_isBallChart_sphere`, X l.62-64) and pull that ball back to `X`. -/
theorem TorusCap.exists_isBallChart_of_diffeo {X : ClosedSmooth4} (cap : TorusCap X)
    (o : X.Orientation) (φ : X.Diffeo standardS4) :
    ∃ β : E4 → X, IsBallChart o β ∧
      (torusSurface cap.ι 1).carrier ⊆ β '' ball (0 : E4) 1 := by
  let F := Filling.torusPairs (fun _ => Unit) o (SurfaceData.empty X)
    cap.injective cap.isLocalDiffeomorph 1
  obtain ⟨p, hp, -⟩ := F.exists_notMem
  done

namespace TorusBallCompression

variable {X : ClosedSmooth4} {v0 v1 : V} (T : TorusBallCompression (k := k) X V v0 v1)

include T

/-- The distinguished pair cannot be a scalar multiple of the empty class. -/
theorem pair_not_mem : v1 ∉ k ∙ v0 := by
  simpa using T.independent.notMem_span_image (s := {(0 : Fin 2)}) (x := 1) (by decide)

/-- **Alternative geometric endpoint** (Astra Section 3 C; X l.62-64): two independent classes
and arbitrary-ball compression rule out a diffeomorphism to the standard four-sphere. -/
theorem isEmpty_diffeo : IsEmpty (X.Diffeo standardS4) := by
  refine ⟨fun φ => ?_⟩
  done

end TorusBallCompression

end ExoticS4
