/-
The ordinary gl₂ skein lasagna module of Morrison-Walker-Wedrich, as an interface, and the
linear-algebra obstruction to being the standard four-sphere.
-/
module

public import ExoticS4.Lib.Lasagna.Surface

/-!
# The skein lasagna module

"The skein lasagna module [16] is the span of these fillings modulo isotopy relative to the
collar, multilinearity in the labels and substitution in balls" (X l.202-210).

`LasagnaTheory k` records the module `S₀²(X; k)` of a closed oriented four-manifold with the
three properties used for the headline: invariance under diffeomorphism, the value on `S⁴`,
and the classes of parallel pairs of an embedded framed torus. It is a field of
`DerivedGluingTheory`, which ties it to the derived evaluation; on its own the structure does
not characterize the module. Its construction is node `C5` of `PLAN.md`.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff

/-- An embedded `T² × D²` (with open normal disk) in a closed smooth four-manifold: the
neighbourhood of a torus with its product framing (X l.269-271). -/
structure TorusCap (X : ClosedSmooth4) where
  /-- The embedding. -/
  ι : (Circle × Circle) × E2 → X
  injective : Function.Injective ι
  isOpenEmbedding : Topology.IsOpenEmbedding ι
  smooth : ContMDiff (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡 4) ∞ ι

/-- **The gl₂ skein lasagna module** `S₀²(X; k)` of closed oriented smooth four-manifolds
(Morrison-Walker-Wedrich; X l.202-210), as an interface.

* `invariance`: an oriented diffeomorphism induces an isomorphism; here the orientation of the
  target is the transported one.
* `sphere_rank`: `S₀²(S⁴) = k`, "any filling of `S⁴` misses a point, so lies in a ball and
  evaluates to a multiple of the empty surface" (X l.62-64).
* `torusPairs cap j`: the class of `j` pairs of parallel copies of the core torus of `cap`,
  the two members of each pair oppositely oriented, with the product framing; `j = 0` is the
  empty filling (Theorem 1.1(1), X l.75-80; Theorem 1.2, X l.269-272). -/
structure LasagnaTheory (k : Type) [Field k] where
  /-- The module of an oriented closed four-manifold. -/
  S : ∀ X : ClosedSmooth4, X.Orientation → ModuleCat.{0} k
  invariance : ∀ (X Y : ClosedSmooth4) (o : X.Orientation) (_ : X.Diffeo Y),
    ∃ o' : Y.Orientation, Nonempty (S X o ≃ₗ[k] S Y o')
  sphere_rank : ∀ o : standardS4.Orientation, Module.rank k (S standardS4 o) ≤ 1
  /-- The class of `j` parallel oppositely oriented pairs of the core torus. -/
  torusPairs : ∀ (X : ClosedSmooth4) (o : X.Orientation), TorusCap X → ℕ → S X o

/-- **Node G.3b (alternative end-game)**. A closed oriented four-manifold whose lasagna module
contains two linearly independent classes is not diffeomorphic to `S⁴`
(blueprint 1.5, "ordinary route"). -/
theorem LasagnaTheory.isEmpty_diffeo_of_linearIndependent {k : Type} [Field k]
    (T : LasagnaTheory k) (X : ClosedSmooth4) (o : X.Orientation) (c : Fin 2 → T.S X o)
    (hc : LinearIndependent k c) : IsEmpty (X.Diffeo standardS4) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨o', ⟨e⟩⟩ := T.invariance X standardS4 o φ
  have h1 := (hc.map' e.toLinearMap e.ker).cardinal_le_rank
  have h2 := h1.trans (T.sphere_rank o')
  simp at h2

end ExoticS4
