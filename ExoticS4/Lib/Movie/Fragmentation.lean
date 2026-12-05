/-
Finite supported ambient factors give actual intermediate fillings (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.Motion
public import Mathlib.Logic.Relation

/-!
# Lifting supported ambient factorizations to filling comparisons

The factors supplied here are actual diffeotopies in specified oriented balls.
The intermediate fillings are explicitly constructed by transport, including all
labels, collars and framed germs. An ambient factorization is an input to this
adapter, not an asserted existence theorem. In particular this file does not prove
smooth fragmentation or Carter–Saito completeness.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- One supplied ambient factor, supported throughout time in its specified ball. -/
structure SupportedMotion (X : ClosedSmooth4) (o : X.Orientation) where
  /-- The specified oriented chart containing this factor's support. -/
  chart : E4 → X
  /-- The chart is valid on a neighbourhood of the closed unit ball. -/
  isBallChart : IsBallChart o chart
  /-- The actual ambient diffeotopy, starting at the identity. -/
  motion : TauCeti.Diffeotopy (𝓡 4) ∞ X
  /-- Every time slice fixes the complement of the chart's open unit ball. -/
  supported : ∀ t, ∀ x ∉ chart '' ball (0 : E4) 1, motion (t, x) = x

namespace SupportedMotion

/-- The pointwise product of a finite ordered list of ambient factors. -/
def composite : List (SupportedMotion X o) → TauCeti.Diffeotopy (𝓡 4) ∞ X
  | [] => TauCeti.Diffeotopy.refl (𝓡 4) ∞ X
  | a :: rest => a.motion.trans (composite rest)

/-- The actual sequence of transported fillings; no realization is chosen by existence. -/
def transport (F : Filling H X o c) : List (SupportedMotion X o) → Filling H X o c
  | [] => F
  | a :: rest => transport (move F a.motion) rest

/-- F l.596-601: each intermediate object is an actual filling, and successive
factors give a finite sequence of the existing ball-supported comparisons. -/
theorem eqvGen_transport (L : List (SupportedMotion X o)) (F : Filling H X o c) :
    Relation.EqvGen BallSupportedChange F (transport F L) := by
  induction L generalizing F with
  | nil => exact .refl _
  | cons a rest ih =>
    exact Relation.EqvGen.trans _ _ _
      (.rel _ _ (ballSupportedChange_move F a.isBallChart a.motion a.supported)) (ih _)

/-- The last filling of the constructed sequence is exactly the image by the product
of its factors, including its globally defined representative of the surface germ. -/
theorem transport_eq_move (L : List (SupportedMotion X o)) (F : Filling H X o c) :
    transport F L = move F (composite L) := by
  induction L generalizing F with
  | nil => exact (move_refl F).symm
  | cons a rest ih => simp only [transport, composite, ih, move_move]

/-- F l.587-601: an endpoint factorization of a specified filling motion gives
local generation for the actual fillings, including the terminal germ/reindex change.
The smooth fragmentation theorem producing `L` is not asserted by this adapter. -/
theorem eqvGen_of_factorization {F G : Filling H X o c}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) {β : E4 → X} (hβ : IsBallChart o β)
    (L : List (SupportedMotion X o)) (hfinal : Φ.final = (composite L).final) :
    Relation.EqvGen BallSupportedChange F G := by
  refine Relation.EqvGen.trans _ (move F (composite L)) _ ?_
    (.rel _ _ (ballSupportedChange_of_stationary hβ (h.of_final_eq hfinal).from_move))
  simpa only [transport_eq_move] using eqvGen_transport L F

end SupportedMotion

end ExoticS4.Movie
