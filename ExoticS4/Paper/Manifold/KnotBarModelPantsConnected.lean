import ExoticS4.Paper.Manifold.KnotBarModelPants

/-! # Connectedness of the actual C7 model surface

The model surface is the intrinsic boundary. Its connectedness follows from
the explicit paths on the two planar faces and circular walls
(X 1489–1496); no separate pants quotient is involved.
-/

namespace ExoticS4.KnotBar.Pants

/-- Connectedness of the actual surface on which the pants must be cut
(X 1489–1496). -/
theorem pathConnectedSpace_modelSurface (n : ℕ) : PathConnectedSpace (ModelSurface n) :=
  inferInstance

end ExoticS4.KnotBar.Pants
