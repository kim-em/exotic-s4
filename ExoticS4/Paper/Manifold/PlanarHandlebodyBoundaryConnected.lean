import ExoticS4.Paper.Manifold.PlanarHandlebodyFreeGroup
import ExoticS4.Paper.Manifold.PlanarHandlebodyWalls

/-!
# Connectedness of the chosen solid boundary

For the boundary comparison at X 1489–1496, the sharp product boundary has
two copies of the planar region, joined by its circular walls. This proves
path connectedness of the actual intrinsic smooth boundary. It does not
identify the C7 pants or their oriented cuffs.
-/

open TauCeti Set Topology Function
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The chosen planar solid is path connected (X 1489–1496). -/
instance (g : ℕ) : PathConnectedSpace (Solid g) := (cutHandleStarCover g).connected

/-- Projecting the product solid proves that its planar region is path
connected (X 1489–1496). -/
instance (g : ℕ) : PathConnectedSpace (Region g) :=
  (Prod.fst_surjective.comp (productHomeomorph g).symm.surjective).pathConnectedSpace
    (continuous_fst.comp (productHomeomorph g).symm.continuous)

/-- The bottom face in the sharp boundary, with all planar coordinates
retained (X 1489–1496). -/
def sharpLowerFace (g : ℕ) : C(Region g, SharpBoundary g) :=
  ⟨fun z => ⟨(z, 0), Or.inl (Or.inl rfl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The top face in the sharp boundary (X 1489–1496). -/
def sharpUpperFace (g : ℕ) : C(Region g, SharpBoundary g) :=
  ⟨fun z => ⟨(z, 1), Or.inl (Or.inr rfl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The entire interval over an actual planar boundary point lies in the
sharp boundary (X 1489–1496). -/
def sharpVerticalWall {g : ℕ} (z : Region g) (hz : planar g z.val = 0) :
    C(I, SharpBoundary g) :=
  ⟨fun t => ⟨(z, t), Or.inr hz⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

private def outerWallPoint (g : ℕ) : Region g :=
  ⟨wallPoint (none : WallLabel g) 1,
    (planar_nonneg g _).mp (wallPoint_zero _ _).ge⟩

private theorem joined_lower (g : ℕ) (z w : Region g) :
    Joined (sharpLowerFace g z) (sharpLowerFace g w) :=
  (PathConnectedSpace.joined z w).map (sharpLowerFace g).continuous

private theorem joined_upper_lower (g : ℕ) (z : Region g) :
    Joined (sharpUpperFace g z) (sharpLowerFace g (outerWallPoint g)) := by
  exact ((PathConnectedSpace.joined z (outerWallPoint g)).map
    (sharpUpperFace g).continuous).trans
      ((PathConnectedSpace.joined (1 : I) 0).map
        (sharpVerticalWall (outerWallPoint g) (wallPoint_zero _ _)).continuous)

private theorem joined_to_lower (g : ℕ) (q : SharpBoundary g) :
    Joined q (sharpLowerFace g (outerWallPoint g)) := by
  rcases q.property with (hs | hs) | hz
  · exact (show q = sharpLowerFace g q.val.1 from
      Subtype.ext (Prod.ext rfl hs)) ▸ joined_lower g q.val.1 (outerWallPoint g)
  · exact (show q = sharpUpperFace g q.val.1 from
      Subtype.ext (Prod.ext rfl hs)) ▸ joined_upper_lower g q.val.1
  · exact ((PathConnectedSpace.joined q.val.2 (0 : I)).map
      (sharpVerticalWall q.val.1 hz).continuous).trans
        (joined_lower g q.val.1 (outerWallPoint g))

/-- The two endpoint faces and full circular walls form a path-connected
boundary (X 1489–1496). -/
instance (g : ℕ) : PathConnectedSpace (SharpBoundary g) :=
  ⟨⟨sharpLowerFace g (outerWallPoint g)⟩,
    fun x y => (joined_to_lower g x).trans (joined_to_lower g y).symm⟩

/-- The actual intrinsic smooth boundary is path connected (X 1489–1496).
This uses the whole product boundary, including every wall. -/
instance (g : ℕ) : PathConnectedSpace (Boundary g) :=
  (sharpBoundaryHomeomorph g).pathConnectedSpace

end ExoticS4.KnotBar.PlanarHandlebody
