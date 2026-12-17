import ExoticS4.Paper.Manifold.PlanarHandlebodyCapHeights

/-! # Graph parametrizations of both curved caps

For the direct construction at X 1489–1496, both caps are graphs over the
actual closed planar region. Their graph maps preserve planar coordinates,
embeddedness and disjointness, including the wall junction circles. This
module does not choose the labelled triangulation arcs or assert that a
graph lift is smooth at a junction.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The top (`true`) or bottom (`false`) curved cap, with its actual height
and the unchanged planar coordinate (X 1489–1496). -/
def capGraph (g : ℕ) (top : Bool) (z : Region g) : Boundary g :=
  ⟨⟨(z.val, if top then height g z else -height g z),
    ((equation_zero_iff g z _).mpr (Or.inl (by
      cases top <;> simp [abs_of_nonneg (zero_le_one.trans (one_le_height g z))]))).le⟩,
    (mem_boundary_iff g _).mpr ((equation_zero_iff g z _).mpr (Or.inl (by
      cases top <;> simp [abs_of_nonneg (zero_le_one.trans (one_le_height g z))])))⟩

/-- Both graph coordinates are retained exactly (X 1489–1496). -/
theorem capGraph_val (g : ℕ) (top : Bool) (z : Region g) :
    (capGraph g top z).val.val =
      (z.val, if top then height g z else -height g z) := rfl

/-- The graph map is continuous on the entire closed cap, including every
wall junction (X 1489–1496). -/
theorem capGraph_continuous (g : ℕ) (top : Bool) : Continuous (capGraph g top) := by
  exact ((continuous_subtypeVal.prodMk
    (show Continuous (fun z : Region g => if top then height g z else -height g z) from by
      cases top <;> first
      | exact height_continuous g
      | exact (height_continuous g).neg)).subtype_mk _).subtype_mk _

/-- Projection to the planar region is a left inverse of either cap graph
(X 1489–1496). -/
theorem capGraph_injective (g : ℕ) (top : Bool) : Injective (capGraph g top) := by
  exact fun _ _ h => Subtype.ext (congrArg (fun x : Boundary g => x.val.val.1) h)

/-- Either full cap is a closed embedded copy of the actual planar region
(X 1489–1496). -/
theorem capGraph_isClosedEmbedding (g : ℕ) (top : Bool) :
    IsClosedEmbedding (capGraph g top) := by
  exact letI : CompactSpace (Region g) :=
    (isCompact_iff_compactSpace (s := Region g)).mp (isCompact_region g)
    (capGraph_continuous g top).isClosedEmbedding (capGraph_injective g top)

/-- The two caps are disjoint, including all their junction circles
(X 1489–1496). -/
theorem capGraphs_disjoint (g : ℕ) :
    Disjoint (range (capGraph g true)) (range (capGraph g false)) := by
  exact disjoint_left.mpr fun _ ⟨z, hz⟩ ⟨w, hw⟩ => (by
    have h := congrArg (fun x : Boundary g => x.val.val.2) (hz.trans hw.symm)
    change height g z = -height g w at h
    linarith [one_le_height g z, one_le_height g w])

/-- A disjoint planar drawing stays disjoint on either curved cap
(X 1489–1496). This applies simultaneously to every pair of its edges. -/
theorem capGraph_disjoint_image_iff (g : ℕ) (top : Bool) (s t : Set (Region g)) :
    Disjoint (capGraph g top '' s) (capGraph g top '' t) ↔ Disjoint s t := by
  exact disjoint_image_iff (capGraph_injective g top)

/-- Lift a planar arc to either actual cap, retaining both endpoints
(X 1489–1496). -/
def capPath {g : ℕ} {z w : Region g} (top : Bool) (p : Path z w) :
    Path (capGraph g top z) (capGraph g top w) :=
  p.map (capGraph_continuous g top)

/-- A closed embedded planar arc remains closed embedded on a cap
(X 1489–1496). -/
theorem capPath_isClosedEmbedding {g : ℕ} {z w : Region g} (top : Bool)
    (p : Path z w) (hp : Injective p) : IsClosedEmbedding (capPath top p) := by
  exact (capPath top p).continuous.isClosedEmbedding ((capGraph_injective g top).comp hp)

/-- Disjointness of two entire lifted arcs is exactly their planar
disjointness, including endpoints (X 1489–1496). -/
theorem capPaths_disjoint_iff {g : ℕ} {z w z' w' : Region g} (top : Bool)
    (p : Path z w) (q : Path z' w') :
    Disjoint (range (capPath top p)) (range (capPath top q)) ↔
      Disjoint (range p) (range q) := by
  exact (show range (capPath top p) = capGraph g top '' range p from
    range_comp (capGraph g top) p) ▸
    (show range (capPath top q) = capGraph g top '' range q from
      range_comp (capGraph g top) q) ▸
      capGraph_disjoint_image_iff g top (range p) (range q)

/-- Every cap point has absolute height at least one, so cap arcs cannot
meet any helical segment at heights strictly between -1 and 1 (X 1489–1496). -/
theorem capGraph_abs_height (g : ℕ) (top : Bool) (z : Region g) :
    1 ≤ |(capGraph g top z).val.val.2| := by
  cases top <;> simpa only [capGraph_val, Bool.false_eq_true, ↓reduceIte,
    abs_neg, abs_of_nonneg (zero_le_one.trans (one_le_height g z))] using one_le_height g z

/-- The exact top or bottom junction circle of a retained wall
(X 1489–1496). -/
def wallJunction {g : ℕ} (i : WallLabel g) (top : Bool) (u : Circle) : Boundary g :=
  closedWall i (u, ⟨if top then 1 else -1, by cases top <;> norm_num⟩)

/-- A cap graph meets a wall at actual height +1 or -1 and at exactly the
specified angular parameter (X 1489–1496). -/
theorem capGraph_wallJunction {g : ℕ} (top : Bool) (z : Region g)
    (i : WallLabel g) (u : Circle) (hz : z.val = wallPoint i u) :
    capGraph g top z = wallJunction i top u := by
  exact Subtype.ext (Subtype.ext (Prod.ext hz (show
    (if top then height g z else -height g z) = (if top then 1 else -1) from by
      rw [(height_eq_one_iff g z).mpr (hz ▸ wallPoint_zero i u)])))

/-- Include either cap graph in the actual solid (X 1489–1496). -/
def capInSolid (g : ℕ) (top : Bool) : C(Region g, Solid g) :=
  ⟨fun z => (capGraph g top z).val,
    continuous_subtypeVal.comp (capGraph_continuous g top)⟩

/-- The vertical homotopy from the lower cap to the upper cap in the
actual solid, fixing every planar coordinate (X 1489–1496). -/
def capDeformation (g : ℕ) : (capInSolid g false).Homotopy (capInSolid g true) where
  toFun q := productHomeomorph g (q.2, q.1)
  continuous_toFun := (productHomeomorph g).continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left z := Subtype.ext (by norm_num [productHomeomorph_apply, capInSolid, capGraph])
  map_one_left z := Subtype.ext (by norm_num [productHomeomorph_apply, capInSolid, capGraph])

/-- The full lower and upper cap arcs agree in the solid fundamental
groupoid after retaining both vertical endpoint paths (X 1493–1496).
No claim about their relative planar winding is used. -/
theorem capPath_homotopic_square {g : ℕ} {z w : Region g} (p : Path z w) :
    (((capPath false p).map continuous_subtypeVal).trans ((capDeformation g).evalAt w)).Homotopic
      (((capDeformation g).evalAt z).trans ((capPath true p).map continuous_subtypeVal)) := by
  exact Path.Homotopic.map_trans_evalAt (capDeformation g) p

/-- At a planar wall point, the endpoint path of the cap homotopy is
exactly the full vertical wall segment with its affine height parameter
(X 1493–1496). -/
theorem capDeformation_wall {g : ℕ} (z : Region g) (i : WallLabel g) (u : Circle)
    (hz : z.val = wallPoint i u) (t : I) :
    (capDeformation g (t, z)).val = (wallPoint i u, 2 * (t : ℝ) - 1) := by
  exact (productHomeomorph_wall g z t (hz ▸ wallPoint_zero i u)).trans (Prod.ext hz rfl)

end ExoticS4.KnotBar.PlanarHandlebody
