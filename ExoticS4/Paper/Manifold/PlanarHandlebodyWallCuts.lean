import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryCover
import ExoticS4.Paper.Manifold.PlanarHandlebodyEuler

/-! # Cutting the actual boundary along the circular walls

The middle circles of all circular walls cut the chosen solid boundary
into two open planar regions (X 1489–1496). Their labels are vertices,
not edges: this is an initial cut of the actual boundary, not yet the
required C7 pants decomposition.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval ContinuousMap

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The middle circle of an actual circular wall (X 1489–1496). -/
def wallCoreCircle {g : ℕ} (i : WallLabel g) : C(Circle, Boundary g) :=
  ⟨fun u => closedWall i (u, ⟨0, by norm_num⟩),
    (closedWall_continuous i).comp (continuous_id.prodMk continuous_const)⟩

/-- Each cut is a closed embedded circle in the actual boundary
(X 1489–1496). -/
theorem wallCoreCircle_isClosedEmbedding {g : ℕ} (i : WallLabel g) :
    IsClosedEmbedding (wallCoreCircle i) :=
  (wallCoreCircle i).continuous.isClosedEmbedding fun _ _ h =>
    congrArg Prod.fst ((closedWall_injective i) h)

/-- The cuts are smooth in the intrinsic boundary atlas (X 1489–1496). -/
theorem wallCoreCircle_smooth {g : ℕ} (i : WallLabel g) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (wallCoreCircle i) :=
  (openWall_smooth i).comp (contMDiff_id.prodMk
    (contMDiff_const (c := (⟨0, by norm_num [wallHeight]⟩ : wallHeight))))

/-- Different circular walls give disjoint cut circles (X 1489–1496). -/
theorem wallCores_disjoint {g : ℕ} {i j : WallLabel g} (hij : i ≠ j) :
    Disjoint (range (wallCoreCircle i)) (range (wallCoreCircle j)) :=
  disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ =>
    wallPoint_ne hij u v
      (congrArg (fun x : Boundary g => x.val.val.1) (hu.trans hv.symm))

/-- Circle membership keeps the original angle and cuts exactly at height
zero (X 1489–1496). -/
theorem mem_range_wallCoreCircle_iff {g : ℕ} (i : WallLabel g) (x : Boundary g) :
    x ∈ range (wallCoreCircle i) ↔
      ‖x.val.val.1 - wallCenter i‖ = wallRadius i ∧ x.val.val.2 = 0 := by
  refine ⟨fun ⟨u, hu⟩ => hu ▸ ⟨wallPoint_norm i u, rfl⟩, ?_⟩
  rintro ⟨hz, ht⟩
  obtain ⟨q, hq⟩ := (mem_openWallRange_iff i x).mpr
    ⟨hz, ht ▸ (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩
  exact ⟨q.1, Subtype.ext (Subtype.ext (Prod.ext
    (show wallPoint i q.1 = x.val.val.1 from
      congrArg (fun y : Boundary g => y.val.val.1) hq) ht.symm))⟩

/-- The wall cuts exhaust exactly the height-zero section of the boundary
(X 1489–1496). -/
theorem wallCores_exhaust (g : ℕ) :
    (⋃ i : WallLabel g, range (wallCoreCircle i)) = {x : Boundary g | x.val.val.2 = 0} := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, mem_range_wallCoreCircle_iff]
  exact ⟨fun ⟨_, hi⟩ => hi.2, fun ht =>
    let ⟨i, hi⟩ := (exists_mem_openWallRange_iff x).mpr
      (ht ▸ (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1))
    ⟨i, ((mem_openWallRange_iff i x).mp hi).1, ht⟩⟩

/-- The upper piece after cutting the actual boundary at every wall core
(X 1489–1496). -/
def upperBoundaryPiece (g : ℕ) : Set (Boundary g) := {x | 0 < x.val.val.2}

/-- The lower piece of the same cut (X 1489–1496). -/
def lowerBoundaryPiece (g : ℕ) : Set (Boundary g) := {x | x.val.val.2 < 0}

/-- Both actual cut pieces are open (X 1489–1496). -/
theorem isOpen_upperBoundaryPiece (g : ℕ) : IsOpen (upperBoundaryPiece g) :=
  isOpen_lt continuous_const (by fun_prop)

/-- The lower cut piece is open (X 1489–1496). -/
theorem isOpen_lowerBoundaryPiece (g : ℕ) : IsOpen (lowerBoundaryPiece g) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The two pieces are disjoint subsets of the actual boundary
(X 1489–1496). -/
theorem boundaryPieces_disjoint (g : ℕ) :
    Disjoint (upperBoundaryPiece g) (lowerBoundaryPiece g) :=
  disjoint_left.mpr fun x hp hn =>
    (lt_trans (show x.val.val.2 < 0 from hn) (show 0 < x.val.val.2 from hp)).false

/-- Their union is precisely the complement of the actual wall core
circles, including the outer wall (X 1489–1496). -/
theorem boundaryPieces_complement (g : ℕ) :
    upperBoundaryPiece g ∪ lowerBoundaryPiece g =
      (⋃ i : WallLabel g, range (wallCoreCircle i))ᶜ := by
  rw [wallCores_exhaust]
  ext x
  change (0 < x.val.val.2 ∨ x.val.val.2 < 0) ↔ x.val.val.2 ≠ 0
  exact or_comm.trans ne_iff_lt_or_gt.symm


private def sharpUpperCutPiece (g : ℕ) : Set (SharpBoundary g) :=
  {q | (1 : ℝ) / 2 < (q.val.2 : ℝ)}

private def sharpLowerCutPiece (g : ℕ) : Set (SharpBoundary g) :=
  {q | (q.val.2 : ℝ) < (1 : ℝ) / 2}

private def raiseCut (t s : I) : I :=
  unitInterval.symm (unitInterval.symm t * unitInterval.symm s)

private theorem le_raiseCut (t s : I) : (s : ℝ) ≤ (raiseCut t s : ℝ) := by
  change (s : ℝ) ≤ 1 - (1 - (t : ℝ)) * (1 - (s : ℝ))
  nlinarith [t.property.1, s.property.2]

private theorem raiseCut_one (t : I) : raiseCut t 1 = 1 := by simp [raiseCut]

private theorem raiseCut_zero_left (s : I) : raiseCut 0 s = s := by simp [raiseCut]

private theorem raiseCut_one_left (s : I) : raiseCut 1 s = 1 := by simp [raiseCut]

private theorem raiseCut_mem_boundary {g : ℕ} (t : I) (q : sharpUpperCutPiece g) :
    (q.val.val.1, raiseCut t q.val.val.2) ∈ SharpBoundary g := by
  rcases q.val.property with (hs | hs) | hz
  · have hq : (1 : ℝ) / 2 < 0 := by simpa [sharpUpperCutPiece, hs] using q.property
    norm_num at hq
  · exact Or.inl (Or.inr (hs ▸ raiseCut_one t))
  · exact Or.inr hz

private def cutUpperProjection (g : ℕ) : C(sharpUpperCutPiece g, Region g) :=
  ⟨fun q => q.val.val.1, by fun_prop⟩

private def cutUpperSection (g : ℕ) : C(Region g, sharpUpperCutPiece g) :=
  ⟨fun z => ⟨sharpUpperFace g z, by norm_num [sharpUpperCutPiece, sharpUpperFace]⟩,
    (sharpUpperFace g).continuous.subtype_mk _⟩

private def sharpUpperCutDeformation (g : ℕ) :
    (ContinuousMap.id (sharpUpperCutPiece g)).Homotopy
      ((cutUpperSection g).comp (cutUpperProjection g)) where
  toFun p := ⟨⟨(p.2.val.val.1, raiseCut p.1 p.2.val.val.2), raiseCut_mem_boundary p.1 p.2⟩,
    (show (1 : ℝ) / 2 < (p.2.val.val.2 : ℝ) from p.2.property).trans_le
      (le_raiseCut p.1 p.2.val.val.2)⟩
  continuous_toFun := by unfold raiseCut; fun_prop
  map_zero_left q := Subtype.ext (Subtype.ext (Prod.ext rfl (raiseCut_zero_left _)))
  map_one_left q := Subtype.ext (Subtype.ext (Prod.ext rfl (raiseCut_one_left _)))

private def sharpUpperCutHomotopyEquiv (g : ℕ) : sharpUpperCutPiece g ≃ₕ Region g where
  toFun := cutUpperProjection g
  invFun := cutUpperSection g
  left_inv := ⟨(sharpUpperCutDeformation g).symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

private theorem sharp_upperCut_iff (g : ℕ) (q : SharpBoundary g) :
    q ∈ sharpUpperCutPiece g ↔ sharpBoundaryHomeomorph g q ∈ upperBoundaryPiece g := by
  change 1 / 2 < (q.val.2 : ℝ) ↔ 0 < (2 * (q.val.2 : ℝ) - 1) * height g q.val.1
  rw [mul_pos_iff_of_pos_right (zero_lt_one.trans_le (one_le_height g q.val.1))]
  constructor <;> intro h <;> linarith

private theorem sharp_lowerCut_iff (g : ℕ) (q : SharpBoundary g) :
    q ∈ sharpLowerCutPiece g ↔ sharpBoundaryHomeomorph g q ∈ lowerBoundaryPiece g := by
  change (q.val.2 : ℝ) < 1 / 2 ↔ (2 * (q.val.2 : ℝ) - 1) * height g q.val.1 < 0
  rw [← neg_pos, ← neg_mul,
    mul_pos_iff_of_pos_right (zero_lt_one.trans_le (one_le_height g q.val.1))]
  constructor <;> intro h <;> linarith

private def upperCutHomeomorph (g : ℕ) :
    sharpUpperCutPiece g ≃ₜ upperBoundaryPiece g :=
  (sharpBoundaryHomeomorph g).subtype (sharp_upperCut_iff g)

private def lowerCutHomeomorph (g : ℕ) :
    sharpLowerCutPiece g ≃ₜ lowerBoundaryPiece g :=
  (sharpBoundaryHomeomorph g).subtype (sharp_lowerCut_iff g)

private def lowerUpperCutHomeomorph (g : ℕ) :
    sharpLowerCutPiece g ≃ₜ sharpUpperCutPiece g :=
  (sharpBoundaryReflection g).subtype (fun q => by
    change (q.val.2 : ℝ) < 1 / 2 ↔ 1 / 2 < 1 - (q.val.2 : ℝ)
    constructor <;> intro h <;> linarith)

/-- The actual upper cut piece retracts, up to homotopy, onto the original
planar region. The deformation retains the planar coordinate at every time
(X 1489–1496). -/
def upperBoundaryHomotopyEquiv (g : ℕ) : upperBoundaryPiece g ≃ₕ Region g :=
  (upperCutHomeomorph g).symm.toHomotopyEquiv.trans (sharpUpperCutHomotopyEquiv g)

/-- The lower piece has the same explicit homotopy type, by reflection
(X 1489–1496). -/
def lowerBoundaryHomotopyEquiv (g : ℕ) : lowerBoundaryPiece g ≃ₕ Region g :=
  (lowerCutHomeomorph g).symm.toHomotopyEquiv.trans
    ((lowerUpperCutHomeomorph g).toHomotopyEquiv.trans (sharpUpperCutHomotopyEquiv g))

/-- The upper cut piece is path connected (X 1489–1496). -/
instance (g : ℕ) : PathConnectedSpace (upperBoundaryPiece g) :=
  (upperBoundaryHomotopyEquiv g).symm.pathConnectedSpace

/-- The lower cut piece is path connected (X 1489–1496). -/
instance (g : ℕ) : PathConnectedSpace (lowerBoundaryPiece g) :=
  (lowerBoundaryHomotopyEquiv g).symm.pathConnectedSpace

/-- Singular Euler characteristic of the actual upper cut piece
(X 1489–1496). For C7 this is `1-(27+n)`, not the Euler characteristic
of one pair of pants. -/
theorem euler_upperBoundaryPiece (g : ℕ) :
    OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ
      (upperBoundaryPiece g) (1 - (g : ℤ)) :=
  OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic.homotopyEquiv
    (upperBoundaryHomotopyEquiv g).symm (euler_region g)

/-- Singular Euler characteristic of the actual lower cut piece
(X 1489–1496). -/
theorem euler_lowerBoundaryPiece (g : ℕ) :
    OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ
      (lowerBoundaryPiece g) (1 - (g : ℤ)) :=
  OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic.homotopyEquiv
    (lowerBoundaryHomotopyEquiv g).symm (euler_region g)

/-- The upper cut piece is an entire connected component of the cut
boundary (X 1489–1496). -/
theorem upperBoundaryPiece_component {g : ℕ} {x : Boundary g}
    (hx : x ∈ upperBoundaryPiece g) :
    connectedComponentIn (⋃ i : WallLabel g, range (wallCoreCircle i))ᶜ x =
      upperBoundaryPiece g := by
  rw [← boundaryPieces_complement]
  apply Subset.antisymm
  · exact IsPreconnected.subset_left_of_subset_union
      (isOpen_upperBoundaryPiece g) (isOpen_lowerBoundaryPiece g) (boundaryPieces_disjoint g)
      (connectedComponentIn_subset _ _)
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ isPreconnected_connectedComponentIn
  · exact (isPreconnected_iff_preconnectedSpace.mpr
      (inferInstance : PreconnectedSpace (upperBoundaryPiece g))).subset_connectedComponentIn
        hx subset_union_left

/-- The lower cut piece is the other connected component
(X 1489–1496). -/
theorem lowerBoundaryPiece_component {g : ℕ} {x : Boundary g}
    (hx : x ∈ lowerBoundaryPiece g) :
    connectedComponentIn (⋃ i : WallLabel g, range (wallCoreCircle i))ᶜ x =
      lowerBoundaryPiece g := by
  rw [← boundaryPieces_complement]
  apply Subset.antisymm
  · exact IsPreconnected.subset_right_of_subset_union
      (isOpen_upperBoundaryPiece g) (isOpen_lowerBoundaryPiece g) (boundaryPieces_disjoint g)
      (connectedComponentIn_subset _ _)
      ⟨x, mem_connectedComponentIn (Or.inr hx), hx⟩ isPreconnected_connectedComponentIn
  · exact (isPreconnected_iff_preconnectedSpace.mpr
      (inferInstance : PreconnectedSpace (lowerBoundaryPiece g))).subset_connectedComponentIn
        hx subset_union_right

end ExoticS4.KnotBar.PlanarHandlebody
