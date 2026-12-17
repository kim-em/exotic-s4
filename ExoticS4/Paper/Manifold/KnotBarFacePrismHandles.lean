import ExoticS4.Paper.Manifold.KnotBarFacePrismCore
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandlePaths

/-!
# Closed handles of the actual unrounded C7 exterior

The two caps and face-zero prism form the contractible core. The other
closed face prisms are its disjoint product handles. The closed-handle
van Kampen theorem therefore applies to this compact subspace itself,
not merely to the open graph complement (X 1489–1496).
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Every single-prism core is contained in the full compact exterior
(X 1489–1496). -/
theorem facePrismCore_subset_union {n : ℕ} (v : Vertex n) :
    facePrismCore v ⊆ closedFacePrismUnion n :=
  Set.union_subset (fun _ h => Or.inl h)
    (fun _ h => Or.inr (mem_iUnion.mpr ⟨v, h⟩))

/-- Each nonreference face prism as a continuous map into the actual
compact exterior (X 1489–1496). -/
def exteriorPrismHandle {n : ℕ} (v : Vertex n) :
    C(FacePrismDisk × I, closedFacePrismUnion n) :=
  ⟨fun p => ⟨facePrismParam v p, Or.inr (mem_iUnion.mpr ⟨v, ⟨p, rfl⟩⟩)⟩,
    (continuous_facePrismParam v).subtype_mk _⟩

/-- The core as an actual subspace of the compact exterior (X 1489–1496). -/
def exteriorPrismCore (n : ℕ) : Set (closedFacePrismUnion n) :=
  {x | x.val ∈ facePrismCore (n := n) (.inl 0)}

/-- The core is compact in the compact exterior (X 1489–1496). -/
theorem isCompact_exteriorPrismCore (n : ℕ) : IsCompact (exteriorPrismCore n) :=
  ((isCompact_facePrismCore (n := n) (.inl 0)).isClosed.preimage continuous_subtypeVal).isCompact

/-- Subspace identification with the actual two-cap face-zero core in
its original ambient sphere (X 1489–1496). -/
def exteriorPrismCoreHomeomorph (n : ℕ) :
    exteriorPrismCore n ≃ₜ facePrismCore (n := n) (.inl 0) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, facePrismCore_subset_union _ x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- The actual reference core of the compact exterior is contractible
(X 1489–1496). -/
theorem contractible_exteriorPrismCore (n : ℕ) : ContractibleSpace (exteriorPrismCore n) := by
  let : ContractibleSpace (facePrismCore (n := n) (.inl 0)) := contractible_facePrismCore _
  exact (exteriorPrismCoreHomeomorph n).contractibleSpace

/-- A nonreference prism meets the core precisely in its complete two
end disks (X 1489–1496). -/
theorem exteriorPrismHandle_mem_core_iff {n : ℕ} (v : {v : Vertex n // v ≠ .inl 0})
    (p : FacePrismDisk × I) :
    exteriorPrismHandle v.val p ∈ exteriorPrismCore n ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hnot : facePrismParam v.val p ∉ facePrism (n := n) (.inl 0) :=
    fun h => Set.disjoint_left.mp (pairwise_disjoint_facePrism n v.property) ⟨p, rfl⟩ h
  simpa only [exteriorPrismCore, exteriorPrismHandle, ContinuousMap.coe_mk,
    mem_ofPred_eq, facePrismCore, mem_union, hnot, or_false] using
      or_congr (facePrismParam_mem_northCap_iff v.val p)
        (facePrismParam_mem_southCap_iff v.val p)

/-- The actual closed decomposition with face zero in the core and one
product handle for every other face (X 1489–1496). -/
def exteriorClosedHandles (n : ℕ) :
    ClosedHandles {v : Vertex n // v ≠ .inl 0} FacePrismDisk (closedFacePrismUnion n) where
  core := exteriorPrismCore n
  isCompact_core := isCompact_exteriorPrismCore n
  handle v := exteriorPrismHandle v.val
  embedding v := (exteriorPrismHandle v.val).continuous.isClosedEmbedding
    (fun _ _ h => (isClosedEmbedding_facePrismParam v.val).injective
      (congrArg Subtype.val h)) |>.isEmbedding
  disjoint := by
    intro v w hne
    exact Set.disjoint_left.mpr fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      Set.disjoint_left.mp (pairwise_disjoint_facePrism n (fun h => hne (Subtype.ext h)))
        ⟨p, rfl⟩ ⟨q, congrArg Subtype.val (hq.trans hp.symm)⟩
  covers := by
    intro x
    rcases x.property with hc | hp
    · exact Or.inl (Or.inl hc)
    · obtain ⟨v, ⟨p, hp⟩⟩ := mem_iUnion.mp hp
      exact if hv : v = .inl 0 then Or.inl (Or.inr ⟨p, hv ▸ hp⟩)
        else Or.inr ⟨⟨v, hv⟩, p, Subtype.ext hp⟩
  attaches := exteriorPrismHandle_mem_core_iff

/-- The northern pole as a point of the reference core (X 1493–1496). -/
def exteriorPrismCoreNorth (n : ℕ) : (exteriorClosedHandles n).core :=
  ⟨closedFacePrismNorth n,
    (sphereBand_mem_facePrismCore_iff (.inl 0) (sphereFaceCentre (n := n) (.inl 0)) 0).mpr
      (Or.inl (by norm_num))⟩

/-- The transverse origin for the actual closed disk coordinates
(X 1489–1496). -/
def exteriorPrismDiskOrigin : FacePrismDisk := ⟨0, by simp⟩

private theorem contractible_disk : ContractibleSpace FacePrismDisk :=
  (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩

/-- The open star cover obtained from the actual exterior decomposition
and the proved face-zero core contraction (X 1493–1496). -/
def exteriorPrismStarCover (n : ℕ) :
    StarCover {v : Vertex n // v ≠ .inl 0} Bool (closedFacePrismUnion n) := by
  let : ContractibleSpace FacePrismDisk := contractible_disk
  let : ContractibleSpace (exteriorClosedHandles n).core := contractible_exteriorPrismCore n
  exact (exteriorClosedHandles n).starCover (exteriorPrismCoreNorth n) exteriorPrismDiskOrigin

/-- The disk-dual generator of the compact exterior (X 1493–1496). -/
def exteriorPrismDualLoop {n : ℕ} (v : {v : Vertex n // v ≠ .inl 0}) :
    Loops (closedFacePrismUnion n) (closedFacePrismNorth n) :=
  (exteriorPrismStarCover n).stableLetter v false

/-- The compact exterior has one free generator for each nonreference
face prism, with specified disk-dual representatives (X 1493–1496). -/
theorem exists_exteriorPrismFreeBasis_dual (n : ℕ) :
    ∃ e : FreeGroup {v : Vertex n // v ≠ .inl 0} ≃*
        Loops (closedFacePrismUnion n) (closedFacePrismNorth n),
      ∀ v, e (FreeGroup.of v) = exteriorPrismDualLoop v := by
  let : ContractibleSpace FacePrismDisk := contractible_disk
  let : ContractibleSpace (exteriorClosedHandles n).core := contractible_exteriorPrismCore n
  exact (exteriorClosedHandles n).exists_freeGroup_mulEquiv
    (exteriorPrismCoreNorth n) exteriorPrismDiskOrigin

end ExoticS4.KnotBar.Pants
