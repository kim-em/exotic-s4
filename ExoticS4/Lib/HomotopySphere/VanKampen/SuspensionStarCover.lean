import ExoticS4.Lib.HomotopySphere.VanKampen.SuspensionFaceRegion

/-!
# A polar cover of a suspension complement

The polar regions and face cylinders of X 1493–1496 give an actual open
cover. All paths below retain the common north and south endpoints.
-/

open Set Topology TauCeti
open scoped unitInterval OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.SuspensionComplement

variable {X κ : Type*} [TopologicalSpace X]

/-- The complement represented by the union of the two polar regions
(X 1493–1496). -/
abbrev PolarComplement (F : Set X) := ↥(northRegion F ∪ southRegion F)

/-- Removing a redundant nested subtype preserves its topology
(X 1493–1496). -/
def subspaceHomeomorph {Y : Type*} [TopologicalSpace Y] (S T : Set Y) (h : S ⊆ T) :
    (Subtype.val ⁻¹' S : Set T) ≃ₜ S where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The common equatorial parameter (X 1493–1496). -/
def middleTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The north pole as a point of the actual union (X 1493–1496). -/
def polarNorth (F : Set X) (x : X) : PolarComplement F :=
  ⟨northPole F x, Or.inl (northPole F x).property⟩

/-- The south pole as a point of the actual union (X 1493–1496). -/
def polarSouth (F : Set X) (x : X) : PolarComplement F :=
  ⟨UnreducedSuspension.mk X (x, 1), Or.inr
    ((mk_mem_southRegion_iff F x 1).mpr (by norm_num))⟩

/-- A point of a face on the equator, as a point of the complement
(X 1493–1496). -/
def polarMiddle {F : Set X} (x : F) : PolarComplement F :=
  ⟨UnreducedSuspension.mk X (x.val, middleTime), Or.inl
    ((mk_mem_northRegion_iff F _ _).mpr ⟨by norm_num [middleTime], Or.inr x.property⟩)⟩

/-- The actual northern half of the crossing through a specified face
(X 1493–1496). -/
def northLeg {F : Set X} (x₀ : X) (x : F) :
    Path (northPole F x₀)
      (⟨UnreducedSuspension.mk X (x.val, middleTime),
        (mk_mem_northRegion_iff F _ _).mpr
          ⟨by norm_num [middleTime], Or.inr x.property⟩⟩ : northRegion F) where
  toFun t := ⟨UnreducedSuspension.mk X (x.val,
    ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩),
      (mk_mem_northRegion_iff F _ _).mpr
        ⟨by dsimp; linarith [t.property.2], Or.inr x.property⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [northPole])
  target' := rfl

/-- The actual southern half, directed from the south pole to the face
(X 1493–1496). -/
def southLeg {F : Set X} (x₀ : X) (x : F) :
    Path (⟨UnreducedSuspension.mk X (x₀, 1),
      (mk_mem_southRegion_iff F x₀ 1).mpr (by norm_num)⟩ : southRegion F)
      (⟨UnreducedSuspension.mk X (x.val, middleTime),
        (mk_mem_southRegion_iff F _ _).mpr
          ⟨by norm_num [middleTime], Or.inr x.property⟩⟩ : southRegion F) where
  toFun t := ⟨UnreducedSuspension.mk X (x.val,
    ⟨1 - (t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩),
      (mk_mem_southRegion_iff F _ _).mpr
        ⟨by dsimp; linarith [t.property.2], Or.inr x.property⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (congrArg (fun t => UnreducedSuspension.mk X (x.val, t))
    (Subtype.ext (by dsimp [middleTime]; norm_num)))

/-- The whole crossing in the union, with its exact pole endpoints
(X 1493–1496). -/
def polarFacePath {F : Set X} (x₀ : X) (x : F) :
    Path (polarNorth F x₀) (polarSouth F x₀) where
  toFun t := ⟨UnreducedSuspension.mk X (x.val, t),
    (mk_mem_union_iff F _ _).mpr (Or.inr x.property)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [polarNorth, northPole])
  target' := Subtype.ext (by simp [polarSouth])

/-- Face cylinders preserve inclusions (X 1493–1496). -/
theorem faceRegion_mono {A B : Set X} (h : A ⊆ B) : faceRegion A ⊆ faceRegion B :=
  Set.image_mono fun _ hp => ⟨h hp.1, hp.2⟩

/-- Face cylinders preserve disjointness (X 1493–1496). -/
theorem disjoint_faceRegion {A B : Set X} (h : Disjoint A B) :
    Disjoint (faceRegion A) (faceRegion B) :=
  Disjoint.of_preimage UnreducedSuspension.mk_surjective
    (Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp h
      ((mk_mem_faceRegion_iff A p.1 p.2).mp hp).1
      ((mk_mem_faceRegion_iff B p.1 p.2).mp hq).1)

/-- The open face cylinders exhaust the intersection (X 1493–1496). -/
theorem faceRegion_iUnion (A : κ → Set X) :
    faceRegion (⋃ j, A j) = ⋃ j, faceRegion (A j) :=
  Set.ext (UnreducedSuspension.induction fun ⟨x, t⟩ => by
    simp [mk_mem_faceRegion_iff, exists_and_right])

/-- The northern open set in the complement (X 1493–1496). -/
def polarU (F : Set X) : Set (PolarComplement F) := Subtype.val ⁻¹' northRegion F

/-- The southern open set in the complement (X 1493–1496). -/
def polarV (F : Set X) : Set (PolarComplement F) := Subtype.val ⁻¹' southRegion F

/-- One overlap component in the complement (X 1493–1496). -/
def polarE (F A : Set X) : Set (PolarComplement F) := Subtype.val ⁻¹' faceRegion A

/-- Face cylinders are contained in the polar complement
(X 1493–1496). -/
theorem faceRegion_subset_union {A F : Set X} (h : A ⊆ F) :
    faceRegion A ⊆ northRegion F ∪ southRegion F :=
  (faceRegion_mono h).trans
    (northRegion_inter_southRegion F ▸ (inter_subset_left.trans subset_union_left))

/-- Northern coordinates within the complement (X 1493–1496). -/
def polarUHomeomorph (F : Set X) : polarU F ≃ₜ northRegion F :=
  subspaceHomeomorph _ _ subset_union_left

/-- Southern coordinates within the complement (X 1493–1496). -/
def polarVHomeomorph (F : Set X) : polarV F ≃ₜ southRegion F :=
  subspaceHomeomorph _ _ subset_union_right

/-- Overlap coordinates within the complement (X 1493–1496). -/
def polarEHomeomorph {A F : Set X} (h : A ⊆ F) : polarE F A ≃ₜ faceRegion A :=
  subspaceHomeomorph _ _ (faceRegion_subset_union h)

/-- Overlap membership implies northern membership (X 1493–1496). -/
theorem polarE_subset_U {A F : Set X} (h : A ⊆ F) : polarE F A ⊆ polarU F :=
  fun _ hx => ((Set.ext_iff.mp (northRegion_inter_southRegion F) _).mpr
    (faceRegion_mono h hx)).1

/-- Overlap membership implies southern membership (X 1493–1496). -/
theorem polarE_subset_V {A F : Set X} (h : A ⊆ F) : polarE F A ⊆ polarV F :=
  fun _ hx => ((Set.ext_iff.mp (northRegion_inter_southRegion F) _).mpr
    (faceRegion_mono h hx)).2

/-- The intersection is exhausted by the labelled overlap components
(X 1493–1496). -/
theorem polar_common (A : κ → Set X) {x : PolarComplement (⋃ j, A j)}
    (hU : x ∈ polarU (⋃ j, A j)) (hV : x ∈ polarV (⋃ j, A j)) :
    ∃ j, x ∈ polarE (⋃ j, A j) (A j) := by
  have hx : x.val ∈ faceRegion (⋃ j, A j) :=
    (Set.ext_iff.mp (northRegion_inter_southRegion (⋃ j, A j)) _).mp ⟨hU, hV⟩
  change ∃ j, x.val ∈ faceRegion (A j)
  exact mem_iUnion.mp (show x.val ∈ ⋃ j, faceRegion (A j) from faceRegion_iUnion A ▸ hx)

/-- The actual polar star cover with one side and one overlap for every
face, including the preferred face (X 1493–1496). -/
def polarStarCover (A : κ → Set X) (hA : ∀ j, IsOpen (A j))
    (hC : ∀ j, ContractibleSpace (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (c : ∀ j, A j) (preferred : κ) :
    StarCover Unit κ (PolarComplement (⋃ j, A j)) where
  U := polarU (⋃ j, A j)
  V _ := polarV (⋃ j, A j)
  E _ j := polarE (⋃ j, A j) (A j)
  center := (polarUHomeomorph _).symm (northPole _ (c preferred).val)
  sideBasepoint _ := (polarVHomeomorph _).symm
    ⟨UnreducedSuspension.mk X ((c preferred).val, 1),
      (mk_mem_southRegion_iff _ _ _).mpr (by norm_num)⟩
  overlapBasepoint _ j :=
    ⟨polarMiddle ⟨(c j).val, mem_iUnion.mpr ⟨j, (c j).property⟩⟩,
      (mk_mem_faceRegion_iff _ _ _).mpr
        ⟨(c j).property, by norm_num [middleTime], by norm_num [middleTime]⟩⟩
  overlap_subset_left _ j := polarE_subset_U (subset_iUnion _ j)
  overlap_subset_right _ j := polarE_subset_V (subset_iUnion _ j)
  common := polar_common A
  cover x := x.property.imp_right fun h => ⟨(), h⟩
  disjoint_sides := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  disjoint_overlaps _ := fun _ _ h => (disjoint_faceRegion (hd h)).preimage Subtype.val
  openU := (isOpen_northRegion (isOpen_iUnion hA)).preimage continuous_subtypeVal
  openV _ := (isOpen_southRegion (isOpen_iUnion hA)).preimage continuous_subtypeVal
  openE _ j := (isOpen_faceRegion (hA j)).preimage continuous_subtypeVal
  connU :=
    let := contractibleSpace_northRegion (isOpen_iUnion hA) (c preferred).val
    let := (polarUHomeomorph (⋃ j, A j)).contractibleSpace
    inferInstance
  connV _ :=
    let := contractibleSpace_southRegion (isOpen_iUnion hA) (c preferred).val
    let := (polarVHomeomorph (⋃ j, A j)).contractibleSpace
    inferInstance
  connE _ j :=
    let := hC j
    let := contractibleSpace_faceRegion (hA j)
    let := (polarEHomeomorph (subset_iUnion A j)).contractibleSpace
    inferInstance
  preferred := preferred
  leftPath _ j := Path.Homotopic.Quotient.mk
    ((northLeg (c preferred).val ⟨(c j).val, mem_iUnion.mpr ⟨j, (c j).property⟩⟩).map
      (polarUHomeomorph _).symm.continuous)
  rightPath _ j := Path.Homotopic.Quotient.mk
    ((southLeg (c preferred).val ⟨(c j).val, mem_iUnion.mpr ⟨j, (c j).property⟩⟩).map
      (polarVHomeomorph _).symm.continuous)

/-- The connecting path of the open cover is the original crossing
through the specified face, with the same endpoints (X 1493–1496). -/
theorem polarStarCover_connectingPath (A : κ → Set X) (hA : ∀ j, IsOpen (A j))
    (hC : ∀ j, ContractibleSpace (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (c : ∀ j, A j) (preferred j : κ) :
    (polarStarCover A hA hC hd c preferred).connectingPath () j =
      Path.Homotopic.Quotient.mk
        (polarFacePath (c preferred).val ⟨(c j).val, mem_iUnion.mpr ⟨j, (c j).property⟩⟩) := by
  simp only [StarCover.connectingPath, polarStarCover,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  refine Path.ext (funext fun t => Subtype.ext ?_)
  simp only [Path.trans_apply]
  split_ifs
  all_goals apply congrArg (fun u => UnreducedSuspension.mk X ((c j).val, u))
  all_goals apply Subtype.ext
  all_goals norm_num [unitInterval.symm]
  ring

end ExoticS4.SuspensionComplement
