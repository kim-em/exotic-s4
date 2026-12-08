import ExoticS4.Paper.Manifold.FourPlatCrossingRoundCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ExoticS4.Lib.HomotopySphere.VanKampen.StableLetterBasis
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# Based free groups of the two actual crossing sides

The two transverse open pieces are contractible. The three marked connected
components of their overlap give two free generators relative to mark two.
The resulting based groups transport to the original crossing regions along
the actual height deformation and the round coordinates.
-/

open TauCeti Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem roundCover_conn (b side : Bool) : PathConnectedSpace (roundCover b side) :=
  letI : ContractibleSpace (roundCover b side) := roundCover_contractible b side
  inferInstance

private theorem roundCover_covers (b : Bool) (x : roundHalf b) :
    x ∈ roundCover b true ∨ x ∈ roundCover b false :=
  show x ∈ roundCover b true ∪ roundCover b false from
    (roundCover_union b).symm ▸ mem_univ x

/-- The actual two-piece cover, based at the third overlap marking. -/
def roundStar (b : Bool) : StarCover Unit (Fin 3) (roundHalf b) where
  U := roundCover b true
  V _ := roundCover b false
  E _ := roundOverlapRegion b
  center := ⟨roundHalfMark b 2,(roundHalfMark_inter b 2).1⟩
  sideBasepoint _ := ⟨roundHalfMark b 2,(roundHalfMark_inter b 2).2⟩
  overlapBasepoint _ i := ⟨roundHalfMark b i,roundHalfMark_region b i⟩
  overlap_subset_left _ i _ h := (roundOverlapRegion_subset b i h).1
  overlap_subset_right _ i _ h := (roundOverlapRegion_subset b i h).2
  common := fun {x _} hx hy ↦ ⟨roundIntersectionComponent b ⟨x,⟨hx,hy⟩⟩,⟨⟨hx,hy⟩,rfl⟩⟩
  cover x := (roundCover_covers b x).imp_right fun h ↦ ⟨(),h⟩
  disjoint_sides := fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim
  disjoint_overlaps _ := roundOverlapRegion_disjoint b
  openU := isOpen_roundCover b true
  openV _ := isOpen_roundCover b false
  openE _ := isOpen_roundOverlapRegion b
  connU := roundCover_conn b true
  connV _ := roundCover_conn b false
  connE _ := roundOverlapRegion_pathConnected b
  preferred := 2
  leftPath _ i := by
    letI : PathConnectedSpace (roundCover b true) := roundCover_conn b true
    exact Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath (X := roundCover b true)
        ⟨roundHalfMark b 2,(roundHalfMark_inter b 2).1⟩
        ⟨roundHalfMark b i,(roundHalfMark_inter b i).1⟩)
  rightPath _ i := by
    letI : PathConnectedSpace (roundCover b false) := roundCover_conn b false
    exact Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath (X := roundCover b false)
        ⟨roundHalfMark b 2,(roundHalfMark_inter b 2).2⟩
        ⟨roundHalfMark b i,(roundHalfMark_inter b i).2⟩)

private def sideLetterIndex : Unit × {j : Fin 3 // j ≠ 2} ≃ Fin 2 where
  toFun x := ⟨x.2.val.val,by
    have h : x.2.val.val ≠ 2 := fun he ↦ x.2.property (Fin.ext he)
    have hh := x.2.val.isLt
    omega⟩
  invFun x := ((),⟨x.castSucc,by
    intro h
    have he : x.val = 2 := congrArg Fin.val h
    exact (Nat.ne_of_lt x.isLt) he⟩)
  left_inv x := Prod.ext (Subsingleton.elim _ _) (Subtype.ext (Fin.ext rfl))
  right_inv x := Fin.ext rfl

/-- Exact stable-letter basis at the third mark of either round half. -/
theorem exists_roundHalfGroup (b : Bool) :
    ∃ e : Loops (roundHalf b) (roundHalfMark b 2) ≃* FreeGroup (Fin 2),
      ∀ i : Fin 2, e ((roundStar b).stableLetter () i.castSucc) = FreeGroup.of i := by
  let P := roundStar b
  have trivialLoops (side : Bool) (x : roundCover b side) (z : Loops (roundCover b side) x) :
      z = 1 := by
    have hs := @SimplyConnectedSpace.ofContractible (roundCover b side) _
      (roundCover_contractible b side)
    have h := (simply_connected_iff_unique_homotopic _).mp hs
    let hs : Unique (Arrow x x) := (h.2 x x).some
    exact toPathClass_injective x (Subsingleton.elim _ _)
  have hc : P.fromU = 1 := by
    ext z
    have hz : z = 1 := trivialLoops true P.center z
    rw [hz]
    simp
  have hv : ∀ i, P.fromV i = 1 := by
    intro i
    ext z
    have hz : z = 1 := trivialLoops false (P.sideBasepoint i) z
    rw [hz]
    simp
  obtain ⟨e,he⟩ := P.exists_mulEquiv_freeGroup hc hv
  let ind : Unit × {j : Fin 3 // j ≠ P.preferred} ≃ Fin 2 := sideLetterIndex
  refine ⟨e.trans (FreeGroup.freeGroupCongr ind),fun i ↦ ?_⟩
  change FreeGroup.map ind (e (P.stableLetter () i.castSucc)) = FreeGroup.of i
  have hi : i.castSucc ≠ P.preferred := by
    intro h
    have he : i.val = 2 := congrArg Fin.val h
    exact (Nat.ne_of_lt i.isLt) he
  rw [he () i.castSucc hi,FreeGroup.map.of]
  rfl

/-- The actual point represented by the third marked cut component. -/
def nativeSideMark (b : Bool) : coverSide b :=
  (heightHalfEquiv b).toFun ((heightHalfRound b).symm (roundHalfMark b 2))

/-- The round based group maps isomorphically to the original crossing region. -/
def nativeSideLoopTransport (b : Bool) :
    Loops (roundHalf b) (roundHalfMark b 2) ≃* Loops (coverSide b) (nativeSideMark b) :=
  ((FundamentalGroup.homeomorphMulEquiv (heightHalfRound b).symm (roundHalfMark b 2)).trans
    (MulEquiv.ofBijective
      (FundamentalGroup.map (heightHalfEquiv b).toFun ((heightHalfRound b).symm (roundHalfMark b 2)))
      ((heightHalfEquiv b).fundamentalGroup_map_bijective
        ((heightHalfRound b).symm (roundHalfMark b 2))))).op

/-- The two based native stable letters, transported along the actual inclusion. -/
def nativeSideLetter (b : Bool) (i : Fin 2) : Loops (coverSide b) (nativeSideMark b) :=
  nativeSideLoopTransport b ((roundStar b).stableLetter () i.castSucc)

/-- Both actual crossing region groups are free of rank two with marked generators. -/
theorem exists_nativeSideGroup (b : Bool) :
    ∃ e : Loops (coverSide b) (nativeSideMark b) ≃* FreeGroup (Fin 2),
      ∀ i, e (nativeSideLetter b i) = FreeGroup.of i := by
  obtain ⟨e,he⟩ := exists_roundHalfGroup b
  exact ⟨(nativeSideLoopTransport b).symm.trans e,fun i ↦ by
    let letter : Loops (roundHalf b) (roundHalfMark b 2) := (roundStar b).stableLetter () i.castSucc
    change e ((nativeSideLoopTransport b).symm (nativeSideLoopTransport b letter)) = FreeGroup.of i
    exact (congrArg e ((nativeSideLoopTransport b).symm_apply_apply letter)).trans (he i)⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
