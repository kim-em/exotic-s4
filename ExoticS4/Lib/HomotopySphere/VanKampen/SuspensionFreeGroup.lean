import ExoticS4.Lib.HomotopySphere.VanKampen.SuspensionStarCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The fundamental group of a suspension complement

When the complementary faces are contractible, the polar cover proves
that crossing a face and returning through the preferred face gives the
free basis asserted at X 1493–1496. The basis retains the actual paths.
-/

open Set Topology TauCeti
open scoped OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.SuspensionComplement

variable {X κ : Type*} [TopologicalSpace X]

/-- A reference path identifies paths with fixed endpoints with based
loops, by returning along that reference (X 1493–1496). -/
def referenceArrowEquiv {x y : X} (r : Arrow x y) : Arrow x y ≃ Loops X x where
  toFun p := toLoop (p ▷ r.symm)
  invFun l := toPathClass l ▷ r
  left_inv p := by simp
  right_inv l := by simp

/-- A face crossing relative to the specified reference crossing
(X 1493–1496). -/
def polarVertexLoop {F : Set X} (x₀ : X) (x r : F) :
    Loops (PolarComplement F) (polarNorth F x₀) :=
  toLoop (Path.Homotopic.Quotient.mk (polarFacePath x₀ x) ▷
    (Path.Homotopic.Quotient.mk (polarFacePath x₀ r)).symm)

/-- The actual nonreference face loops freely generate the fundamental
group of the complement (X 1493–1496). -/
theorem exists_polarFreeBasis (A : κ → Set X) (hA : ∀ j, IsOpen (A j))
    (hC : ∀ j, ContractibleSpace (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (c : ∀ j, A j) (preferred : κ) :
    ∃ e : FreeGroup {j : κ // j ≠ preferred} ≃*
        Loops (PolarComplement (⋃ j, A j)) (polarNorth _ (c preferred).val),
      ∀ j : {j : κ // j ≠ preferred}, e (FreeGroup.of j) =
        polarVertexLoop (c preferred).val
          ⟨(c j.val).val, mem_iUnion.mpr ⟨j.val, (c j.val).property⟩⟩
          ⟨(c preferred).val, mem_iUnion.mpr ⟨preferred, (c preferred).property⟩⟩ := by
  let P := polarStarCover A hA hC hd c preferred
  have hU : P.fromU = 1 :=
    let := contractibleSpace_northRegion (isOpen_iUnion hA) (c preferred).val
    let : ContractibleSpace P.U := (polarUHomeomorph (⋃ j, A j)).contractibleSpace
    MonoidHom.ext fun z => (congrArg P.fromU (Subsingleton.elim z 1)).trans (map_one _)
  have hV : ∀ i, P.fromV i = 1 := fun i =>
    let := contractibleSpace_southRegion (isOpen_iUnion hA) (c preferred).val
    let : ContractibleSpace (P.V i) := (polarVHomeomorph (⋃ j, A j)).contractibleSpace
    MonoidHom.ext fun z => (congrArg (P.fromV i) (Subsingleton.elim z 1)).trans (map_one _)
  obtain ⟨e, he⟩ := P.exists_mulEquiv_freeGroup hU hV
  let labels : {j : κ // j ≠ preferred} ≃ Unit × {j : κ // j ≠ P.preferred} := {
    toFun := fun j => ((), j)
    invFun := Prod.snd
    left_inv := fun _ => rfl
    right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }
  refine ⟨(FreeGroup.freeGroupCongr labels).trans e.symm, fun j => ?_⟩
  change e.symm (FreeGroup.map labels (FreeGroup.of j)) = _
  erw [FreeGroup.map.of, show labels j = ((), j) from rfl,
    e.symm_apply_eq.mpr (he () j.val j.property).symm]
  simp only [P, StarCover.stableLetter, polarStarCover_connectingPath, polarVertexLoop]
  rfl

end ExoticS4.SuspensionComplement
