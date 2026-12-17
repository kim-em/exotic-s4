import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryConnected
import ExoticS4.Paper.Manifold.GenusTwoEuler

/-!
# Singular Euler characteristic of the chosen solid

The actual central region and open handles have contractible overlaps.
The open-cover formula gives Euler characteristic `1-g`, and the planar
region has the same Euler characteristic (X 1489–1496).
-/

open TauCeti Set Topology Function
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.VanKampen
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem contractible_square : ContractibleSpace (I × I) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  infer_instance

private theorem euler_center (g : ℕ) :
    HasEulerCharacteristic ℚ (cutHandleStarCover g).U 1 := by
  let : ContractibleSpace (cutClosedHandles g).core := contractible_solidCore g
  exact @HasEulerCharacteristic.contractible ℚ _ (cutHandleStarCover g).U _
    (cutClosedHandles g).contractible_center

private theorem euler_side (g : ℕ) (i : Fin g) :
    HasEulerCharacteristic ℚ ((cutHandleStarCover g).V i) 1 := by
  let := contractible_square
  exact @HasEulerCharacteristic.contractible ℚ _ ((cutHandleStarCover g).V i) _
    ((cutClosedHandles g).contractible_intervalImage i le_rfl le_rfl zero_lt_one)

private theorem euler_overlap (g : ℕ) (i : Fin g) (b : Bool) :
    HasEulerCharacteristic ℚ ((cutHandleStarCover g).E i b) 1 := by
  let := contractible_square
  cases b <;> exact @HasEulerCharacteristic.contractible ℚ _ _ _
    ((cutClosedHandles g).contractible_intervalImage i (by norm_num) (by norm_num) (by norm_num))

private theorem overlaps_disjoint {g : ℕ} :
    Pairwise fun p q : Fin g × Bool => Disjoint
      ((cutHandleStarCover g).E p.1 p.2) ((cutHandleStarCover g).E q.1 q.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  by_cases hij : i = j
  · subst j
    exact (cutHandleStarCover g).disjoint_overlaps i (fun hbc => h (Prod.ext rfl hbc))
  · exact ((cutHandleStarCover g).disjoint_sides hij).mono
      ((cutHandleStarCover g).overlap_subset_right i b)
      ((cutHandleStarCover g).overlap_subset_right j c)

private theorem overlap_union (g : ℕ) :
    (cutHandleStarCover g).U ∩ (⋃ i, (cutHandleStarCover g).V i) =
      ⋃ p : Fin g × Bool, (cutHandleStarCover g).E p.1 p.2 := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, Prod.exists]
  exact ⟨fun ⟨hx, i, hi⟩ => ⟨i, (cutHandleStarCover g).common hx hi⟩,
    fun ⟨i, b, hb⟩ => ⟨(cutHandleStarCover g).overlap_subset_left i b hb,
      i, (cutHandleStarCover g).overlap_subset_right i b hb⟩⟩

/-- The singular Euler characteristic of the actual chosen solid, from its
proved geometric open cover (X 1489–1496). -/
theorem euler_solid (g : ℕ) : HasEulerCharacteristic ℚ (Solid g) (1 - (g : ℤ)) := by
  have hs := StandardMarking.euler_finite_union (cutHandleStarCover g).V (fun _ => 1)
    (cutHandleStarCover g).openV (cutHandleStarCover g).disjoint_sides (euler_side g)
  have hi := StandardMarking.euler_finite_union
    (fun p : Fin g × Bool => (cutHandleStarCover g).E p.1 p.2) (fun _ => 1)
    (fun p => (cutHandleStarCover g).openE p.1 p.2) overlaps_disjoint
    (fun p => euler_overlap g p.1 p.2)
  have hc : univ ⊆ interior (cutHandleStarCover g).U ∪
      interior (⋃ i, (cutHandleStarCover g).V i) := by
    rw [(cutHandleStarCover g).openU.interior_eq,
      (isOpen_iUnion (cutHandleStarCover g).openV).interior_eq]
    exact fun x _ => ((cutHandleStarCover g).cover x).imp_right mem_iUnion.mpr
  convert HasEulerCharacteristic.open_cover hc (euler_center g) hs
    (overlap_union g ▸ hi) using 1
  simp [Fintype.card_prod, Fintype.card_bool]
  ring

/-- The actual planar region has singular Euler characteristic `1-g`,
since its interval product is the chosen solid (X 1489–1496). -/
theorem euler_region (g : ℕ) : HasEulerCharacteristic ℚ (Region g) (1 - (g : ℤ)) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact HasEulerCharacteristic.homotopyEquiv
    (((productHomeomorph g).symm.toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl (Region g)).prodCongr
        (Classical.choice (ContractibleSpace.hequiv_unit I)))).trans
          (Homeomorph.prodUnique (Region g) Unit).toHomotopyEquiv) (euler_solid g)

end ExoticS4.KnotBar.PlanarHandlebody
