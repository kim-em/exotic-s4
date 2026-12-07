module

public import ExoticS4.Lib.Annular.OppositeCoreCylinder
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Circle.Degree

/-!
# A longitudinal wire survives in the retained annular exterior

The band at an omitted page disk is longitudinally periodic. F 2770–2772
appends its tangles to the punctured-page tangles. A whole longitude cannot
be assigned to disjoint ball inputs: its projection to the circle has degree
one. This also applies to each component of the oppositely oriented core pair.
-/

@[expose] public noncomputable section

namespace ExoticS4.PageDisk

open Set

variable {W : Type} [TopologicalSpace W] (longitude : C(W, Circle)) (wire : C(Circle, W))
  (section_eq : ∀ z, longitude (wire z) = z)

include section_eq in
/-- A longitudinal component of an appended tangle cannot lie in one
simply connected input region (F 2712–2717, 2770–2772). -/
theorem longitude_not_in_aperture (U : Set W) [SimplyConnectedSpace U] :
    ¬ range wire ⊆ U := by
  intro contained
  let inside : C(Circle, U) :=
    ⟨fun z => ⟨wire z, contained ⟨z,rfl⟩⟩, wire.continuous.subtype_mk _⟩
  let proj : C(U, Circle) := longitude.comp ⟨Subtype.val, continuous_subtypeVal⟩
  let γ := Circle.expLoop.map inside.continuous
  have h := (SimplyConnectedSpace.paths_homotopic γ (Path.refl (inside 1))).map proj
  have degree := Circle.degree_eq_of_homotopic h
  have one := (Circle.degree_congr (γ.map proj.continuous) Circle.expLoop
    (fun t => section_eq (Circle.expLoop t))).trans Circle.degree_expLoop
  have zero := (Circle.degree_congr ((Path.refl (inside 1)).map proj.continuous)
    (Path.refl (proj (inside 1))) (fun _ => rfl)).trans (Circle.degree_refl _)
  exact one_ne_zero (one.symm.trans (degree.trans zero))

include section_eq in
/-- Even for a finite disjoint collection of closed ball inputs, part of
the longitudinal wire belongs to the retained exterior. The balls may
depend on the whole picture (F 354–368, 2770–2772). -/
theorem longitude_meets_exterior {J : Type} [Finite J] (U : J → Set W)
    [∀ j, SimplyConnectedSpace (U j)] (closed : ∀ j, IsClosed (U j))
    (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ z, ∀ j, wire z ∉ U j := by
  classical
  by_contra! cover
  obtain ⟨k, hk⟩ := cover 1
  let V (j : J) := wire ⁻¹' U j
  have complement : (V k)ᶜ = ⋃ j : {j // j ≠ k}, V j := Set.ext fun z =>
    ⟨fun hz => let ⟨j, hj⟩ := cover z
               mem_iUnion.mpr ⟨⟨j, fun h => hz (h ▸ hj)⟩, hj⟩,
     fun hz hk' => let ⟨j, hj⟩ := mem_iUnion.mp hz
                   disjoint_left.mp (disj j.property) hj hk'⟩
  have clopen : IsClopen (V k) := ⟨(closed k).preimage wire.continuous,
    isClosed_compl_iff.mp (complement ▸ isClosed_iUnion_of_finite
      (fun j : {j // j ≠ k} => (closed j).preimage wire.continuous))⟩
  exact longitude_not_in_aperture longitude wire section_eq (U k) (fun _ ⟨z, hz⟩ =>
    hz ▸ (show z ∈ V k from clopen.eq_univ ⟨1, hk⟩ ▸ mem_univ z))

open Annular.MeridionalCut
open scoped unitInterval

/-- The actual two-foot signed product cylinder has a retained point on
each of its two wires, even with zero total oriented charge. This holds
at each movie time (F 2704–2714, 2770–2772, X 1748–1760). -/
theorem coreCylinder_meets_exterior (p q : Disk) (t : I) {J : Type} [Finite J]
    (U : J → Set (I × SolidTorus)) [∀ j, SimplyConnectedSpace (U j)]
    (closed : ∀ j, IsClosed (U j)) (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∀ a ∈ ({p, q} : Set Disk), ∃ z : Circle,
      (t, z, a) ∈ (coreCylinder p q).carrier ∧ ∀ j, (t, z, a) ∉ U j :=
  fun a ha =>
    let ⟨z, hz⟩ := longitude_meets_exterior
      (⟨fun w : I × SolidTorus => w.2.1, continuous_fst.comp continuous_snd⟩ : C(_, Circle))
      (⟨fun z => (t,z,a), continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩ :
        C(Circle, I × SolidTorus)) (fun _ => rfl) U closed disj
    ⟨z, ha, hz⟩

end ExoticS4.PageDisk
