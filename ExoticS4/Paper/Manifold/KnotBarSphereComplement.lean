import ExoticS4.Paper.Manifold.KnotBarSphereFacePaths
import ExoticS4.Lib.HomotopySphere.VanKampen.SuspensionFreeGroup
import ExoticS4.Lib.HomotopySphere.VanKampen.Functoriality

/-!
# The actual C7 sphere graph complement

The polar cover of the suspension is identified with the actual complement
of the equatorial dual graph at X 1493–1496. Its free generators retain the
original face paths, including the face-zero reference.
-/

open TauCeti Set Topology
open scoped unitInterval OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
open ExoticS4.SuspensionComplement

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.Pants

/-- All the open complementary faces of the original C7 sphere
(X 1493–1496). -/
def sphereFaces (n : ℕ) : Set C7Sphere := ⋃ v : Vertex n, sphereDualFace v

/-- The open faces exhaust exactly the actual graph complement in the
sphere (X 1493–1496). -/
theorem mem_sphereFaces_iff (n : ℕ) (x : C7Sphere) :
    x ∈ sphereFaces n ↔ x ∉ Set.range (dualGraphInSphere n) :=
  (Set.ext_iff.mp (compl_range_dualGraphInSphere n) x).symm

/-- The actual equatorial graph occurs only at the middle suspension
parameter, with its original sphere coordinates (X 1493–1496). -/
theorem suspension_mem_ambientGraph_iff (n : ℕ) (x : C7Sphere) (t : I) :
    euclideanSphereUnreducedSuspensionHomeomorph 2
      (UnreducedSuspension.mk _ (x, t)) ∈ Set.range (sphereDualGraphInAmbient n) ↔
        t = equatorTime ∧ x ∈ Set.range (dualGraphInSphere n) := by
  constructor
  · rintro ⟨y, he⟩
    have h := UnreducedSuspension.mk_eq_mk_iff.mp
      ((euclideanSphereUnreducedSuspensionHomeomorph 2).injective he)
    exact ⟨h.1.symm, ⟨y, h.2 equatorTime_ne_zero equatorTime_ne_one⟩⟩
  · rintro ⟨rfl, y, rfl⟩
    exact ⟨y, rfl⟩

/-- Exact identification of the polar union with the actual graph
complement (X 1493–1496). -/
theorem mem_polar_iff_notMem_graph (n : ℕ) (z : UnreducedSuspension C7Sphere) :
    z ∈ northRegion (sphereFaces n) ∪ southRegion (sphereFaces n) ↔
      euclideanSphereUnreducedSuspensionHomeomorph 2 z ∉
        Set.range (sphereDualGraphInAmbient n) := by
  induction z using UnreducedSuspension.induction with
  | h p =>
    rcases p with ⟨x, t⟩
    simp only [mk_mem_union_iff, mem_sphereFaces_iff, suspension_mem_ambientGraph_iff,
      not_and_or, ne_eq, equatorTime, Subtype.ext_iff]

/-- The polar cover describes the original open graph complement in the
unit three-sphere (X 1493–1496). -/
def polarSphereHomeomorph (n : ℕ) :
    PolarComplement (sphereFaces n) ≃ₜ SphereGraphComplement n :=
  (euclideanSphereUnreducedSuspensionHomeomorph 2).subtype
    (mem_polar_iff_notMem_graph n)

/-- The face centres as points of the union of open faces
(X 1493–1496). -/
def sphereFacePoint {n : ℕ} (v : Vertex n) : sphereFaces n :=
  ⟨sphereFaceCentre v, mem_iUnion.mpr ⟨v, sphereFaceCentre_mem v⟩⟩

/-- The homeomorphism preserves every actual crossing path pointwise,
including its common pole endpoints (X 1493–1496). -/
theorem polarSphereFacePath_map {n : ℕ} (v : Vertex n) :
    (polarFacePath (sphereFaceCentre (n := n) (.inl 0)) (sphereFacePoint v)).map
      (polarSphereHomeomorph n).continuous = graphComplementFacePath v := rfl

/-- The actual based face loop in the three-sphere graph complement
(X 1493–1496). -/
def graphComplementVertexLoop {n : ℕ} (v : Vertex n) :
    Loops (SphereGraphComplement n) (graphComplementNorth n) :=
  toLoop (Path.Homotopic.Quotient.mk (graphComplementFacePath v) ▷
    (Path.Homotopic.Quotient.mk (graphComplementFacePath (n := n) (.inl 0))).symm)

/-- Face zero is the actual nonconstant reference path, so its relative
class is one by cancellation (X 1494–1495). -/
@[simp] theorem graphComplementVertexLoop_zero (n : ℕ) :
    graphComplementVertexLoop (n := n) (.inl 0) = 1 := by
  simp [graphComplementVertexLoop]

/-- Transport through the actual complement homeomorphism preserves the
relative face classes (X 1493–1496). -/
theorem polarSphereGroupIso_vertexLoop {n : ℕ} (v : Vertex n) :
    groupIso (polarSphereHomeomorph n)
      (polarNorth (sphereFaces n) (sphereFaceCentre (n := n) (.inl 0)))
      (polarVertexLoop (sphereFaceCentre (n := n) (.inl 0))
        (sphereFacePoint v) (sphereFacePoint (.inl 0))) =
      graphComplementVertexLoop v := by
  apply toPathClass_injective
  change toPathClass (mapLoops (continuousMapOfHomeomorph (polarSphereHomeomorph n)) _
    (polarVertexLoop _ _ _)) = _
  simp only [mapLoops, toPathClass_mapBasedLoops, polarVertexLoop, graphComplementVertexLoop,
    toPathClass_toLoop, map_trans, map_rev, rev_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.mk_map,
    polarSphereFacePath_map]

/-- The actual face crossings relative to face zero are a free basis of
the original graph complement group (X 1493–1496). -/
theorem exists_graphComplementFreeBasis (n : ℕ) :
    ∃ e : FreeGroup {v : Vertex n // v ≠ .inl 0} ≃*
        Loops (SphereGraphComplement n) (graphComplementNorth n),
      ∀ j, e (FreeGroup.of j) = graphComplementVertexLoop j.val := by
  obtain ⟨e, he⟩ := exists_polarFreeBasis (sphereDualFace (n := n))
    isOpen_sphereDualFace contractibleSpace_sphereDualFace
    (pairwise_disjoint_sphereDualFace n)
    (fun v => ⟨sphereFaceCentre v, sphereFaceCentre_mem v⟩) (.inl 0)
  exact ⟨e.trans (groupIso (polarSphereHomeomorph n) _), fun j =>
    (congrArg (groupIso (polarSphereHomeomorph n) _) (he j)).trans
      (polarSphereGroupIso_vertexLoop j.val)⟩

end ExoticS4.KnotBar.Pants
