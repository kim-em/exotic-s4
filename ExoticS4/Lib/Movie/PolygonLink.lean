/-
Explicit finite polygon-link realization for GM.1 (F l.582–586).
-/
module

public import TauCeti.Geometry.Polygon.Simple
public import ExoticS4.Lib.Movie.PolygonProjection
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite polygonal links as embedded unions of circles

Reuse TauCeti's realization of a simple polygon as an embedded circle. Pairwise
disjoint component boundaries give one closed embedding of a finite union of circles,
with exactly the polygonal support as its range. This is a topological polygonal model;
no smoothing, normal framing, or comparison with the project's smooth framed germs is
asserted here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite disjoint family of oriented polygonal circles. The cyclic vertex order
specifies traversal direction. F l.582–586; the empty link is allowed. -/
structure PolygonLink (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  count : ℕ
  component : Fin count → TauCeti.SimplePolygon ℝ V
  disjoint : Pairwise (fun i j => Disjoint
    ((component i).toPolygon.boundary ℝ) ((component j).toPolygon.boundary ℝ))

namespace PolygonLink

variable (L : PolygonLink V)

/-- The actual union of polygon boundaries. -/
def support : Set V := ⋃ i, (L.component i).toPolygon.boundary ℝ

/-- Realization of the finite union of oriented circles using TauCeti's parametrizations. -/
def realize : Fin L.count × Circle → V := fun x => (L.component x.1).realize x.2

/-- Each realized point belongs to its specified component. -/
theorem realize_mem_component (i : Fin L.count) (z : Circle) :
    L.realize (i, z) ∈ (L.component i).toPolygon.boundary ℝ := by
  exact (L.component i).range_realize ▸ mem_range_self z

/-- Realization recovers exactly the original union, including the empty case. -/
theorem range_realize : Set.range L.realize = L.support := by
  simp only [Set.ext_iff, support, mem_iUnion, ← TauCeti.SimplePolygon.range_realize,
    Set.mem_range, Prod.exists, realize, forall_const]

/-- Continuity of all component parametrizations gives joint continuity because the
finite component index is discrete. -/
theorem continuous_realize : Continuous L.realize := by
  exact continuous_prod_of_discrete_left.mpr
    (fun i => (L.component i).isClosedEmbedding_realize.continuous)

/-- Distinct components never realize the same point. -/
theorem component_eq_of_realize_eq {i j : Fin L.count} {z w : Circle}
    (h : L.realize (i, z) = L.realize (j, w)) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (L.disjoint hij)
    (h ▸ L.realize_mem_component i z) (L.realize_mem_component j w)

/-- Disjointness and TauCeti's component embeddings give an injective realization. -/
theorem injective_realize : Function.Injective L.realize := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  cases L.component_eq_of_realize_eq h
  exact Prod.ext rfl ((L.component i).isClosedEmbedding_realize.injective h)

/-- F l.582–586: an actual closed embedding of a finite union of circles, obtained
without rebuilding TauCeti's polygonal-circle theorem. -/
theorem isClosedEmbedding_realize : IsClosedEmbedding L.realize := by
  exact L.continuous_realize.isClosedEmbedding L.injective_realize

/-- The realized support, with its subspace topology, is explicitly homeomorphic to
the finite union of parameter circles. -/
def homeomorphSupport : (Fin L.count × Circle) ≃ₜ L.support :=
  L.isClosedEmbedding_realize.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr L.range_realize)

/-- The polygonal link support is compact. -/
theorem isCompact_support : IsCompact L.support := by
  exact L.range_realize ▸ isCompact_range L.continuous_realize

/-- Compactness of the support as a topological space. -/
instance compactSpace_support : CompactSpace L.support :=
  isCompact_iff_compactSpace.mp L.isCompact_support

/-- Local connectedness comes from the finite union of circles via the explicit
homeomorphism, not from compactness alone. -/
instance locallyConnectedSpace_support : LocallyConnectedSpace L.support :=
  L.homeomorphSupport.symm.locallyConnectedSpace

/-- The actual polygonal support has finitely many connected components.
This makes no assertion yet about an arbitrary smooth cone-and-germ link. -/
theorem finite_connectedComponents_support : Finite (ConnectedComponents L.support) := by
  infer_instance

/-- Forget embedding conditions to use the common-projection theorem of GM.1b. -/
def toFamily : PolygonFamily V where
  count := L.count
  size i := (L.component i).numVertices
  component i := (L.component i).toPolygon

/-- The projection adapter retains the actual support. -/
@[simp] theorem support_toFamily : L.toFamily.support = L.support := rfl

/-- A finite polygonal link has a globally regular projection with finitely many
crossings, while retaining its explicit embedded-circle realization. F l.582–586. -/
theorem exists_ne_zero_isRegularProjection (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    ∃ d : V, d ≠ 0 ∧ L.toFamily.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      (L.toFamily.doublePoints (Polygon.projAlong ℝ p₀ d)).Finite := by
  exact L.toFamily.exists_ne_zero_isRegularProjection hV p₀

end PolygonLink

end ExoticS4.Movie
