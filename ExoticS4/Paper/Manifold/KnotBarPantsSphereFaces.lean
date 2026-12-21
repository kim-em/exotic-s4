import ExoticS4.Paper.Manifold.KnotBarPantsDualGraph
import ExoticS4.Lib.Simplicial.OpenStar

/-!
# Complementary faces of the realized C7 dual graph

In X 1493–1496 the faces of the dual graph are indexed by the original
vertices. They are the open stars of singleton faces in the barycentric
subdivision. They are open, nonempty, contractible, pairwise disjoint and
exhaust the complement of the actual embedded dual graph. The face at
vertex zero is retained with its original label.
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open ExoticS4.FiniteSimplicial Set

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The vertex of the subdivision representing an original sphere vertex
(X 1493–1496). -/
def dualFaceVertex {n : ℕ} (v : Vertex n) : TauCeti.SetLike.Face (sphereAbstractComplex n) :=
  ⟨{v}, singleton_mem_sphereComplex v⟩

/-- The actual complementary face indexed by an original vertex, in the
subdivision realization (X 1493–1496). -/
def openDualFace {n : ℕ} (v : Vertex n) :
    Set (Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex)) :=
  (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    (sphereAbstractComplex n).toPreAbstractSimplicialComplex).openStarRealization (dualFaceVertex v)

/-- Each complementary face is open (X 1493–1496). -/
theorem isOpen_openDualFace {n : ℕ} (v : Vertex n) : IsOpen (openDualFace v) :=
  isOpen_openStarRealization _ _

/-- Each complementary face is contractible by an explicit open-star
contraction (X 1493–1496). -/
theorem contractibleSpace_openDualFace {n : ℕ} (v : Vertex n) :
    ContractibleSpace (openDualFace v) :=
  contractibleSpace_openStar _ _

/-- Every complementary face contains its original vertex (X 1493–1496). -/
theorem nonempty_openDualFace {n : ℕ} (v : Vertex n) : (openDualFace v).Nonempty :=
  ⟨vertex _ (dualFaceVertex v), by simp [openDualFace]⟩

/-- Face membership is the occurrence of its singleton vertex in the
barycentric carrier (X 1493–1496). -/
theorem mem_openDualFace_iff {n : ℕ} (v : Vertex n)
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex)) :
    x ∈ openDualFace v ↔ dualFaceVertex v ∈ x.val.support :=
  mem_openStarRealization_iff_mem_support _

/-- Exactly the points outside every complementary face lie on the actual
dual graph (X 1493–1496). -/
theorem mem_dualGraph_iff {n : ℕ}
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex)) :
    x.val.support ∈ dualGraphComplex n ↔ ∀ v : Vertex n, x ∉ openDualFace v := by
  constructor
  · intro hx v hv
    have h := hx.2 (dualFaceVertex v) ((mem_openDualFace_iff v x).mp hv)
    simp [dualFaceVertex] at h
  · intro hx
    refine ⟨support_mem _ x, fun σ hσ => ?_⟩
    by_contra hc
    have hpos : 0 < σ.val.card := Finset.card_pos.mpr
      ((sphereAbstractComplex n).isRelLowerSet_faces σ.property).1
    have hone : σ.val.card = 1 := by omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
    have he : σ = dualFaceVertex v := Subtype.ext hv
    subst σ
    exact hx v ((mem_openDualFace_iff v x).mpr hσ)

/-- Distinct original vertices determine disjoint actual complementary
faces (X 1493–1496). -/
theorem eq_of_mem_openDualFace {n : ℕ} {v w : Vertex n}
    {x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex)}
    (hv : x ∈ openDualFace v) (hw : x ∈ openDualFace w) : v = w := by
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff').mp
    (support_mem _ x)
  have h := hchain.2 (dualFaceVertex v) ((mem_openDualFace_iff v x).mp hv)
    (dualFaceVertex w) ((mem_openDualFace_iff w x).mp hw)
  rcases h with h | h
  · simpa [dualFaceVertex] using h
  · exact (by simpa [dualFaceVertex] using h : w = v).symm

/-- Distinct face labels give pairwise disjoint open regions
(X 1493–1496). -/
theorem pairwise_disjoint_openDualFace (n : ℕ) :
    Pairwise (fun v w : Vertex n => Disjoint (openDualFace v) (openDualFace w)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hv hw => h (eq_of_mem_openDualFace hv hw)

/-- The geometric face region in the actual unit sphere (X 1493–1496). -/
def sphereDualFace {n : ℕ} (v : Vertex n) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  subdivisionSphereHomeomorph n '' openDualFace v

/-- Each sphere face is open (X 1493–1496). -/
theorem isOpen_sphereDualFace {n : ℕ} (v : Vertex n) : IsOpen (sphereDualFace v) :=
  (subdivisionSphereHomeomorph n).isOpenMap _ (isOpen_openDualFace v)

/-- Each sphere face is nonempty, with the specified original vertex as
an explicit point (X 1493–1496). -/
theorem nonempty_sphereDualFace {n : ℕ} (v : Vertex n) : (sphereDualFace v).Nonempty :=
  (nonempty_openDualFace v).image _

/-- The actual sphere faces are contractible (X 1493–1496). -/
theorem contractibleSpace_sphereDualFace {n : ℕ} (v : Vertex n) :
    ContractibleSpace (sphereDualFace v) := by
  let := contractibleSpace_openDualFace v
  exact ((subdivisionSphereHomeomorph n).image (openDualFace v)).symm.contractibleSpace

/-- The actual sphere faces remain pairwise disjoint (X 1493–1496). -/
theorem pairwise_disjoint_sphereDualFace (n : ℕ) :
    Pairwise (fun v w : Vertex n => Disjoint (sphereDualFace v) (sphereDualFace w)) := by
  intro v w hvw
  exact Set.disjoint_image_of_injective (subdivisionSphereHomeomorph n).injective
    (pairwise_disjoint_openDualFace n hvw)

/-- A point of the sphere is off the actual embedded dual graph exactly
when it belongs to one of these faces (X 1493–1496). -/
theorem notMem_range_dualGraphInSphere_iff {n : ℕ}
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (sphereAbstractComplex n).toPreAbstractSimplicialComplex)) :
    subdivisionSphereHomeomorph n x ∉ Set.range (dualGraphInSphere n) ↔
      ∃ v : Vertex n, x ∈ openDualFace v := by
  constructor
  · intro h
    by_contra hh
    have hg : x.val.support ∈ dualGraphComplex n :=
      (mem_dualGraph_iff x).mpr fun v hv => hh ⟨v, hv⟩
    exact h ⟨⟨x, hg⟩, rfl⟩
  · rintro ⟨v, hv⟩ ⟨y, hy⟩
    have he : y.val = x := (subdivisionSphereHomeomorph n).injective hy
    exact (mem_dualGraph_iff x).mp (he ▸ y.property) v hv

/-- The actual embedded graph complement is the disjoint union of all
labelled sphere faces (X 1493–1496). -/
theorem compl_range_dualGraphInSphere (n : ℕ) :
    (Set.range (dualGraphInSphere n))ᶜ = ⋃ v : Vertex n, sphereDualFace v := by
  apply Set.ext
  intro y
  obtain ⟨x, rfl⟩ := (subdivisionSphereHomeomorph n).surjective y
  simp only [Set.mem_compl_iff, notMem_range_dualGraphInSphere_iff, Set.mem_iUnion,
    sphereDualFace, (subdivisionSphereHomeomorph n).injective.mem_set_image]

/-- The original vertex is the chosen point in its actual sphere face,
including the face labelled zero (X 1493–1496). -/
def sphereFaceCentre {n : ℕ} (v : Vertex n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  subdivisionSphereHomeomorph n (vertex _ (dualFaceVertex v))

/-- The chosen point belongs to its specified face (X 1493–1496). -/
theorem sphereFaceCentre_mem {n : ℕ} (v : Vertex n) :
    sphereFaceCentre v ∈ sphereDualFace v :=
  ⟨vertex _ (dualFaceVertex v), by simp [openDualFace], rfl⟩

/-- The chosen face points avoid the entire embedded dual graph
(X 1493–1496). -/
theorem sphereFaceCentre_notMem_graph {n : ℕ} (v : Vertex n) :
    sphereFaceCentre v ∉ Set.range (dualGraphInSphere n) :=
  (notMem_range_dualGraphInSphere_iff _).mpr
    ⟨v, by simp [openDualFace]⟩

/-- Distinct face labels select distinct geometric points (X 1493–1496). -/
theorem sphereFaceCentre_injective (n : ℕ) :
    Function.Injective (sphereFaceCentre (n := n)) := by
  intro v w h
  by_contra hvw
  exact Set.disjoint_left.mp (pairwise_disjoint_sphereDualFace n hvw)
    (sphereFaceCentre_mem v) (h ▸ sphereFaceCentre_mem w)

/-- The labelled open faces are exactly the connected components of the
embedded graph complement, with face zero kept as the reference face
(X 1493–1496). -/
theorem connectedComponentIn_graph_compl {n : ℕ} (v : Vertex n) :
    connectedComponentIn (Set.range (dualGraphInSphere n))ᶜ (sphereFaceCentre v) =
      sphereDualFace v := by
  let := contractibleSpace_sphereDualFace v
  have hface : IsPreconnected (sphereDualFace v) := isPreconnected_iff_preconnectedSpace.mpr
    inferInstance
  have hsub : sphereDualFace v ⊆ (Set.range (dualGraphInSphere n))ᶜ := by
    rw [compl_range_dualGraphInSphere]
    exact Set.subset_iUnion _ v
  have hcomp := hface.subset_connectedComponentIn (sphereFaceCentre_mem v) hsub
  apply Set.Subset.antisymm ?_ hcomp
  let U := ⋃ w : Vertex n, ⋃ (_ : w ≠ v), sphereDualFace w
  have ho : IsOpen U := isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_sphereDualFace w
  have hd : Disjoint (sphereDualFace v) U := by
    apply Set.disjoint_left.mpr
    intro y hv hy
    obtain ⟨w, hw, hy⟩ := Set.mem_iUnion₂.mp hy
    exact Set.disjoint_left.mp (pairwise_disjoint_sphereDualFace n hw.symm) hv hy
  apply IsPreconnected.subset_left_of_subset_union (isOpen_sphereDualFace v) ho hd
      ?_ ⟨sphereFaceCentre v, mem_connectedComponentIn (hsub (sphereFaceCentre_mem v)),
        sphereFaceCentre_mem v⟩ isPreconnected_connectedComponentIn
  intro y hy
  have hym := connectedComponentIn_subset (Set.range (dualGraphInSphere n))ᶜ
    (sphereFaceCentre v) hy
  rw [compl_range_dualGraphInSphere] at hym
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hym
  by_cases hwv : w = v
  · exact Or.inl (hwv ▸ hw)
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, hwv, hw⟩)

end ExoticS4.KnotBar.Pants
