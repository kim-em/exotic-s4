import ExoticS4.Paper.Manifold.KnotBarCuffNontrivial
import ExoticS4.Paper.Manifold.KnotBarTriangulationEdges
import ExoticS4.Paper.Manifold.KnotBarExteriorBoundary
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# The two transverse directions at each C7 edge

The link of every original edge is a zero-sphere. Its two vertices give
the two actual incident triangles and the two halves of a meridian
annulus on the exterior boundary (X 1489–1496).
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Every original edge has its two distinct endpoints (X 1489–1496). -/
theorem card_edgeVertices {n : ℕ} (e : Edge n) : (edgeVertices e).card = 2 :=
  Finset.card_pair (edge_endpoints_ne e)

/-- The actual combinatorial link of each edge is a zero-sphere
(X 1489–1496). -/
theorem edgeLink_sphere {n : ℕ} (e : Edge n) :
    IsCombinatorialSphere (link (sphereComplex n) (edgeVertices e)) 0 := by
  simpa only [card_edgeVertices, Nat.sub_self] using
    (isCombinatorialSphere_sphereComplex n).isCombinatorialSphere_link
      (edgeVertices_mem e) (card_edgeVertices e).le

private theorem exists_edgeLink_vertices {n : ℕ} (e : Edge n) :
    ∃ a b : Vertex n, a ≠ b ∧
      link (sphereComplex n) (edgeVertices e) = simplexBoundary {a, b} :=
  isCombinatorialSphere_zero_iff.mp (edgeLink_sphere e)

/-- One of the two actual transverse link vertices. The order is an
auxiliary topological choice, independent of positive cuff orientations
(X 1489–1496). -/
def edgeLinkVertex {n : ℕ} (e : Edge n) (b : Bool) : Vertex n :=
  if b then Classical.choose (Classical.choose_spec (exists_edgeLink_vertices e))
  else Classical.choose (exists_edgeLink_vertices e)

/-- The two selected transverse vertices are distinct (X 1489–1496). -/
theorem edgeLinkVertex_ne {n : ℕ} (e : Edge n) :
    edgeLinkVertex e false ≠ edgeLinkVertex e true :=
  (Classical.choose_spec (Classical.choose_spec (exists_edgeLink_vertices e))).1

/-- The complete edge link has exactly these two vertices (X 1489–1496). -/
theorem edgeLink_eq {n : ℕ} (e : Edge n) :
    link (sphereComplex n) (edgeVertices e) =
      simplexBoundary {edgeLinkVertex e false, edgeLinkVertex e true} :=
  (Classical.choose_spec (Classical.choose_spec (exists_edgeLink_vertices e))).2

/-- Both selected vertices are genuine singleton faces of the original
edge link (X 1489–1496). -/
theorem edgeLinkVertex_mem {n : ℕ} (e : Edge n) (b : Bool) :
    ({edgeLinkVertex e b} : Finset (Vertex n)) ∈ link (sphereComplex n) (edgeVertices e) := by
  rw [edgeLink_eq]
  change {edgeLinkVertex e b} ∈
    (simplexBoundary {edgeLinkVertex e false, edgeLinkVertex e true}).faces
  rw [faces_simplexBoundary_pair (edgeLinkVertex_ne e)]
  exact Bool.rec (Or.inl rfl) (Or.inr rfl) b

/-- A transverse link vertex is different from both edge endpoints
(X 1489–1496). -/
theorem edgeLinkVertex_notMem {n : ℕ} (e : Edge n) (b : Bool) :
    edgeLinkVertex e b ∉ edgeVertices e :=
  Finset.disjoint_singleton_left.mp ((mem_link.mp (edgeLinkVertex_mem e b)).2.1)

/-- Neither transverse vertex is the first endpoint (X 1489–1496). -/
theorem edgeLinkVertex_ne_fst {n : ℕ} (e : Edge n) (b : Bool) :
    edgeLinkVertex e b ≠ (edge e).1 :=
  fun h => edgeLinkVertex_notMem e b (by simp only [h, edgeVertices, Finset.mem_insert_self])

/-- Neither transverse vertex is the second endpoint (X 1489–1496). -/
theorem edgeLinkVertex_ne_snd {n : ℕ} (e : Edge n) (b : Bool) :
    edgeLinkVertex e b ≠ (edge e).2 :=
  fun h => edgeLinkVertex_notMem e b (by simp [h, edgeVertices])

/-- Adding either transverse vertex gives an actual triangle of the
original sphere (X 1489–1496). -/
theorem edgeLinkTriangle_mem {n : ℕ} (e : Edge n) (b : Bool) :
    insert (edgeLinkVertex e b) (edgeVertices e) ∈ sphereComplex n := by
  simpa only [Finset.singleton_union] using (mem_link.mp (edgeLinkVertex_mem e b)).2.2

/-- Each of these triangles retains all three distinct vertices
(X 1489–1496). -/
theorem card_edgeLinkTriangle {n : ℕ} (e : Edge n) (b : Bool) :
    (insert (edgeLinkVertex e b) (edgeVertices e)).card = 3 := by
  simp only [Finset.card_insert_of_notMem (edgeLinkVertex_notMem e b), card_edgeVertices]

/-- Each actual transverse triangle is one of the original labelled
triangles; no new triangulation is substituted (X 1489–1496). -/
theorem exists_edgeLinkFace {n : ℕ} (e : Edge n) (b : Bool) :
    ∃ P : Face n, faceVertices P = insert (edgeLinkVertex e b) (edgeVertices e) :=
  let ⟨_, _, hσ, hsub⟩ := edgeLinkTriangle_mem e b
  let ⟨P, _, hP⟩ := Finset.mem_image.mp hσ
  ⟨P, (Finset.eq_of_subset_of_card_le (hP ▸ hsub)
    (by rw [card_faceVertices, card_edgeLinkTriangle])).symm⟩

/-- The labelled triangle on a selected transverse side (X 1489–1496). -/
def edgeLinkFace {n : ℕ} (e : Edge n) (b : Bool) : Face n :=
  Classical.choose (exists_edgeLinkFace e b)

/-- The selected face has precisely the edge and its actual transverse
vertex (X 1489–1496). -/
theorem edgeLinkFace_vertices {n : ℕ} (e : Edge n) (b : Bool) :
    faceVertices (edgeLinkFace e b) = insert (edgeLinkVertex e b) (edgeVertices e) :=
  Classical.choose_spec (exists_edgeLinkFace e b)

end ExoticS4.KnotBar.Pants
