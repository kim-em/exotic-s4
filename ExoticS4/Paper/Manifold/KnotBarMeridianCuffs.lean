import ExoticS4.Lib.Topology.RectangularCircle
import ExoticS4.Paper.Manifold.KnotBarExteriorBoundary
import ExoticS4.Paper.Manifold.KnotBarCuffNontrivial
import ExoticS4.Paper.Manifold.KnotBarTriangulationEdges

/-!
# Embedded edge meridians on the compact C7 exterior boundary

At X 1489–1496, each original triangulation edge gives the boundary of
its truncated edge times the middle interval. Its horizontal sides lie
on the two cap boundaries; its vertical sides lie on the boundaries of
the two adjacent face prisms. These are actual boundary circles.
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

private def edgeEndpointSimplex {n : ℕ} (e : Edge n) (v : Vertex n)
    (hv : v ∈ edgeVertices e) : StandardSimplex (edgeVertices e) :=
  ⟨(vertex (sphereAbstractComplex n) v).val,
    Realization.mem_convexHull_of_support_subset _ _
      (by simpa only [support_vertex] using Finset.singleton_subset_iff.mpr hv)⟩

/-- The entire truncated original edge, with both endpoints on the
closed face-disk circles (X 1489–1496). -/
def truncatedEdgeParam {n : ℕ} (e : Edge n) (s : I) :
    Realization (sphereAbstractComplex n) :=
  (sphereAbstractComplex n).faceInclusion (dualEdgeCentre e)
    (StandardSimplex.lineMap
      (edgeEndpointSimplex e (edge e).1 (by simp [edgeVertices]))
      (edgeEndpointSimplex e (edge e).2 (by simp [edgeVertices])) (facePrismTime s))

/-- Truncated edge coordinates are continuous (X 1489–1496). -/
theorem continuous_truncatedEdgeParam {n : ℕ} (e : Edge n) :
    Continuous (truncatedEdgeParam e) :=
  (continuous_faceInclusion _ _).comp
    ((StandardSimplex.continuous_lineMap _ _).comp continuous_facePrismTime)

/-- Exact barycentric coordinates on the truncated edge (X 1489–1496). -/
theorem truncatedEdgeParam_apply {n : ℕ} (e : Edge n) (s : I) (v : Vertex n) :
    (truncatedEdgeParam e s).val v =
      (1 - (facePrismTime s).val) * (if (edge e).1 = v then 1 else 0) +
      (facePrismTime s).val * (if (edge e).2 = v then 1 else 0) := by
  simp only [truncatedEdgeParam, faceInclusion_val, StandardSimplex.lineMap,
    AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    edgeEndpointSimplex, vertex_val, Finsupp.single_apply]

/-- The first labelled endpoint coordinate determines the position on
the whole truncated edge (X 1489–1496). -/
theorem truncatedEdgeParam_fst {n : ℕ} (e : Edge n) (s : I) :
    (truncatedEdgeParam e s).val (edge e).1 = 3 / 4 - s.val / 2 := by
  simp only [truncatedEdgeParam_apply, Ne.symm (edge_endpoints_ne e),
    ↓reduceIte, mul_one, mul_zero, add_zero, facePrismTime]
  ring

/-- The other labelled coordinate on the truncated edge (X 1489–1496). -/
theorem truncatedEdgeParam_snd {n : ℕ} (e : Edge n) (s : I) :
    (truncatedEdgeParam e s).val (edge e).2 = 1 / 4 + s.val / 2 := by
  simp only [truncatedEdgeParam_apply, edge_endpoints_ne e, ↓reduceIte, mul_one,
    mul_zero, zero_add, facePrismTime]
  ring

/-- No coordinate outside the two endpoints occurs (X 1489–1496). -/
theorem truncatedEdgeParam_other {n : ℕ} (e : Edge n) (s : I) (v : Vertex n)
    (hi : (edge e).1 ≠ v) (hj : (edge e).2 ≠ v) :
    (truncatedEdgeParam e s).val v = 0 := by
  simp only [truncatedEdgeParam_apply, hi, hj, ↓reduceIte, mul_zero, add_zero]

/-- Every point of the truncated edge avoids the open vertex disks
(X 1489–1496). -/
theorem truncatedEdgeParam_le {n : ℕ} (e : Edge n) (s : I) (v : Vertex n) :
    (truncatedEdgeParam e s).val v ≤ 3 / 4 :=
  if hi : (edge e).1 = v then hi ▸
    (by linarith [truncatedEdgeParam_fst e s, s.property.1])
  else if hj : (edge e).2 = v then hj ▸
    (by linarith [truncatedEdgeParam_snd e s, s.property.2])
  else by norm_num [truncatedEdgeParam_other e s v hi hj]

/-- The whole original edge, rather than a vertex, is the support at
every parameter, including both truncated endpoints (X 1489–1496). -/
theorem truncatedEdgeParam_support {n : ℕ} (e : Edge n) (s : I) :
    (truncatedEdgeParam e s).val.support = edgeVertices e := by
  ext v
  exact if hi : (edge e).1 = v then
    ⟨fun _ => by simp only [edgeVertices, ← hi, Finset.mem_insert_self],
      fun _ => Finsupp.mem_support_iff.mpr
        (by linarith [hi ▸ truncatedEdgeParam_fst e s, s.property.2])⟩
    else if hj : (edge e).2 = v then
    ⟨fun _ => by simp only [edgeVertices, ← hj, Finset.mem_insert, Finset.mem_singleton,
        or_true], fun _ => Finsupp.mem_support_iff.mpr
        (by linarith [hj ▸ truncatedEdgeParam_snd e s, s.property.1])⟩
    else
    ⟨fun hv => False.elim (Finsupp.mem_support_iff.mp hv (truncatedEdgeParam_other e s v hi hj)),
      fun hv => False.elim (by simp only [edgeVertices, Finset.mem_insert,
        Finset.mem_singleton, Ne.symm hi, Ne.symm hj, or_false] at hv)⟩

/-- The actual product over a truncated edge in the middle band
(X 1489–1496). -/
def truncatedEdgeBand {n : ℕ} (e : Edge n) (p : I × I) : C7AmbientSphere :=
  sphereBand (originalSphereHomeomorph n (truncatedEdgeParam e p.1), facePrismTime p.2)

/-- The complete edge product is continuously parametrized (X 1489–1496). -/
theorem continuous_truncatedEdgeBand {n : ℕ} (e : Edge n) : Continuous (truncatedEdgeBand e) :=
  continuous_sphereBand.comp
    (((originalSphereHomeomorph n).continuous.comp
      ((continuous_truncatedEdgeParam e).comp continuous_fst)).prodMk
        (continuous_facePrismTime.comp continuous_snd))

/-- The whole edge product retains its two independent parameters
(X 1489–1496). -/
theorem truncatedEdgeBand_injective {n : ℕ} (e : Edge n) :
    Function.Injective (truncatedEdgeBand e) := by
  intro p q h
  exact let hc := (sphereBand_eq_iff _ _).mp h
    let hp := (originalSphereHomeomorph n).injective
      (hc.2 (facePrismTime_ne_zero p.2) (facePrismTime_ne_one p.2))
    Prod.ext (Subtype.ext (by
      linarith [truncatedEdgeParam_fst e p.1, truncatedEdgeParam_fst e q.1,
        congrArg (fun x : Realization (sphereAbstractComplex n) => x.val (edge e).1) hp]))
      (facePrismTime_injective hc.1)

/-- Every side of the edge rectangle lies on the actual exterior
boundary; neither vertical side is omitted (X 1489–1496). -/
theorem truncatedEdgeBand_mem_frontier {n : ℕ} (e : Edge n) (p : I × I)
    (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) :
    truncatedEdgeBand e p ∈ frontier (closedFacePrismUnion n) :=
  let P := (incident e).1
  let ⟨r, hr⟩ := (mem_incident P e).mpr (Or.inl rfl)
  truncatedTriangle_mem_frontier P
    ⟨truncatedEdgeParam e p.1,
      by simpa only [truncatedEdgeParam_support, hr] using edgeVertices_pants_subset P r,
      truncatedEdgeParam_le e p.1⟩ p.2
    (h.elim (fun hs => Or.inr (Or.inr ⟨(edge e).1, by
      norm_num [truncatedEdgeParam_fst, hs]⟩))
      (fun h => h.elim (fun hs => Or.inr (Or.inr ⟨(edge e).2, by
        norm_num [truncatedEdgeParam_snd, hs]⟩))
        (fun ht => ht.elim Or.inl (fun ht => Or.inr (Or.inl ht)))))

/-- The complete embedded rectangular meridian of each original dual
edge, as a map to the actual exterior boundary (X 1489–1496). -/
def exteriorMeridianCuff {n : ℕ} (e : Edge n) (a : RectangularCircle.Rim) :
    frontier (closedFacePrismUnion n) :=
  ⟨truncatedEdgeBand e (RectangularCircle.coord a),
    truncatedEdgeBand_mem_frontier e _ (RectangularCircle.coord_boundary a)⟩

/-- Continuity of every meridian through its four corners (X 1489–1496). -/
theorem continuous_exteriorMeridianCuff {n : ℕ} (e : Edge n) :
    Continuous (exteriorMeridianCuff e) :=
  ((continuous_truncatedEdgeBand e).comp RectangularCircle.continuous_coord).subtype_mk _

/-- Each whole meridian circle is closed embedded on the actual boundary
(X 1489–1496). -/
theorem isClosedEmbedding_exteriorMeridianCuff {n : ℕ} (e : Edge n) :
    IsClosedEmbedding (exteriorMeridianCuff e) :=
  (continuous_exteriorMeridianCuff e).isClosedEmbedding fun _ _ h =>
    RectangularCircle.coord_injective (truncatedEdgeBand_injective e (congrArg Subtype.val h))

/-- The same actual embedded meridian, parametrized by the usual circle
(X 1489–1496). -/
def exteriorMeridianCircle {n : ℕ} (e : Edge n) :
    Circle → frontier (closedFacePrismUnion n) :=
  exteriorMeridianCuff e ∘ RectangularCircle.circleHomeomorph

/-- The ordinary-circle parametrization is also closed embedded
(X 1489–1496). -/
theorem isClosedEmbedding_exteriorMeridianCircle {n : ℕ} (e : Edge n) :
    IsClosedEmbedding (exteriorMeridianCircle e) :=
  (isClosedEmbedding_exteriorMeridianCuff e).comp
    RectangularCircle.circleHomeomorph.isClosedEmbedding

/-- Meridians of different actual triangulation edges are disjoint on
the actual exterior boundary (X 1489–1496). -/
theorem pairwise_disjoint_exteriorMeridianCuff (n : ℕ) :
    Pairwise (fun e f : Edge n =>
      Disjoint (range (exteriorMeridianCuff e)) (range (exteriorMeridianCuff f))) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha⟩ ⟨b, hb⟩
  exact let hc := (sphereBand_eq_iff _ _).mp (congrArg Subtype.val (ha.trans hb.symm))
    let hp := (originalSphereHomeomorph n).injective
      (hc.2 (facePrismTime_ne_zero (RectangularCircle.coord a).2)
        (facePrismTime_ne_one (RectangularCircle.coord a).2))
    hef (edgeVertices_injective n (by
      simpa only [truncatedEdgeParam_support] using
        congrArg (fun x : Realization (sphereAbstractComplex n) => x.val.support) hp))

end ExoticS4.KnotBar.Pants
