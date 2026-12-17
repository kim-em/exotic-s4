import ExoticS4.Paper.Manifold.KnotBarPantsSphereFaces
import TauCeti.Topology.Sphere.UnreducedSuspension
import Mathlib.Topology.Homotopy.Path

/-!
# Geometric face crossings in the three-sphere

Place the realized C7 sphere at the equator of its suspension, which is
homeomorphic to the three-sphere. The suspension segments through the
specified face points are embedded paths between its two poles. They
avoid the whole dual graph and cross the equator only through their
labelled faces (X 1493–1496). Comparing these paths in the graph complement
with the reference paths in the chosen compact solid remains a further step.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The ambient unit two-sphere carrying the C7 triangulation
(X 1489–1496). -/
abbrev C7Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The actual ambient three-sphere (X 1489–1496). -/
abbrev C7AmbientSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The equatorial suspension parameter (X 1493–1496). -/
def equatorTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem equatorTime_ne_zero : equatorTime ≠ 0 := by
  norm_num [equatorTime, Subtype.ext_iff]

@[simp] theorem equatorTime_ne_one : equatorTime ≠ 1 := by
  norm_num [equatorTime, Subtype.ext_iff]

/-- The actual equatorial placement of the realized sphere
(X 1489–1496). -/
def sphereEquator (x : C7Sphere) : C7AmbientSphere :=
  euclideanSphereUnreducedSuspensionHomeomorph 2
    (UnreducedSuspension.mk _ (x, equatorTime))

/-- The equatorial map is continuous (X 1489–1496). -/
theorem continuous_sphereEquator : Continuous sphereEquator :=
  (euclideanSphereUnreducedSuspensionHomeomorph 2).continuous.comp
    ((UnreducedSuspension.mk _).continuous.comp (continuous_id.prodMk continuous_const))

/-- The equatorial map is injective (X 1489–1496). -/
theorem sphereEquator_injective : Function.Injective sphereEquator := by
  intro x y h
  exact (UnreducedSuspension.mk_eq_mk_iff.mp
    ((euclideanSphereUnreducedSuspensionHomeomorph 2).injective h)).2
      equatorTime_ne_zero equatorTime_ne_one

/-- The sphere is closed embedded in the actual three-sphere
(X 1489–1496). -/
theorem isClosedEmbedding_sphereEquator : IsClosedEmbedding sphereEquator :=
  continuous_sphereEquator.isClosedEmbedding sphereEquator_injective

/-- The actual dual graph placed on the equatorial sphere (X 1489–1496). -/
def sphereDualGraphInAmbient (n : ℕ) : DualGraph n → C7AmbientSphere :=
  sphereEquator ∘ dualGraphInSphere n

/-- The graph stays closed embedded after equatorial placement
(X 1489–1496). -/
theorem isClosedEmbedding_sphereDualGraphInAmbient (n : ℕ) :
    IsClosedEmbedding (sphereDualGraphInAmbient n) :=
  isClosedEmbedding_sphereEquator.comp (isClosedEmbedding_dualGraphInSphere n)

/-- The open complement of the actual graph in the three-sphere
(X 1489–1496). This is not a compact regular-neighborhood exterior. -/
abbrev SphereGraphComplement (n : ℕ) :=
  {x : C7AmbientSphere // x ∉ Set.range (sphereDualGraphInAmbient n)}

/-- A fixed northern pole for all face paths at this genus (X 1493–1496). -/
def sphereNorth (n : ℕ) : C7AmbientSphere :=
  euclideanSphereUnreducedSuspensionHomeomorph 2
    (UnreducedSuspension.mk _ (sphereFaceCentre (n := n) (.inl 0), 0))

/-- A fixed southern pole for all face paths at this genus (X 1493–1496). -/
def sphereSouth (n : ℕ) : C7AmbientSphere :=
  euclideanSphereUnreducedSuspensionHomeomorph 2
    (UnreducedSuspension.mk _ (sphereFaceCentre (n := n) (.inl 0), 1))

/-- The actual suspension path through a specified complementary face,
with common endpoints on opposite sides of the sphere (X 1493–1496). -/
def sphereFacePath {n : ℕ} (v : Vertex n) : Path (sphereNorth n) (sphereSouth n) where
  toFun t := euclideanSphereUnreducedSuspensionHomeomorph 2
    (UnreducedSuspension.mk _ (sphereFaceCentre v, t))
  continuous_toFun := (euclideanSphereUnreducedSuspensionHomeomorph 2).continuous.comp
    ((UnreducedSuspension.mk _).continuous.comp (continuous_const.prodMk continuous_id))
  source' := congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
    (UnreducedSuspension.mk_zero_eq _ _)
  target' := congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
    (UnreducedSuspension.mk_one_eq _ _)

/-- Each whole face crossing is an embedded arc (X 1493–1496). -/
theorem isClosedEmbedding_sphereFacePath {n : ℕ} (v : Vertex n) :
    IsClosedEmbedding (sphereFacePath v) :=
  (sphereFacePath v).continuous.isClosedEmbedding fun _ _ h =>
    (UnreducedSuspension.mk_eq_mk_iff.mp
      ((euclideanSphereUnreducedSuspensionHomeomorph 2).injective h)).1

/-- The path meets the equatorial sphere precisely once, at its specified
face point and at the middle parameter (X 1493–1496). -/
theorem sphereFacePath_equator_iff {n : ℕ} (v : Vertex n) (t : I) (x : C7Sphere) :
    sphereFacePath v t = sphereEquator x ↔ t = equatorTime ∧ x = sphereFaceCentre v := by
  change euclideanSphereUnreducedSuspensionHomeomorph 2
      (UnreducedSuspension.mk _ (sphereFaceCentre v, t)) =
    euclideanSphereUnreducedSuspensionHomeomorph 2
      (UnreducedSuspension.mk _ (x, equatorTime)) ↔ _
  rw [(euclideanSphereUnreducedSuspensionHomeomorph 2).injective.eq_iff,
    UnreducedSuspension.mk_eq_mk_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, (h equatorTime_ne_zero equatorTime_ne_one).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ _ => rfl⟩

/-- The two common endpoints lie on opposite sides of the sphere and are
distinct (X 1493–1496). -/
theorem sphereNorth_ne_south (n : ℕ) : sphereNorth n ≠ sphereSouth n := by
  intro h
  have ht := (UnreducedSuspension.mk_eq_mk_iff.mp
    ((euclideanSphereUnreducedSuspensionHomeomorph 2).injective h)).1
  exact zero_ne_one ht

/-- Every point of every face-crossing path avoids the entire actual
equatorial dual graph (X 1493–1496). -/
theorem sphereFacePath_notMem_graph {n : ℕ} (v : Vertex n) (t : I) :
    sphereFacePath v t ∉ Set.range (sphereDualGraphInAmbient n) := by
  rintro ⟨z, hz⟩
  have h := (sphereFacePath_equator_iff v t (dualGraphInSphere n z)).mp hz.symm
  exact sphereFaceCentre_notMem_graph v ⟨z, h.2⟩

/-- The actual northern pole, as a point of the graph complement
(X 1493–1496). -/
def graphComplementNorth (n : ℕ) : SphereGraphComplement n :=
  ⟨sphereNorth n, by simpa using sphereFacePath_notMem_graph (n := n) (.inl 0) 0⟩

/-- The actual southern pole, as a point of the graph complement
(X 1493–1496). -/
def graphComplementSouth (n : ℕ) : SphereGraphComplement n :=
  ⟨sphereSouth n, by simpa using sphereFacePath_notMem_graph (n := n) (.inl 0) 1⟩

/-- The face crossing as an actual path in the graph complement,
including vertex zero (X 1493–1496). -/
def graphComplementFacePath {n : ℕ} (v : Vertex n) :
    Path (graphComplementNorth n) (graphComplementSouth n) where
  toFun t := ⟨sphereFacePath v t, sphereFacePath_notMem_graph v t⟩
  continuous_toFun := (sphereFacePath v).continuous.subtype_mk _
  source' := Subtype.ext (sphereFacePath v).source
  target' := Subtype.ext (sphereFacePath v).target

/-- Face crossings are embedded even when considered in the actual graph
complement (X 1493–1496). -/
theorem isClosedEmbedding_graphComplementFacePath {n : ℕ} (v : Vertex n) :
    IsClosedEmbedding (graphComplementFacePath v) :=
  (graphComplementFacePath v).continuous.isClosedEmbedding
    fun _ _ h => (isClosedEmbedding_sphereFacePath v).injective (congrArg Subtype.val h)

/-- Different face paths intersect only at their common poles; their
interiors are pairwise disjoint (X 1493–1496). -/
theorem sphereFacePath_eq_iff {n : ℕ} (v w : Vertex n) (t u : I) :
    sphereFacePath v t = sphereFacePath w u ↔
      t = u ∧ (t ≠ 0 → t ≠ 1 → v = w) := by
  change euclideanSphereUnreducedSuspensionHomeomorph 2
      (UnreducedSuspension.mk _ (sphereFaceCentre v, t)) =
    euclideanSphereUnreducedSuspensionHomeomorph 2
      (UnreducedSuspension.mk _ (sphereFaceCentre w, u)) ↔ _
  simp only [(euclideanSphereUnreducedSuspensionHomeomorph 2).injective.eq_iff,
    UnreducedSuspension.mk_eq_mk_iff, (sphereFaceCentre_injective n).eq_iff]

/-- Each actual path crosses the sphere in its specified connected face,
and no other face (X 1493–1496). -/
theorem sphereFacePath_face_iff {n : ℕ} (v w : Vertex n) (t : I) :
    sphereFacePath v t ∈ sphereEquator '' sphereDualFace w ↔ t = equatorTime ∧ v = w := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨ht, hcx⟩ := (sphereFacePath_equator_iff v t x).mp he.symm
    refine ⟨ht, ?_⟩
    by_contra hvw
    exact Set.disjoint_left.mp (pairwise_disjoint_sphereDualFace n hvw)
      (sphereFaceCentre_mem v) (hcx ▸ hx)
  · rintro ⟨rfl, rfl⟩
    exact ⟨sphereFaceCentre v, sphereFaceCentre_mem v,
      ((sphereFacePath_equator_iff v equatorTime (sphereFaceCentre v)).mpr ⟨rfl, rfl⟩).symm⟩

end ExoticS4.KnotBar.Pants
