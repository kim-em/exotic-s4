/- Inscribed polygonal links in actual pole coordinates (F l.582–586, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SphericalLinkCircles
public import ExoticS4.Lib.Movie.SmoothLinkPolygons
public import ExoticS4.Lib.Movie.PolygonLinkCrossings

/-!
# Inscribed polygons on the original spherical link

The vertices are original points in pole coordinates, and lift to the original
four-dimensional carrier with its ordered normal coframe. The entire polygonal
components are simple and disjoint and admit one regular projection. The whole
link has a simultaneous topological ambient comparison. Smooth
framing transport, edge framings, and a realized `FramedDiagram` still require
construction (F l.1189–1195, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalLinkPolygons

open Set Function TauCeti
open scoped Manifold ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (L : FramedLink) (p : LinkPole L)

/-- One common mesh for all the actual projected components (F l.582–586). -/
def mesh : ℕ := SmoothLinkPolygons.mesh (SphericalLinkCircles.poleSmoothLink L p)

/-- Every component polygon has at least three vertices (F l.582–586). -/
theorem three_le_mesh : 3 ≤ mesh L p :=
  SmoothLinkPolygons.three_le_mesh (SphericalLinkCircles.poleSmoothLink L p)

/-- A finite disjoint polygonal link inscribed in the actual projected circles.
The simultaneous topological ambient comparison is proved below; smooth
framing transport remains separate (F l.1189–1195). -/
def polygonal : PolygonLink E3 :=
  SmoothLinkPolygons.polygonal (SphericalLinkCircles.poleSmoothLink L p)

/-- The actual component count is preserved (F l.582–586). -/
@[simp] theorem count_polygonal : (polygonal L p).count = SphericalLinkCircles.count L := rfl

/-- Each polygon vertex uses the original positively oriented parameter circle
(F l.582–586). -/
theorem vertex_polygonal (i : Fin (SphericalLinkCircles.count L)) (j : Fin (mesh L p)) :
    ((polygonal L p).component i).toPolygon j =
      SphericalLinkCircles.projected L p i (Circle.exp (j * (2 * Real.pi / mesh L p))) :=
  by simpa only [polygonal, mesh, SphericalLinkCircles.poleSmoothLink_apply] using
    SmoothLinkPolygons.vertex_polygonal (SphericalLinkCircles.poleSmoothLink L p) i j

/-- Inverse stereographic projection recovers the exact original spherical vertex
(F l.582–586). -/
theorem lift_vertex (i : Fin (SphericalLinkCircles.count L)) (j : Fin (mesh L p)) :
    p.lift (((polygonal L p).component i).toPolygon j) =
      SphericalLinkCircles.spherical L i (Circle.exp (j * (2 * Real.pi / mesh L p))) := by
  rw [vertex_polygonal, SphericalLinkCircles.lift_projected]

/-- Every vertex lies on the actual projected carrier (F l.582–586). -/
theorem vertex_mem_support (i : Fin (SphericalLinkCircles.count L)) (j : Fin (mesh L p)) :
    ((polygonal L p).component i).toPolygon j ∈ p.support := by
  rw [vertex_polygonal]
  exact SphericalLinkCircles.projected_mem L p i _

/-- Both original normal covectors at every sampled vertex are retained in the
actual pole coordinates (F l.1272–1283). -/
theorem framingDerivative_vertex (i : Fin (SphericalLinkCircles.count L))
    (j : Fin (mesh L p)) :
    fderiv ℝ p.equation (((polygonal L p).component i).toPolygon j) =
      (fderiv ℝ L.f (SphericalLinkCircles.spherical L i
        (Circle.exp (j * (2 * Real.pi / mesh L p))))).comp
        (fderiv ℝ p.lift (((polygonal L p).component i).toPolygon j)) := by
  simpa only [vertex_polygonal] using SphericalLinkCircles.framingDerivative_projected
    L p i (Circle.exp (j * (2 * Real.pi / mesh L p)))

/-- The two framing covectors at every original vertex remain independent.
This does not construct a framing along the polygon edges (F l.1272–1283). -/
theorem surjective_framingDerivative_vertex (i : Fin (SphericalLinkCircles.count L))
    (j : Fin (mesh L p)) :
    Surjective (fderiv ℝ p.equation (((polygonal L p).component i).toPolygon j)) :=
  p.surjective_fderiv_equation (vertex_mem_support L p i j)

/-- The actual smooth link determines a finite disjoint inscribed polygonal link
with one globally regular finite-crossing projection (F l.582–586). -/
theorem exists_regular_projection (p₀ : E3) :
    ∃ d : E3, d ≠ 0 ∧
      (polygonal L p).toFamily.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      ((polygonal L p).toFamily.doublePoints (Polygon.projAlong ℝ p₀ d)).Finite :=
  (polygonal L p).exists_ne_zero_isRegularProjection (by simp) p₀

/-- The empty original link produces the empty polygonal link, in every
admissible pole chart (F l.582–586). -/
theorem count_empty (p : LinkPole FramedLink.empty) :
    (polygonal FramedLink.empty p).count = 0 :=
  SphericalLinkCircles.count_empty

/-- Choose one nonzero regular direction for all inscribed components together
(F l.582–586). -/
def direction : E3 := (exists_regular_projection L p 0).choose

/-- The chosen direction is nonzero (F l.582–586). -/
theorem direction_ne_zero : direction L p ≠ 0 :=
  (exists_regular_projection L p 0).choose_spec.1

/-- Global regularity holds for the actual inscribed link, including its
mixed-component crossings (F l.582–586). -/
theorem regular : (polygonal L p).toFamily.IsRegularProjection
    (Polygon.projAlong ℝ 0 (direction L p)) :=
  (exists_regular_projection L p 0).choose_spec.2.1

/-- The double points of the chosen projection are finite (F l.582–586). -/
theorem finite_doublePoints :
    ((polygonal L p).toFamily.doublePoints (Polygon.projAlong ℝ 0 (direction L p))).Finite :=
  (exists_regular_projection L p 0).choose_spec.2.2

/-- Actual crossings indexed by the unique physical over sheet. They belong to
the constructed inscribed link, before any framed-isotopy comparison to the
original smooth link (F l.582–586, 1272–1283). -/
abbrev Crossing := (polygonal L p).Crossing 0 (direction L p)

/-- The physical crossings form a finite type (F l.582–586). -/
instance : Finite (Crossing L p) :=
  (polygonal L p).finite_crossing 0 (direction L p) (finite_doublePoints L p)

/-- Enumerate the original inscribed link's crossings, excluding crossings of
the auxiliary walk used in the regular-direction proof (F l.582–586). -/
def crossingEnumeration : Fin (Nat.card (Crossing L p)) ≃ Crossing L p :=
  (polygonal L p).crossingEnumeration 0 (direction L p) (finite_doublePoints L p)

/-- Every spatial double point is a physical sheet of one actual crossing
(F l.582–586). -/
theorem exists_crossing_of_doublePoint
    (x : (polygonal L p).CrossingPoint (Polygon.projAlong ℝ 0 (direction L p))) :
    ∃ c : Crossing L p, (x : E3) = (polygonal L p).overPoint c ∨
      (x : E3) = (polygonal L p).underPoint c :=
  (polygonal L p).exists_crossing_of_doublePoint 0 (direction L p)
    (direction_ne_zero L p) (regular L p) x

/-- No two crossing indices give the same projected crossing (F l.582–586). -/
theorem crossing_projection_injective :
    Injective (fun c : Crossing L p =>
      Polygon.projAlong ℝ 0 (direction L p) ((polygonal L p).overPoint c)) :=
  (polygonal L p).crossing_projection_injective 0 (direction L p)
    (direction_ne_zero L p) (regular L p)

/-- The empty spherical link produces no physical crossing sheets
(F l.582–586). -/
instance crossing_empty (p : LinkPole FramedLink.empty) :
    IsEmpty (Crossing FramedLink.empty p) :=
  ⟨fun c => Fin.elim0 (Fin.cast (count_empty p)
    (mem_iUnion.mp c.val.property.1).choose)⟩

/-- The chosen empty-link projection has zero crossings. This is a geometric
count, preceding the empty-diagram presentation law (F l.582–586, 1272–1283). -/
theorem card_crossing_empty (p : LinkPole FramedLink.empty) :
    Nat.card (Crossing FramedLink.empty p) = 0 := by simp

/-- The same selected polygonal link carrying the physical crossing labels is
ambient isotopic to the entire original pole-chart carrier. This is a single
topological isotopy on three-space; no smooth framing transport is asserted.
F l.582–586, 1189–1195. -/
theorem exists_ambientIsotopy_support : ∃ Φ : AmbientIsotopy E3,
    Φ.final '' p.support = (polygonal L p).support := by
  simpa only [polygonal, SphericalLinkCircles.range_poleSmoothLink] using
    SmoothLinkPolygons.exists_ambientIsotopy_support (SphericalLinkCircles.poleSmoothLink L p)

end ExoticS4.Movie.SphericalLinkPolygons
