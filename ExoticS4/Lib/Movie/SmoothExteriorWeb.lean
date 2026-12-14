/- The planar exterior web of the actual projection (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorCheckerboard
public import ExoticS4.Lib.Movie.FramedDiagram

/-!
# The exterior web and its physical endpoints

Cut after every exterior interval. The resulting web has identity successor:
each outgoing end is paired formally with the incoming end of the same arc.
Both ends remain cut. Their actual placements are the already constructed
checkerboard port bijection; no gluing across a vertex square is made here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

/-- Cut every actual exterior interval at its two physical ends
(F l.1189–1195, 1272–1275). -/
def exteriorWeb :
    Gl2.Tangle.Web (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))
      (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :=
  ⟨Equiv.refl _, Function.Embedding.refl _⟩

/-- The exterior object in the existing coefficient category, with no
quantum shift (F l.1190–1200, 1272–1275). -/
def exteriorObject {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    Gl2.Tangle.FoamCat P k (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) where
  E := ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)
  fintype := Fintype.ofFinite _
  decEq := Classical.decEq _
  web := exteriorWeb
  shift := 0

/-- The actual exterior supplies a flat leaf of the existing diagram
syntax (F l.1189–1195, 1272–1275). -/
def exteriorDiagram {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    Gl2.Tangle.Diagram P k (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :=
  .flat (exteriorObject P k)

/-- The incoming and outgoing ends of this flat web are precisely the
original physical ports, each used once. True denotes outgoing
(F l.1189–1195, 1272–1275). -/
def exteriorWebPort :
    (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) × Bool) ≃ squarePorts L p K :=
  checkerboardExteriorPortEquiv

/-- The actual planar parametrization of every whole closed exterior
interval (F l.1189–1195, 1272–1275). -/
def exteriorWebMap (x : Σ a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj),
    Icc a.interval.lower a.interval.upper) : ℝ × ℝ :=
  x.1.projectedArc x.2

/-- The whole parametrization is continuous on the finite disjoint union
of the original intervals (F l.1189–1195, 1272–1275). -/
theorem continuous_exteriorWebMap :
    Continuous (exteriorWebMap (K := K) (hK := hK) (hdisj := hdisj)) := by
  exact continuous_sigma fun a => a.isClosedEmbedding_projectedArc.continuous

/-- Distinct actual exterior intervals have disjoint closed images;
their parametrization retains all points and endpoints
(F l.1189–1195, 1272–1275). -/
theorem injective_exteriorWebMap :
    Injective (exteriorWebMap (K := K) (hK := hK) (hdisj := hdisj)) := by
  rintro ⟨a, t⟩ ⟨b, u⟩ h
  cases a.eq_of_projectedArc_eq b t u h
  exact congrArg (Sigma.mk a) (a.isClosedEmbedding_projectedArc.injective h)

/-- The whole exterior is closed embedded in the actual plane, including
every physical attachment (F l.1189–1195, 1272–1275). -/
theorem isClosedEmbedding_exteriorWebMap :
    IsClosedEmbedding (exteriorWebMap (K := K) (hK := hK) (hdisj := hdisj)) := by
  exact continuous_exteriorWebMap.isClosedEmbedding injective_exteriorWebMap

/-- This flat leaf covers exactly the full projected link outside the
open vertex squares (F l.1189–1195, 1272–1275). -/
theorem range_exteriorWebMap :
    range (exteriorWebMap (K := K) (hK := hK) (hdisj := hdisj)) =
      range (projectedPoint L p) \ ⋃ v, interior (K v) := by
  simpa only [exteriorWebMap, range_sigma_eq_iUnion_range, closedExterior] using
    (closedExterior_eq (K := K) (hK := hK) (hdisj := hdisj))

/-- The outgoing and incoming labels of the exterior object refer to the
same actual interval; the identity successor does not glue its cut
(F l.1189–1195, 1272–1275). -/
theorem exteriorWeb_next_out (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :
    exteriorWeb.next (exteriorWeb.out a) = a := rfl

/-- All colorings of the cut exterior intervals are admissible: there
are no uncut junctions (F l.1190–1200). -/
theorem exteriorWeb_adm (σ : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) → Bool) :
    exteriorWeb.Adm σ := by
  exact fun _ _ => rfl

/-- The exterior introduces no crossing leaves (F l.1272–1275). -/
theorem exteriorDiagram_crossings {R : Type} [CommRing R]
    (P : Gl2.Pigments R) (k : Type) :
    (exteriorDiagram (K := K) (hK := hK) (hdisj := hdisj) P k).crossings = 0 := rfl

/-- Reorientation keeps the shaded side on the left along the whole
actual exterior interval (F l.1189–1195, 1272–1275). -/
theorem exteriorWeb_colors (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :
    (if a.checkerboardForward then a.leftParity else a.rightParity) = 1 ∧
      (if a.checkerboardForward then a.rightParity else a.leftParity) = 0 :=
  a.checkerboardForward_colors

end ExoticS4.Movie.SmoothSphericalCrossings
