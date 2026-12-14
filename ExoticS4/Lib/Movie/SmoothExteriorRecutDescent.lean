/- Common refinement at an actual regular-square port (F l.596–605, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorRecut
/-! # Common refinement of cuts at a regular-square port -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set Gl2.Tangle

variable {L : FramedLink} {p : LinkPole L}
  {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

local notation "A" => ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)
local notation "Verts" => projectionVertices L p
local notation "v₀" => Equiv.symm (Finite.equivFin Verts)
local notation "BoundaryAt" => fun i : Fin (Nat.card Verts) =>
  VertexPiece.Boundary (vertexPiece hK (v₀ i))

/-- Insert the cut strictly inside the regular leaf, keeping the exterior as supplied.
Both contexts retain the same physical port bijection (F l.1195–1196, 1272–1275). -/
def localSubdivision (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i))
    (c : BoundaryAt i) (O : FoamCat P k A) :
    MovieTool.Recut ((globalVertexContextWithExterior hK hdisj P k i O).plug (.flat X))
      ((globalVertexContextWithExterior hK hdisj P k i O).plug
        (.flat (X.cutStrand c true))) :=
  .inContext _ (flatRecut P k (X.cutRecut c true))

/-- The common refinement retains both cuts. The two orders of insertion give the
same signed chain map in the actual closed exterior (F l.599–605, 1272–1283). -/
theorem subdivision_square (i : Fin (Nat.card Verts)) (X : FoamCat P k (BoundaryAt i))
    (c : BoundaryAt i) (q : ℤ) :
    let O : FoamCat P k A := {exteriorObject P k with shift := q}
    let O' := subdividedExterior hK hdisj P k i c q
    (localSubdivision hK hdisj P k i X c O).iso.hom ≫
        (exteriorSubdivision hK hdisj P k i c q (.flat (X.cutStrand c true))).iso.hom =
      (exteriorSubdivision hK hdisj P k i c q (.flat X)).iso.hom ≫
        (localSubdivision hK hdisj P k i X c O').iso.hom := by
  exact exteriorSubdivision_naturality hK hdisj P k i c q
    (flatRecut P k (X.cutRecut c true)).iso.hom

end ExoticS4.Movie.SmoothSphericalCrossings
