module

public import ExoticS4.Paper.Manifold.KnotBarPantsCombinatorics
public import Mathlib.Data.Finset.Sort

/-! # Uniqueness of the faces in the seed triangulation (X 1489–1496) -/

@[expose] public section
set_option maxRecDepth 16384

namespace ExoticS4.KnotBar.Pants

/-- The triangles in `triangles` containing both endpoints of the edge. -/
def trianglesOn {V : Type*} [DecidableEq V] (endpoints : V × V)
    (triangles : Finset (Finset V)) : Finset (Finset V) :=
  triangles.filter fun t => endpoints.1 ∈ t ∧ endpoints.2 ∈ t

/-- A subset of triangles has two incidences at each edge (X 1489–1496). -/
def HasTwoIncidences {V E : Type*} [DecidableEq V] (edge : E → V × V)
    (triangles : Finset (Finset V)) : Prop :=
  ∀ e, (trianglesOn (edge e) triangles).card = 2

-- The bounds on the unknown subset are the required and still possible triangles.
private abbrev TriangleBounds (V : Type*) := Finset (Finset V) × Finset (Finset V)

private def eliminate {V : Type*} [DecidableEq V] (endpoints : V × V)
    (bounds : TriangleBounds V) : Option (TriangleBounds V) :=
  let required := trianglesOn endpoints bounds.1
  let possible := trianglesOn endpoints bounds.2
  let undecided := possible \ required
  if undecided = ∅ then none
  else if required.card = 2 then some (bounds.1, bounds.2 \ undecided)
  else if possible.card = 2 then some (bounds.1 ∪ undecided, bounds.2)
  else none

namespace Seed

/-- The seed edges oriented from the smaller endpoint to the larger. -/
def edgePairs : List (Fin 28 × Fin 28) := List.ofFn edge

/-- The neighbors of a vertex with larger label. -/
def successors (a : Fin 28) : List (Fin 28) :=
  (edgePairs.filter fun p => p.1 == a).map Prod.snd

/-- All three-cliques of the seed graph (X 1489–1496).
Each starts with an increasing edge `a,b`, extends to `c` along `b,c`,
and is retained exactly when its closing side `a,c` is present. -/
def cliques : Finset (Finset (Fin 28)) :=
  (edgePairs.flatMap fun (a, b) =>
    ((successors b).filter fun c => c ∈ successors a).map fun c => {a, b, c}).toFinset

/-- The seed has 66 three-cliques (X 1489–1496). -/
theorem cliques_card : cliques.card = 66 := by
  decide

/-- The vertex sets of the 52 triangles in `face` (X 1489–1496). -/
def faces : Finset (Finset (Fin 28)) :=
  Finset.univ.image fun f => {face f 0, face f 1, face f 2}

private def eliminationOrder : List (Fin 78) :=
  [0, 1, 5, 3, 6, 8, 4, 10, 11, 13, 9, 14, 16, 21, 19, 20, 23, 24, 26, 32, 28, 30, 33, 29,
   35, 38, 34, 39, 40, 45, 43, 44, 48, 49, 52, 57, 55, 56, 59, 60, 62, 67, 64, 65, 70, 71, 68, 72]

set_option maxHeartbeats 3200000 in
-- Kernel reduction checks all 48 elimination steps on the 66 cliques.
private theorem eliminationOrder_result :
    eliminationOrder.foldlM (fun bounds e => eliminate (edge e) bounds) (∅, cliques) =
      some (faces, faces) := by
  decide

end Seed

end ExoticS4.KnotBar.Pants
