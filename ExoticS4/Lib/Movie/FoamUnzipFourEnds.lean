module

public import ExoticS4.Lib.Gl2.Tangle.FourEndBraid
public import ExoticS4.Lib.Movie.FoamZipFacet
public import ExoticS4.Lib.Movie.FoamUnzipSaddle

/-!
# Four marked blue ends of the reflected zip

Number the endpoints counterclockwise starting at the negative horizontal
axis. The reflected source web has a red edge joining the two blue
branches. Each complementary blue arc joins the two branches along a
single side of the binding. This identifies the two bare matchings used
in the four-end braid test with the actual marked unzip ends
(BHPW l.597–627, 1555–1563, 1578–1581).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Gl2.Tangle.FourEndBraid

/-- The two bits are the branch of the reflected source web and the blue
side of the binding. The slots are `(-x, -y, +x, +y)`
(BHPW l.597–627, 1578–1581). -/
def unzipPort : Fin 4 ≃ Bool × Bool where
  toFun i := (incoming i, decide (i = 0 ∨ i = 3))
  invFun
    | (true, true) => 0
    | (true, false) => 1
    | (false, false) => 2
    | (false, true) => 3
  left_inv := by decide
  right_inv := by decide

/-- The like-signed matching changes the blue side and keeps the
trivalent vertex (BHPW l.873–886, 1578–1581). -/
theorem unzipPort_adjacent (i : Fin 4) :
    unzipPort (adjacent.σ i) = ((unzipPort i).1, !(unzipPort i).2) := by
  decide +revert

/-- The other matching changes the branch and keeps the blue side
(BHPW l.873–886, 1578–1581). -/
theorem unzipPort_nested (i : Fin 4) :
    unzipPort (nested.σ i) = (!(unzipPort i).1, (unzipPort i).2) := by
  decide +revert

/-- Sewing follows the original radial endpoint of a blue half edge to
the corresponding endpoint of the full arc on the same blue facet
(BHPW l.597–627, 1578–1581). -/
theorem blueEndEdge_one_eq_unzipArc (branch side : Bool) :
    blueEndEdge branch side 1 =
      arcEmbedding false side (if branch == side then 1 else 0) := by
  cases branch <;> cases side <;>
    norm_num [blueEndEdge_one, arcEmbedding_one, arcEmbedding_zero, branchSign, endSign]

/-- The actual marked points at the source of the unzip, in cyclic order
(BHPW l.597–627, 1578–1581). -/
theorem unzipPort_coordinates (i : Fin 4) :
    blueEndEdge (unzipPort i).1 (unzipPort i).2 1 =
      (![!₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1]] : Fin 4 → DiskPlane) i := by
  fin_cases i <;>
    norm_num [unzipPort, incoming, blueEndEdge_one, arcEmbedding_one, arcEmbedding_zero,
      branchSign, endSign]

/-- The theta flag over a port has the blue edge label of its binding
side and the orientation of the four-end word. The two flags with the
same edge label are paired by the full arc at the reflected output
(BHPW l.478–487, 621–627, 1578–1581). -/
theorem unzipPort_theta_flag (i : Fin 4) :
    BicoloredWeb.theta.reverse.ends ((unzipPort i).1, if (unzipPort i).2 then 2 else 1) =
      (if (unzipPort i).2 then 2 else 1, incoming i) := by
  decide +revert

/-- The displacement separating the saddle and the binding maximum fixes
the marked ports on both chronological faces (BHPW l.597–627, 1578–1581). -/
theorem unzipTilt_fix_port (ε : ℝ) (i : Fin 4) (upper : Bool) :
    let z : DiskPlane × ℝ :=
      (blueEndEdge (unzipPort i).1 (unzipPort i).2 1, if upper then 1 else 0)
    z + ε • unzipDisplacement z = z := by
  apply unzipTilt_eq_self_of_le_dist
  rw [Prod.dist_eq]
  exact le_max_of_le_right (by cases upper <;> norm_num [Real.dist_eq])

end ExoticS4.Movie.FoamZipModel
