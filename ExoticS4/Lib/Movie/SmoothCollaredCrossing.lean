/- Physical crossing smoothings with fixed radial collars (F l.1189–1195, 1281–1282). -/
module

public import ExoticS4.Lib.Movie.SquareCollaredSmoothing
public import ExoticS4.Lib.Movie.SmoothCrossingExterior

/-!
# Collared smoothings in the actual crossing coordinates

Both whole closed intervals are embedded and regular. The original marked
port pairing is retained, and neighborhoods of every endpoint coincide
with the original physical radial branch.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff

variable {L : FramedLink} {p : LinkPole L}

/-- Both original physical branch curves are replaced inside their own
square, through the same actual inverse-coordinate map
(F l.1189–1195, 1281–1282). -/
def crossingCollaredMap (c : Crossing L p) (δ : ℝ) (oriented : Bool)
    (x : Fin 2 × unitInterval) : ℝ × ℝ :=
  crossingParametrization c (squareCollaredMap (crossingParameter c) δ oriented x)

/-- The smooth continuation of one physical smoothing arc through both
of its original boundary ports (F l.1189–1195, 1281–1282). -/
def crossingCollaredArc (c : Crossing L p) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    (t : ℝ) : ℝ × ℝ :=
  crossingParametrization c (squareCollaredArc (crossingParameter c) δ oriented i t)

/-- This physical continuation is smooth in the original plane
(F l.1189–1195, 1281–1282). -/
theorem contDiff_crossingCollaredArc (c : Crossing L p) (δ : ℝ) (oriented : Bool)
    (i : Fin 2) : ContDiff ℝ ∞ (crossingCollaredArc c δ oriented i) :=
  (contDiff_crossingParametrization c).comp
    (contDiff_squareCollaredArc (crossingParameter c) δ oriented i)

/-- The physical derivative is the actual crossing-coordinate
differential applied to the collared smoothing velocity
(F l.1189–1195, 1281–1282). -/
theorem hasDerivAt_crossingCollaredArc (c : Crossing L p) (δ : ℝ) (oriented : Bool)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (crossingCollaredArc c δ oriented i)
      (fderiv ℝ (crossingParametrization c)
        (squareCollaredArc (crossingParameter c) δ oriented i t)
          ((-δ * deriv squareCollarCoefficient (1 - t)) • squareOutward (squareSmoothingStart i) +
            (δ * deriv squareCollarCoefficient t) • squareOutward
              (squareSmoothingMate oriented (squareSmoothingStart i)))) t :=
  (((contDiff_crossingParametrization c).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_squareCollaredArc (crossingParameter c) δ oriented i t)

/-- The whole physical collared arc is regular, including both ports
of its selected square (F l.1189–1195, 1281–1282). -/
theorem deriv_crossingCollaredArc_ne_zero (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (oriented : Bool) (i : Fin 2) {t : ℝ} (htime : t ∈ Icc (0 : ℝ) 1) :
    deriv (crossingCollaredArc c δ oriented i) t ≠ 0 := by
  have hi : Injective (fderiv ℝ (crossingParametrization c)
      (squareCollaredArc (crossingParameter c) δ oriented i t)) :=
    fun x y hxy => injective_crossingTangentMap _ _
      (planarJacobian_ne_zero_of_localDiffeomorph
        (isLocalDiffeomorphAt_crossingParametrization_of_mem c
          (ht (squareCollaredArc_mem_closedBall _ hδ oriented i htime))))
      ((planar_linear_columns _ x).symm.trans (hxy.trans (planar_linear_columns _ y)))
  exact fun h => squareCollaredVelocity_ne_zero (t := t) hδ oriented i
    (hi (((hasDerivAt_crossingCollaredArc c δ oriented i t).deriv.symm.trans h).trans
      (map_zero _).symm))

/-- The whole physical smoothing is continuous
(F l.1189–1195, 1281–1282). -/
theorem continuous_crossingCollaredMap (c : Crossing L p) (δ : ℝ) (oriented : Bool) :
    Continuous (crossingCollaredMap c δ oriented) :=
  (contDiff_crossingParametrization c).continuous.comp
    (continuous_squareCollaredMap (crossingParameter c) δ oriented)

/-- Its whole image stays in the same original physical square
(F l.1189–1195, 1281–1282). -/
theorem crossingCollaredMap_mem_square (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (x : Fin 2 × unitInterval) :
    crossingCollaredMap c δ oriented x ∈
      crossingParametrization c '' Metric.closedBall (crossingParameter c) δ :=
  ⟨_, squareCollaredArc_mem_closedBall _ hδ oriented x.1 x.2.property, rfl⟩

/-- No point of either whole physical collared arc is identified with
another point: the original coordinate inverse applies on the entire
selected square (F l.1189–1195, 1281–1282). -/
theorem injective_crossingCollaredMap (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (oriented : Bool) : Injective (crossingCollaredMap c δ oriented) := by
  intro x y h
  exact injective_squareCollaredMap _ hδ oriented
    (((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv
      (ht (squareCollaredArc_mem_closedBall _ hδ oriented x.1 x.2.property))).symm.trans
        ((congrArg (crossingCoordinates c) h).trans
          ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv
            (ht (squareCollaredArc_mem_closedBall _ hδ oriented y.1 y.2.property)))))

/-- The two actual physical smoothing arcs are closed embedded together
in the original projection plane (F l.1189–1195, 1281–1282). -/
theorem isClosedEmbedding_crossingCollaredMap (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (oriented : Bool) : IsClosedEmbedding (crossingCollaredMap c δ oriented) :=
  (continuous_crossingCollaredMap c δ oriented).isClosedEmbedding
    (injective_crossingCollaredMap c hδ ht oriented)

/-- The smoothing endpoint and the original marked crossing port are
the same physical point. All four ports occur once
(F l.1189–1195, 1281–1282). -/
theorem crossingCollaredMap_endpoint (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (δ : ℝ) (oriented : Bool) (i : Fin 2 ⊕ Fin 2) :
    let e := crossingSmoothingEndpointOrder c color oriented i
    crossingCollaredMap c δ oriented (e.1, if e.2 then 1 else 0) =
      crossingMarkedPort c color δ i := by
  simpa only [crossingCollaredMap, crossingSmoothingEndpointOrder, Equiv.trans_apply,
    Equiv.apply_symm_apply, crossingCoordinatePorts_eq, crossingMarkedPort,
    clockwiseCrossingSide_zero] using
      congrArg (crossingParametrization c)
        (squareCollaredMap_endpoint (crossingParameter c) δ oriented
          (crossingSmoothingEndpointOrder c color oriented i))

/-- The full initial collar coincides with the original physical radial
branch, including its continuation outside the square
(F l.1189–1195, 1281–1282). -/
theorem crossingCollaredArc_initial (c : Crossing L p) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    {t : ℝ} (ht : t ≤ 1 / 4) :
    crossingCollaredArc c δ oriented i t = crossingParametrization c
      (squarePort (crossingParameter c) (δ * (1 - t)) (squareSmoothingStart i)) :=
  congrArg (crossingParametrization c)
    ((squareCollaredArc_initial _ δ oriented i ht).trans
      (squarePort_eq_add_smul _ _ _).symm)

/-- The full final collar is the other unchanged physical radial branch
(F l.1189–1195, 1281–1282). -/
theorem crossingCollaredArc_final (c : Crossing L p) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    {t : ℝ} (ht : 3 / 4 ≤ t) :
    crossingCollaredArc c δ oriented i t = crossingParametrization c
      (squarePort (crossingParameter c) (δ * t)
        (squareSmoothingMate oriented (squareSmoothingStart i))) :=
  congrArg (crossingParametrization c)
    ((squareCollaredArc_final _ δ oriented i ht).trans
      (squarePort_eq_add_smul _ _ _).symm)

variable {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}
    (c : Crossing L p) {v : projectionVertices L p} {δ : ℝ}
    (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (hcolors : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3))

include hcolors

/-- At a marked outgoing crossing port, either actual smoothing and the
selected incoming exterior end have exactly the same physical point
(F l.1189–1195, 1272–1282). -/
theorem crossingCollaredMap_exterior_out (oriented : Bool) (i : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let e := crossingSmoothingEndpointOrder c color oriented (Sum.inl i)
    let a := (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color
      (Sum.inl i)).1
    crossingCollaredMap c δ oriented (e.1, if e.2 then 1 else 0) =
      (exteriorWebPort (a, false)).val :=
  (crossingCollaredMap_endpoint c (clockwiseCrossingSectorParity c hδ htrace)
    δ oriented (Sum.inl i)).trans
      (congrArg Subtype.val (exteriorWebPort_crossing_out c hδ ht hKv htrace hcolors i)).symm

/-- The corresponding physical equality at a marked incoming crossing
port retains the selected outgoing exterior end
(F l.1189–1195, 1272–1282). -/
theorem crossingCollaredMap_exterior_in (oriented : Bool) (i : Fin 2) :
    let color := clockwiseCrossingSectorParity c hδ htrace
    let e := crossingSmoothingEndpointOrder c color oriented (Sum.inr i)
    let a := (crossingExteriorEnd (hK := hK) (hdisj := hdisj) c hδ ht hKv color
      (Sum.inr i)).1
    crossingCollaredMap c δ oriented (e.1, if e.2 then 1 else 0) =
      (exteriorWebPort (a, true)).val :=
  (crossingCollaredMap_endpoint c (clockwiseCrossingSectorParity c hδ htrace)
    δ oriented (Sum.inr i)).trans
      (congrArg Subtype.val (exteriorWebPort_crossing_in c hδ ht hKv htrace hcolors i)).symm

end ExoticS4.Movie.SmoothSphericalCrossings
