/- Actual planar crossing smoothings and signed leaves (F l.1189–1195, 1281–1282). -/
module

public import ExoticS4.Lib.Movie.SquareSmoothing
public import ExoticS4.Lib.Movie.SmoothCrossingAttachment

/-!
# Smoothings at a physical crossing

The two polynomial intervals lie in the original inverse-coordinate domain.
Their image is closed embedded in the actual projection plane. The marked
boundary permutation transports the original planar pairings to the existing
web model; its incoming-end convention determines the web successor.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff

/-- The marked clockwise labels expressed in the original branch
coordinates (F l.1189–1195, 1272–1275). -/
def markedCoordinatePorts (positive : Bool) (mark : Fin 4) :
    Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  (fourBoundaryOrder.trans (Equiv.addRight mark)).trans
    (if positive then Equiv.refl _ else reverseSquarePorts)

/-- Successor for either planar smoothing, with outgoing labels fixed.
Both possible successors are involutions (F l.1189–1195, 1281–1282). -/
def markedSmoothingNext (oriented positive : Bool) (mark : Fin 4) : Equiv.Perm (Fin 2) :=
  if squareSmoothingMate oriented (markedCoordinatePorts positive mark (Sum.inl 0)) =
      markedCoordinatePorts positive mark (Sum.inr 0)
    then Equiv.refl _ else Equiv.swap 0 1

/-- The web successor gives exactly the geometric pairing of physical
marked ports, for both coordinate orientations and all marked starts
(F l.1189–1195, 1281–1282). -/
theorem markedSmoothingNext_ports : ∀ oriented positive mark i,
    markedCoordinatePorts positive mark (Sum.inr (markedSmoothingNext oriented positive mark i)) =
      squareSmoothingMate oriented (markedCoordinatePorts positive mark (Sum.inl i)) := by
  decide

/-- Both planar matching permutations are their own inverses
(F l.1189–1195, 1281–1282). -/
theorem markedSmoothingNext_involutive : ∀ oriented positive mark i,
    markedSmoothingNext oriented positive mark
      (markedSmoothingNext oriented positive mark i) = i := by
  decide

/-- The oriented smoothing in the marked word joins an incoming blue
arrow to an outgoing blue arrow (F l.1189–1195, 1281–1282). -/
theorem markedSmoothingNext_blue : ∀ positive mark i,
    coordinatePortBlueIn (markedCoordinatePorts positive mark
      (Sum.inr (markedSmoothingNext true positive mark i))) =
        !coordinatePortBlueIn (markedCoordinatePorts positive mark (Sum.inl i)) := by
  decide

/-- The two local smoothings differ by the saddle transposition in the
existing web model (F l.1194–1198, 1281–1282). -/
theorem markedSmoothingNext_other : ∀ positive mark,
    markedSmoothingNext false positive mark =
      Equiv.swap 0 1 * markedSmoothingNext true positive mark := by
  decide

variable {L : FramedLink} {p : LinkPole L}

/-- The actual marked-slot bijection, retaining the determinant reversal
of the original crossing coordinates (F l.1189–1195, 1272–1275). -/
def crossingCoordinatePorts (c : Crossing L p) (color : Fin 4 → ZMod 2) :
    Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  markedCoordinatePorts (decide (0 < physicalCrossingDet c)) (fourColorMark color)

/-- This bijection is exactly the previously constructed physical
clockwise and marked order (F l.1189–1195, 1272–1275). -/
theorem crossingCoordinatePorts_eq (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (i : Fin 2 ⊕ Fin 2) :
    crossingCoordinatePorts c color i =
      clockwiseCrossingPortOrder c (markedSquareOrder color (fourBoundaryOrder i)) := by
  simp [crossingCoordinatePorts, markedCoordinatePorts, clockwiseCrossingPortOrder,
    markedSquareOrder]

/-- Both original physical branch curves are replaced inside their own
square, through the same actual inverse-coordinate map
(F l.1189–1195, 1281–1282). -/
def crossingSmoothingMap (c : Crossing L p) (δ : ℝ) (oriented : Bool)
    (x : Fin 2 × unitInterval) : ℝ × ℝ :=
  crossingParametrization c (squareSmoothingMap (crossingParameter c) δ oriented x)

/-- The smooth continuation of one physical smoothing arc through both
of its original boundary ports (F l.1189–1195, 1281–1282). -/
def crossingSmoothingArc (c : Crossing L p) (δ : ℝ) (oriented : Bool) (i : Fin 2)
    (t : ℝ) : ℝ × ℝ :=
  crossingParametrization c (squareSmoothingArc (crossingParameter c) δ oriented i t)

/-- This physical continuation is smooth in the original plane
(F l.1189–1195, 1281–1282). -/
theorem contDiff_crossingSmoothingArc (c : Crossing L p) (δ : ℝ) (oriented : Bool)
    (i : Fin 2) : ContDiff ℝ ∞ (crossingSmoothingArc c δ oriented i) :=
  (contDiff_crossingParametrization c).comp
    (contDiff_squareSmoothingArc (crossingParameter c) δ oriented i)

/-- The physical derivative is the actual crossing-coordinate
differential applied to the polynomial smoothing velocity
(F l.1189–1195, 1281–1282). -/
theorem hasDerivAt_crossingSmoothingArc (c : Crossing L p) (δ : ℝ) (oriented : Bool)
    (i : Fin 2) (t : ℝ) :
    HasDerivAt (crossingSmoothingArc c δ oriented i)
      (fderiv ℝ (crossingParametrization c)
        (squareSmoothingArc (crossingParameter c) δ oriented i t)
          ((-2 * δ * (1 - t)) • squareOutward (squareSmoothingStart i) +
            (2 * δ * t) • squareOutward
              (squareSmoothingMate oriented (squareSmoothingStart i)))) t :=
  (((contDiff_crossingParametrization c).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_squareSmoothingArc (crossingParameter c) δ oriented i t)

/-- The whole physical smoothing arc is regular, including both ports
of its selected square (F l.1189–1195, 1281–1282). -/
theorem deriv_crossingSmoothingArc_ne_zero (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (oriented : Bool) (i : Fin 2) {t : ℝ} (htime : t ∈ Icc (0 : ℝ) 1) :
    deriv (crossingSmoothingArc c δ oriented i) t ≠ 0 := by
  have hi : Injective (fderiv ℝ (crossingParametrization c)
      (squareSmoothingArc (crossingParameter c) δ oriented i t)) :=
    fun x y hxy => injective_crossingTangentMap _ _
      (planarJacobian_ne_zero_of_localDiffeomorph
        (isLocalDiffeomorphAt_crossingParametrization_of_mem c
          (ht (squareSmoothingArc_mem_closedBall _ hδ oriented i htime))))
      ((planar_linear_columns _ x).symm.trans (hxy.trans (planar_linear_columns _ y)))
  exact fun h => squareSmoothingVelocity_ne_zero hδ oriented i t
    (hi (((hasDerivAt_crossingSmoothingArc c δ oriented i t).deriv.symm.trans h).trans
      (map_zero _).symm))

/-- The whole physical smoothing is continuous
(F l.1189–1195, 1281–1282). -/
theorem continuous_crossingSmoothingMap (c : Crossing L p) (δ : ℝ) (oriented : Bool) :
    Continuous (crossingSmoothingMap c δ oriented) :=
  (contDiff_crossingParametrization c).continuous.comp
    (continuous_squareSmoothingMap (crossingParameter c) δ oriented)

/-- Its whole image stays in the same original physical square
(F l.1189–1195, 1281–1282). -/
theorem crossingSmoothingMap_mem_square (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (oriented : Bool) (x : Fin 2 × unitInterval) :
    crossingSmoothingMap c δ oriented x ∈
      crossingParametrization c '' Metric.closedBall (crossingParameter c) δ :=
  ⟨_, squareSmoothingArc_mem_closedBall _ hδ oriented x.1 x.2.property, rfl⟩

/-- No point of either whole physical smoothing arc is identified with
another point: the original coordinate inverse applies on the entire
selected square (F l.1189–1195, 1281–1282). -/
theorem injective_crossingSmoothingMap (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (oriented : Bool) : Injective (crossingSmoothingMap c δ oriented) := by
  intro x y h
  exact injective_squareSmoothingMap _ hδ oriented
    (((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv
      (ht (squareSmoothingArc_mem_closedBall _ hδ oriented x.1 x.2.property))).symm.trans
        ((congrArg (crossingCoordinates c) h).trans
          ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv
            (ht (squareSmoothingArc_mem_closedBall _ hδ oriented y.1 y.2.property)))))

/-- The two actual physical smoothing arcs are closed embedded together
in the original projection plane (F l.1189–1195, 1281–1282). -/
theorem isClosedEmbedding_crossingSmoothingMap (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (oriented : Bool) : IsClosedEmbedding (crossingSmoothingMap c δ oriented) :=
  (continuous_crossingSmoothingMap c δ oriented).isClosedEmbedding
    (injective_crossingSmoothingMap c hδ ht oriented)

/-- Match every marked physical port to its original endpoint of the
chosen smoothing (F l.1189–1195, 1281–1282). -/
def crossingSmoothingEndpointOrder (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (oriented : Bool) : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Bool :=
  (crossingCoordinatePorts c color).trans (squareSmoothingEndpointOrder oriented).symm

/-- The smoothing endpoint and the original marked crossing port are
the same physical point. All four ports occur once
(F l.1189–1195, 1281–1282). -/
theorem crossingSmoothingMap_endpoint (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (δ : ℝ) (oriented : Bool) (i : Fin 2 ⊕ Fin 2) :
    let e := crossingSmoothingEndpointOrder c color oriented i
    crossingSmoothingMap c δ oriented (e.1, if e.2 then 1 else 0) =
      crossingMarkedPort c color δ i := by
  simpa only [crossingSmoothingMap, crossingSmoothingEndpointOrder, Equiv.trans_apply,
    Equiv.apply_symm_apply, crossingCoordinatePorts_eq, crossingMarkedPort,
    clockwiseCrossingSide_zero] using
      congrArg (crossingParametrization c)
        (squareSmoothingMap_endpoint (crossingParameter c) δ oriented
          (crossingSmoothingEndpointOrder c color oriented i))

/-- The local coefficient object with the actual marked port pairing
(F l.1189–1195, 1281–1282). -/
def crossingSmoothingObject {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (c : Crossing L p) (color : Fin 4 → ZMod 2) (oriented : Bool) :
    Gl2.Tangle.FoamCat P k (Fin 2) where
  E := Fin 2
  web := ⟨markedSmoothingNext oriented (decide (0 < physicalCrossingDet c))
    (fourColorMark color), Function.Embedding.refl _⟩
  shift := 0

/-- The coefficient successor matches exactly the original marked
physical ports of the same planar smoothing
(F l.1189–1195, 1281–1282). -/
theorem crossingSmoothingObject_ports {R : Type} [CommRing R]
    (P : Gl2.Pigments R) (k : Type) (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (oriented : Bool) (i : Fin 2) :
    crossingCoordinatePorts c color
        (Sum.inr ((crossingSmoothingObject P k c color oriented).web.next i)) =
      squareSmoothingMate oriented (crossingCoordinatePorts c color (Sum.inl i)) :=
  markedSmoothingNext_ports oriented _ _ i

/-- The algebraic saddle switches exactly the two actual planar
smoothings (F l.1194–1198, 1281–1282). -/
theorem crossingSmoothingObject_surgery {R : Type} [CommRing R]
    (P : Gl2.Pigments R) (k : Type) (c : Crossing L p) (color : Fin 4 → ZMod 2) :
    (crossingSmoothingObject P k c color true).web.surgery (0 : Fin 2) (1 : Fin 2) =
      (crossingSmoothingObject P k c color false).web :=
  congrArg (fun next => (⟨next, Function.Embedding.refl _⟩ : Gl2.Tangle.Web (Fin 2) (Fin 2)))
    (markedSmoothingNext_other (decide (0 < physicalCrossingDet c)) (fourColorMark color)).symm

/-- The signed crossing leaf of F's mirrored diagram. A positive leaf
takes the other smoothing; a negative leaf takes the oriented smoothing
(F l.1273, 1281–1282). -/
def crossingDiagram {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (c : Crossing L p) (color : Fin 4 → ZMod 2) : Gl2.Tangle.Diagram P k (Fin 2) :=
  match mirroredSign c with
  | .positive => .positive (crossingSmoothingObject P k c color false)
      (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)
  | .negative => .negative (crossingSmoothingObject P k c color true)
      (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1)

/-- Each physical crossing contributes precisely one crossing leaf
(F l.1272–1283). -/
theorem crossingDiagram_crossings {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (c : Crossing L p) (color : Fin 4 → ZMod 2) :
    (crossingDiagram P k c color).crossings = 1 := by
  cases h : mirroredSign c <;> simp only [crossingDiagram, h, Gl2.Tangle.Diagram.crossings]

/-- Its sign is the sign of the original physical mirrored crossing,
including crossings between distinct components (F l.1272–1283). -/
theorem crossingDiagram_crossingSign {R : Type} [CommRing R]
    (P : Gl2.Pigments R) (k : Type) (c : Crossing L p) (color : Fin 4 → ZMod 2)
    (i : Fin (crossingDiagram P k c color).crossings) :
    Diagram.crossingSign (crossingDiagram P k c color) i = mirroredSign c := by
  revert i
  unfold crossingDiagram
  cases mirroredSign c <;> exact fun _ => rfl

end ExoticS4.Movie.SmoothSphericalCrossings
