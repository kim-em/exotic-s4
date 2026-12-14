/- Physical clockwise crossing boundaries (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothCrossingOrientation
public import ExoticS4.Lib.Movie.SquareBoundaryOrientation
public import ExoticS4.Lib.Movie.SmoothCrossingSectorColors

/-!
# Clockwise order on the actual crossing square

The actual boundary is parametrized by its four sides, through the same four
physical ports. Consecutive sides meet at their common corners. The differential
sends an outward vector followed by a clockwise tangent to negative oriented
area in the fixed projection plane. The crossing sign determines the permutation
from clockwise physical slots to the original branch-coordinate labels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti
open scoped ContDiff Manifold Topology

variable {L : FramedLink} {p : LinkPole L}

/-- Physical sides of the existing crossing square in clockwise order
(F l.1189–1195, 1272–1275). -/
def clockwiseCrossingSide (c : Crossing L p) (δ : ℝ) (j : Fin 4) (s : ℝ) : ℝ × ℝ :=
  orientedCrossingParametrization c (squareSide (crossingParameter c) δ j s)

/-- The physical clockwise tangent is the derivative of the actual side
parametrization (F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_clockwiseCrossingSide (c : Crossing L p) (δ : ℝ) (j : Fin 4) (s : ℝ) :
    HasDerivAt (clockwiseCrossingSide c δ j)
      (fderiv ℝ (orientedCrossingParametrization c)
        (squareSide (crossingParameter c) δ j s) (squareClockwiseTangent j)) s := by
  change HasDerivAt
    (fun t => orientedCrossingParametrization c (squareSide (crossingParameter c) δ j t)) _ s
  exact ((contDiff_orientedCrossingParametrization c).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt s (hasDerivAt_squareSide _ δ j s)

/-- The actual side orientation is clockwise relative to its transported
outward vector, at every side point including the ports
(F l.1189–1195, 1272–1275). -/
theorem crossingDet_clockwiseCrossingSide_neg (c : Crossing L p) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (j : Fin 4) {s : ℝ} (hs : |s| ≤ δ) :
    crossingDet
      (fderiv ℝ (orientedCrossingParametrization c)
        (squareSide (crossingParameter c) δ j s) (squareOutward j))
      (fderiv ℝ (orientedCrossingParametrization c)
        (squareSide (crossingParameter c) δ j s) (squareClockwiseTangent j)) < 0 := by
  rw [crossingDet_map, crossingDet_square_outward_tangent, mul_neg_one]
  exact
    neg_lt_zero.mpr (planarJacobian_orientedCrossing_pos c hδ ht
      (Metric.sphere_subset_closedBall (squareSide_mem_sphere _ hδ j hs)))

/-- The four actual sides join cyclically at their physical corners
(F l.1189–1195, 1272–1275). -/
theorem clockwiseCrossingSide_corner (c : Crossing L p) (δ : ℝ) (j : Fin 4) :
    clockwiseCrossingSide c δ j δ = clockwiseCrossingSide c δ (j + 1) (-δ) :=
  congrArg (orientedCrossingParametrization c) (squareSide_corner _ δ j)

/-- Every actual side point lies on the frontier of the same original
crossing square (F l.1189–1195, 1272–1275). -/
theorem clockwiseCrossingSide_mem_frontier (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (j : Fin 4) {s : ℝ} (hs : |s| ≤ δ) :
    clockwiseCrossingSide c δ j s ∈
      frontier (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) :=
  (frontier_crossing_square L p c hδ ht).symm ▸
    ((orientedCrossingParametrization_image_sphere c δ) ▸
      (show clockwiseCrossingSide c δ j s ∈
          orientedCrossingParametrization c '' Metric.sphere (crossingParameter c) δ from
        ⟨_, squareSide_mem_sphere _ hδ.le j hs, rfl⟩))

/-- The four clockwise sides cover the entire physical square frontier
(F l.1189–1195, 1272–1275). -/
theorem exists_clockwiseCrossingSide_of_mem_frontier (c : Crossing L p) {δ : ℝ}
    (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    {y : ℝ × ℝ}
    (hy : y ∈ frontier
      (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)) :
    ∃ (j : Fin 4) (s : ℝ), |s| ≤ δ ∧ clockwiseCrossingSide c δ j s = y :=
  have he := (frontier_crossing_square L p c hδ ht).trans
    (orientedCrossingParametrization_image_sphere c δ).symm
  (show y ∈ orientedCrossingParametrization c '' Metric.sphere (crossingParameter c) δ from
    he ▸ hy).elim fun _u hu =>
      (exists_squareSide_of_mem_sphere _ hδ.le hu.1).elim fun j hj =>
        hj.elim fun s hs => ⟨j, s, hs.1,
          (congrArg (orientedCrossingParametrization c) hs.2).trans hu.2⟩

/-- Reflection acts on the original four coordinate ports by reversing
the cyclic order, while fixing the horizontal ports
(F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_squarePort (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    horizontalReflection a (squarePort a δ j) = squarePort a δ (reverseSquarePorts j) := by
  fin_cases j <;> apply Prod.ext <;> dsimp [horizontalReflection, squarePort, reverseSquarePorts]
  all_goals ring

/-- The physical clockwise slot-to-port bijection, before choosing a
checkerboard marked starting point (F l.1189–1195, 1272–1275). -/
def clockwiseCrossingPortOrder (c : Crossing L p) : Equiv.Perm (Fin 4) :=
  if 0 < physicalCrossingDet c then Equiv.refl _ else reverseSquarePorts

/-- The midpoint of each clockwise physical side is exactly its original
physical branch port under the determinant-controlled bijection
(F l.1189–1195, 1272–1275). -/
theorem clockwiseCrossingSide_zero (c : Crossing L p) (δ : ℝ) (j : Fin 4) :
    clockwiseCrossingSide c δ j 0 = crossingParametrization c
      (squarePort (crossingParameter c) δ (clockwiseCrossingPortOrder c j)) := by
  by_cases h : 0 < physicalCrossingDet c
  all_goals simp [clockwiseCrossingSide, squareSide_zero, orientedCrossingParametrization,
    clockwiseCrossingPortOrder, h, horizontalReflection_squarePort]

/-- The four physical clockwise slots are distinct actual ports
(F l.1189–1195, 1272–1275). -/
theorem clockwiseCrossingSide_zero_injective (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target) :
    Injective (fun j => clockwiseCrossingSide c δ j 0) := by
  simpa only [clockwiseCrossingSide_zero, Function.comp_def] using
    (crossing_square_ports_injective L p c hδ ht).comp
      (clockwiseCrossingPortOrder c).injective

/-- The entire link meets the physical frontier exactly at the four
clockwise side midpoints, with no omitted strand or port
(F l.1189–1195, 1272–1275). -/
theorem frontier_crossing_square_clockwise_trace (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2) :
    frontier (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∩
      range (projectedPoint L p) = range (fun j => clockwiseCrossingSide c δ j 0) :=
  (frontier_crossing_square_trace L p c hδ ht htrace).trans
    (Subset.antisymm
      (fun _ ⟨j, hj⟩ => ⟨(clockwiseCrossingPortOrder c).symm j,
        (clockwiseCrossingSide_zero c δ _).trans
          ((congrArg (fun i => crossingParametrization c
            (squarePort (crossingParameter c) δ i))
            ((clockwiseCrossingPortOrder c).apply_symm_apply j)).trans hj)⟩)
      (fun _ ⟨j, hj⟩ => ⟨clockwiseCrossingPortOrder c j,
        ((clockwiseCrossingSide_zero c δ j).symm.trans hj)⟩))

/-- Reflection takes each coordinate sector to the corresponding sector
in reversed clockwise order (F l.1189–1195, 1272–1275). -/
theorem horizontalReflection_mem_squareSector (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4)
    (u : ℝ × ℝ) :
    horizontalReflection a u ∈ squareSector a δ (reverseSquareSectors j) ↔
      u ∈ squareSector a δ j := by
  fin_cases j <;> simp [horizontalReflection, squareSector, reverseSquareSectors]
  all_goals grind

/-- Sector following a physical clockwise port, expressed in the original
branch coordinates (F l.1189–1195, 1272–1275). -/
def clockwiseCrossingSectorOrder (c : Crossing L p) : Equiv.Perm (Fin 4) :=
  if 0 < physicalCrossingDet c then Equiv.refl _ else reverseSquareSectors

/-- The actual winding color of the sector following a clockwise
physical port (F l.1189–1195, 1272–1275). -/
def clockwiseCrossingSectorParity (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) : ZMod 2 :=
  crossingSectorParity c hδ htrace (clockwiseCrossingSectorOrder c j)

/-- Reversing cyclic order retains alternation of four colors
(F l.1189–1195, 1272–1275). -/
theorem alternating_reverseSquareSectors (color : Fin 4 → ZMod 2)
    (h : ∀ j, color j ≠ color (j + 3)) (j : Fin 4) :
    color (reverseSquareSectors j) ≠ color (reverseSquareSectors (j + 3)) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  fin_cases j <;> simp_all [reverseSquareSectors, Ne.symm]

/-- The actual sector colors alternate in physical clockwise order.
The original coordinate order is corrected by the same determinant as
the actual side parametrization (F l.1189–1195, 1272–1275). -/
theorem clockwiseCrossingSectorParity_ne (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (h : ∀ j, crossingSectorParity c hδ htrace j ≠
      crossingSectorParity c hδ htrace (j + 3)) (j : Fin 4) :
    clockwiseCrossingSectorParity c hδ htrace j ≠
      clockwiseCrossingSectorParity c hδ htrace (j + 3) := by
  by_cases hp : 0 < physicalCrossingDet c
  · simpa only [clockwiseCrossingSectorParity, clockwiseCrossingSectorOrder, hp,
      ↓reduceIte, Equiv.refl_apply] using h j
  · simpa only [clockwiseCrossingSectorParity, clockwiseCrossingSectorOrder, hp,
      ↓reduceIte] using alternating_reverseSquareSectors _ h j

/-- A point of a clockwise physical sector, in the complement of the
whole original projected link (F l.1189–1195, 1272–1275). -/
def clockwiseCrossingSectorMap (c : Crossing L p) {δ : ℝ}
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u : squareSector (crossingParameter c) δ j) : ProjectionComplement L p :=
  if 0 < physicalCrossingDet c then crossingSectorMap c δ htrace j u
  else crossingSectorMap c δ htrace (reverseSquareSectors j)
    ⟨horizontalReflection (crossingParameter c) u,
      (horizontalReflection_mem_squareSector _ δ j u).mpr u.property⟩

/-- The sector map uses the same corrected physical parametrization as
the clockwise boundary, rather than assigning independent colors
(F l.1189–1195, 1272–1275). -/
theorem clockwiseCrossingSectorMap_val (c : Crossing L p) {δ : ℝ}
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u : squareSector (crossingParameter c) δ j) :
    (clockwiseCrossingSectorMap c htrace j u).val =
      Complex.equivRealProdCLM.symm (orientedCrossingParametrization c u) := by
  by_cases h : 0 < physicalCrossingDet c
  all_goals simp only [clockwiseCrossingSectorMap, orientedCrossingParametrization,
    h, ↓reduceIte, crossingSectorMap]

/-- Every point in a physical clockwise sector has the specified actual
winding color (F l.1189–1195, 1272–1275). -/
theorem regionParity_clockwiseCrossingSectorMap (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u : squareSector (crossingParameter c) δ j) :
    regionParity L p (clockwiseCrossingSectorMap c htrace j u) =
      clockwiseCrossingSectorParity c hδ htrace j := by
  by_cases h : 0 < physicalCrossingDet c
  · simpa only [clockwiseCrossingSectorMap, clockwiseCrossingSectorParity,
      clockwiseCrossingSectorOrder, h, ↓reduceIte, Equiv.refl_apply] using
      regionParity_eq_crossingSectorParity c hδ htrace j u
  · simpa only [clockwiseCrossingSectorMap, clockwiseCrossingSectorParity,
      clockwiseCrossingSectorOrder, h, ↓reduceIte] using
      regionParity_eq_crossingSectorParity c hδ htrace (reverseSquareSectors j)
        ⟨horizontalReflection (crossingParameter c) u,
          (horizontalReflection_mem_squareSector _ δ j u).mpr u.property⟩

end ExoticS4.Movie.SmoothSphericalCrossings
