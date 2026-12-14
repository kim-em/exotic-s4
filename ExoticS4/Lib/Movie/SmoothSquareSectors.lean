/- Actual checkerboard colors in crossing sectors (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothSquarePortSides

/-!
# Winding parity on the actual crossing sectors

The four coordinate sectors are ordered between successive clockwise coordinate
ports. Their actual images avoid the whole projected link. The existing winding
parity is constant on each sector. Alternation of their colors and identification
of the physical oriented cyclic order are further comparison statements.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

/-- The four open sectors between successive clockwise coordinate ports:
southeast, southwest, northwest, northeast (F l.1189–1195, 1272–1275). -/
def squareSector (a : ℝ × ℝ) (δ : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![Ioo a.1 (a.1 + δ) ×ˢ Ioo (a.2 - δ) a.2,
    Ioo (a.1 - δ) a.1 ×ˢ Ioo (a.2 - δ) a.2,
    Ioo (a.1 - δ) a.1 ×ˢ Ioo a.2 (a.2 + δ),
    Ioo a.1 (a.1 + δ) ×ˢ Ioo a.2 (a.2 + δ)]

/-- Each coordinate sector is preconnected (F l.1189–1195). -/
theorem isPreconnected_squareSector (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    IsPreconnected (squareSector a δ j) := by
  fin_cases j
  all_goals exact isPreconnected_Ioo.prod isPreconnected_Ioo

/-- Every sector stays inside its coordinate square and avoids both axes
(F l.1189–1195, 1272–1275). -/
theorem squareSector_subset (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    squareSector a δ j ⊆ {u | u ∈ Metric.closedBall a δ ∧ u.1 ≠ a.1 ∧ u.2 ≠ a.2} := by
  intro u hu
  fin_cases j
  all_goals simp [squareSector] at hu
  all_goals grind [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]

/-- A specified interior point of each coordinate sector
(F l.1189–1195, 1272–1275). -/
def squareSectorPoint (a : ℝ × ℝ) (δ : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(a.1 + δ / 2, a.2 - δ / 2), (a.1 - δ / 2, a.2 - δ / 2),
    (a.1 - δ / 2, a.2 + δ / 2), (a.1 + δ / 2, a.2 + δ / 2)]

/-- The specified sector points lie strictly off both crossing axes
(F l.1189–1195, 1272–1275). -/
theorem squareSectorPoint_mem (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (j : Fin 4) :
    squareSectorPoint a δ j ∈ squareSector a δ j := by
  fin_cases j
  all_goals simp [squareSectorPoint, squareSector, half_pos hδ, half_lt_self hδ]

/-- Open halves of the coordinate square around its four axis segments
(F l.1189–1195, 1272–1275). -/
def squareHalf (a : ℝ × ℝ) (δ : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![Ioo a.1 (a.1 + δ) ×ˢ Ioo (a.2 - δ) (a.2 + δ),
    Ioo (a.1 - δ) (a.1 + δ) ×ˢ Ioo (a.2 - δ) a.2,
    Ioo (a.1 - δ) a.1 ×ˢ Ioo (a.2 - δ) (a.2 + δ),
    Ioo (a.1 - δ) (a.1 + δ) ×ˢ Ioo a.2 (a.2 + δ)]

/-- Each coordinate half-square is open (F l.1189–1195). -/
theorem isOpen_squareHalf (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    IsOpen (squareHalf a δ j) := by
  fin_cases j
  all_goals exact isOpen_Ioo.prod isOpen_Ioo

/-- The coordinate half-squares stay inside the full closed square
(F l.1189–1195, 1272–1275). -/
theorem squareHalf_subset (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) :
    squareHalf a δ j ⊆ Metric.closedBall a δ := by
  intro u hu
  fin_cases j
  all_goals simp [squareHalf] at hu
  all_goals grind [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]

/-- The midpoint of each coordinate axis segment lies in its open half-square
(F l.1189–1195, 1272–1275). -/
theorem squarePort_half_mem (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (j : Fin 4) :
    squarePort a (δ / 2) j ∈ squareHalf a δ j := by
  fin_cases j
  all_goals simp [squarePort, squareHalf, half_pos hδ, half_lt_self hδ, hδ]

/-- Away from the two axes, a half-square is the union of its two adjacent
coordinate sectors (F l.1189–1195, 1272–1275). -/
theorem squareHalf_mem_sectors (a : ℝ × ℝ) (δ : ℝ) (j : Fin 4) {u : ℝ × ℝ}
    (hu : u ∈ squareHalf a δ j) (hx : u.1 ≠ a.1) (hy : u.2 ≠ a.2) :
    u ∈ squareSector a δ j ∨ u ∈ squareSector a δ (j + 3) := by
  fin_cases j
  all_goals simp [squareHalf, squareSector] at hu ⊢
  all_goals grind

variable {L : FramedLink} {p : LinkPole L}

/-- Each actual coordinate sector maps into the complement of the whole
projected link; the full-link trace excludes every other strand
(F l.1189–1195, 1272–1275). -/
def crossingSectorMap (c : Crossing L p) (δ : ℝ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u : squareSector (crossingParameter c) δ j) : ProjectionComplement L p :=
  ⟨Complex.equivRealProdCLM.symm (crossingParametrization c u), fun x he =>
    ((htrace u (squareSector_subset _ _ j u.property).1).mp
      ⟨x, Complex.equivRealProdCLM.symm.injective he⟩).elim
        (squareSector_subset _ _ j u.property).2.1
        (squareSector_subset _ _ j u.property).2.2⟩

/-- The physical map of a coordinate sector into the actual link complement
is continuous (F l.1189–1195, 1272–1275). -/
theorem continuous_crossingSectorMap (c : Crossing L p) (δ : ℝ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) : Continuous (crossingSectorMap c δ htrace j) :=
  continuous_induced_rng.mpr
    ((Complex.equivRealProdCLM.symm.continuous.comp
      (contDiff_crossingParametrization c).continuous).comp continuous_subtypeVal)

/-- The actual integral winding index is constant on each crossing sector
(F l.1189–1195, 1272–1275). -/
theorem regionIndex_crossingSector_eq (c : Crossing L p) (δ : ℝ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u v : squareSector (crossingParameter c) δ j) :
    regionIndex L p (crossingSectorMap c δ htrace j u) =
      regionIndex L p (crossingSectorMap c δ htrace j v) :=
  letI := Subtype.preconnectedSpace (isPreconnected_squareSector (crossingParameter c) δ j)
  ((isLocallyConstant_regionIndex L p).comp_continuous
    (continuous_crossingSectorMap c δ htrace j)).apply_eq_of_preconnectedSpace u v

/-- Winding parity, and hence the actual checkerboard color, is constant
on each crossing sector (F l.1189–1195, 1272–1275). -/
theorem regionParity_crossingSector_eq (c : Crossing L p) (δ : ℝ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u v : squareSector (crossingParameter c) δ j) :
    regionParity L p (crossingSectorMap c δ htrace j u) =
      regionParity L p (crossingSectorMap c δ htrace j v) :=
  congrArg (fun n : ℤ => (n : ZMod 2)) (regionIndex_crossingSector_eq c δ htrace j u v)

/-- The actual checkerboard color of each coordinate sector, selected at
its specified interior point (F l.1189–1195, 1272–1275). -/
def crossingSectorParity (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) : ZMod 2 :=
  regionParity L p (crossingSectorMap c δ htrace j
    ⟨squareSectorPoint _ δ j, squareSectorPoint_mem _ hδ j⟩)

/-- Every physical point in a coordinate sector has its actual selected
checkerboard color (F l.1189–1195, 1272–1275). -/
theorem regionParity_eq_crossingSectorParity (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (u : squareSector (crossingParameter c) δ j) :
    regionParity L p (crossingSectorMap c δ htrace j u) = crossingSectorParity c hδ htrace j :=
  regionParity_crossingSector_eq c δ htrace j u
    ⟨squareSectorPoint _ δ j, squareSectorPoint_mem _ hδ j⟩

/-- If two adjacent sector colors agree, every actual complement point
in their coordinate half-square has that same color
(F l.1189–1195, 1272–1275). -/
theorem regionParity_eq_on_crossing_half_of_sector_eq (c : Crossing L p) {δ : ℝ}
    (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (heq : crossingSectorParity c hδ htrace j =
      crossingSectorParity c hδ htrace (j + 3)) (y : ProjectionComplement L p)
    (hy : Complex.equivRealProdCLM y.val ∈
      crossingParametrization c '' squareHalf (crossingParameter c) δ j) :
    regionParity L p y = crossingSectorParity c hδ htrace j :=
  hy.elim fun u hu =>
    have hn : crossingParametrization c u ∉ range (projectedPoint L p) :=
      fun ⟨x, hx⟩ => y.property x ((congrArg Complex.equivRealProdCLM.symm
        (hx.trans hu.2)).trans (Complex.equivRealProdCLM.symm_apply_apply y.val))
    have ha := not_or.mp (fun h => hn ((htrace u
      (squareHalf_subset _ _ j hu.1)).mpr h))
    (squareHalf_mem_sectors _ _ j hu.1 ha.1 ha.2).elim
      (fun hsector =>
        have hpoint : crossingSectorMap c δ htrace j ⟨u, hsector⟩ = y :=
          Subtype.ext ((congrArg Complex.equivRealProdCLM.symm hu.2).trans
            (Complex.equivRealProdCLM.symm_apply_apply y.val))
        hpoint ▸ regionParity_eq_crossingSectorParity c hδ htrace j ⟨u, hsector⟩)
      (fun hsector =>
        have hpoint : crossingSectorMap c δ htrace (j + 3) ⟨u, hsector⟩ = y :=
          Subtype.ext ((congrArg Complex.equivRealProdCLM.symm hu.2).trans
            (Complex.equivRealProdCLM.symm_apply_apply y.val))
        hpoint ▸ (regionParity_eq_crossingSectorParity c hδ htrace (j + 3)
          ⟨u, hsector⟩).trans heq.symm)

end ExoticS4.Movie.SmoothSphericalCrossings
