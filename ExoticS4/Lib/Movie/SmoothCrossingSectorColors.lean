/- Alternating actual crossing-sector colors (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothSquareSectors
public import ExoticS4.Lib.Movie.SmoothVertexTrimming

/-!
# Alternation of the actual checkerboard colors

At a regular point of each physical crossing branch, the existing winding
jump separates the colors of its two adjacent coordinate sectors. This uses
actual complement points and the same global winding parity, rather than
assigning independent colors to algebraic crossing leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

variable {L : FramedLink} {p : LinkPole L}

/-- Adjacent actual sector colors differ whenever their common physical
axis segment contains the indicated regular source point. The global
vertex-square construction supplies this regularity below
(F l.1189–1195, 1272–1275). -/
theorem crossingSectorParity_ne_of_regular (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) (x : Parameter L) (hx : IsRegularArcPoint L p x)
    (hpoint : projectedPoint L p x =
      crossingParametrization c (squarePort (crossingParameter c) (δ / 2) j)) :
    crossingSectorParity c hδ htrace j ≠ crossingSectorParity c hδ htrace (j + 3) :=
  fun hcolors =>
    let e := (crossingCoordinates c).toOpenPartialHomeomorph
    let U := crossingParametrization c '' squareHalf (crossingParameter c) δ j
    have heq : EqOn e.symm (crossingParametrization c) e.target := fun _ hu =>
      ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_right_inv
        (e.symm.map_source hu)).symm.trans (congrArg (crossingParametrization c) (e.right_inv hu))
    have hH : squareHalf (crossingParameter c) δ j ⊆ e.target :=
      (squareHalf_subset _ _ j).trans ht
    have hU : IsOpen U := by
      simpa only [(heq.mono hH).image_eq] using
        e.symm.isOpen_image_of_subset_source (isOpen_squareHalf _ _ j) hH
    have hxU : projectedPoint L p x ∈ U := hpoint.symm ▸
      (show crossingParametrization c (squarePort (crossingParameter c) (δ / 2) j) ∈ U from
        ⟨_, squarePort_half_mem _ hδ j, rfl⟩)
    let plus := fun h : ℝ => Complex.equivRealProdCLM
      (complexPoint L p x + h • (Complex.I * complexVelocity L p x))
    let minus := fun h : ℝ => Complex.equivRealProdCLM
      (complexPoint L p x - h • (Complex.I * complexVelocity L p x))
    have hp : Continuous plus := Complex.equivRealProdCLM.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
    have hn : Continuous minus := Complex.equivRealProdCLM.continuous.comp
      (continuous_const.sub (continuous_id.smul continuous_const))
    have hzero : (0 : ℝ) ∈ plus ⁻¹' U ∩ minus ⁻¹' U := by
      simpa only [plus, minus, mem_inter_iff, mem_preimage, zero_smul, add_zero, sub_zero,
        complexPoint, ContinuousLinearEquiv.apply_symm_apply] using And.intro hxU hxU
    (exists_checkerboard_jump L p hx).elim fun ε hε =>
      (Metric.mem_nhds_iff.mp
        (((hU.preimage hp).inter (hU.preimage hn)).mem_nhds hzero)).elim fun r hr =>
        let h := min ε r / 2
        have hhpos : 0 < h := half_pos (lt_min hε.1 hr.1)
        have hhε : h ∈ Ioo 0 ε := ⟨hhpos,
          (half_lt_self (lt_min hε.1 hr.1)).trans_le (min_le_left _ _)⟩
        have hhr : h < r := (half_lt_self (lt_min hε.1 hr.1)).trans_le (min_le_right _ _)
        have hnear : plus h ∈ U ∧ minus h ∈ U := hr.2 (by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhpos] using hhr)
        (hε.2 h hhε).elim fun hplus hrest => hrest.elim fun hminus hjump =>
          hjump.2.2
            ((regionParity_eq_on_crossing_half_of_sector_eq c hδ htrace j hcolors
              ⟨_, hplus⟩ hnear.1).trans
              (regionParity_eq_on_crossing_half_of_sector_eq c hδ htrace j hcolors
                ⟨_, hminus⟩ hnear.2).symm)

variable {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))

include hK hdisj

/-- A square contains no other actual projected vertex
(F l.1189–1195, 1272–1275). -/
theorem notMem_vertices_of_mem_square_ne_center {v : projectionVertices L p}
    {y : ℝ × ℝ} (hy : y ∈ K v) (hne : y ≠ v.val) :
    y ∉ projectionVertices L p :=
  fun hp =>
    let w : projectionVertices L p := ⟨y, hp⟩
    Classical.byCases (fun h : w = v => hne (congrArg Subtype.val h))
      (fun h : w ≠ v => disjoint_left.mp (hdisj h) (interior_subset (hK w).mem_interior) hy)

/-- The sectors of each selected actual crossing square have alternating
checkerboard colors. Regularity of the intermediate axis points follows
from the disjoint physical vertex squares, and is not assumed
(F l.1189–1195, 1272–1275). -/
theorem crossingSectorParity_ne (c : Crossing L p) {v : projectionVertices L p}
    (hc : projectedPoint L p (overSheet c) = v.val) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (hKv : K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (j : Fin 4) :
    crossingSectorParity c hδ htrace j ≠ crossingSectorParity c hδ htrace (j + 3) :=
  let u := squarePort (crossingParameter c) (δ / 2) j
  have hu : u ∈ Metric.closedBall (crossingParameter c) δ :=
    squareHalf_subset _ _ j (squarePort_half_mem _ hδ j)
  have ha : crossingParameter c ∈ Metric.closedBall (crossingParameter c) δ :=
    Metric.mem_closedBall_self hδ.le
  have hneq : crossingParametrization c u ≠ v.val := fun h =>
    have hh : crossingParametrization c u = crossingParametrization c (crossingParameter c) :=
      h.trans (hc.symm.trans (crossingParametrization_base c).symm)
    have hueq : u = crossingParameter c :=
      ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv (ht hu)).symm.trans
        ((congrArg (crossingCoordinates c) hh).trans
          ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv (ht ha)))
    have hd : dist u (crossingParameter c) = δ / 2 :=
      (dist_squarePort _ _ j).trans (abs_of_pos (half_pos hδ))
    (half_pos hδ).ne' (hd.symm.trans
      ((congrArg (fun z => dist z (crossingParameter c)) hueq).trans (dist_self _)))
  have hnov : crossingParametrization c u ∉ projectionVertices L p :=
    notMem_vertices_of_mem_square_ne_center hK hdisj
      (hKv.symm ▸ (show crossingParametrization c u ∈
        crossingParametrization c '' Metric.closedBall (crossingParameter c) δ from
          ⟨u, hu, rfl⟩)) hneq
  (crossing_squarePort_mem_range L p c (δ / 2) j).elim fun x hx =>
    crossingSectorParity_ne_of_regular c hδ ht htrace j x
      (isRegularArcPoint_of_projected_notMem_vertices L p (hx.symm ▸ hnov)) hx

/-- Every actual crossing vertex has its own selected square with the
proved alternating actual checkerboard sectors. The supplied crossing is
identified with that same physical crossing (F l.1189–1195, 1272–1275). -/
theorem exists_crossing_square_sectors (c : Crossing L p) (v : projectionVertices L p)
    (hc : projectedPoint L p (overSheet c) = v.val) :
    ∃ (δ : ℝ) (hδ : 0 < δ)
      (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
        crossingParametrization c u ∈ range (projectedPoint L p) ↔
          u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2),
      Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target ∧
      K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ ∧
      ∀ j : Fin 4, crossingSectorParity c hδ htrace j ≠
        crossingSectorParity c hδ htrace (j + 3) := by
  rcases hK v with ⟨δ, hδ, hreg, ht, hKv, htrace⟩ | ⟨d, δ, hd, hδ, ht, hKv, htrace⟩
  · exact (over_ne_under c
      ((hreg _ (congrArg Complex.equivRealProdCLM.symm
        (hc.trans (projected_vertexRepresentative L p v).symm))).trans
      (hreg _ (congrArg Complex.equivRealProdCLM.symm
        ((projected_over_eq_under c).symm.trans
          (hc.trans (projected_vertexRepresentative L p v).symm)))).symm)).elim
  · cases crossing_projection_injective L p (hd.trans hc.symm)
    exact ⟨δ, hδ, htrace, ht, hKv,
      crossingSectorParity_ne hK hdisj c hc hδ ht hKv htrace⟩

omit hK hdisj in
/-- Disjoint actual vertex squares with alternating checkerboard sectors
exist for every framed link and selected pole. No further geometric input
is supplied to this construction (F l.1189–1195, 1272–1275). -/
theorem exists_vertex_squares_with_alternating_sectors (L : FramedLink) (p : LinkPole L) :
    ∃ K : projectionVertices L p → Set (ℝ × ℝ),
      (∀ v, IsVertexSquare L p v (K v)) ∧
      Pairwise (fun v w => Disjoint (K v) (K w)) ∧
      ∀ (c : Crossing L p) (v : projectionVertices L p),
        projectedPoint L p (overSheet c) = v.val →
        ∃ (δ : ℝ) (hδ : 0 < δ)
          (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
            crossingParametrization c u ∈ range (projectedPoint L p) ↔
              u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2),
          Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target ∧
          K v = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ ∧
          ∀ j : Fin 4, crossingSectorParity c hδ htrace j ≠
            crossingSectorParity c hδ htrace (j + 3) :=
  (exists_disjoint_vertex_squares L p).elim fun K hK =>
    ⟨K, hK.1, hK.2, exists_crossing_square_sectors hK.1 hK.2⟩

end ExoticS4.Movie.SmoothSphericalCrossings
