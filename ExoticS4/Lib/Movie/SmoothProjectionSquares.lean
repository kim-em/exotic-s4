/- Coordinate squares at actual projected vertices (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkGraph

/-!
# Coordinate squares for planar cuts

The previously constructed smooth coordinates cut the actual projected link
into one regular arc or two physical crossing branches. Inside any prescribed
positive neighborhood, choose a closed coordinate square retaining these
full-link trace equations. The square lies in the smooth coordinate domain;
it is not an assumed planar gluing or a diagram expression.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- The actual planar boundary of a compact coordinate square is the
image of its parameter boundary under the local coordinate homeomorphism
(F l.1189–1195, 1272–1275). -/
theorem frontier_image_closedBall (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall a δ ⊆ e.source) :
    frontier (e '' Metric.closedBall a δ) = e '' Metric.sphere a δ := by
  have himage : e.IsImage (Metric.closedBall a δ) (e '' Metric.closedBall a δ) := by
    intro u hu
    constructor
    · rintro ⟨v, hv, hvu⟩
      exact (e.injOn (h hv) hu hvu) ▸ hv
    · exact fun hv => ⟨u, hv, rfl⟩
  have hclosed : IsClosed (e '' Metric.closedBall a δ) :=
    ((isCompact_closedBall a δ).image_of_continuousOn (e.continuousOn.mono h)).isClosed
  have htarget : e '' Metric.closedBall a δ ⊆ e.target :=
    fun _ ⟨u, hu, he⟩ => he ▸ e.map_source (h hu)
  have hfsub : frontier (e '' Metric.closedBall a δ) ⊆ e.target :=
    fun _ hy => htarget (hclosed.closure_eq ▸ (frontier_subset_closure hy))
  simpa only [frontier_closedBall a hδ.ne',
    inter_eq_right.mpr (Metric.sphere_subset_closedBall.trans h), inter_eq_right.mpr hfsub]
      using himage.frontier.image_eq.symm

/-- A positive coordinate square is a genuine neighborhood of its center
in the actual plane (F l.1189–1195, 1272–1275). -/
theorem center_mem_interior_image_closedBall
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ)
    {δ : ℝ} (hδ : 0 < δ) (h : Metric.closedBall a δ ⊆ e.source) :
    e a ∈ interior (e '' Metric.closedBall a δ) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((e.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans h)).mem_nhds ⟨a, Metric.mem_ball_self hδ, rfl⟩)
      (image_mono Metric.ball_subset_closedBall))

/-- The four axis ports of a coordinate square, in clockwise coordinate
order starting on the positive horizontal axis. The orientation of the
actual crossing coordinates is a separate determinant calculation
(F l.1189–1195, 1272–1275). -/
def squarePort (a : ℝ × ℝ) (δ : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(a.1 + δ, a.2), (a.1, a.2 - δ), (a.1 - δ, a.2), (a.1, a.2 + δ)]

/-- A positive square has four distinct labelled ports
(F l.1189–1195, 1272–1275). -/
theorem squarePort_injective (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Injective (squarePort a δ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [squarePort, Prod.mk.injEq] <;> linarith

/-- The coordinate axes meet the square boundary precisely at its four
labelled ports (F l.1189–1195, 1272–1275). -/
theorem square_boundary_axes (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ × ℝ) :
    (u ∈ Metric.sphere a δ ∧ (u.1 = a.1 ∨ u.2 = a.2)) ↔
      u ∈ range (squarePort a δ) := by
  rcases a with ⟨a, b⟩
  rcases u with ⟨x, y⟩
  simp only [Metric.mem_sphere, Prod.dist_eq, Real.dist_eq, mem_range,
    Fin.exists_fin_succ, squarePort, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Prod.mk.injEq, Fin.exists_fin_zero, or_false]
  constructor
  · rintro ⟨hs, rfl | rfl⟩
    · have habs : |y - b| = δ := by
        simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (y - b))] using hs
      rcases (abs_eq hδ.le).mp habs with h | h
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
      · exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    · have habs : |x - a| = δ := by
        simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x - a))] using hs
      rcases (abs_eq hδ.le).mp habs with h | h
      · exact Or.inl ⟨by linarith, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals simp [abs_of_pos hδ, hδ.le]

/-- A horizontal regular arc meets a coordinate square boundary only at
its right and left ports (F l.1189–1195, 1272–1275). -/
theorem square_boundary_horizontal (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ × ℝ) :
    (u ∈ Metric.sphere a δ ∧ u.2 = a.2) ↔
      u = squarePort a δ 0 ∨ u = squarePort a δ 2 := by
  constructor
  · rintro ⟨hu, hy⟩
    obtain ⟨j, rfl⟩ := (square_boundary_axes a hδ u).mp ⟨hu, Or.inr hy⟩
    fin_cases j <;> simp_all [squarePort]
  · rintro (rfl | rfl)
    · exact ⟨((square_boundary_axes a hδ _).mpr ⟨0, rfl⟩).1, rfl⟩
    · exact ⟨((square_boundary_axes a hδ _).mpr ⟨2, rfl⟩).1, rfl⟩

/-- At every actual regular arc point, an arbitrarily small closed
coordinate square has exactly the horizontal arc as its full projected
trace. The original positive angular parameter is retained
(F l.1189–1195, 1272–1275). -/
theorem exists_arc_square {x : Parameter L} (hx : IsRegularArcPoint L p x)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target ∧
      arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ ⊆
        Metric.ball (projectedPoint L p x) ρ ∧
      ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
        arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0 := by
  obtain ⟨r, hr, -, haxis⟩ := exists_ball_arc_axis L p hx
  let U := (arcCoordinates L p x).target ∩
    (arcParametrization L p x) ⁻¹' Metric.ball (projectedPoint L p x) (min r ρ)
  have hU : IsOpen U := (arcCoordinates L p x).open_target.inter
    (Metric.isOpen_ball.preimage (contDiff_arcParametrization L p x).continuous)
  have hxU : arcParameter L x ∈ U :=
    ⟨arcParameter_mem_target L p x, by
      simpa only [mem_preimage, arcParametrization_base] using
        Metric.mem_ball_self (lt_min hr hρ)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hsub : Metric.closedBall (arcParameter L x) (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, fun u hu => (hsub hu).1, ?_, ?_⟩
  · rintro y ⟨u, hu, rfl⟩
    exact Metric.ball_subset_ball (min_le_right _ _) (hsub hu).2
  · intro u hu
    have he := (isLocalDiffeomorphAt_arcParametrization L p x).localInverse_left_inv
      (hsub hu).1
    simpa only [arcCoordinates, he] using haxis (arcParametrization L p x u)
      (Metric.ball_subset_ball (min_le_left _ _) (hsub hu).2)

/-- At every physical crossing, an arbitrarily small closed coordinate
square has precisely the two original crossing branches as its whole-link
trace. Its axes keep both original positive parameters and sheet labels
(F l.1189–1195, 1272–1275). -/
theorem exists_crossing_square (c : Crossing L p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target ∧
      crossingParametrization c '' Metric.closedBall (crossingParameter c) δ ⊆
        Metric.ball (projectedPoint L p (overSheet c)) ρ ∧
      ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
        crossingParametrization c u ∈ range (projectedPoint L p) ↔
          u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2 := by
  obtain ⟨r, hr, -, haxes⟩ := exists_ball_crossing_axes c
  let U := (crossingCoordinates c).target ∩
    crossingParametrization c ⁻¹' Metric.ball (projectedPoint L p (overSheet c)) (min r ρ)
  have hU : IsOpen U := (crossingCoordinates c).open_target.inter
    (Metric.isOpen_ball.preimage (contDiff_crossingParametrization c).continuous)
  have hcU : crossingParameter c ∈ U :=
    ⟨crossingParameter_mem_target c, by
      simpa only [mem_preimage, crossingParametrization_base] using
        Metric.mem_ball_self (lt_min hr hρ)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hcU)
  have hsub : Metric.closedBall (crossingParameter c) (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, fun u hu => (hsub hu).1, ?_, ?_⟩
  · rintro y ⟨u, hu, rfl⟩
    exact Metric.ball_subset_ball (min_le_right _ _) (hsub hu).2
  · intro u hu
    have he := (isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv
      (hsub hu).1
    simpa only [crossingCoordinates, he] using haxes (crossingParametrization c u)
      (Metric.ball_subset_ball (min_le_left _ _) (hsub hu).2)

/-- The parametrized regular-arc square is a closed embedded square in
the actual projection plane (F l.1189–1195, 1272–1275). -/
theorem isClosedEmbedding_arc_square (x : Parameter L) {δ : ℝ}
    (h : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target) :
    IsClosedEmbedding (fun u : Metric.closedBall (arcParameter L x) δ =>
      arcParametrization L p x u) := by
  apply ((contDiff_arcParametrization L p x).continuous.comp
    continuous_subtypeVal).isClosedEmbedding
  intro u v huv
  exact Subtype.ext (((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_left_inv
    (h u.property)).symm.trans ((congrArg (arcCoordinates L p x) huv).trans
      ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_left_inv (h v.property))))

/-- The parametrized crossing square is a closed embedded square in the
actual plane, with the two physical branches inside it
(F l.1189–1195, 1272–1275). -/
theorem isClosedEmbedding_crossing_square (c : Crossing L p) {δ : ℝ}
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target) :
    IsClosedEmbedding (fun u : Metric.closedBall (crossingParameter c) δ =>
      crossingParametrization c u) := by
  apply ((contDiff_crossingParametrization c).continuous.comp
    continuous_subtypeVal).isClosedEmbedding
  intro u v huv
  exact Subtype.ext (((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv
    (h u.property)).symm.trans ((congrArg (crossingCoordinates c) huv).trans
      ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv (h v.property))))

/-- The actual crossing branches meet the selected square boundary
precisely at the four labelled coordinate ports
(F l.1189–1195, 1272–1275). -/
theorem crossing_square_boundary_trace (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2)
    (u : ℝ × ℝ) :
    (u ∈ Metric.sphere (crossingParameter c) δ ∧
      crossingParametrization c u ∈ range (projectedPoint L p)) ↔
        u ∈ range (squarePort (crossingParameter c) δ) :=
  (and_congr_right fun hu => htrace u (Metric.sphere_subset_closedBall hu)).trans
    (square_boundary_axes _ hδ u)

/-- The actual regular arc meets its selected square boundary at exactly
the right and left coordinate ports (F l.1189–1195, 1272–1275). -/
theorem arc_square_boundary_trace (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (u : ℝ × ℝ) :
    (u ∈ Metric.sphere (arcParameter L x) δ ∧
      arcParametrization L p x u ∈ range (projectedPoint L p)) ↔
        u = squarePort (arcParameter L x) δ 0 ∨
          u = squarePort (arcParameter L x) δ 2 :=
  (and_congr_right fun hu => htrace u (Metric.sphere_subset_closedBall hu)).trans
    (square_boundary_horizontal _ hδ u)

/-- The four actual physical crossing ports are distinct. The proof uses
the inverse of the actual smooth crossing coordinates
(F l.1189–1195, 1272–1275). -/
theorem crossing_square_ports_injective (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target) :
    Injective (crossingParametrization c ∘ squarePort (crossingParameter c) δ) := by
  intro i j hij
  have hi := h (Metric.sphere_subset_closedBall
    ((square_boundary_axes _ hδ _).mpr ⟨i, rfl⟩).1)
  have hj := h (Metric.sphere_subset_closedBall
    ((square_boundary_axes _ hδ _).mpr ⟨j, rfl⟩).1)
  exact squarePort_injective _ hδ
    (((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv hi).symm.trans
      ((congrArg (crossingCoordinates c) hij).trans
        ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_left_inv hj)))

/-- The actual frontier of a regular-arc square is the image of the
parameter-square boundary (F l.1189–1195, 1272–1275). -/
theorem frontier_arc_square (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target) :
    frontier (arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ) =
      arcParametrization L p x '' Metric.sphere (arcParameter L x) δ := by
  let e := (arcCoordinates L p x).toOpenPartialHomeomorph
  have heq : EqOn e.symm (arcParametrization L p x) e.target := fun u hu =>
    ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_right_inv
      (e.symm.map_source hu)).symm.trans (congrArg (arcParametrization L p x) (e.right_inv hu))
  have hf := frontier_image_closedBall e.symm _ hδ h
  simpa only [(heq.mono h).image_eq,
    (heq.mono (Metric.sphere_subset_closedBall.trans h)).image_eq] using hf

/-- The actual regular arc point is in the planar interior of its
coordinate square (F l.1189–1195, 1272–1275). -/
theorem arcPoint_mem_interior_square (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target) :
    projectedPoint L p x ∈
      interior (arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ) := by
  let e := (arcCoordinates L p x).toOpenPartialHomeomorph
  have heq : EqOn e.symm (arcParametrization L p x) e.target := fun u hu =>
    ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_right_inv
      (e.symm.map_source hu)).symm.trans (congrArg (arcParametrization L p x) (e.right_inv hu))
  simpa only [(heq.mono h).image_eq, heq (h (Metric.mem_closedBall_self hδ.le)),
    arcParametrization_base] using center_mem_interior_image_closedBall e.symm _ hδ h

/-- The actual frontier of a physical-crossing square is the image of the
parameter-square boundary (F l.1189–1195, 1272–1275). -/
theorem frontier_crossing_square (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target) :
    frontier (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) =
      crossingParametrization c '' Metric.sphere (crossingParameter c) δ := by
  let e := (crossingCoordinates c).toOpenPartialHomeomorph
  have heq : EqOn e.symm (crossingParametrization c) e.target := fun u hu =>
    ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_right_inv
      (e.symm.map_source hu)).symm.trans (congrArg (crossingParametrization c) (e.right_inv hu))
  have hf := frontier_image_closedBall e.symm _ hδ h
  simpa only [(heq.mono h).image_eq,
    (heq.mono (Metric.sphere_subset_closedBall.trans h)).image_eq] using hf

/-- The physical crossing point is in the actual planar interior of its
coordinate square (F l.1189–1195, 1272–1275). -/
theorem crossingPoint_mem_interior_square (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target) :
    projectedPoint L p (overSheet c) ∈
      interior (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) := by
  let e := (crossingCoordinates c).toOpenPartialHomeomorph
  have heq : EqOn e.symm (crossingParametrization c) e.target := fun u hu =>
    ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_right_inv
      (e.symm.map_source hu)).symm.trans (congrArg (crossingParametrization c) (e.right_inv hu))
  simpa only [(heq.mono h).image_eq, heq (h (Metric.mem_closedBall_self hδ.le)),
    crossingParametrization_base] using center_mem_interior_image_closedBall e.symm _ hδ h

/-- The actual full link meets the actual frontier of a crossing square
at precisely its four labelled physical ports (F l.1189–1195, 1272–1275). -/
theorem frontier_crossing_square_trace (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (htrace : ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2) :
    frontier (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∩
      range (projectedPoint L p) =
        range (crossingParametrization c ∘ squarePort (crossingParameter c) δ) := by
  rw [frontier_crossing_square L p c hδ h]
  ext y
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hy⟩
    obtain ⟨j, hj⟩ := (crossing_square_boundary_trace L p c hδ htrace u).mp ⟨hu, hy⟩
    exact ⟨j, congrArg (crossingParametrization c) hj⟩
  · rintro ⟨j, rfl⟩
    have he := (crossing_square_boundary_trace L p c hδ htrace _).mpr ⟨j, rfl⟩
    exact ⟨⟨_, he.1, rfl⟩, he.2⟩

/-- The actual full link meets the actual frontier of a regular-arc
square at precisely its two physical ports (F l.1189–1195, 1272–1275). -/
theorem frontier_arc_square_trace (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0) :
    frontier (arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ) ∩
      range (projectedPoint L p) =
        {arcParametrization L p x (squarePort (arcParameter L x) δ 0),
          arcParametrization L p x (squarePort (arcParameter L x) δ 2)} := by
  rw [frontier_arc_square L p x hδ h]
  ext y
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hy⟩
    exact ((arc_square_boundary_trace L p x hδ htrace u).mp ⟨hu, hy⟩).imp
      (congrArg (arcParametrization L p x)) (congrArg (arcParametrization L p x))
  · rintro (rfl | rfl)
    · have he := (arc_square_boundary_trace L p x hδ htrace _).mpr (Or.inl rfl)
      exact ⟨⟨_, he.1, rfl⟩, he.2⟩
    · have he := (arc_square_boundary_trace L p x hδ htrace _).mpr (Or.inr rfl)
      exact ⟨⟨_, he.1, rfl⟩, he.2⟩

/-- A closed coordinate square at an actual projected cut vertex, with
the precise one-arc or two-branch full-link trace. The local parametrization
is one of the already constructed actual smooth coordinate maps
(F l.1189–1195, 1272–1275). -/
def IsVertexSquare (v : projectionVertices L p) (K : Set (ℝ × ℝ)) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ IsRegularArcPoint L p (vertexRepresentative L p v).val ∧
    Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ ⊆
      (arcCoordinates L p (vertexRepresentative L p v).val).target ∧
    K = arcParametrization L p (vertexRepresentative L p v).val ''
      Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ ∧
    ∀ u ∈ Metric.closedBall (arcParameter L (vertexRepresentative L p v).val) δ,
      arcParametrization L p (vertexRepresentative L p v).val u ∈
        range (projectedPoint L p) ↔ u.2 = 0) ∨
  ∃ (c : Crossing L p) (δ : ℝ), projectedPoint L p (overSheet c) = v.val ∧ 0 < δ ∧
    Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target ∧
    K = crossingParametrization c '' Metric.closedBall (crossingParameter c) δ ∧
    ∀ u ∈ Metric.closedBall (crossingParameter c) δ,
      crossingParametrization c u ∈ range (projectedPoint L p) ↔
        u.1 = (crossingParameter c).1 ∨ u.2 = (crossingParameter c).2

/-- Every constructed vertex square contains its actual vertex in its
planar interior (F l.1189–1195, 1272–1275). -/
theorem IsVertexSquare.mem_interior {v : projectionVertices L p} {K : Set (ℝ × ℝ)}
    (h : IsVertexSquare L p v K) : v.val ∈ interior K := by
  rcases h with ⟨δ, hδ, -, ht, rfl, -⟩ | ⟨c, δ, hc, hδ, ht, rfl, -⟩
  · simpa only [projected_vertexRepresentative] using
      arcPoint_mem_interior_square L p (vertexRepresentative L p v).val hδ ht
  · exact hc ▸ crossingPoint_mem_interior_square L p c hδ ht

/-- The actual frontier of every constructed vertex square has finitely
many full-link intersection points: exactly the two or four ports above
(F l.1189–1195, 1272–1275). -/
theorem IsVertexSquare.finite_frontier_inter {v : projectionVertices L p}
    {K : Set (ℝ × ℝ)} (h : IsVertexSquare L p v K) :
    (frontier K ∩ range (projectedPoint L p)).Finite := by
  rcases h with ⟨δ, hδ, -, ht, rfl, htrace⟩ | ⟨c, δ, -, hδ, ht, rfl, htrace⟩
  · rw [frontier_arc_square_trace L p _ hδ ht htrace]
    exact (finite_singleton _).insert _
  · rw [frontier_crossing_square_trace L p c hδ ht htrace]
    exact finite_range _

/-- Choose all vertex squares simultaneously, with disjoint closed images
and the precise full-link traces. The choice includes regular cut points
on crossingless components (F l.1189–1195, 1272–1275). -/
theorem exists_disjoint_vertex_squares :
    ∃ K : projectionVertices L p → Set (ℝ × ℝ),
      (∀ v, IsVertexSquare L p v (K v)) ∧ Pairwise (fun v w => Disjoint (K v) (K w)) := by
  obtain ⟨r, hr, hdisj⟩ := exists_disjoint_vertex_neighborhoods L p
  have hlocal (v : projectionVertices L p) : ∃ K : Set (ℝ × ℝ),
      IsVertexSquare L p v K ∧ K ⊆ Metric.closedBall v.val (r v) := by
    rcases regular_or_crossing L p (vertexRepresentative L p v).val with hx | ⟨c, hc⟩
    · obtain ⟨δ, hδ, ht, hsub, htrace⟩ := exists_arc_square L p hx (hr v).1
      exact ⟨_, Or.inl ⟨δ, hδ, hx, ht, rfl, htrace⟩,
        hsub.trans (by
          simpa only [projected_vertexRepresentative] using
            (Metric.ball_subset_closedBall :
              Metric.ball (projectedPoint L p (vertexRepresentative L p v).val) (r v) ⊆
                Metric.closedBall (projectedPoint L p (vertexRepresentative L p v).val) (r v)))⟩
    · have hcenter : projectedPoint L p (overSheet c) = v.val := by
        rcases hc with hc | hc
        · exact (congrArg (projectedPoint L p) hc).symm.trans (projected_vertexRepresentative L p v)
        · exact (projected_over_eq_under c).trans
            ((congrArg (projectedPoint L p) hc).symm.trans (projected_vertexRepresentative L p v))
      obtain ⟨δ, hδ, ht, hsub, htrace⟩ := exists_crossing_square L p c (hr v).1
      exact ⟨_, Or.inr ⟨c, δ, hcenter, hδ, ht, rfl, htrace⟩,
        hsub.trans (hcenter ▸ Metric.ball_subset_closedBall)⟩
  choose K hK using hlocal
  exact ⟨K, fun v => (hK v).1, fun v w hvw =>
    (hdisj hvw).mono (hK v).2 (hK w).2⟩

end ExoticS4.Movie.SmoothSphericalCrossings
