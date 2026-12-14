/- The two sides of physical square ports (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothProjectionSquares

/-!
# Interior and exterior at a square port

The radial coordinate curves through the physical ports cross the actual
square frontier. Their inward halves lie in the planar interior and their
outward halves leave the closed square. These statements use the local
coordinate homeomorphism, including on the outward side.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology Filter
open scoped ContDiff Manifold Topology

/-- Distance of a labelled axis port from the coordinate center, for every
real radius (F l.1189–1195, 1272–1275). -/
theorem dist_squarePort (a : ℝ × ℝ) (r : ℝ) (j : Fin 4) :
    dist (squarePort a r j) a = |r| := by
  fin_cases j
  all_goals simp [squarePort, Prod.dist_eq]

/-- A radial coordinate curve through any selected port is continuous
(F l.1189–1195, 1272–1275). -/
theorem continuous_squarePort (a : ℝ × ℝ) (j : Fin 4) :
    Continuous (fun r : ℝ => squarePort a r j) := by
  fin_cases j
  all_goals fun_prop [squarePort]

/-- An open coordinate square maps into the actual interior of the closed
physical square (F l.1189–1195, 1272–1275). -/
theorem image_ball_subset_interior_image_closedBall
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ) (δ : ℝ)
    (h : Metric.closedBall a δ ⊆ e.source) :
    e '' Metric.ball a δ ⊆ interior (e '' Metric.closedBall a δ) :=
  interior_maximal (image_mono Metric.ball_subset_closedBall)
    (e.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans h))

/-- A point in the smooth coordinate domain outside the parameter square
cannot map back into its physical image (F l.1189–1195, 1272–1275). -/
theorem notMem_image_closedBall_of_notMem
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ) (δ : ℝ)
    (h : Metric.closedBall a δ ⊆ e.source) {u : ℝ × ℝ} (hs : u ∈ e.source)
    (hu : u ∉ Metric.closedBall a δ) : e u ∉ e '' Metric.closedBall a δ :=
  fun ⟨_, hw, he⟩ => hu ((e.injOn (h hw) hs he) ▸ hw)

/-- The actual radial curve through any port has an interior half and an
exterior half. The outward half stays in the coordinate domain before
injectivity is applied (F l.1189–1195, 1272–1275). -/
theorem exists_squarePort_sides
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (a : ℝ × ℝ)
    {δ : ℝ} (hδ : 0 < δ) (h : Metric.closedBall a δ ⊆ e.source) (j : Fin 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      squarePort a (δ + s) j ∈ e.source ∧
      e (squarePort a (δ - s) j) ∈ interior (e '' Metric.closedBall a δ) ∧
        e (squarePort a (δ + s) j) ∉ e '' Metric.closedBall a δ :=
  let q := fun s : ℝ => squarePort a (δ + s) j
  have hq : Continuous q := (continuous_squarePort a j).comp (continuous_const.add continuous_id)
  have hq0 : q 0 ∈ e.source := by
    simpa only [q, add_zero] using
      h (Metric.sphere_subset_closedBall (((square_boundary_axes a hδ _).mpr ⟨j, rfl⟩).1))
  (Metric.mem_nhds_iff.mp ((e.open_source.preimage hq).mem_nhds hq0)).elim fun ε hε =>
    ⟨min ε δ, lt_min hε.1 hδ, fun s hs =>
      have hsε : s < ε := hs.2.trans_le (min_le_left _ _)
      have hsδ : s < δ := hs.2.trans_le (min_le_right _ _)
      have hsin : squarePort a (δ - s) j ∈ Metric.ball a δ :=
        Metric.mem_ball.mpr ((dist_squarePort a (δ - s) j).trans_lt
          ((abs_of_pos (sub_pos.mpr hsδ)).trans_lt (sub_lt_self δ hs.1)))
      have hsout : squarePort a (δ + s) j ∉ Metric.closedBall a δ :=
        fun hc => (lt_add_of_pos_right δ hs.1).not_ge
          ((abs_of_pos (add_pos hδ hs.1)).symm.trans_le
            ((dist_squarePort a (δ + s) j).symm.trans_le (Metric.mem_closedBall.mp hc)))
      have hsource : q s ∈ e.source := hε.2 (Metric.mem_ball.mpr
        ((Real.dist_eq s 0).trans_lt ((sub_zero s).symm ▸
          ((abs_of_pos hs.1).trans_lt hsε))))
      ⟨hsource, image_ball_subset_interior_image_closedBall e a δ h ⟨_, hsin, rfl⟩,
        notMem_image_closedBall_of_notMem e a δ h hsource hsout⟩⟩

/-- The two-sided port statement also holds for the actual smooth map
represented by the coordinate homeomorphism (F l.1189–1195, 1272–1275). -/
theorem exists_squarePort_sides_of_eqOn
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ × ℝ)
    (heq : EqOn e g e.source) (a : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall a δ ⊆ e.source) (j : Fin 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      g (squarePort a (δ - s) j) ∈ interior (g '' Metric.closedBall a δ) ∧
        g (squarePort a (δ + s) j) ∉ g '' Metric.closedBall a δ :=
  (exists_squarePort_sides e a hδ h j).elim fun ε hε =>
    ⟨min ε δ, lt_min hε.1 hδ, fun s hs =>
      have hse : s ∈ Ioo 0 ε := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
      have hsd : s < δ := hs.2.trans_le (min_le_right _ _)
      have hin : squarePort a (δ - s) j ∈ e.source := h (Metric.mem_closedBall.mpr
        ((dist_squarePort a (δ - s) j).trans_le
          ((abs_of_pos (sub_pos.mpr hsd)).trans_le (sub_le_self δ hs.1.le))))
      by simpa only [heq hin, heq (hε.2 s hse).1, (heq.mono h).image_eq] using
        (hε.2 s hse).2⟩

variable (L : FramedLink) (p : LinkPole L)

/-- Both halves of each physical regular-arc port are given by the actual
smooth parametrization (F l.1189–1195, 1272–1275). -/
theorem exists_arc_squarePort_sides (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (j : Fin 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      arcParametrization L p x (squarePort (arcParameter L x) (δ - s) j) ∈
        interior (arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ) ∧
      arcParametrization L p x (squarePort (arcParameter L x) (δ + s) j) ∉
        arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ :=
  let e := (arcCoordinates L p x).toOpenPartialHomeomorph
  have heq : EqOn e.symm (arcParametrization L p x) e.target := fun _ hu =>
    ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_right_inv
      (e.symm.map_source hu)).symm.trans (congrArg (arcParametrization L p x) (e.right_inv hu))
  exists_squarePort_sides_of_eqOn e.symm _ heq _ hδ h j

/-- The same interior/exterior distinction holds at all four physical
crossing ports (F l.1189–1195, 1272–1275). -/
theorem exists_crossing_squarePort_sides (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (j : Fin 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      crossingParametrization c (squarePort (crossingParameter c) (δ - s) j) ∈
        interior (crossingParametrization c '' Metric.closedBall (crossingParameter c) δ) ∧
      crossingParametrization c (squarePort (crossingParameter c) (δ + s) j) ∉
        crossingParametrization c '' Metric.closedBall (crossingParameter c) δ :=
  let e := (crossingCoordinates c).toOpenPartialHomeomorph
  have heq : EqOn e.symm (crossingParametrization c) e.target := fun _ hu =>
    ((isLocalDiffeomorphAt_crossingParametrization c).localInverse_right_inv
      (e.symm.map_source hu)).symm.trans (congrArg (crossingParametrization c) (e.right_inv hu))
  exists_squarePort_sides_of_eqOn e.symm _ heq _ hδ h j

/-- Every point of either horizontal port curve lies on the actual regular
arc, for every radial parameter (F l.1189–1195, 1272–1275). -/
theorem arc_squarePort_mem_range (x : Parameter L) (r : ℝ) {j : Fin 4}
    (hj : j = 0 ∨ j = 2) :
    arcParametrization L p x (squarePort (arcParameter L x) r j) ∈
      range (projectedPoint L p) :=
  hj.elim
    (fun he => he ▸ ⟨⟨x.1, Circle.exp (Complex.arg x.2 + r)⟩,
      (arcParametrization_axis L p x _).symm⟩)
    (fun he => he ▸ ⟨⟨x.1, Circle.exp (Complex.arg x.2 - r)⟩,
      (arcParametrization_axis L p x _).symm⟩)

/-- Every point of all four radial port curves lies on its actual physical
crossing branch (F l.1189–1195, 1272–1275). -/
theorem crossing_squarePort_mem_range (c : Crossing L p) (r : ℝ) (j : Fin 4) :
    crossingParametrization c (squarePort (crossingParameter c) r j) ∈
      range (projectedPoint L p) := by
  fin_cases j
  · exact ⟨⟨(overSheet c).1, Circle.exp ((crossingParameter c).1 + r)⟩,
      (crossingParametrization_over c _).symm⟩
  · exact ⟨⟨(underSheet c).1, Circle.exp ((crossingParameter c).2 - r)⟩,
      (crossingParametrization_under c _).symm⟩
  · exact ⟨⟨(overSheet c).1, Circle.exp ((crossingParameter c).1 - r)⟩,
      (crossingParametrization_over c _).symm⟩
  · exact ⟨⟨(underSheet c).1, Circle.exp ((crossingParameter c).2 + r)⟩,
      (crossingParametrization_under c _).symm⟩

/-- A continuous path on a positive interval approaches the closure of its
image subset at the zero endpoint (F l.1189–1195, 1272–1275). -/
theorem mem_closure_of_positive_interval (f : ℝ → ℝ × ℝ) (hf : Continuous f)
    {S : Set (ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ s ∈ Ioo 0 ε, f s ∈ S) : f 0 ∈ closure S :=
  mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.Eventually.mono (Ioo_mem_nhdsGT hε) hS)

/-- The two radial halves prove density of the actual interior and exterior
link traces at a physical port (F l.1189–1195, 1272–1275). -/
theorem port_mem_closure_of_sides (f : ℝ → ℝ × ℝ) (hf : Continuous f)
    (hlink : ∀ r, f r ∈ range (projectedPoint L p)) (S : Set (ℝ × ℝ)) (δ : ℝ)
    (hsides : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε,
      f (δ - s) ∈ interior S ∧ f (δ + s) ∉ S) :
    f δ ∈ closure (range (projectedPoint L p) ∩ interior S) ∧
      f δ ∈ closure (range (projectedPoint L p) \ S) :=
  hsides.elim fun _ hε =>
    ⟨by simpa only [sub_zero] using
      (mem_closure_of_positive_interval (S := range (projectedPoint L p) ∩ interior S)
        (fun s => f (δ - s))
        (hf.comp (continuous_const.sub continuous_id)) hε.1
        (fun s hs => ⟨hlink _, (hε.2 s hs).1⟩)),
     by simpa only [add_zero] using
      (mem_closure_of_positive_interval (S := range (projectedPoint L p) \ S)
        (fun s => f (δ + s))
        (hf.comp (continuous_const.add continuous_id)) hε.1
        (fun s hs => ⟨hlink _, (hε.2 s hs).2⟩))⟩

/-- Both local link traces accumulate at each regular-arc port
(F l.1189–1195, 1272–1275). -/
theorem arc_squarePort_mem_closure (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    {j : Fin 4} (hj : j = 0 ∨ j = 2) :
    let S := arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ
    arcParametrization L p x (squarePort (arcParameter L x) δ j) ∈
      closure (range (projectedPoint L p) ∩ interior S) ∧
    arcParametrization L p x (squarePort (arcParameter L x) δ j) ∈
      closure (range (projectedPoint L p) \ S) :=
  port_mem_closure_of_sides L p _
    ((contDiff_arcParametrization L p x).continuous.comp (continuous_squarePort _ j))
    (fun r => arc_squarePort_mem_range L p x r hj) _ δ
    (exists_arc_squarePort_sides L p x hδ h j)

/-- Both local link traces accumulate at every crossing port
(F l.1189–1195, 1272–1275). -/
theorem crossing_squarePort_mem_closure (c : Crossing L p) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.closedBall (crossingParameter c) δ ⊆ (crossingCoordinates c).target)
    (j : Fin 4) :
    let S := crossingParametrization c '' Metric.closedBall (crossingParameter c) δ
    crossingParametrization c (squarePort (crossingParameter c) δ j) ∈
      closure (range (projectedPoint L p) ∩ interior S) ∧
    crossingParametrization c (squarePort (crossingParameter c) δ j) ∈
      closure (range (projectedPoint L p) \ S) :=
  port_mem_closure_of_sides L p _
    ((contDiff_crossingParametrization c).continuous.comp (continuous_squarePort _ j))
    (fun r => crossing_squarePort_mem_range L p c r j) _ δ
    (exists_crossing_squarePort_sides L p c hδ h j)

/-- At every physical square-boundary port, both the interior and exterior
traces of the same actual link accumulate (F l.1189–1195, 1272–1275). -/
theorem IsVertexSquare.port_mem_closure {v : projectionVertices L p} {S : Set (ℝ × ℝ)}
    (h : IsVertexSquare L p v S) {y : ℝ × ℝ}
    (hy : y ∈ frontier S ∩ range (projectedPoint L p)) :
    y ∈ closure (range (projectedPoint L p) ∩ interior S) ∧
      y ∈ closure (range (projectedPoint L p) \ S) := by
  rcases h with ⟨δ, hδ, -, ht, rfl, htrace⟩ | ⟨c, δ, -, hδ, ht, rfl, htrace⟩
  · have hp : y = arcParametrization L p (vertexRepresentative L p v).val
        (squarePort (arcParameter L (vertexRepresentative L p v).val) δ 0) ∨
      y = arcParametrization L p (vertexRepresentative L p v).val
        (squarePort (arcParameter L (vertexRepresentative L p v).val) δ 2) := by
      simpa only [frontier_arc_square_trace L p _ hδ ht htrace,
        mem_insert_iff, mem_singleton_iff] using hy
    exact hp.elim
      (fun he => he.symm ▸ arc_squarePort_mem_closure L p _ hδ ht (Or.inl rfl))
      (fun he => he.symm ▸ arc_squarePort_mem_closure L p _ hδ ht (Or.inr rfl))
  · exact ((frontier_crossing_square_trace L p c hδ ht htrace) ▸ hy).elim
      fun j hj => hj ▸ crossing_squarePort_mem_closure L p c hδ ht j

end ExoticS4.Movie.SmoothSphericalCrossings
