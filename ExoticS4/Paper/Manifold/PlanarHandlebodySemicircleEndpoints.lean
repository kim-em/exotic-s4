import ExoticS4.Paper.Manifold.PlanarHandlebodySemicircleArcs
import ExoticS4.Paper.Manifold.KnotBarHamiltonianBasis

/-! # The left endpoints of the labelled C7 semicircles

For X 1489–1496 the left endpoint is an intersection with the assigned
unit circle, or with the outer circle for the reference vertex. Both
cases retain the full interval parametrizations and their wall labels.
-/

open Set Function Topology
open scoped unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem circlePoint_memRegion {g : ℕ} (i : WallLabel g) {z : ℂ}
    (hz : ‖z - wallCenter i‖ = wallRadius i) : z ∈ Region g := by
  exact (planar_nonneg g z).mp (le_of_eq ((planar_zero_iff g z).mpr
    (by cases i with
      | none => exact Or.inl (by simpa only [wallCenter, sub_zero, wallRadius] using hz)
      | some i => exact Or.inr ⟨i, hz⟩)).symm)

/-- The smaller Hamiltonian rank of an edge (X 1489–1496). -/
def drawingLeftRank {n : ℕ} (e : Pants.Edge n) : ℕ :=
  min (Pants.hamiltonianRank (Pants.edge e).1) (Pants.hamiltonianRank (Pants.edge e).2)

/-- The left rank retains the full vertex bound (X 1489–1504). -/
theorem drawingLeftRank_lt {n : ℕ} (e : Pants.Edge n) :
    drawingLeftRank e < Pants.genus n + 1 :=
  lt_of_le_of_lt (min_le_left _ _) (Pants.hamiltonianRank_lt _)

/-- The left diameter centre has exactly the smaller Hamiltonian rank
(X 1489–1496). -/
theorem drawingDiameter_left {n : ℕ} (e : Pants.Edge n) :
    (drawingDiameter e).1 = drawingAbscissa (Pants.genus n) (drawingLeftRank e) :=
  ((drawingAbscissa_strictMono _).monotone.map_min).symm

/-- The actual left hole, when the left vertex is nonreference
(X 1493–1495). -/
def drawingLeftHole {n : ℕ} (e : Pants.Edge n) (h : 0 < drawingLeftRank e) :
    Fin (Pants.genus n) :=
  ⟨drawingLeftRank e - 1, by have hb := drawingLeftRank_lt e; omega⟩

/-- The positive left rank gives the centre of its actual unit hole
(X 1493–1495). -/
theorem drawingDiameter_left_inner {n : ℕ} (e : Pants.Edge n)
    (h : 0 < drawingLeftRank e) :
    (drawingDiameter e).1 = (holeCenter (drawingLeftHole e h)).re := by
  simp only [drawingDiameter_left, drawingAbscissa, (Nat.ne_of_gt h), ↓reduceIte,
    holeCenter, drawingLeftHole, Complex.ofReal_re]
  exact_mod_cast (show 3 * drawingLeftRank e = 3 * (drawingLeftRank e - 1) + 3 by omega)

/-- The zero left rank is the reference centre outside the outer circle
(X 1493–1495). -/
theorem drawingDiameter_left_outer {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftRank e = 0) :
    (drawingDiameter e).1 = -outerRadius (Pants.genus n) - 3 := by
  simp only [drawingDiameter_left, drawingAbscissa, h, ↓reduceIte]

private theorem semicircle_inner_left_Ioo {a b : ℝ} (hL : 1 < b - a) :
    a + (b - a)⁻¹ ∈ Ioo a b := by
  have hi : 0 < (b - a)⁻¹ ∧ (b - a)⁻¹ < 1 :=
    ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr hL⟩
  constructor <;> linarith

private theorem semicircle_inner_left_norm (upper : Bool) {a b : ℝ} (hL : 1 < b - a) :
    ‖semicirclePoint upper a b (a + (b - a)⁻¹) - (a : ℂ)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  nlinarith [semicirclePoint_sq_norm_sub upper a b a (a + (b - a)⁻¹)
    (Ioo_subset_Icc_self (semicircle_inner_left_Ioo hL)),
    mul_inv_cancel₀ (show b - a ≠ 0 by linarith)]

/-- For a nonreference left vertex, the first surviving parameter is
exactly the intersection with its own unit hole (X 1493–1496). -/
theorem drawingParameters_isLeast_inner {n : ℕ} (e : Pants.Edge n)
    (h : 0 < drawingLeftRank e) :
    IsLeast (drawingParameters e) ((drawingDiameter e).1 +
      ((drawingDiameter e).2 - (drawingDiameter e).1)⁻¹) := by
  have hL : 1 < (drawingDiameter e).2 - (drawingDiameter e).1 := by
    linarith [drawingDiameter_gap e]
  have hn : ‖semicirclePoint (Pants.edgePage e) (drawingDiameter e).1
      (drawingDiameter e).2 ((drawingDiameter e).1 +
        ((drawingDiameter e).2 - (drawingDiameter e).1)⁻¹) -
      holeCenter (drawingLeftHole e h)‖ = 1 := by
    simpa only [drawingDiameter_left_inner e h, holeCenter, Complex.ofReal_re] using
      semicircle_inner_left_norm (Pants.edgePage e) hL
  refine ⟨(mem_semicircleParameters_iff (Pants.edgePage e)
    (Ioo_subset_Icc_self (semicircle_inner_left_Ioo hL))).mpr
      (circlePoint_memRegion (some (drawingLeftHole e h)) hn), fun x hx => ?_⟩
  have hi := mem_iInter.mp hx.2 (drawingLeftHole e h)
  have hc : 3 * ((drawingLeftHole e h).val : ℝ) + 3 = (drawingDiameter e).1 :=
    (drawingDiameter_left_inner e h).symm
  simp only [mem_ofPred_eq, hc] at hi
  apply (mul_le_mul_iff_right₀ (show 0 < (drawingDiameter e).2 -
    (drawingDiameter e).1 by linarith)).mp
  nlinarith [mul_inv_cancel₀
    (show (drawingDiameter e).2 - (drawingDiameter e).1 ≠ 0 by linarith)]

private theorem semicircle_outer_sum_neg {g : ℕ} {a b : ℝ}
    (ha : a = -outerRadius g - 3) (hb : b ≤ outerRadius g - 3) : a + b < 0 := by
  linarith

private theorem semicircle_outer_left_Ioo {g : ℕ} {a b : ℝ}
    (ha : a = -outerRadius g - 3) (hb0 : 3 ≤ b) (hb : b ≤ outerRadius g - 3) :
    (outerRadius g ^ 2 + a * b) / (a + b) ∈ Ioo a b := by
  have hR : 0 ≤ outerRadius g := le_of_lt (wallRadius_pos (none : WallLabel g))
  refine ⟨(lt_div_iff_of_neg (semicircle_outer_sum_neg ha hb)).mpr ?_,
    (div_lt_iff_of_neg (semicircle_outer_sum_neg ha hb)).mpr ?_⟩
  case refine_1 => nlinarith [congrArg (fun t => t ^ 2) ha]
  case refine_2 =>
    nlinarith [(sq_le_sq₀ (show 0 ≤ b by linarith)
      (show 0 ≤ outerRadius g - 3 by linarith)).mpr hb]

private theorem semicircle_outer_left_norm (upper : Bool) {g : ℕ} {a b : ℝ}
    (ha : a = -outerRadius g - 3) (hb0 : 3 ≤ b) (hb : b ≤ outerRadius g - 3) :
    ‖semicirclePoint upper a b ((outerRadius g ^ 2 + a * b) / (a + b))‖ =
      outerRadius g := by
  apply (sq_eq_sq₀ (norm_nonneg _) (le_of_lt (wallRadius_pos (none : WallLabel g)))).mp
  have hn : ‖semicirclePoint upper a b
      ((outerRadius g ^ 2 + a * b) / (a + b))‖ ^ 2 =
      (a + b) * ((outerRadius g ^ 2 + a * b) / (a + b)) - a * b := by
    simpa using semicirclePoint_sq_norm_sub upper a b 0 _
      (Ioo_subset_Icc_self (semicircle_outer_left_Ioo ha hb0 hb))
  simpa only [mul_div_cancel₀ _ (semicircle_outer_sum_neg ha hb).ne,
    add_sub_cancel_right, wallRadius] using hn

/-- For a reference edge, the first surviving parameter is exactly its
outer-circle intersection (X 1493–1496). -/
theorem drawingParameters_isLeast_outer {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftRank e = 0) :
    IsLeast (drawingParameters e) ((outerRadius (Pants.genus n) ^ 2 +
      (drawingDiameter e).1 * (drawingDiameter e).2) /
        ((drawingDiameter e).1 + (drawingDiameter e).2)) := by
  have ha := drawingDiameter_left_outer e h
  obtain ⟨_, hb0, hb⟩ := drawingDiameter_bounds e
  refine ⟨(mem_semicircleParameters_iff (Pants.edgePage e)
    (Ioo_subset_Icc_self (semicircle_outer_left_Ioo ha hb0 hb))).mpr
      (circlePoint_memRegion none (by
        simpa only [wallCenter, sub_zero, wallRadius] using
          semicircle_outer_left_norm (Pants.edgePage e) ha hb0 hb)), fun x hx => ?_⟩
  exact (div_le_iff_of_neg (semicircle_outer_sum_neg ha hb)).mpr (by
    nlinarith [show ((drawingDiameter e).1 + (drawingDiameter e).2) * x -
      (drawingDiameter e).1 * (drawingDiameter e).2 ≤ outerRadius (Pants.genus n) ^ 2
        from hx.1.2])

/-- The left parameter for a nonreference edge end has the explicit
unit-circle formula (X 1493–1496). -/
theorem drawingLeftParameter_inner {n : ℕ} (e : Pants.Edge n)
    (h : 0 < drawingLeftRank e) :
    drawingLeftParameter e = (drawingDiameter e).1 +
      ((drawingDiameter e).2 - (drawingDiameter e).1)⁻¹ :=
  (drawingParameters_isLeast_inner e h).csInf_eq

/-- The left parameter for a reference edge has the explicit
outer-circle formula (X 1493–1496). -/
theorem drawingLeftParameter_outer {n : ℕ} (e : Pants.Edge n)
    (h : drawingLeftRank e = 0) :
    drawingLeftParameter e = (outerRadius (Pants.genus n) ^ 2 +
      (drawingDiameter e).1 * (drawingDiameter e).2) /
        ((drawingDiameter e).1 + (drawingDiameter e).2) :=
  (drawingParameters_isLeast_outer e h).csInf_eq

/-- The actual left wall label, with rank zero assigned to the outer
wall (X 1493–1495). -/
def drawingLeftWall {n : ℕ} (e : Pants.Edge n) : WallLabel (Pants.genus n) :=
  if h : drawingLeftRank e = 0 then none
    else some (drawingLeftHole e (Nat.pos_of_ne_zero h))

/-- The first point of the entire labelled closed planar arc
(X 1489–1496). -/
def drawingLeftEndpoint {n : ℕ} (e : Pants.Edge n) : Region (Pants.genus n) :=
  drawingPoint e ⟨drawingLeftParameter e, (drawingParameters_end e).1⟩

/-- The left path endpoint retains the exact interval coordinate
(X 1489–1496). -/
theorem drawingPath_zero {n : ℕ} (e : Pants.Edge n) :
    drawingPath e 0 = drawingLeftEndpoint e := (drawingPath e).source

/-- The left point belongs to its full labelled arc (X 1489–1496). -/
theorem drawingLeftEndpoint_mem {n : ℕ} (e : Pants.Edge n) :
    drawingLeftEndpoint e ∈ drawingArc e :=
  drawingPoint_mem e ⟨drawingLeftParameter e, (drawingParameters_end e).1⟩

/-- The left endpoint lies exactly on its assigned circular wall
(X 1493–1496). -/
theorem drawingLeftEndpoint_norm {n : ℕ} (e : Pants.Edge n) :
    ‖(drawingLeftEndpoint e).val - wallCenter (drawingLeftWall e)‖ =
      wallRadius (drawingLeftWall e) := by
  by_cases h : drawingLeftRank e = 0
  case pos =>
    simpa only [drawingLeftEndpoint, drawingPoint, drawingLeftWall, dite_eq_left h,
      wallCenter, sub_zero, wallRadius, drawingLeftParameter_outer e h] using
      semicircle_outer_left_norm (Pants.edgePage e) (drawingDiameter_left_outer e h)
        (drawingDiameter_bounds e).2.1 (drawingDiameter_bounds e).2.2
  case neg =>
    simpa only [drawingLeftEndpoint, drawingPoint, drawingLeftWall, dite_eq_right h,
      wallCenter, wallRadius, drawingLeftParameter_inner e (Nat.pos_of_ne_zero h),
      drawingDiameter_left_inner e (Nat.pos_of_ne_zero h), holeCenter, Complex.ofReal_re] using
      semicircle_inner_left_norm (Pants.edgePage e)
        (show 1 < (drawingDiameter e).2 - (drawingDiameter e).1 by
          linarith [drawingDiameter_gap e])

/-- The actual left angular parameter, normalized by its wall radius
(X 1493–1496). -/
def drawingLeftAngle {n : ℕ} (e : Pants.Edge n) : Circle :=
  ⟨(wallRadius (drawingLeftWall e))⁻¹ •
      ((drawingLeftEndpoint e).val - wallCenter (drawingLeftWall e)),
    mem_sphere_zero_iff_norm.mpr (by
      simp only [norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (wallRadius_pos (drawingLeftWall e))).le,
        drawingLeftEndpoint_norm, inv_mul_cancel₀ (wallRadius_pos (drawingLeftWall e)).ne'])⟩

/-- The left endpoint agrees with its actual wall parametrization,
including the outer-wall case (X 1493–1496). -/
theorem drawingLeftEndpoint_wallPoint {n : ℕ} (e : Pants.Edge n) :
    (drawingLeftEndpoint e).val = wallPoint (drawingLeftWall e) (drawingLeftAngle e) := by
  simp only [wallPoint, drawingLeftAngle,
    smul_inv_smul₀ (wallRadius_pos (drawingLeftWall e)).ne',
    ← add_sub_assoc, add_sub_cancel_left]

/-- Both cap paths begin on their assigned left junction circles at
the exact angular parameter (X 1493–1496). -/
theorem capDrawingPath_zero {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    capDrawingPath top e 0 = wallJunction (drawingLeftWall e) top (drawingLeftAngle e) := by
  exact (congrArg (capGraph _ top) (drawingPath_zero e)).trans
    (capGraph_wallJunction top _ _ _ (drawingLeftEndpoint_wallPoint e))

/-- The left and right wall labels differ for every edge
(X 1489–1496). -/
theorem drawingEndpointWalls_ne {n : ℕ} (e : Pants.Edge n) :
    drawingLeftWall e ≠ some (drawingRightHole e) := by
  by_cases h : drawingLeftRank e = 0
  case pos =>
    simp only [drawingLeftWall, dite_eq_left h, ne_eq, reduceCtorEq, not_false_eq_true]
  case neg =>
    intro he
    have hc := congrArg (fun i => (wallCenter i).re) he
    simp only [drawingLeftWall, dite_eq_right h, wallCenter] at hc
    exact (drawingDiameter_lt e).ne
      ((drawingDiameter_left_inner e (Nat.pos_of_ne_zero h)).trans
        (hc.trans (drawingDiameter_right e).symm))

/-- The rank of an actual wall, with the outer circle at zero
(X 1493–1495). -/
def drawingWallRank {g : ℕ} : WallLabel g → ℕ
  | none => 0
  | some i => i.val + 1

/-- Actual wall labels are determined by their ranks (X 1493–1495). -/
theorem drawingWallRank_injective (g : ℕ) : Injective (drawingWallRank (g := g)) := by
  intro i j h
  cases i <;> cases j <;> simp_all [drawingWallRank, Fin.ext_iff]

private theorem drawingWallRank_finSucc {g : ℕ} (r : Fin (g + 1)) :
    drawingWallRank (finSuccEquiv' 0 r) = r.val := by
  refine Fin.cases ?_ (fun i => ?_) r
  all_goals simp [finSuccEquiv'_zero, drawingWallRank]

/-- The actual wall relabelling agrees with the checked Hamiltonian
basis relabelling (X 1493–1496). -/
theorem drawingWallRank_hamiltonian {n : ℕ} (v : Pants.Vertex n) :
    drawingWallRank (Pants.hamiltonianWallEquiv n v) = Pants.hamiltonianRank v :=
  drawingWallRank_finSucc (Pants.hamiltonianEquiv n v)

/-- The left endpoint retains the smaller original vertex rank
(X 1493–1496). -/
theorem drawingLeftWall_rank {n : ℕ} (e : Pants.Edge n) :
    drawingWallRank (drawingLeftWall e) = drawingLeftRank e := by
  by_cases h : drawingLeftRank e = 0
  all_goals simp only [drawingLeftWall, h, ↓reduceDIte, drawingWallRank, drawingLeftHole]
  omega

/-- The right endpoint retains the larger original vertex rank
(X 1493–1496). -/
theorem drawingRightWall_rank {n : ℕ} (e : Pants.Edge n) :
    drawingWallRank (some (drawingRightHole e)) = drawingRightRank e := by
  exact Nat.sub_add_cancel (drawingRightRank_pos e)

/-- The actual two endpoint walls are exactly the original edge's two
vertex labels in the checked relabelling (X 1489–1496). -/
theorem drawingEndpointWalls_incidence {n : ℕ} (e : Pants.Edge n) :
    ({drawingLeftWall e, some (drawingRightHole e)} : Finset (WallLabel (Pants.genus n))) =
      {Pants.hamiltonianWallEquiv n (Pants.edge e).1,
        Pants.hamiltonianWallEquiv n (Pants.edge e).2} := by
  apply Finset.image_injective (drawingWallRank_injective (Pants.genus n))
  simp only [Finset.image_insert, Finset.image_singleton, drawingLeftWall_rank,
    drawingRightWall_rank, drawingWallRank_hamiltonian, drawingLeftRank, drawingRightRank]
  rcases le_total (Pants.hamiltonianRank (Pants.edge e).1)
    (Pants.hamiltonianRank (Pants.edge e).2) with h | h
  all_goals simp [h, Finset.pair_comm]

end ExoticS4.KnotBar.PlanarHandlebody
