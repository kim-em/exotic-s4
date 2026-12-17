import ExoticS4.Paper.Manifold.PlanarHandlebodyCapGraphs
import ExoticS4.Paper.Manifold.KnotBarPantsTwoPage
import ExoticS4.Paper.Manifold.KnotBarTriangulationEdges

/-! # Semicircles for the labelled C7 cap drawing

For X 1489–1496 the Hamiltonian order places the nonreference vertices
at the fixed hole centres. Semicircles with noninterleaving diameters
are disjoint away from their endpoint centres. Their portions in the
punctured region are candidates for the cap arcs. Smooth wall joins,
complementary pants and the based cuff equations require further proofs.
-/

open Set
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The upper semicircle with real diameter endpoints `a < b`, with its
endpoint centres omitted (X 1489–1496). -/
def openSemicircle (a b : ℝ) : Set ℂ :=
  {z | a < z.re ∧ z.re < b ∧ 0 < z.im ∧ z.im ^ 2 = (z.re - a) * (b - z.re)}

/-- Distinct nested diameters give disjoint open semicircles. This also
allows a shared diameter endpoint (X 1489–1496). -/
theorem openSemicircles_nested_disjoint {a b c d : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (hne : a ≠ c ∨ d ≠ b) :
    Disjoint (openSemicircle a b) (openSemicircle c d) := by
  apply disjoint_left.mpr
  rintro z ⟨hax, hxb, hy, he⟩ ⟨hcx, hxd, _, hf⟩
  have hp := mul_nonneg (sub_nonneg.mpr hac) (sub_pos.mpr hxb).le
  have hq := mul_nonneg (sub_nonneg.mpr hdb) (sub_pos.mpr hcx).le
  rcases hne with hne | hne
  · have hs : 0 < c - a := sub_pos.mpr (lt_of_le_of_ne hac hne)
    nlinarith [mul_pos hs (sub_pos.mpr hxb)]
  · have hs : 0 < b - d := sub_pos.mpr (lt_of_le_of_ne hdb hne)
    nlinarith [mul_pos hs (sub_pos.mpr hcx)]

/-- Ordered, distinct, noninterleaving diameters give disjoint open
semicircles (X 1489–1496). -/
theorem openSemicircles_disjoint {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hne : (a, b) ≠ (c, d)) (h : ¬ Pants.Interleaves a b c d) :
    Disjoint (openSemicircle a b) (openSemicircle c d) := by
  have hs : b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
    simp only [Pants.Interleaves, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_left hcd.le, max_eq_right hcd.le] at h
    grind
  rcases hs with hs | hs | hs | hs
  · exact disjoint_left.mpr fun _ hz hw => not_lt_of_ge (hs.trans hw.1.le) hz.2.1
  · exact disjoint_left.mpr fun _ hz hw => not_lt_of_ge (hs.trans hz.1.le) hw.2.1
  · exact openSemicircles_nested_disjoint hs.1 hs.2
      (not_and_or.mp (fun hp => hne (Prod.ext hp.1 hp.2.symm)))
  · exact (openSemicircles_nested_disjoint hs.1 hs.2
      (not_and_or.mp (fun hp => hne (Prod.ext hp.1.symm hp.2)))).symm

/-- Real position of a vertex of rank `r`. The reference vertex lies
outside the outer circle, so its incident arcs meet different points of
that circle after restriction (X 1493–1495). -/
def drawingAbscissa (g r : ℕ) : ℝ :=
  if r = 0 then -outerRadius g - 3 else 3 * (r : ℝ)

/-- The real positions retain the entire Hamiltonian order
(X 1489–1504). -/
theorem drawingAbscissa_strictMono (g : ℕ) : StrictMono (drawingAbscissa g) := by
  apply strictMono_nat_of_lt_succ
  intro r
  cases r <;> simp [drawingAbscissa, outerRadius]
  linarith [Nat.cast_nonneg (α := ℝ) g]

/-- Real position of each original C7 label in the chosen drawing
(X 1489–1504). -/
def drawingVertex (n : ℕ) (v : Pants.Vertex n) : ℝ :=
  drawingAbscissa (Pants.genus n) (Pants.hamiltonianRank v)

/-- Distinct C7 vertices have distinct real positions (X 1489–1504). -/
theorem drawingVertex_injective (n : ℕ) : Function.Injective (drawingVertex n) :=
  (drawingAbscissa_strictMono (Pants.genus n)).injective.comp
    (Pants.hamiltonianRank_injective n)

/-- The ordered diameter endpoints for each labelled edge (X 1489–1496). -/
def drawingDiameter {n : ℕ} (e : Pants.Edge n) : ℝ × ℝ :=
  (min (drawingVertex n (Pants.edge e).1) (drawingVertex n (Pants.edge e).2),
    max (drawingVertex n (Pants.edge e).1) (drawingVertex n (Pants.edge e).2))

private theorem drawingEdge_endpoints_ne {n : ℕ} (e : Pants.Edge n) :
    (Pants.edge e).1 ≠ (Pants.edge e).2 := by
  obtain ⟨r, hr⟩ := (Pants.mem_incident (Pants.incident e).1 e).mpr (Or.inl rfl)
  have hc : (Pants.edgeVertices e).card = 2 :=
    hr ▸ Pants.card_edgeVertices_pants (Pants.incident e).1 r
  aesop (add simp [Pants.edgeVertices])

/-- Every chosen diameter is nondegenerate (X 1489–1496). -/
theorem drawingDiameter_lt {n : ℕ} (e : Pants.Edge n) :
    (drawingDiameter e).1 < (drawingDiameter e).2 :=
  min_lt_max.mpr ((drawingVertex_injective n).ne (drawingEdge_endpoints_ne e))

private theorem pair_min_max (a b : ℝ) :
    ({min a b, max a b} : Finset ℝ) = {a, b} := by
  rcases le_total a b with h | h
  all_goals simp [h, Finset.pair_comm]

/-- Unordered endpoints recover every edge label of the triangulation
(X 1489–1496). -/
theorem drawingDiameter_injective (n : ℕ) :
    Function.Injective (drawingDiameter (n := n)) := by
  intro e f h
  apply Pants.edgeVertices_injective n
  apply Finset.image_injective (drawingVertex_injective n)
  simpa only [drawingDiameter, pair_min_max, Pants.edgeVertices, Finset.image_insert,
    Finset.image_singleton] using congrArg (fun p : ℝ × ℝ => ({p.1, p.2} : Finset ℝ)) h

/-- The diameter endpoints of edges in one family never alternate in
the actual real positions, including the exterior reference vertex
(X 1489–1504). -/
theorem drawingDiameters_noninterleaving {n : ℕ} (e f : Pants.Edge n)
    (h : Pants.edgePage e = Pants.edgePage f) :
    ¬ Pants.Interleaves (drawingDiameter e).1 (drawingDiameter e).2
      (drawingDiameter f).1 (drawingDiameter f).2 := by
  have hc := ((Pants.interleaves_strictMono (drawingAbscissa (Pants.genus n))
    (drawingAbscissa_strictMono _) _ _ _ _).not).mpr
      (Pants.edgePage_noninterleaving e f h)
  simpa only [drawingDiameter, drawingVertex, Pants.Interleaves,
    min_eq_left min_le_max, max_eq_right min_le_max] using hc

/-- The chosen upper (`true`) or lower (`false`) semicircle in the plane
(X 1489–1496). These are the two planar half-planes, not the two caps. -/
def drawingSemicircle (upper : Bool) (a b : ℝ) : Set ℂ :=
  if upper then openSemicircle a b else (starRingEnd ℂ) ⁻¹' openSemicircle a b

/-- Noninterleaving diameters give disjoint semicircles in either
half-plane (X 1489–1496). -/
theorem drawingSemicircles_same_disjoint (upper : Bool) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hne : (a, b) ≠ (c, d))
    (h : ¬ Pants.Interleaves a b c d) :
    Disjoint (drawingSemicircle upper a b) (drawingSemicircle upper c d) := by
  cases upper
  all_goals exact disjoint_left.mpr fun _ hz hw =>
    (disjoint_left.mp (openSemicircles_disjoint hab hcd hne h)) hz hw

/-- Semicircles in opposite half-planes are disjoint for every pair of
diameters (X 1489–1496). -/
theorem drawingSemicircles_opposite_disjoint (a b c d : ℝ) :
    Disjoint (drawingSemicircle true a b) (drawingSemicircle false c d) := by
  apply disjoint_left.mpr
  intro z hz hw
  have ht : 0 < z.im := hz.2.2.1
  have hb : 0 < -z.im := hw.2.2.1
  linarith

/-- The full edge-indexed candidate planar arc subsets, restricted to the
unchanged punctured region (X 1489–1496). No path parametrization or
complementary pants is inferred from these subsets. -/
def drawingArc {n : ℕ} (e : Pants.Edge n) : Set (Region (Pants.genus n)) :=
  {z | z.val ∈ drawingSemicircle (Pants.edgePage e) (drawingDiameter e).1 (drawingDiameter e).2}

/-- All chosen labelled planar arc subsets are pairwise disjoint,
including their portions on every circular wall (X 1489–1496). -/
theorem drawingArcs_disjoint (n : ℕ) : Pairwise fun e f : Pants.Edge n =>
    Disjoint (drawingArc e) (drawingArc f) := by
  intro e f hef
  by_cases h : Pants.edgePage e = Pants.edgePage f
  · exact disjoint_left.mpr fun z hz hw =>
      disjoint_left.mp (drawingSemicircles_same_disjoint (Pants.edgePage e)
        (drawingDiameter_lt e) (drawingDiameter_lt f)
        ((drawingDiameter_injective n).ne hef) (drawingDiameters_noninterleaving e f h))
          hz (h.symm ▸ hw)
  · cases he : Pants.edgePage e <;> cases hf : Pants.edgePage f
    all_goals simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false]
    · exact disjoint_left.mpr fun z hz hw => disjoint_left.mp
        (drawingSemicircles_opposite_disjoint (drawingDiameter f).1 (drawingDiameter f).2
          (drawingDiameter e).1 (drawingDiameter e).2)
            (show z.val ∈ drawingSemicircle true _ _ from by
              simpa only [drawingArc, hf, mem_ofPred_eq] using hw)
            (show z.val ∈ drawingSemicircle false _ _ from by
              simpa only [drawingArc, he, mem_ofPred_eq] using hz)
    · exact disjoint_left.mpr fun z hz hw => disjoint_left.mp
        (drawingSemicircles_opposite_disjoint (drawingDiameter e).1 (drawingDiameter e).2
          (drawingDiameter f).1 (drawingDiameter f).2)
            (show z.val ∈ drawingSemicircle true _ _ from by
              simpa only [drawingArc, he, mem_ofPred_eq] using hz)
            (show z.val ∈ drawingSemicircle false _ _ from by
              simpa only [drawingArc, hf, mem_ofPred_eq] using hw)

/-- The lift of a labelled planar arc subset to either actual curved
cap, retaining every point on its circular walls (X 1489–1496). -/
def capDrawingArc {n : ℕ} (top : Bool) (e : Pants.Edge n) : Set (Boundary (Pants.genus n)) :=
  capGraph (Pants.genus n) top '' drawingArc e

/-- The entire edge-indexed candidate subsets are disjoint on each
actual cap (X 1489–1496). -/
theorem capDrawingArcs_disjoint (n : ℕ) (top : Bool) : Pairwise fun e f : Pants.Edge n =>
    Disjoint (capDrawingArc top e) (capDrawingArc top f) :=
  fun _ _ h => (capGraph_disjoint_image_iff _ _ _ _).mpr (drawingArcs_disjoint n h)

/-- Candidate arc subsets on opposite actual caps are disjoint for all
edge labels, including equal labels (X 1489–1496). -/
theorem capDrawingArcs_opposite_disjoint {n : ℕ} (e f : Pants.Edge n) :
    Disjoint (capDrawingArc true e) (capDrawingArc false f) :=
  (capGraphs_disjoint _).mono (image_subset_range _ _) (image_subset_range _ _)

/-- An explicit point on the right unit wall of a semicircle with
separation `L`; its displacement along the real axis is `1/L`
(X 1489–1496). -/
def semicircleRightEnd (b L : ℝ) : ℂ :=
  ⟨b - L⁻¹, Real.sqrt (1 - L⁻¹ ^ 2)⟩

/-- The proposed right endpoint lies exactly on its unit wall
(X 1489–1496). -/
theorem semicircleRightEnd_norm (b L : ℝ) (hL : 1 < L) :
    ‖semicircleRightEnd b L - (b : ℂ)‖ = 1 := by
  have hδ : 0 < L⁻¹ ∧ L⁻¹ < 1 :=
    ⟨inv_pos.mpr (lt_trans zero_lt_one hL), (inv_lt_one₀ (lt_trans zero_lt_one hL)).mpr hL⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, semicircleRightEnd, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, sub_sub_cancel_left]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - L⁻¹ ^ 2 from by nlinarith [sq_nonneg (1 - L⁻¹)])]

/-- Each explicit right endpoint lies in the fixed punctured planar
region, on the chosen unit wall and away from all other holes
(X 1489–1496). -/
theorem semicircleRightEnd_memRegion {g : ℕ} (i : Fin g) (L : ℝ) (hL : 1 < L) :
    semicircleRightEnd (3 * (i.val : ℝ) + 3) L ∈ Region g := by
  have hδ : 0 < L⁻¹ ∧ L⁻¹ < 1 :=
    ⟨inv_pos.mpr (lt_trans zero_lt_one hL), (inv_lt_one₀ (lt_trans zero_lt_one hL)).mpr hL⟩
  have hu : ‖semicircleRightEnd (3 * (i.val : ℝ) + 3) L - holeCenter i‖ = 1 :=
    semicircleRightEnd_norm _ _ hL
  have hc : ‖holeCenter i‖ = 3 * (i.val : ℝ) + 3 := by
    rw [holeCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ht : ‖semicircleRightEnd (3 * (i.val : ℝ) + 3) L‖ ≤
      ‖semicircleRightEnd (3 * (i.val : ℝ) + 3) L - holeCenter i‖ + ‖holeCenter i‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (semicircleRightEnd (3 * (i.val : ℝ) + 3) L - holeCenter i) (holeCenter i)
  refine ⟨?_, ?_⟩
  case refine_1 =>
    dsimp only [outerRadius]
    linarith [show (i.val : ℝ) + 1 ≤ (g : ℝ) from by
      exact_mod_cast Nat.succ_le_of_lt i.isLt]
  case refine_2 =>
    intro j
    by_cases hij : j = i
    · simpa only [hij, hu] using (le_refl (1 : ℝ))
    · have hr := Complex.abs_re_le_norm
        (semicircleRightEnd (3 * (i.val : ℝ) + 3) L - holeCenter j)
      apply le_trans ?_ hr
      change 1 ≤ |3 * (i.val : ℝ) + 3 - L⁻¹ - (3 * (j.val : ℝ) + 3)|
      rw [le_abs]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hji | hij
      · have hs : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hji
        exact Or.inl (by linarith)
      · have hs : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hij
        exact Or.inr (by linarith)

/-- The explicit right wall point belongs to the required open
semicircle, with no limiting endpoint at the hole centre (X 1489–1496). -/
theorem semicircleRightEnd_mem (a b : ℝ) (hL : 1 < b - a) :
    semicircleRightEnd b (b - a) ∈ openSemicircle a b := by
  have hδ : 0 < (b - a)⁻¹ ∧ (b - a)⁻¹ < 1 :=
    ⟨inv_pos.mpr (lt_trans zero_lt_one hL),
      (inv_lt_one₀ (lt_trans zero_lt_one hL)).mpr hL⟩
  have hs : 0 < 1 - (b - a)⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (1 - (b - a)⁻¹)]
  refine ⟨?_, ?_, Real.sqrt_pos.mpr hs, ?_⟩
  case refine_1 => change a < b - (b - a)⁻¹; linarith
  case refine_2 => change b - (b - a)⁻¹ < b; linarith
  case refine_3 =>
    change Real.sqrt (1 - (b - a)⁻¹ ^ 2) ^ 2 =
      (b - (b - a)⁻¹ - a) * (b - (b - (b - a)⁻¹))
    rw [Real.sq_sqrt hs.le]
    nlinarith [mul_inv_cancel₀ (lt_trans zero_lt_one hL).ne']

/-- Distinct successive real positions are separated by at least three,
including the exterior reference position (X 1489–1504). -/
theorem drawingAbscissa_gap (g : ℕ) {a b : ℕ} (hab : a < b) :
    3 ≤ drawingAbscissa g b - drawingAbscissa g a := by
  have hs : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
  have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a) hab)
  by_cases ha : a = 0
  all_goals simp only [drawingAbscissa, hb, ↓reduceIte, ha, outerRadius]
  all_goals linarith [Nat.cast_nonneg (α := ℝ) g, Nat.cast_nonneg (α := ℝ) b]

/-- Every edge diameter has length at least three (X 1489–1496). -/
theorem drawingDiameter_gap {n : ℕ} (e : Pants.Edge n) :
    3 ≤ (drawingDiameter e).2 - (drawingDiameter e).1 := by
  have hne := (Pants.hamiltonianRank_injective n).ne (drawingEdge_endpoints_ne e)
  rcases lt_or_gt_of_ne hne with h | h
  · simpa only [drawingDiameter, drawingVertex,
      min_eq_left ((drawingAbscissa_strictMono _) h).le,
      max_eq_right ((drawingAbscissa_strictMono _) h).le] using
        drawingAbscissa_gap (Pants.genus n) h
  · simpa only [drawingDiameter, drawingVertex,
      min_eq_right ((drawingAbscissa_strictMono _) h).le,
      max_eq_left ((drawingAbscissa_strictMono _) h).le] using drawingAbscissa_gap (Pants.genus n) h

/-- The larger of the two Hamiltonian ranks of an edge (X 1489–1496). -/
def drawingRightRank {n : ℕ} (e : Pants.Edge n) : ℕ :=
  max (Pants.hamiltonianRank (Pants.edge e).1) (Pants.hamiltonianRank (Pants.edge e).2)

/-- The right endpoint always corresponds to an inner wall, even for
edges incident to face zero (X 1493–1495). -/
theorem drawingRightRank_pos {n : ℕ} (e : Pants.Edge n) : 0 < drawingRightRank e := by
  have hn := (Pants.hamiltonianRank_injective n).ne (drawingEdge_endpoints_ne e)
  dsimp only [drawingRightRank]
  omega

/-- The right endpoint retains the genus bound (X 1489–1504). -/
theorem drawingRightRank_lt {n : ℕ} (e : Pants.Edge n) :
    drawingRightRank e < Pants.genus n + 1 :=
  max_lt (Pants.hamiltonianRank_lt _) (Pants.hamiltonianRank_lt _)

/-- Actual hole index of the right endpoint in the fixed planar region
(X 1493–1495). -/
def drawingRightHole {n : ℕ} (e : Pants.Edge n) : Fin (Pants.genus n) :=
  ⟨drawingRightRank e - 1, by
    have hp := drawingRightRank_pos e
    have hb := drawingRightRank_lt e
    omega⟩

/-- The larger diameter endpoint is exactly the centre of its assigned
unit hole, with the original real coordinate (X 1493–1495). -/
theorem drawingDiameter_right {n : ℕ} (e : Pants.Edge n) :
    (drawingDiameter e).2 = 3 * ((drawingRightHole e).val : ℝ) + 3 := by
  change max (drawingAbscissa (Pants.genus n) (Pants.hamiltonianRank (Pants.edge e).1))
    (drawingAbscissa (Pants.genus n) (Pants.hamiltonianRank (Pants.edge e).2)) = _
  rw [← (drawingAbscissa_strictMono (Pants.genus n)).monotone.map_max]
  change drawingAbscissa (Pants.genus n) (drawingRightRank e) =
    3 * ((drawingRightRank e - 1 : ℕ) : ℝ) + 3
  rw [drawingAbscissa, ite_eq_right (Nat.ne_of_gt (drawingRightRank_pos e))]
  have hr : ((drawingRightRank e - 1 : ℕ) : ℝ) + 1 = (drawingRightRank e : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (drawingRightRank_pos e)
  linarith

/-- Reflection in the real axis preserves the fixed planar region and
every hole label (X 1489–1496). -/
theorem conjugate_memRegion {g : ℕ} {z : ℂ} (hz : z ∈ Region g) :
    (starRingEnd ℂ) z ∈ Region g := by
  refine ⟨?_, ?_⟩
  · simpa only [Complex.norm_conj] using hz.1
  · intro i
    have hs : (starRingEnd ℂ) (holeCenter i) = holeCenter i := by
      exact RCLike.conj_ofReal _
    rw [← hs, ← map_sub, Complex.norm_conj]
    exact hz.2 i

/-- An explicit right endpoint for every labelled planar arc subset,
on its assigned unit wall (X 1489–1496). -/
def drawingRightEndpoint {n : ℕ} (e : Pants.Edge n) : Region (Pants.genus n) :=
  let z := semicircleRightEnd (drawingDiameter e).2 ((drawingDiameter e).2 - (drawingDiameter e).1)
  have hz : z ∈ Region (Pants.genus n) := by
    simpa only [z, drawingDiameter_right] using semicircleRightEnd_memRegion (drawingRightHole e)
      ((drawingDiameter e).2 - (drawingDiameter e).1)
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (drawingDiameter_gap e))
  if Pants.edgePage e then ⟨z, hz⟩ else ⟨(starRingEnd ℂ) z, conjugate_memRegion hz⟩

/-- Every chosen right endpoint belongs to its labelled arc subset;
thus no edge in the disjointness theorem is empty (X 1489–1496). -/
theorem drawingRightEndpoint_mem {n : ℕ} (e : Pants.Edge n) :
    drawingRightEndpoint e ∈ drawingArc e := by
  cases hp : Pants.edgePage e
  all_goals
    simpa [drawingRightEndpoint, drawingArc, drawingSemicircle, hp] using
      semicircleRightEnd_mem (drawingDiameter e).1 (drawingDiameter e).2
        (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (drawingDiameter_gap e))

/-- All `3g-3` labelled planar arc subsets are nonempty (X 1489–1496). -/
theorem drawingArc_nonempty {n : ℕ} (e : Pants.Edge n) : (drawingArc e).Nonempty :=
  ⟨drawingRightEndpoint e, drawingRightEndpoint_mem e⟩

/-- Every labelled candidate arc subset on either actual cap is nonempty
(X 1489–1496). -/
theorem capDrawingArc_nonempty {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    (capDrawingArc top e).Nonempty :=
  (drawingArc_nonempty e).image (capGraph _ top)

/-- The right endpoint of every actual labelled planar subset lies
exactly on the unit circle with its assigned hole index (X 1493–1496). -/
theorem drawingRightEndpoint_norm {n : ℕ} (e : Pants.Edge n) :
    ‖(drawingRightEndpoint e).val - holeCenter (drawingRightHole e)‖ = 1 := by
  have hu := semicircleRightEnd_norm (drawingDiameter e).2
    ((drawingDiameter e).2 - (drawingDiameter e).1)
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (drawingDiameter_gap e))
  have hc : holeCenter (drawingRightHole e) = ((drawingDiameter e).2 : ℂ) := by
    rw [drawingDiameter_right]
    rfl
  cases hp : Pants.edgePage e
  · simp only [drawingRightEndpoint, hp, Bool.false_eq_true, ↓reduceIte, hc]
    have hr : (starRingEnd ℂ) ((drawingDiameter e).2 : ℂ) = ((drawingDiameter e).2 : ℂ) :=
      RCLike.conj_ofReal _
    rw [← hr, ← map_sub, Complex.norm_conj]
    exact hu
  · simpa only [drawingRightEndpoint, hp, ↓reduceIte, hc] using hu

/-- The exact angular parameter at the right endpoint of each labelled
arc subset, retaining the chosen half-plane (X 1493–1496). -/
def drawingRightAngle {n : ℕ} (e : Pants.Edge n) : Circle :=
  ⟨(drawingRightEndpoint e).val - holeCenter (drawingRightHole e),
    mem_sphere_zero_iff_norm.mpr (drawingRightEndpoint_norm e)⟩

/-- The explicit endpoint agrees with the actual wall parametrization
at its assigned angular parameter (X 1493–1496). -/
theorem drawingRightEndpoint_wallPoint {n : ℕ} (e : Pants.Edge n) :
    (drawingRightEndpoint e).val = wallPoint (some (drawingRightHole e)) (drawingRightAngle e) := by
  change (drawingRightEndpoint e).val = holeCenter (drawingRightHole e) +
    1 • ((drawingRightEndpoint e).val - holeCenter (drawingRightHole e))
  simp only [one_smul]
  abel

/-- On either actual curved cap the chosen endpoint lies on the labelled
wall junction at actual height +1 or -1, with the exact angle
(X 1489–1496). -/
theorem capDrawingRightEndpoint_junction {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    capGraph (Pants.genus n) top (drawingRightEndpoint e) =
      wallJunction (some (drawingRightHole e)) top (drawingRightAngle e) :=
  capGraph_wallJunction top _ _ _ (drawingRightEndpoint_wallPoint e)

/-- Every labelled cap subset contains its explicit right wall-junction
point, including the actual angular parameter (X 1489–1496). -/
theorem capDrawingRightJunction_mem {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    wallJunction (some (drawingRightHole e)) top (drawingRightAngle e) ∈ capDrawingArc top e :=
  ⟨drawingRightEndpoint e, drawingRightEndpoint_mem e, capDrawingRightEndpoint_junction top e⟩

end ExoticS4.KnotBar.PlanarHandlebody
