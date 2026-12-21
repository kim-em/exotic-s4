import ExoticS4.Paper.Manifold.PlanarHandlebodyWalls

/-!
# Explicit arcs for cutting the planar thickening

For the boundary identification at X 1489–1496, join the top of every inner
circle vertically to the outer circle. Their products with the interval give
disjoint embedded topological disks in the chosen smooth thickening. The C7
marked pants identification and the completeness of the disk system are
separate constructions.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Real coordinate of the centre of a hole (X 1489–1496). -/
def cutAbscissa {g : ℕ} (i : Fin g) : ℝ := 3 * (i.val : ℝ) + 3

/-- Height of the outer endpoint of a vertical cutting arc (X 1489–1496). -/
def cutTop {g : ℕ} (i : Fin g) : ℝ :=
  Real.sqrt (outerRadius g ^ 2 - cutAbscissa i ^ 2)

/-- Every hole centre has positive real coordinate (X 1489–1496). -/
theorem cutAbscissa_pos {g : ℕ} (i : Fin g) : 0 < cutAbscissa i := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Nat.cast_nonneg i.val)) (by norm_num)

/-- Each hole centre stays three units inside the outer radius (X 1489–1496). -/
theorem cutAbscissa_bound {g : ℕ} (i : Fin g) :
    cutAbscissa i + 3 ≤ outerRadius g := by
  change 3 * (i.val : ℝ) + 3 + 3 ≤ 3 * (g : ℝ) + 3
  exact_mod_cast (show 3 * i.val + 3 + 3 ≤ 3 * g + 3 by omega)

private theorem cutRadicand_pos {g : ℕ} (i : Fin g) :
    1 < outerRadius g ^ 2 - cutAbscissa i ^ 2 := by
  nlinarith [cutAbscissa_pos i, cutAbscissa_bound i]

/-- The outer endpoint lies at the prescribed circular height (X 1489–1496). -/
theorem cutTop_sq {g : ℕ} (i : Fin g) :
    cutTop i ^ 2 = outerRadius g ^ 2 - cutAbscissa i ^ 2 :=
  Real.sq_sqrt (zero_lt_one.trans (cutRadicand_pos i)).le

/-- Each vertical arc has distinct endpoints (X 1489–1496). -/
theorem one_lt_cutTop {g : ℕ} (i : Fin g) : 1 < cutTop i := by
  nlinarith [cutTop_sq i, cutRadicand_pos i, (show 0 ≤ cutTop i from Real.sqrt_nonneg _)]

/-- Height along a vertical cutting arc (X 1489–1496). -/
def cutHeight {g : ℕ} (i : Fin g) (s : unitInterval) : ℝ :=
  1 + (cutTop i - 1) * (s : ℝ)

/-- The entire cut has height between its two endpoints (X 1489–1496). -/
theorem cutHeight_bounds {g : ℕ} (i : Fin g) (s : unitInterval) :
    1 ≤ cutHeight i s ∧ cutHeight i s ≤ cutTop i := by
  dsimp only [cutHeight]
  constructor <;> nlinarith [s.property.1, s.property.2, one_lt_cutTop i]

/-- The straight arc from the top of a hole to the outer circle
(X 1489–1496). -/
def cutPoint {g : ℕ} (i : Fin g) (s : unitInterval) : ℂ :=
  ⟨cutAbscissa i, cutHeight i s⟩

private theorem cutPoint_norm_sq {g : ℕ} (i : Fin g) (s : unitInterval) :
    ‖cutPoint i s‖ ^ 2 = cutAbscissa i ^ 2 + cutHeight i s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [cutPoint, pow_two]

private theorem cutPoint_inside {g : ℕ} (i : Fin g) (s : unitInterval) :
    ‖cutPoint i s‖ ≤ outerRadius g := by
  nlinarith [cutPoint_norm_sq i s, (cutHeight_bounds i s).1,
    (cutHeight_bounds i s).2, cutTop_sq i, cutAbscissa_pos i, cutAbscissa_bound i]

private theorem cutPoint_own_norm_sq {g : ℕ} (i : Fin g) (s : unitInterval) :
    ‖cutPoint i s - holeCenter i‖ ^ 2 = cutHeight i s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cutPoint, holeCenter, cutAbscissa, pow_two]

/-- The distance along a cut from its own hole centre is its actual height
(X 1489–1496). -/
theorem cutPoint_own_norm {g : ℕ} (i : Fin g) (s : unitInterval) :
    ‖cutPoint i s - holeCenter i‖ = cutHeight i s :=
  (sq_eq_sq₀ (norm_nonneg _) (zero_le_one.trans (cutHeight_bounds i s).1)).mp
    (cutPoint_own_norm_sq i s)

/-- Distinct cutting lines are separated by at least three units (X 1489–1496). -/
theorem cutAbscissa_separated {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    3 ≤ |cutAbscissa i - cutAbscissa j| := by
  rw [le_abs]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  all_goals have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h)
  all_goals simp only [Nat.cast_succ, cutAbscissa] at *
  all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- Every cut stays at distance at least three from every other hole centre
(X 1489–1496). -/
theorem cutPoint_other_norm {g : ℕ} {i j : Fin g} (hij : i ≠ j) (s : unitInterval) :
    3 ≤ ‖cutPoint i s - holeCenter j‖ := by
  exact (cutAbscissa_separated hij).trans (by
    simpa only [cutPoint, holeCenter, Complex.sub_re, Complex.ofReal_re, cutAbscissa] using
      Complex.abs_re_le_norm (cutPoint i s - holeCenter j))

/-- The entire closed cutting arc belongs to the actual planar region
(X 1489–1496). -/
theorem cutPoint_mem_region {g : ℕ} (i : Fin g) (s : unitInterval) :
    cutPoint i s ∈ Region g := by
  refine ⟨cutPoint_inside i s, fun j => ?_⟩
  by_cases hij : i = j
  · simpa only [← hij, cutPoint_own_norm] using (cutHeight_bounds i s).1
  · exact (by norm_num : (1 : ℝ) ≤ 3).trans (cutPoint_other_norm hij s)

private theorem cutHeight_eq_one_iff {g : ℕ} (i : Fin g) (s : unitInterval) :
    cutHeight i s = 1 ↔ s = 0 := by
  simp only [cutHeight, add_eq_left, mul_eq_zero, (sub_pos.mpr (one_lt_cutTop i)).ne',
    false_or, Subtype.ext_iff]
  rfl

private theorem cutHeight_eq_top_iff {g : ℕ} (i : Fin g) (s : unitInterval) :
    cutHeight i s = cutTop i ↔ s = 1 := by
  change 1 + (cutTop i - 1) * (s : ℝ) = cutTop i ↔ s = 1
  constructor
  · exact fun h => Subtype.ext (by simpa only [Icc.coe_one] using
      (show (s : ℝ) = 1 from by nlinarith [one_lt_cutTop i]))
  · exact fun h => by simp only [h, Icc.coe_one, mul_one, add_sub_cancel]

private theorem cutPoint_outer_iff {g : ℕ} (i : Fin g) (s : unitInterval) :
    ‖cutPoint i s‖ = outerRadius g ↔ s = 1 := by
  rw [← cutHeight_eq_top_iff i s, ← sq_eq_sq₀
    (zero_le_one.trans (cutHeight_bounds i s).1) (zero_le_one.trans (one_lt_cutTop i).le),
    ← sq_eq_sq₀ (norm_nonneg (cutPoint i s))
      (by linarith [cutAbscissa_pos i, cutAbscissa_bound i]), cutPoint_norm_sq, cutTop_sq]
  exact eq_sub_iff_add_eq'.symm

private theorem cutPoint_hole_iff {g : ℕ} (i j : Fin g) (s : unitInterval) :
    ‖cutPoint i s - holeCenter j‖ = 1 ↔ i = j ∧ s = 0 := by
  by_cases hij : i = j
  · simp only [← hij, cutPoint_own_norm, cutHeight_eq_one_iff, true_and]
  · exact iff_of_false (by linarith [cutPoint_other_norm hij s]) (fun h => hij h.1)

/-- Exactly the two endpoints of a cutting arc lie on the planar boundary
(X 1489–1496). -/
theorem cutPoint_zero_iff {g : ℕ} (i : Fin g) (s : unitInterval) :
    planar g (cutPoint i s) = 0 ↔ s = 0 ∨ s = 1 := by
  simp only [planar_zero_iff, cutPoint_outer_iff, cutPoint_hole_iff,
    exists_eq_left', or_comm]

/-- The vertical cutting arc as a map into the actual planar region
(X 1489–1496). -/
def cutArc {g : ℕ} (i : Fin g) (s : unitInterval) : Region g :=
  ⟨cutPoint i s, cutPoint_mem_region i s⟩

private theorem cutPoint_continuous {g : ℕ} (i : Fin g) : Continuous (cutPoint i) := by
  unfold cutPoint cutHeight
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
    (continuous_const.add (continuous_const.mul continuous_subtypeVal)))

/-- Each entire cutting arc is continuous (X 1489–1496). -/
theorem cutArc_continuous {g : ℕ} (i : Fin g) : Continuous (cutArc i) :=
  (cutPoint_continuous i).subtype_mk _

private theorem cutPoint_injective {g : ℕ} (i : Fin g) : Injective (cutPoint i) := by
  intro s t h
  exact Subtype.ext (by nlinarith [one_lt_cutTop i,
    (show 1 + (cutTop i - 1) * (s : ℝ) = 1 + (cutTop i - 1) * (t : ℝ) from
      congrArg Complex.im h)])

/-- Each entire cutting arc is embedded and closed (X 1489–1496). -/
theorem cutArc_isClosedEmbedding {g : ℕ} (i : Fin g) : IsClosedEmbedding (cutArc i) :=
  (cutArc_continuous i).isClosedEmbedding
    (fun _ _ h => cutPoint_injective i (congrArg Subtype.val h))

private theorem cutPoint_ne {g : ℕ} {i j : Fin g} (hij : i ≠ j)
    (s t : unitInterval) : cutPoint i s ≠ cutPoint j t := by
  exact fun h => (not_le_of_gt (by norm_num : (0 : ℝ) < 3)) (by
    simpa only [show cutAbscissa i = cutAbscissa j from congrArg Complex.re h,
      sub_self, abs_zero] using cutAbscissa_separated hij)

/-- The closed cutting arcs are pairwise disjoint (X 1489–1496). -/
theorem cutArcs_disjoint {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Disjoint (range (cutArc i)) (range (cutArc j)) :=
  disjoint_left.mpr (fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
    cutPoint_ne hij s t (congrArg Subtype.val (hs.trans ht.symm)))

/-- An actual closed product disk in the chosen smooth solid
(X 1489–1496). Smoothness of its disk parametrization is not asserted. -/
def cutDisk {g : ℕ} (i : Fin g) (q : unitInterval × unitInterval) : Solid g :=
  productHomeomorph g (cutArc i q.1, q.2)

/-- The product disk retains the cutting arc and scaled vertical coordinate
(X 1489–1496). -/
theorem cutDisk_val {g : ℕ} (i : Fin g) (q : unitInterval × unitInterval) :
    (cutDisk i q).val =
      (cutPoint i q.1, (2 * (q.2 : ℝ) - 1) * height g (cutArc i q.1)) := rfl

/-- Every entire product disk is a closed embedded square, hence a
topologically embedded disk (X 1489–1496). -/
theorem cutDisk_isClosedEmbedding {g : ℕ} (i : Fin g) : IsClosedEmbedding (cutDisk i) :=
  (productHomeomorph g).isClosedEmbedding.comp
    ((cutArc_isClosedEmbedding i).prodMap (Homeomorph.refl unitInterval).isClosedEmbedding)

/-- Distinct entire product disks are disjoint (X 1489–1496). -/
theorem cutDisks_disjoint {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Disjoint (range (cutDisk i)) (range (cutDisk j)) := by
  refine disjoint_left.mpr (fun _ ⟨p, hp⟩ ⟨q, hq⟩ => ?_)
  exact cutPoint_ne hij p.1 q.1
    (congrArg (fun x : Solid g => x.val.1) (hp.trans hq.symm))

/-- A product disk meets the intrinsic boundary exactly along its perimeter
(X 1489–1496). -/
theorem cutDisk_boundary_iff {g : ℕ} (i : Fin g) (q : unitInterval × unitInterval) :
    cutDisk i q ∈ (𝓡∂ (2 + 1)).boundary (Solid g) ↔
      (q.1 = 0 ∨ q.1 = 1) ∨ (q.2 = 0 ∨ q.2 = 1) := by
  rw [mem_boundary_iff, cutDisk, product_boundary_iff]
  simp only [cutArc, cutPoint_zero_iff, or_comm]

/-- The same actual disk with the standard closed unit disk as domain
(X 1489–1496). -/
def cutUnitDisk {g : ℕ} (i : Fin g) : Metric.closedBall (0 : ℂ) 1 → Solid g :=
  cutDisk i ∘ (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm

/-- Changing from the square to the unit disk preserves the actual image
(X 1489–1496). -/
theorem range_cutUnitDisk {g : ℕ} (i : Fin g) :
    range (cutUnitDisk i) = range (cutDisk i) :=
  (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm.surjective.range_comp (cutDisk i)

/-- The closed unit-disk parametrization is a closed embedding
(X 1489–1496). -/
theorem cutUnitDisk_isClosedEmbedding {g : ℕ} (i : Fin g) :
    IsClosedEmbedding (cutUnitDisk i) :=
  (cutDisk_isClosedEmbedding i).comp
    (squareHomeomorphClosedBall (F := ℂ) (by simp)).symm.isClosedEmbedding

/-- The circle bounds precisely the part of the disk on the intrinsic
boundary of the solid (X 1489–1496). -/
theorem cutUnitDisk_boundary_iff {g : ℕ} (i : Fin g)
    (z : Metric.closedBall (0 : ℂ) 1) :
    cutUnitDisk i z ∈ (𝓡∂ (2 + 1)).boundary (Solid g) ↔ ‖(z : ℂ)‖ = 1 := by
  rw [cutUnitDisk, comp_apply, cutDisk_boundary_iff]
  simpa only [Homeomorph.apply_symm_apply, squareBoundary, mem_ofPred_eq, or_assoc] using
    (norm_squareHomeomorphClosedBall_eq_one_iff (F := ℂ) (by simp)
      ((squareHomeomorphClosedBall (F := ℂ) (by simp)).symm z)).symm

end ExoticS4.KnotBar.PlanarHandlebody
