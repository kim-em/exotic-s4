import ExoticS4.Paper.Manifold.KnotBarMeridianCuffs
import ExoticS4.Paper.Manifold.KnotBarEdgeLinks

/-!
# Finite coordinates for C7 meridian annuli

Thicken each truncated edge across both vertices of its zero-sphere link.
The transverse barycentric coordinate is at most `1/16`; both endpoint
coordinates stay between `3/16` and `3/4`. These formulas give disjoint
annular collars of the actual edge meridians at X 1489–1496.
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Absolute transverse distance in barycentric coordinates (X 1489–1496). -/
def meridianNormalRadius (r : I) : ℝ := |2 * r.val - 1| / 16

/-- Transverse weight in the first incident triangle (X 1489–1496). -/
def meridianNegativeWeight (r : I) : ℝ := max (1 - 2 * r.val) 0 / 16

/-- Transverse weight in the second incident triangle (X 1489–1496). -/
def meridianPositiveWeight (r : I) : ℝ := max (2 * r.val - 1) 0 / 16

/-- Only one transverse weight can be positive (X 1489–1496). -/
theorem meridianNormalRadius_eq (r : I) :
    meridianNormalRadius r = meridianNegativeWeight r + meridianPositiveWeight r := by
  by_cases h : 0 ≤ 2 * r.val - 1
  · simp only [meridianNormalRadius, meridianNegativeWeight, meridianPositiveWeight,
      abs_of_nonneg h, max_eq_left h, max_eq_right (show 1 - 2 * r.val ≤ 0 by linarith),
      zero_div, zero_add]
  · simp only [meridianNormalRadius, meridianNegativeWeight, meridianPositiveWeight,
      abs_of_neg (not_le.mp h), max_eq_right (not_le.mp h).le,
      max_eq_left (show 0 ≤ 1 - 2 * r.val by linarith), zero_div, add_zero]
    ring

/-- The whole collar lies within the chosen transverse width
(X 1489–1496). -/
theorem meridianNormalRadius_bounds (r : I) :
    0 ≤ meridianNormalRadius r ∧ meridianNormalRadius r ≤ 1 / 16 :=
  ⟨div_nonneg (abs_nonneg _) (by norm_num),
    (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 16)).mpr
      (abs_le.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩)⟩

/-- First endpoint weight in a transverse edge strip (X 1489–1496). -/
def meridianFirstWeight (s r : I) : ℝ :=
  3 / 4 - (1 / 2 + meridianNormalRadius r) * s.val

/-- Second endpoint weight in a transverse edge strip (X 1489–1496). -/
def meridianSecondWeight (s r : I) : ℝ :=
  1 / 4 - meridianNormalRadius r + (1 / 2 + meridianNormalRadius r) * s.val

/-- Both endpoint coordinates stay uniformly positive throughout the
collar (X 1489–1496). -/
theorem meridianFirstWeight_bounds (s r : I) :
    3 / 16 ≤ meridianFirstWeight s r ∧ meridianFirstWeight s r ≤ 3 / 4 := by
  dsimp only [meridianFirstWeight]
  exact ⟨by
    nlinarith [meridianNormalRadius_bounds r,
      mul_nonneg (sub_nonneg.mpr s.property.2)
        (show 0 ≤ 1 / 2 + meridianNormalRadius r by linarith [meridianNormalRadius_bounds r])],
    by
      nlinarith [mul_nonneg s.property.1
        (show 0 ≤ 1 / 2 + meridianNormalRadius r by linarith [meridianNormalRadius_bounds r])]⟩

/-- The second endpoint has the same uniform bounds (X 1489–1496). -/
theorem meridianSecondWeight_bounds (s r : I) :
    3 / 16 ≤ meridianSecondWeight s r ∧ meridianSecondWeight s r ≤ 3 / 4 := by
  dsimp only [meridianSecondWeight]
  exact ⟨by
    nlinarith [meridianNormalRadius_bounds r, mul_nonneg s.property.1
      (show 0 ≤ 1 / 2 + meridianNormalRadius r by linarith [meridianNormalRadius_bounds r])],
    by
      nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2)
        (show 0 ≤ 1 / 2 + meridianNormalRadius r by linarith [meridianNormalRadius_bounds r])]⟩

/-- Barycentric coordinates across both incident triangles, with no
discontinuity at the original edge (X 1489–1496). -/
def meridianAnnulusCoordinates {n : ℕ} (e : Edge n) (s r : I) : Vertex n →₀ ℝ :=
  Finsupp.single (edge e).1 (meridianFirstWeight s r) +
    Finsupp.single (edge e).2 (meridianSecondWeight s r) +
    Finsupp.single (edgeLinkVertex e false) (meridianNegativeWeight r) +
    Finsupp.single (edgeLinkVertex e true) (meridianPositiveWeight r)

/-- Every barycentric weight is nonnegative (X 1489–1496). -/
theorem meridianAnnulusCoordinates_nonneg {n : ℕ} (e : Edge n) (s r : I) :
    0 ≤ meridianAnnulusCoordinates e s r :=
  add_nonneg (add_nonneg
    (add_nonneg (Finsupp.single_nonneg.mpr (by linarith [meridianFirstWeight_bounds s r]))
      (Finsupp.single_nonneg.mpr (by linarith [meridianSecondWeight_bounds s r])))
    (Finsupp.single_nonneg.mpr (div_nonneg (le_max_right _ _) (by norm_num))))
    (Finsupp.single_nonneg.mpr (div_nonneg (le_max_right _ _) (by norm_num)))

/-- The barycentric weights sum to one on both sides (X 1489–1496). -/
theorem meridianAnnulusCoordinates_sum {n : ℕ} (e : Edge n) (s r : I) :
    (meridianAnnulusCoordinates e s r).sum (fun _ z => z) = 1 := by
  simp only [meridianAnnulusCoordinates,
    Finsupp.sum_add_index' (h := fun (_ : Vertex n) (z : ℝ) => z)
      (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (h := fun (_ : Vertex n) (z : ℝ) => z) (by rfl),
    meridianFirstWeight, meridianSecondWeight]
  linarith [meridianNormalRadius_eq r]

private theorem support_three (n : ℕ) (e : Edge n) (k : Vertex n) (a b c : ℝ) :
    (Finsupp.single (edge e).1 a + Finsupp.single (edge e).2 b +
      Finsupp.single k c).support ⊆ insert k (edgeVertices e) :=
  Finsupp.support_add.trans (Finset.union_subset
    (Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (by simp [edgeVertices]))
      (Finsupp.support_single_subset.trans (by simp [edgeVertices]))))
    (Finsupp.support_single_subset.trans (by simp)))

private theorem negative_support {n : ℕ} (e : Edge n) (s r : I)
    (h : 2 * r.val - 1 ≤ 0) :
    (meridianAnnulusCoordinates e s r).support ⊆
      insert (edgeLinkVertex e false) (edgeVertices e) := by
  simpa only [meridianAnnulusCoordinates, meridianPositiveWeight, max_eq_right h,
    zero_div, Finsupp.single_zero, add_zero] using
      support_three n e (edgeLinkVertex e false) (meridianFirstWeight s r)
        (meridianSecondWeight s r) (meridianNegativeWeight r)

private theorem positive_support {n : ℕ} (e : Edge n) (s r : I)
    (h : 0 ≤ 2 * r.val - 1) :
    (meridianAnnulusCoordinates e s r).support ⊆
      insert (edgeLinkVertex e true) (edgeVertices e) := by
  simpa only [meridianAnnulusCoordinates, meridianNegativeWeight,
    max_eq_right (show 1 - 2 * r.val ≤ 0 by linarith),
    zero_div, Finsupp.single_zero, add_zero] using
      support_three n e (edgeLinkVertex e true) (meridianFirstWeight s r)
        (meridianSecondWeight s r) (meridianPositiveWeight r)

/-- The actual sphere point in both transverse triangles, including
their common edge (X 1489–1496). -/
def meridianAnnulusPoint {n : ℕ} (e : Edge n) (s r : I) :
    Realization (sphereAbstractComplex n) :=
  ⟨meridianAnnulusCoordinates e s r,
    if h : 2 * r.val - 1 ≤ 0 then mem_realization_iff.mpr
      ⟨insert (edgeLinkVertex e false) (edgeVertices e), edgeLinkTriangle_mem e false,
        by simpa only [Finset.coe_image] using (mem_standardSimplex_iff.mpr
          ⟨meridianAnnulusCoordinates_nonneg e s r,
            meridianAnnulusCoordinates_sum e s r, negative_support e s r h⟩)⟩
    else mem_realization_iff.mpr
      ⟨insert (edgeLinkVertex e true) (edgeVertices e), edgeLinkTriangle_mem e true,
        by simpa only [Finset.coe_image] using (mem_standardSimplex_iff.mpr
          ⟨meridianAnnulusCoordinates_nonneg e s r,
            meridianAnnulusCoordinates_sum e s r, positive_support e s r (not_le.mp h).le⟩)⟩⟩

/-- The first endpoint coordinate of every annular strip (X 1489–1496). -/
theorem meridianAnnulusPoint_fst {n : ℕ} (e : Edge n) (s r : I) :
    (meridianAnnulusPoint e s r).val (edge e).1 = meridianFirstWeight s r := by
  simp only [meridianAnnulusPoint, meridianAnnulusCoordinates, Finsupp.add_apply,
    Finsupp.single_apply, edgeLinkVertex_ne_fst, Ne.symm (edge_endpoints_ne e),
    ↓reduceIte, add_zero]

/-- The second endpoint coordinate of every annular strip (X 1489–1496). -/
theorem meridianAnnulusPoint_snd {n : ℕ} (e : Edge n) (s r : I) :
    (meridianAnnulusPoint e s r).val (edge e).2 = meridianSecondWeight s r := by
  simp only [meridianAnnulusPoint, meridianAnnulusCoordinates, Finsupp.add_apply,
    Finsupp.single_apply, edgeLinkVertex_ne_snd, edge_endpoints_ne e,
    ↓reduceIte, add_zero, zero_add]

/-- The first transverse vertex measures the negative normal weight
(X 1489–1496). -/
theorem meridianAnnulusPoint_negative {n : ℕ} (e : Edge n) (s r : I) :
    (meridianAnnulusPoint e s r).val (edgeLinkVertex e false) = meridianNegativeWeight r := by
  simp only [meridianAnnulusPoint, meridianAnnulusCoordinates, Finsupp.add_apply,
    Finsupp.single_apply, Ne.symm (edgeLinkVertex_ne_fst e false),
    Ne.symm (edgeLinkVertex_ne_snd e false), Ne.symm (edgeLinkVertex_ne e),
    ↓reduceIte, add_zero, zero_add]

/-- The other transverse vertex measures the positive normal weight
(X 1489–1496). -/
theorem meridianAnnulusPoint_positive {n : ℕ} (e : Edge n) (s r : I) :
    (meridianAnnulusPoint e s r).val (edgeLinkVertex e true) = meridianPositiveWeight r := by
  simp only [meridianAnnulusPoint, meridianAnnulusCoordinates, Finsupp.add_apply,
    Finsupp.single_apply, Ne.symm (edgeLinkVertex_ne_fst e true),
    Ne.symm (edgeLinkVertex_ne_snd e true), edgeLinkVertex_ne,
    ↓reduceIte, add_zero, zero_add]

/-- No other vertex coordinate occurs in an annular strip (X 1489–1496). -/
theorem meridianAnnulusPoint_other {n : ℕ} (e : Edge n) (s r : I) (v : Vertex n)
    (hi : (edge e).1 ≠ v) (hj : (edge e).2 ≠ v)
    (hk : edgeLinkVertex e false ≠ v) (hl : edgeLinkVertex e true ≠ v) :
    (meridianAnnulusPoint e s r).val v = 0 := by
  simp only [meridianAnnulusPoint, meridianAnnulusCoordinates, Finsupp.add_apply,
    Finsupp.single_apply, hi, hj, hk, hl, ↓reduceIte, add_zero]

/-- Both transverse weights stay within the collar width (X 1489–1496). -/
theorem meridianTransverseWeight_bounds (r : I) :
    (0 ≤ meridianNegativeWeight r ∧ meridianNegativeWeight r ≤ 1 / 16) ∧
      (0 ≤ meridianPositiveWeight r ∧ meridianPositiveWeight r ≤ 1 / 16) :=
  let hn : 0 ≤ meridianNegativeWeight r := div_nonneg (le_max_right _ _) (by norm_num)
  let hp : 0 ≤ meridianPositiveWeight r := div_nonneg (le_max_right _ _) (by norm_num)
  ⟨⟨hn, by linarith [(meridianNormalRadius_bounds r).2, meridianNormalRadius_eq r]⟩,
    ⟨hp, by linarith [(meridianNormalRadius_bounds r).2, meridianNormalRadius_eq r]⟩⟩

/-- Every point of an annular strip avoids the interiors of all face
disks (X 1489–1496). -/
theorem meridianAnnulusPoint_le {n : ℕ} (e : Edge n) (s r : I) (v : Vertex n) :
    (meridianAnnulusPoint e s r).val v ≤ 3 / 4 :=
  if hi : (edge e).1 = v then hi ▸ (meridianAnnulusPoint_fst e s r).trans_le
    (meridianFirstWeight_bounds s r).2
  else if hj : (edge e).2 = v then hj ▸ (meridianAnnulusPoint_snd e s r).trans_le
    (meridianSecondWeight_bounds s r).2
  else if hk : edgeLinkVertex e false = v then hk ▸
    (meridianAnnulusPoint_negative e s r).trans_le
      (by linarith [(meridianTransverseWeight_bounds r).1.2])
  else if hl : edgeLinkVertex e true = v then hl ▸
    (meridianAnnulusPoint_positive e s r).trans_le
      (by linarith [(meridianTransverseWeight_bounds r).2.2])
  else by norm_num [meridianAnnulusPoint_other e s r v hi hj hk hl]

/-- Continuity across the common edge follows from the positive and
negative part formulas in the original finite coordinates (X 1489–1496). -/
theorem continuous_meridianAnnulusPoint {n : ℕ} (e : Edge n) :
    Continuous (fun p : I × I => meridianAnnulusPoint e p.1 p.2) :=
  let hi := ((sphereAbstractComplex n).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.isInducing
  hi.continuous_iff.mpr (continuous_pi fun v => by
      simp only [Function.comp_def, meridianAnnulusPoint, meridianAnnulusCoordinates,
        Finsupp.add_apply, Finsupp.single_apply]
      split_ifs
      all_goals fun_prop [meridianFirstWeight, meridianSecondWeight, meridianNormalRadius,
        meridianNegativeWeight, meridianPositiveWeight])

/-- The signed transverse coordinate is recovered from the two actual
link-vertex weights (X 1489–1496). -/
theorem meridianNormalWeight_difference (r : I) :
    meridianPositiveWeight r - meridianNegativeWeight r = (2 * r.val - 1) / 16 := by
  by_cases h : 0 ≤ 2 * r.val - 1
  · simp only [meridianNegativeWeight, meridianPositiveWeight, max_eq_left h,
      max_eq_right (show 1 - 2 * r.val ≤ 0 by linarith), zero_div, sub_zero]
  · simp only [meridianNegativeWeight, meridianPositiveWeight,
      max_eq_right (not_le.mp h).le,
      max_eq_left (show 0 ≤ 1 - 2 * r.val by linarith), zero_div, zero_sub]
    ring

/-- Both strip coordinates are determined by the actual sphere point
(X 1489–1496). -/
theorem meridianAnnulusPoint_injective {n : ℕ} (e : Edge n) :
    Function.Injective (fun p : I × I => meridianAnnulusPoint e p.1 p.2) := by
  intro p q h
  have hr : p.2 = q.2 := Subtype.ext (by
    linarith [meridianNormalWeight_difference p.2, meridianNormalWeight_difference q.2,
      meridianAnnulusPoint_negative e p.1 p.2, meridianAnnulusPoint_negative e q.1 q.2,
      meridianAnnulusPoint_positive e p.1 p.2, meridianAnnulusPoint_positive e q.1 q.2,
      congrArg (fun x : Realization (sphereAbstractComplex n) => x.val (edgeLinkVertex e false)) h,
      congrArg (fun x : Realization (sphereAbstractComplex n) => x.val (edgeLinkVertex e true)) h])
  have hf : meridianFirstWeight p.1 q.2 = meridianFirstWeight q.1 q.2 := by
    simpa only [meridianAnnulusPoint_fst, hr] using
      congrArg (fun x : Realization (sphereAbstractComplex n) => x.val (edge e).1) h
  exact Prod.ext (Subtype.ext (mul_left_cancel₀
    (show (1 / 2 : ℝ) + meridianNormalRadius q.2 ≠ 0 by
      linarith [(meridianNormalRadius_bounds q.2).1])
    (by linarith [show (3 / 4 : ℝ) - (1 / 2 + meridianNormalRadius q.2) * p.1.val =
      3 / 4 - (1 / 2 + meridianNormalRadius q.2) * q.1.val from hf]))) hr

/-- Every coordinate outside the two original edge endpoints is small
throughout the whole collar (X 1489–1496). -/
theorem meridianAnnulusPoint_not_endpoint_le {n : ℕ} (e : Edge n) (s r : I) (v : Vertex n)
    (hi : (edge e).1 ≠ v) (hj : (edge e).2 ≠ v) :
    (meridianAnnulusPoint e s r).val v ≤ 1 / 16 :=
  if hk : edgeLinkVertex e false = v then hk ▸
    (meridianAnnulusPoint_negative e s r).trans_le (meridianTransverseWeight_bounds r).1.2
  else if hl : edgeLinkVertex e true = v then hl ▸
    (meridianAnnulusPoint_positive e s r).trans_le (meridianTransverseWeight_bounds r).2.2
  else by norm_num [meridianAnnulusPoint_other e s r v hi hj hk hl]

/-- The original edge is recovered from every point of its collar by
its two large barycentric coordinates (X 1489–1496). -/
theorem meridianAnnulusPoint_dominant_iff {n : ℕ} (e : Edge n) (s r : I) (v : Vertex n) :
    1 / 8 < (meridianAnnulusPoint e s r).val v ↔ v ∈ edgeVertices e :=
  if hi : (edge e).1 = v then
    ⟨fun _ => by simp only [edgeVertices, ← hi, Finset.mem_insert_self],
      fun _ => by linarith [hi ▸ meridianAnnulusPoint_fst e s r, meridianFirstWeight_bounds s r]⟩
  else if hj : (edge e).2 = v then
    ⟨fun _ => by simp [edgeVertices, ← hj],
      fun _ => by linarith [hj ▸ meridianAnnulusPoint_snd e s r, meridianSecondWeight_bounds s r]⟩
  else
    ⟨fun hv => False.elim (by linarith [meridianAnnulusPoint_not_endpoint_le e s r v hi hj]),
      fun hv => False.elim (by simp only [edgeVertices, Finset.mem_insert, Finset.mem_singleton,
        Ne.symm hi, Ne.symm hj, or_false] at hv)⟩

/-- The central transverse parameter of every meridian collar
(X 1489–1496). -/
def meridianMiddle : I := ⟨1 / 2, by norm_num⟩

/-- The middle of the collar is the entire original truncated edge
pointwise (X 1489–1496). -/
theorem meridianAnnulusPoint_middle {n : ℕ} (e : Edge n) (s : I) :
    meridianAnnulusPoint e s meridianMiddle = truncatedEdgeParam e s := by
  apply Subtype.ext
  ext v
  simp only [meridianAnnulusPoint, meridianAnnulusCoordinates, Finsupp.add_apply,
    Finsupp.single_apply, meridianFirstWeight, meridianSecondWeight, meridianNormalRadius,
    meridianNegativeWeight, meridianPositiveWeight, meridianMiddle, truncatedEdgeParam_apply,
    facePrismTime]
  norm_num
  split_ifs
  all_goals ring

/-- The first end of each strip lies on the complete first disk circle
(X 1489–1496). -/
theorem meridianFirstWeight_zero (r : I) : meridianFirstWeight 0 r = 3 / 4 := by
  simp only [meridianFirstWeight, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, sub_zero]

/-- The other strip end lies on the complete second disk circle
(X 1489–1496). -/
theorem meridianSecondWeight_one (r : I) : meridianSecondWeight 1 r = 3 / 4 := by
  simp only [meridianSecondWeight, show ((1 : I) : ℝ) = 1 from rfl, mul_one]
  ring

/-- The endpoint on a selected transverse side of the annulus
(X 1489–1496). -/
def meridianAnnulusEnd (b : Bool) : I := if b then 1 else 0

/-- Each annulus boundary circle lies in its own actual incident
triangle (X 1493–1496). -/
theorem meridianAnnulusPoint_end_support {n : ℕ} (e : Edge n) (s : I) (b : Bool) :
    (meridianAnnulusPoint e s (meridianAnnulusEnd b)).val.support ⊆
      faceVertices (edgeLinkFace e b) := by
  cases b
  · simpa only [meridianAnnulusPoint, meridianAnnulusEnd, Bool.false_eq_true,
      ↓reduceIte, edgeLinkFace_vertices] using negative_support e s 0 (by norm_num)
  · simpa only [meridianAnnulusPoint, meridianAnnulusEnd, ↓reduceIte,
      edgeLinkFace_vertices] using positive_support e s 1 (by norm_num)

/-- The transverse coordinate is exactly the collar width on each
boundary circle (X 1489–1496). -/
theorem meridianAnnulusPoint_end_transverse {n : ℕ} (e : Edge n) (s : I) (b : Bool) :
    (meridianAnnulusPoint e s (meridianAnnulusEnd b)).val (edgeLinkVertex e b) = 1 / 16 := by
  cases b
  · norm_num [meridianAnnulusEnd, meridianAnnulusPoint_negative, meridianNegativeWeight]
  · norm_num [meridianAnnulusEnd, meridianAnnulusPoint_positive, meridianPositiveWeight]

/-- Every annulus boundary point lies in the central closed hexagon of
the correctly labelled incident triangle (X 1493–1496). -/
theorem meridianAnnulusPoint_end_lower {n : ℕ} (e : Edge n) (s : I) (b : Bool)
    (v : Vertex n) (hv : v ∈ faceVertices (edgeLinkFace e b)) :
    1 / 16 ≤ (meridianAnnulusPoint e s (meridianAnnulusEnd b)).val v := by
  have hm : v = edgeLinkVertex e b ∨ v = (edge e).1 ∨ v = (edge e).2 := by
    simpa only [edgeLinkFace_vertices, edgeVertices, Finset.mem_insert,
      Finset.mem_singleton] using hv
  exact hm.elim (fun h => by
    simpa only [h] using (meridianAnnulusPoint_end_transverse e s b).ge)
    (fun h => h.elim (fun h => by
      simpa only [h, meridianAnnulusPoint_fst] using
        (show 1 / 16 ≤ meridianFirstWeight s (meridianAnnulusEnd b) by
          linarith [meridianFirstWeight_bounds s (meridianAnnulusEnd b)]))
      (fun h => by
        simpa only [h, meridianAnnulusPoint_snd] using
          (show 1 / 16 ≤ meridianSecondWeight s (meridianAnnulusEnd b) by
            linarith [meridianSecondWeight_bounds s (meridianAnnulusEnd b)])))

end ExoticS4.KnotBar.Pants
