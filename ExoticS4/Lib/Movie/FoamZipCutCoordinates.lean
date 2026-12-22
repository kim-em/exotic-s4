module

public import ExoticS4.Lib.Movie.FoamZipModel

/-!
# The diagonal cut in the saddle disk coordinates

The global coordinates on the entire saddle preserve the two sides of
the zip binding. Restricting them identifies both complete blue cut
facets with closed half diamonds (BHPW Figure 1, l.458–487, 597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology

/-- The triangular coordinate change preserves the sign of the
rectangle's first coordinate (BHPW l.597–620). -/
theorem rectangleToTriangle_difference_nonneg {q : ℝ × ℝ}
    (hq : q ∈ patchRectangle) :
    (rectangleToTriangle q).2 ≤ (rectangleToTriangle q).1 ↔ 0 ≤ q.1 := by
  grind [rectangleToTriangle, patchRectangle]

/-- The two triangular coordinates coincide exactly on the central
rectangle interval (BHPW l.597–620). -/
theorem rectangleToTriangle_difference_eq_zero {q : ℝ × ℝ}
    (hq : q ∈ patchRectangle) :
    (rectangleToTriangle q).1 = (rectangleToTriangle q).2 ↔ q.1 = 0 := by
  grind [rectangleToTriangle, patchRectangle]

/-- On the upper half, the diagonal binding has exactly the same
coordinates before and after flattening (BHPW l.458–487). -/
theorem upper_patchFlatten_diagonal {n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch true n) :
    (patchFlatten true n z).1 = (patchFlatten true n z).2 ↔ z.1 0 = z.1 1 := by
  have h := rectangleToTriangle_difference_eq_zero (patchCoordinates_mem hz)
  cases n <;> simpa only [patchFlatten, patchCoordinates, patchDifference, branchSign,
    endSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, neg_neg, neg_inj,
    neg_eq_zero, sub_eq_zero, eq_comm (a := z.1 1)] using h

/-- A lower piece can meet the diagonal only at the central point
(BHPW l.458–487, 597–620). -/
theorem lower_patch_diagonal {n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch false n) (he : z.1 0 = z.1 1) : z.2 = 1 / 2 := by
  have ht := binding_height ⟨hz.1, he⟩
  linarith [show 0 ≤ -(1 : ℝ) * (z.2 - 1 / 2) from hz.2.1]

/-- A lower piece maps to the diagonal only at its central axes
(BHPW l.458–487). -/
theorem lower_patchFlatten_diagonal_coordinates {n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch false n)
    (he : (patchFlatten false n z).1 = (patchFlatten false n z).2) :
    z.2 = 1 / 2 ∧ z.1 0 + z.1 1 = 0 := by
  have hq := rectangleToTriangle_mem (patchCoordinates_mem hz)
  have hi := triangleToRectangle_rectangleToTriangle (patchCoordinates_mem hz)
  have hzero : rectangleToTriangle (patchCoordinates false n z) = (0, 0) := by
    cases n <;> simp only [patchFlatten, branchSign, endSign, Bool.false_eq_true,
      ↓reduceIte, one_mul, mul_neg, mul_one, neg_mul, neg_neg] at he
    all_goals exact Prod.ext (by linarith [hq.1, hq.2.1]) (by linarith [hq.1, hq.2.1])
  rw [hzero] at hi
  have h0 : triangleToRectangle (0, 0) = (0, 0) := by norm_num [triangleToRectangle]
  rw [h0] at hi
  have hx := congrArg Prod.fst hi
  have hy := congrArg Prod.snd hi
  cases n <;> dsimp [patchCoordinates, patchDifference, branchSign, endSign] at hx hy
  all_goals exact ⟨by linarith, by linarith⟩

/-- The planar diagonal cuts out exactly the actual binding on each
lower piece too (BHPW l.458–487). -/
theorem lower_patchFlatten_diagonal {n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch false n) :
    (patchFlatten false n z).1 = (patchFlatten false n z).2 ↔ z.1 0 = z.1 1 := by
  constructor
  · intro he
    obtain ⟨ht, hs⟩ := lower_patchFlatten_diagonal_coordinates hz he
    have hp := product_zero_of_middle (show (z.1, 1 / 2) ∈ saddle from ht ▸ hz.1)
    nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]
  · intro he
    have ht := lower_patch_diagonal hz he
    have hf := patchFlatten_middle (show (z.1, 1 / 2) ∈ patch false n from ht ▸ hz)
    exact (congrArg Prod.fst ((congrArg (patchFlatten false n)
      (show z = (z.1, 1 / 2) from Prod.ext rfl ht)).trans hf)).trans
        (he.trans (congrArg Prod.snd ((congrArg (patchFlatten false n)
          (show z = (z.1, 1 / 2) from Prod.ext rfl ht)).trans hf)).symm)

/-- The global disk homeomorphism takes precisely the whole zip binding
to the diagonal of the closed diamond (BHPW l.458–487, 597–620). -/
theorem saddleFlatten_binding_iff (z : SaddleSource) :
    (saddleFlatten z).1 = (saddleFlatten z).2 ↔ z.val ∈ binding := by
  obtain ⟨u, n, hz⟩ := exists_patch_of_mem z.property
  rw [saddleFlatten_eq (i := (u, n)) hz]
  change _ ↔ z.val ∈ saddle ∧ z.val.1 0 = z.val.1 1
  simp only [z.property, true_and]
  cases u with
  | false => exact lower_patchFlatten_diagonal hz
  | true => exact upper_patchFlatten_diagonal hz

/-- The opposite triangular inequality retains the opposite rectangle
half as well (BHPW l.597–620). -/
theorem rectangleToTriangle_difference_nonpos {q : ℝ × ℝ}
    (hq : q ∈ patchRectangle) :
    (rectangleToTriangle q).1 ≤ (rectangleToTriangle q).2 ↔ q.1 ≤ 0 := by
  grind [rectangleToTriangle, patchRectangle]

/-- Each upper branch retains the positive blue side of the binding
(BHPW l.458–487). -/
theorem upper_patchFlatten_positive {n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch true n) :
    (patchFlatten true n z).2 ≤ (patchFlatten true n z).1 ↔ z.1 1 ≤ z.1 0 := by
  cases n with
  | false => simpa [patchFlatten, patchCoordinates, patchDifference, branchSign, endSign]
      using rectangleToTriangle_difference_nonneg (patchCoordinates_mem hz)
  | true => simpa [patchFlatten, patchCoordinates, patchDifference, branchSign, endSign]
      using rectangleToTriangle_difference_nonpos (patchCoordinates_mem hz)

/-- The lower branches retain the same blue side, including their
central point (BHPW l.458–487). -/
theorem lower_patchFlatten_positive {n : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch false n) :
    (patchFlatten false n z).2 ≤ (patchFlatten false n z).1 ↔ z.1 1 ≤ z.1 0 := by
  have hd := lower_patchFlatten_diagonal hz
  have hq := rectangleToTriangle_mem (patchCoordinates_mem hz)
  have hs := hz.2.2
  cases n <;> simp only [patchFlatten, branchSign, endSign, Bool.false_eq_true,
    ↓reduceIte, one_mul, mul_neg, mul_one, neg_mul, neg_neg] at hd hs ⊢
  all_goals grind [hq.1, hq.2.1]

/-- The global disk homeomorphism identifies the entire positive blue
cut facet with the positive half diamond (BHPW l.458–487, 597–620). -/
theorem saddleFlatten_bluePositive_iff (z : SaddleSource) :
    (saddleFlatten z).2 ≤ (saddleFlatten z).1 ↔ z.val ∈ bluePositive := by
  obtain ⟨u, n, hz⟩ := exists_patch_of_mem z.property
  rw [saddleFlatten_eq (i := (u, n)) hz]
  change _ ↔ z.val ∈ saddle ∧ z.val.1 1 ≤ z.val.1 0
  simp only [z.property, true_and]
  cases u with
  | false => exact lower_patchFlatten_positive hz
  | true => exact upper_patchFlatten_positive hz

/-- The opposite complete blue facet is the opposite half diamond
(BHPW l.458–487, 597–620). -/
theorem saddleFlatten_blueNegative_iff (z : SaddleSource) :
    (saddleFlatten z).1 ≤ (saddleFlatten z).2 ↔ z.val ∈ blueNegative := by
  have hp := saddleFlatten_bluePositive_iff z
  have hd := saddleFlatten_binding_iff z
  grind [blueNegative, bluePositive, binding]

/-- The complete blue facet on the indicated side of the binding;
`false` is the positive side and `true` the negative side
(BHPW l.458–487). -/
def blueFacet (negative : Bool) : Set (DiskPlane × ℝ) :=
  if negative then blueNegative else bluePositive

/-- A half diamond in the same global coordinates (BHPW l.458–487). -/
def halfDiamond (negative : Bool) : Set (ℝ × ℝ) :=
  {q | q ∈ saddleDiamond ∧ if negative then q.1 ≤ q.2 else q.2 ≤ q.1}

/-- Both actual closed blue facets are compact (BHPW l.597–620). -/
theorem isCompact_blueFacet (negative : Bool) : IsCompact (blueFacet negative) := by
  cases negative with
  | false => exact isCompact_saddle.inter_right (isClosed_le
      (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 1))
      (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 0)))
  | true => exact isCompact_saddle.inter_right (isClosed_le
      (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 0))
      (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 1)))

/-- Every cut facet point belongs to the original saddle
(BHPW l.458–487). -/
theorem blueFacet_subset_saddle (negative : Bool) : blueFacet negative ⊆ saddle := by
  cases negative <;> exact fun _ hz => hz.1

/-- The actual whole blue facet in global planar coordinates
(BHPW l.458–487, 597–620). -/
def blueFacetCoordinates (negative : Bool) (z : ↥(blueFacet negative)) :
    ↥(halfDiamond negative) :=
  ⟨saddleFlatten ⟨z.val, blueFacet_subset_saddle negative z.property⟩,
    saddleFlatten_mem _, by
      cases negative with
      | false => exact (saddleFlatten_bluePositive_iff _).mpr z.property
      | true => exact (saddleFlatten_blueNegative_iff _).mpr z.property⟩

/-- The restriction identifies no distinct blue facet points
(BHPW l.458–487, 597–620). -/
theorem injective_blueFacetCoordinates (negative : Bool) :
    Injective (blueFacetCoordinates negative) := by
  exact fun _ _ h => Subtype.ext (congrArg (fun z : SaddleSource => z.val)
    (injective_saddleFlatten (congrArg Subtype.val h)))

/-- The blue facet coordinates cover the entire corresponding closed
half diamond (BHPW l.458–487, 597–620). -/
theorem surjective_blueFacetCoordinates (negative : Bool) :
    Surjective (blueFacetCoordinates negative) := by
  intro q
  obtain ⟨z, hz⟩ := saddleFlatten_surjective q.property.1
  have hmem : z.val ∈ blueFacet negative := by
    cases negative with
    | false => exact (saddleFlatten_bluePositive_iff z).mp (hz.symm ▸ q.property.2)
    | true => exact (saddleFlatten_blueNegative_iff z).mp (hz.symm ▸ q.property.2)
  exact ⟨⟨z.val, hmem⟩, Subtype.ext hz⟩

/-- The entire blue cut facet, including all its chronological and side
boundary, is homeomorphic to a half diamond (BHPW l.458–487, 597–620). -/
def blueFacetHalfDiamondHomeomorph (negative : Bool) :
    ↥(blueFacet negative) ≃ₜ ↥(halfDiamond negative) :=
  letI : CompactSpace ↥(blueFacet negative) :=
    isCompact_iff_compactSpace.mp (isCompact_blueFacet negative)
  let hc : Continuous (blueFacetCoordinates negative) :=
    (continuous_saddleFlatten.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
  hc.isClosedEmbedding (injective_blueFacetCoordinates negative)
    |>.isEmbedding.toHomeomorphOfSurjective (surjective_blueFacetCoordinates negative)

/-- A half diamond is a closed rectangle in sum and signed-difference
coordinates (BHPW l.597–620). -/
theorem halfDiamond_rectangle_iff (negative : Bool) (q : ℝ × ℝ) :
    q ∈ halfDiamond negative ↔
      (q.1 + q.2, branchSign negative * (q.1 - q.2)) ∈ patchRectangle := by
  cases negative <;> simp only [halfDiamond, saddleDiamond, patchRectangle, branchSign,
    Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, mem_prod, mem_Icc]
  all_goals grind [abs_le]

/-- Sum and signed-difference coordinates on the ambient coordinate
plane (BHPW l.597–620). -/
def halfDiamondCoordinates (negative : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (q.1 + q.2, branchSign negative * (q.1 - q.2))
  invFun r := ((r.1 + branchSign negative * r.2) / 2,
    (r.1 - branchSign negative * r.2) / 2)
  left_inv q := by cases negative <;> ext <;> simp [branchSign]
  right_inv r := by cases negative <;> ext <;> simp [branchSign] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Each complete half diamond is homeomorphic to the same closed
rectangle (BHPW l.458–487, 597–620). -/
def halfDiamondRectangleHomeomorph (negative : Bool) :
    ↥(halfDiamond negative) ≃ₜ ↥patchRectangle :=
  (halfDiamondCoordinates negative).sets (Set.ext (halfDiamond_rectangle_iff negative))

/-- The entire actual blue facet has rectangular coordinates
(BHPW l.458–487, 597–620). -/
def blueFacetRectangleHomeomorph (negative : Bool) :
    ↥(blueFacet negative) ≃ₜ ↥patchRectangle :=
  (blueFacetHalfDiamondHomeomorph negative).trans (halfDiamondRectangleHomeomorph negative)

/-- Affine coordinates carrying the whole diamond onto the standard
coordinate rectangle (BHPW l.597–620). -/
def diamondCoordinates : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (q.1 + q.2, (q.1 - q.2 + 1) / 2)
  invFun r := ((r.1 + 2 * r.2 - 1) / 2, (r.1 - 2 * r.2 + 1) / 2)
  left_inv q := by ext <;> dsimp <;> ring
  right_inv r := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine coordinates retain the entire closed diamond
(BHPW l.597–620). -/
theorem diamondCoordinates_rectangle_iff (q : ℝ × ℝ) :
    q ∈ saddleDiamond ↔ diamondCoordinates q ∈ patchRectangle := by
  change |q.1| + |q.2| ≤ 1 ↔
    (-1 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 1) ∧
      0 ≤ (q.1 - q.2 + 1) / 2 ∧ (q.1 - q.2 + 1) / 2 ≤ 1
  grind [abs_le]

/-- A disk parametrization of the standard coordinate rectangle
(BHPW l.597–620). -/
def diskRectangleHomeomorph : FoamCupModel.Source ≃ₜ ↥patchRectangle :=
  diskDiamondHomeomorph.trans (diamondCoordinates.sets
    (Set.ext diamondCoordinates_rectangle_iff))

/-- Both entire cut blue facets are disks, as proved by their actual
parametrizations rather than a genus hypothesis (BHPW l.458–487, 597–620). -/
def blueFacetDiskHomeomorph (negative : Bool) :
    FoamCupModel.Source ≃ₜ ↥(blueFacet negative) :=
  diskRectangleHomeomorph.trans (blueFacetRectangleHomeomorph negative).symm

/-- A parametrization of the complete blue cut disk (BHPW l.458–487). -/
def blueFacetDisk (negative : Bool) (p : FoamCupModel.Source) : DiskPlane × ℝ :=
  (blueFacetDiskHomeomorph negative p).val

/-- The parametrization omits no portion of either cut facet
(BHPW l.458–487, 597–620). -/
theorem range_blueFacetDisk (negative : Bool) :
    range (blueFacetDisk negative) = blueFacet negative := by
  exact ((blueFacetDiskHomeomorph negative).surjective.range_comp Subtype.val).trans
    Subtype.range_coe

/-- Each complete disk parametrization is closed embedded, including
its binding and exterior boundary (BHPW l.458–487, 597–620). -/
theorem isClosedEmbedding_blueFacetDisk (negative : Bool) :
    IsClosedEmbedding (blueFacetDisk negative) := by
  exact (isCompact_blueFacet negative).isClosed.isClosedEmbedding_subtypeVal.comp
    (blueFacetDiskHomeomorph negative).isClosedEmbedding

end ExoticS4.Movie.FoamZipModel
