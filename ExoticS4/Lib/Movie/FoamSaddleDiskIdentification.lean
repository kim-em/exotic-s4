module

public import ExoticS4.Lib.Movie.FoamSaddleTriangleCoordinates
public import Mathlib.Topology.LocallyFinite

/-!
# Global disk coordinates for the collared saddle

The four compact rectangular pieces are mapped to four signed triangles.
Their common central arms are identified pointwise. The resulting map
includes the entire saddle and its complete boundary
(BHPW Figure 1, l.458–487, l.597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The signed triangle coordinates on one whole branch
(BHPW l.597–620). -/
def patchFlatten (upper negative : Bool) (z : DiskPlane × ℝ) : ℝ × ℝ :=
  let q := rectangleToTriangle (patchCoordinates upper negative z)
  (branchSign negative * q.1, branchSign negative * endSign upper * q.2)

/-- On the critical section, the actual equation is precisely the two
coordinate axes (BHPW l.597–620). -/
theorem product_zero_of_middle {p : DiskPlane} (hp : (p, 1 / 2) ∈ saddle) :
    p 0 * p 1 = 0 := by
  simpa only [equation, timeCoefficient_eq_zero_iff (1 / 2) |>.mpr rfl,
    zero_mul, sub_zero] using (show equation (p, 1 / 2) = 0 from hp.1)

/-- Each branch map fixes its two actual central arms pointwise
(BHPW l.597–620). -/
theorem patchFlatten_middle {upper negative : Bool} {p : DiskPlane}
    (hp : (p, 1 / 2) ∈ patch upper negative) :
    patchFlatten upper negative (p, 1 / 2) = (p 0, p 1) := by
  have hprod := product_zero_of_middle hp.1
  have hs := hp.2.2
  simp only [patchFlatten, patchCoordinates, sub_self, mul_zero, rectangleToTriangle_zero]
  rcases mul_eq_zero.mp hprod with h | h
  all_goals cases upper <;> cases negative <;> simp only [patchDifference, branchSign, endSign,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, neg_neg, mul_one, mul_neg] at hs ⊢
  all_goals grind [Prod.ext_iff]

/-- Opposite signed branches on the same chronological half meet only
at the critical height (BHPW l.597–620). -/
theorem middle_of_both_branches {upper : Bool} {z : DiskPlane × ℝ}
    (h0 : z ∈ patch upper false) (h1 : z ∈ patch upper true) : z.2 = 1 / 2 := by
  have hs : z.1 0 + endSign upper * z.1 1 = 0 := by
    have hs0 := h0.2.2
    have hs1 := h1.2.2
    dsimp [branchSign] at hs0 hs1
    linarith
  have he : z.1 0 * z.1 1 = timeCoefficient z.2 * cutoff (‖z.1‖ ^ 2) :=
    sub_eq_zero.mp h0.1.1
  have hn : 0 ≤ endSign upper * (z.1 0 * z.1 1) := by
    rw [he, ← mul_assoc]
    exact mul_nonneg (patch_coefficient_nonneg upper h0.2.1) (cutoff_nonneg _)
  have hp : z.1 = 0 := by
    ext i
    fin_cases i <;> cases upper <;> dsimp [endSign] at hs hn ⊢ <;>
      nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]
  exact (timeCoefficient_eq_zero_iff z.2).mp (by
    simpa [hp, cutoff_inner (by norm_num : (0 : ℝ) ≤ 1 / 4)] using he.symm)

/-- Distinct rectangular pieces meet along the central section only
(BHPW l.597–620). -/
theorem middle_of_distinct_patches {u n v m : Bool} {z : DiskPlane × ℝ}
    (hne : (u, n) ≠ (v, m)) (h0 : z ∈ patch u n) (h1 : z ∈ patch v m) :
    z.2 = 1 / 2 := by
  cases u <;> cases n <;> cases v <;> cases m
  all_goals try first
    | exact (hne rfl).elim
    | exact middle_of_both_branches h0 h1
    | exact middle_of_both_branches h1 h0
  all_goals have ht0 := h0.2.1
  all_goals have ht1 := h1.2.1
  all_goals dsimp [endSign] at ht0 ht1
  all_goals linarith

/-- The four coordinate maps agree pointwise on every overlap
(BHPW l.597–620). -/
theorem patchFlatten_compatible {u n v m : Bool} {z : DiskPlane × ℝ}
    (h0 : z ∈ patch u n) (h1 : z ∈ patch v m) :
    patchFlatten u n z = patchFlatten v m z := by
  by_cases h : (u, n) = (v, m)
  · exact congrArg (fun i : Bool × Bool => patchFlatten i.1 i.2 z) h
  · have ht := middle_of_distinct_patches h h0 h1
    have hz : z = (z.1, 1 / 2) := Prod.ext rfl ht
    rw [hz] at h0 h1 ⊢
    exact (patchFlatten_middle h0).trans (patchFlatten_middle h1).symm

/-- The four compact pieces cover the entire actual saddle
(BHPW l.597–620). -/
theorem exists_patch_of_mem {z : DiskPlane × ℝ} (hz : z ∈ saddle) :
    ∃ u n : Bool, z ∈ patch u n := by
  by_cases ht : 1 / 2 ≤ z.2
  · by_cases hs : 0 ≤ z.1 0 + z.1 1
    · exact ⟨true, false, hz, by dsimp [endSign]; linarith, by simpa [branchSign, endSign] using hs⟩
    · exact ⟨true, true, hz, by dsimp [endSign]; linarith, by dsimp [branchSign, endSign]; linarith⟩
  · by_cases hs : 0 ≤ z.1 0 - z.1 1
    · exact ⟨false, false, hz, by dsimp [endSign]; linarith,
      by dsimp [branchSign, endSign]; linarith⟩
    · exact ⟨false, true, hz, by dsimp [endSign]; linarith,
      by dsimp [branchSign, endSign]; linarith⟩

/-- Each signed triangle map is continuous before restriction to its
compact piece (BHPW l.597–620). -/
theorem continuous_patchFlatten (u n : Bool) : Continuous (patchFlatten u n) := by
  exact ((continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd)).comp
      (continuous_rectangleToTriangle.comp (continuous_patchCoordinates u n))

/-- The actual compact saddle as a topological space (BHPW l.597–620). -/
abbrev SaddleSource := ↥saddle

/-- The four closed subsets of the same actual saddle (BHPW l.597–620). -/
def patchSubset (i : Bool × Bool) : Set SaddleSource := {z | z.val ∈ patch i.1 i.2}

/-- The finite closed cover omits no point of the saddle
(BHPW l.597–620). -/
theorem patchSubset_cover : ⋃ i, patchSubset i = univ := by
  exact Set.eq_univ_of_forall (fun z => let ⟨u, n, h⟩ := exists_patch_of_mem z.property
    mem_iUnion.mpr ⟨(u, n), h⟩)

/-- Global planar coordinates obtained by gluing the four actual
branch maps (BHPW l.597–620). -/
def saddleFlatten : SaddleSource → ℝ × ℝ :=
  Set.liftCover patchSubset (fun i z => patchFlatten i.1 i.2 z.val.val)
    (fun _ _ _ h0 h1 => patchFlatten_compatible h0 h1) patchSubset_cover

/-- On each whole branch the global map is exactly its specified
coordinate map (BHPW l.597–620). -/
theorem saddleFlatten_eq {i : Bool × Bool} {z : SaddleSource}
    (hz : z ∈ patchSubset i) : saddleFlatten z = patchFlatten i.1 i.2 z.val :=
  Set.liftCover_coe (i := i) ⟨z, hz⟩

/-- The gluing is continuous on the whole compact saddle, including
all common arms and the critical point (BHPW l.597–620). -/
theorem continuous_saddleFlatten : Continuous saddleFlatten := by
  apply (locallyFinite_of_finite patchSubset).continuous patchSubset_cover
  · exact fun i => (isCompact_patch i.1 i.2).isClosed.preimage continuous_subtypeVal
  · exact fun i => ((continuous_patchFlatten i.1 i.2).comp continuous_subtypeVal).continuousOn.congr
      (fun z hz => saddleFlatten_eq hz)

/-- Coordinate signs of one of the four planar triangles
(BHPW l.597–620). -/
def signedPoint (u n : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (branchSign n * q.1, branchSign n * endSign u * q.2)

/-- Changing these two signs twice retains every point
(BHPW l.597–620). -/
theorem signedPoint_involutive (u n : Bool) : Involutive (signedPoint u n) := by
  intro q
  cases u <;> cases n <;> simp [signedPoint, branchSign, endSign]

/-- Distinct signed triangles meet only along their radial edges
(BHPW l.597–620). -/
theorem signedPoint_overlap {u n v m : Bool} {q r : ℝ × ℝ}
    (hq : q ∈ patchTriangle) (hr : r ∈ patchTriangle)
    (hne : (u, n) ≠ (v, m)) (he : signedPoint u n q = signedPoint v m r) :
    q.1 = 0 ∨ q.2 = 0 := by
  cases u <;> cases n <;> cases v <;> cases m
  all_goals have he0 := congrArg Prod.fst he
  all_goals have he1 := congrArg Prod.snd he
  all_goals simp only [signedPoint, branchSign, endSign, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_mul, mul_one, mul_neg, neg_neg] at he0 he1
  all_goals grind [patchTriangle]

/-- Equal triangle coordinates from distinct pieces must come from the
critical section (BHPW l.597–620). -/
theorem middle_of_flatten_overlap {u n v m : Bool} {z w : DiskPlane × ℝ}
    (hz : z ∈ patch u n) (hw : w ∈ patch v m) (hne : (u, n) ≠ (v, m))
    (he : patchFlatten u n z = patchFlatten v m w) : z.2 = 1 / 2 := by
  have ha := signedPoint_overlap (rectangleToTriangle_mem (patchCoordinates_mem hz))
    (rectangleToTriangle_mem (patchCoordinates_mem hw)) hne he
  have hh : (patchCoordinates u n z).2 = 0 :=
    (congrArg Prod.snd (triangleToRectangle_rectangleToTriangle
      (patchCoordinates_mem hz))).symm.trans
        (triangleToRectangle_axes (rectangleToTriangle_mem (patchCoordinates_mem hz)) ha)
  cases u <;> dsimp [patchCoordinates, endSign] at hh <;> linarith

/-- The planar map is injective on every whole piece
(BHPW l.597–620). -/
theorem patchFlatten_injective {u n : Bool} {z w : DiskPlane × ℝ}
    (hz : z ∈ patch u n) (hw : w ∈ patch u n)
    (he : patchFlatten u n z = patchFlatten u n w) : z = w := by
  have hq := (signedPoint_involutive u n).injective he
  have hc : patchCoordinates u n z = patchCoordinates u n w :=
    (triangleToRectangle_rectangleToTriangle (patchCoordinates_mem hz)).symm.trans
      ((congrArg triangleToRectangle hq).trans
        (triangleToRectangle_rectangleToTriangle (patchCoordinates_mem hw)))
  exact congrArg Subtype.val (injective_patchCoordinateMap u n
    (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) (Subtype.ext hc))

/-- The global planar map identifies no distinct saddle points
(BHPW l.458–487, 597–620). -/
theorem injective_saddleFlatten : Injective saddleFlatten := by
  intro z w he
  obtain ⟨u, n, hz⟩ := exists_patch_of_mem z.property
  obtain ⟨v, m, hw⟩ := exists_patch_of_mem w.property
  have he' := (saddleFlatten_eq (i := (u, n)) hz).symm.trans
    (he.trans (saddleFlatten_eq (i := (v, m)) hw))
  by_cases hi : (u, n) = (v, m)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    exact Subtype.ext (patchFlatten_injective hz hw he')
  · have ht := middle_of_flatten_overlap hz hw hi he'
    have hs := middle_of_flatten_overlap hw hz (Ne.symm hi) he'.symm
    have hz' : z.val = (z.val.1, 1 / 2) := Prod.ext rfl ht
    have hw' : w.val = (w.val.1, 1 / 2) := Prod.ext rfl hs
    rw [hz'] at hz he'
    rw [hw'] at hw he'
    rw [patchFlatten_middle hz, patchFlatten_middle hw] at he'
    exact Subtype.ext (Prod.ext (by
      ext i
      fin_cases i
      · exact congrArg Prod.fst he'
      · exact congrArg Prod.snd he') (ht.trans hs.symm))

/-- Each actual piece covers its whole signed triangle
(BHPW l.597–620). -/
theorem exists_patchFlatten (u n : Bool) {q : ℝ × ℝ} (hq : q ∈ patchTriangle) :
    ∃ z ∈ patch u n, patchFlatten u n z = signedPoint u n q := by
  let r := rectangleTriangleHomeomorph.symm ⟨q, hq⟩
  let z := (patchHomeomorph u n).symm r
  refine ⟨z.val, z.property, ?_⟩
  have hc : patchCoordinates u n z.val = r.val :=
    congrArg Subtype.val ((patchHomeomorph u n).apply_symm_apply r)
  have hr : rectangleToTriangle r.val = q :=
    congrArg Subtype.val (rectangleTriangleHomeomorph.apply_symm_apply ⟨q, hq⟩)
  exact congrArg (signedPoint u n) ((congrArg rectangleToTriangle hc).trans hr)

/-- The closed planar disk made from four signed triangles
(BHPW l.597–620). -/
def saddleDiamond : Set (ℝ × ℝ) := {q | |q.1| + |q.2| ≤ 1}

/-- Each signed triangle lies in that same planar disk
(BHPW l.597–620). -/
theorem signedPoint_mem_diamond (u n : Bool) {q : ℝ × ℝ}
    (hq : q ∈ patchTriangle) : signedPoint u n q ∈ saddleDiamond := by
  cases u <;> cases n <;>
    simpa [signedPoint, branchSign, endSign, saddleDiamond, abs_of_nonneg hq.1,
      abs_of_nonneg hq.2.1] using hq.2.2

/-- The four signed triangles cover precisely the closed planar disk
(BHPW l.597–620). -/
theorem exists_signedPoint {q : ℝ × ℝ} (hq : q ∈ saddleDiamond) :
    ∃ u n : Bool, ∃ r ∈ patchTriangle, signedPoint u n r = q := by
  have hr : (|q.1|, |q.2|) ∈ patchTriangle := ⟨abs_nonneg _, abs_nonneg _, hq⟩
  by_cases h0 : 0 ≤ q.1 <;> by_cases h1 : 0 ≤ q.2
  · exact ⟨true, false, _, hr, by
      simp [signedPoint, branchSign, endSign, abs_of_nonneg h0, abs_of_nonneg h1]⟩
  · exact ⟨false, false, _, hr, by
      simp [signedPoint, branchSign, endSign, abs_of_nonneg h0, abs_of_neg (lt_of_not_ge h1)]⟩
  · exact ⟨false, true, _, hr, by
      simp [signedPoint, branchSign, endSign, abs_of_neg (lt_of_not_ge h0), abs_of_nonneg h1]⟩
  · exact ⟨true, true, _, hr, by
      simp [signedPoint, branchSign, endSign,
        abs_of_neg (lt_of_not_ge h0), abs_of_neg (lt_of_not_ge h1)]⟩

/-- Every point of the actual saddle maps into the closed planar disk
(BHPW l.597–620). -/
theorem saddleFlatten_mem (z : SaddleSource) : saddleFlatten z ∈ saddleDiamond := by
  obtain ⟨u, n, hz⟩ := exists_patch_of_mem z.property
  exact (saddleFlatten_eq (i := (u, n)) hz).symm ▸
    signedPoint_mem_diamond u n (rectangleToTriangle_mem (patchCoordinates_mem hz))

/-- The map from the actual saddle onto the planar disk is surjective
(BHPW l.458–487, 597–620). -/
theorem saddleFlatten_surjective {q : ℝ × ℝ} (hq : q ∈ saddleDiamond) :
    ∃ z : SaddleSource, saddleFlatten z = q := by
  obtain ⟨u, n, r, hr, he⟩ := exists_signedPoint hq
  obtain ⟨z, hz, hf⟩ := exists_patchFlatten u n hr
  exact ⟨⟨z, hz.1⟩, (saddleFlatten_eq (i := (u, n)) hz).trans (hf.trans he)⟩

/-- The entire compact saddle is homeomorphic to one planar disk. All
four pieces and all their common arms are included in this global
identification (BHPW l.458–487, 597–620). -/
def saddleDiamondHomeomorph : SaddleSource ≃ₜ ↥saddleDiamond :=
  letI : CompactSpace SaddleSource := isCompact_iff_compactSpace.mp isCompact_saddle
  let f : SaddleSource → ↥saddleDiamond := fun z => ⟨saddleFlatten z, saddleFlatten_mem z⟩
  let hc : Continuous f := continuous_saddleFlatten.subtype_mk _
  (hc.isClosedEmbedding (fun _ _ h => injective_saddleFlatten (congrArg Subtype.val h))).isEmbedding
    |>.toHomeomorphOfSurjective (fun q => let ⟨z, hz⟩ := saddleFlatten_surjective q.property
      ⟨z, Subtype.ext hz⟩)

/-- The global homeomorphism uses the same glued triangle coordinates
(BHPW l.597–620). -/
theorem saddleDiamondHomeomorph_apply (z : SaddleSource) :
    (saddleDiamondHomeomorph z).val = saddleFlatten z := rfl

end ExoticS4.Movie.FoamSaddleModel
