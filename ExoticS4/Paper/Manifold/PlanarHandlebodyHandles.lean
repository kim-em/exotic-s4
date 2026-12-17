import ExoticS4.Paper.Manifold.PlanarHandlebodyCuts
import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandles

/-!
# Closed product neighborhoods of the planar cutting disks

For X 1489–1496, a strip of width two above each unit hole is a product
neighborhood of the vertical cutting arc. Its product with the interval is
an actual closed handle in the chosen solid, with the original cutting disk
as middle disk. The core is defined by removing the relative interiors of
these strips. No smoothness at their corners is asserted.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Horizontal coordinate across the strip above a hole (X 1489–1496). -/
def handleAbscissa {g : ℕ} (i : Fin g) (r : I) : ℝ :=
  cutAbscissa i + (2 * (r : ℝ) - 1)

/-- Lower circular edge of a strip (X 1489–1496). -/
def handleLower (r : I) : ℝ :=
  Real.sqrt (1 - (2 * (r : ℝ) - 1) ^ 2)

/-- Upper circular edge of a strip (X 1489–1496). -/
def handleUpper {g : ℕ} (i : Fin g) (r : I) : ℝ :=
  Real.sqrt (outerRadius g ^ 2 - handleAbscissa i r ^ 2)

private theorem offset_bounds (r : I) : |2 * (r : ℝ) - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩

private theorem offset_sq (r : I) : (2 * (r : ℝ) - 1) ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (offset_bounds r)

private theorem abscissa_bounds {g : ℕ} (i : Fin g) (r : I) :
    0 < handleAbscissa i r ∧ handleAbscissa i r + 2 ≤ outerRadius g := by
  have hc : 3 ≤ cutAbscissa i := by
    unfold cutAbscissa
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have ho := abs_le.mp (offset_bounds r)
  dsimp only [handleAbscissa]
  constructor <;> linarith [cutAbscissa_bound i]

/-- The strip has positive vertical width at every horizontal parameter
(X 1489–1496). -/
theorem handleLower_lt_upper {g : ℕ} (i : Fin g) (r : I) :
    handleLower r < handleUpper i r := by
  have hl : handleLower r ^ 2 = 1 - (2 * (r : ℝ) - 1) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (offset_sq r))
  have hr : 0 ≤ outerRadius g ^ 2 - handleAbscissa i r ^ 2 := by
    nlinarith [(abscissa_bounds i r).1, (abscissa_bounds i r).2]
  have hu : handleUpper i r ^ 2 = outerRadius g ^ 2 - handleAbscissa i r ^ 2 :=
    Real.sq_sqrt hr
  have hp : 0 ≤ handleLower r := Real.sqrt_nonneg _
  have hq : 0 ≤ handleUpper i r := Real.sqrt_nonneg _
  nlinarith [(abscissa_bounds i r).1, (abscissa_bounds i r).2, sq_nonneg (2 * (r : ℝ) - 1)]

/-- Points of the closed planar strip, retaining the old arc parameter
(X 1489–1496). -/
def handlePoint {g : ℕ} (i : Fin g) (s r : I) : ℂ :=
  ⟨handleAbscissa i r, handleLower r +
    (handleUpper i r - handleLower r) * (s : ℝ)⟩

private theorem point_height_bounds {g : ℕ} (i : Fin g) (s r : I) :
    handleLower r ≤ (handlePoint i s r).im ∧
      (handlePoint i s r).im ≤ handleUpper i r := by
  change handleLower r ≤ handleLower r +
    (handleUpper i r - handleLower r) * (s : ℝ) ∧
    handleLower r + (handleUpper i r - handleLower r) * (s : ℝ) ≤ handleUpper i r
  constructor <;> nlinarith [s.property.1, s.property.2, handleLower_lt_upper i r]

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem own_norm_sq {g : ℕ} (i : Fin g) (z : ℂ) :
    ‖z - holeCenter i‖ ^ 2 = (z.re - cutAbscissa i) ^ 2 + z.im ^ 2 := by
  simp only [norm_sq, Complex.sub_re, Complex.sub_im, holeCenter,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, cutAbscissa]

/-- The entire closed strip lies in the actual planar region (X 1489–1496). -/
theorem handlePoint_mem_region {g : ℕ} (i : Fin g) (s r : I) :
    handlePoint i s r ∈ Region g := by
  have hl : handleLower r ^ 2 = 1 - (2 * (r : ℝ) - 1) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (offset_sq r))
  have hu : handleUpper i r ^ 2 = outerRadius g ^ 2 - handleAbscissa i r ^ 2 :=
    Real.sq_sqrt (by nlinarith [(abscissa_bounds i r).1, (abscissa_bounds i r).2])
  have hy := point_height_bounds i s r
  have hy0 : 0 ≤ (handlePoint i s r).im := (Real.sqrt_nonneg _).trans hy.1
  refine ⟨?_, fun j => ?_⟩
  · have hn := norm_sq (handlePoint i s r)
    change ‖handlePoint i s r‖ ≤ outerRadius g
    have hx : (handlePoint i s r).re = handleAbscissa i r := rfl
    nlinarith [sq_nonneg (‖handlePoint i s r‖ - outerRadius g),
      (abscissa_bounds i r).1, (abscissa_bounds i r).2]
  · by_cases hij : i = j
    · subst j
      have hn := own_norm_sq i (handlePoint i s r)
      have hx : (handlePoint i s r).re - cutAbscissa i = 2 * (r : ℝ) - 1 := by
        simp [handlePoint, handleAbscissa]
      rw [hx] at hn
      have hp : 0 ≤ handleLower r := Real.sqrt_nonneg _
      nlinarith [norm_nonneg (handlePoint i s r - holeCenter i), hy.1]
    · have hsep := cutAbscissa_separated hij
      have hre := Complex.abs_re_le_norm (handlePoint i s r - holeCenter j)
      simp only [Complex.sub_re, holeCenter, Complex.ofReal_re] at hre
      change |handleAbscissa i r - cutAbscissa j| ≤ _ at hre
      have ho := abs_le.mp (offset_bounds r)
      rcases le_abs.mp hsep with h | h
      · have he : 2 ≤ handleAbscissa i r - cutAbscissa j := by
          dsimp [handleAbscissa]; linarith
        exact (by norm_num : (1 : ℝ) ≤ 2).trans (he.trans ((le_abs_self _).trans hre))
      · have he : 2 ≤ -(handleAbscissa i r - cutAbscissa j) := by
          dsimp [handleAbscissa]; linarith
        exact (by norm_num : (1 : ℝ) ≤ 2).trans (he.trans ((neg_le_abs _).trans hre))

/-- The closed planar strip as an actual map into the region (X 1489–1496). -/
def handleStrip {g : ℕ} (i : Fin g) : C(I × I, Region g) :=
  ⟨fun p => ⟨handlePoint i p.1 p.2, handlePoint_mem_region i p.1 p.2⟩, by
    apply Continuous.subtype_mk
    unfold handlePoint handleAbscissa handleLower handleUpper
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun p : I × I =>
        (cutAbscissa i + (2 * (p.2 : ℝ) - 1),
        Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2) +
          (Real.sqrt (outerRadius g ^ 2 - (cutAbscissa i + (2 * (p.2 : ℝ) - 1)) ^ 2) -
            Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2)) * (p.1 : ℝ))) from by fun_prop)⟩

/-- Strip coordinates are unique (X 1489–1496). -/
theorem handleStrip_injective {g : ℕ} (i : Fin g) : Injective (handleStrip i) := by
  intro p q h
  have hr : p.2 = q.2 := Subtype.ext (by
    have he := congrArg (fun z : Region g => z.val.re) h
    change cutAbscissa i + (2 * (p.2 : ℝ) - 1) =
      cutAbscissa i + (2 * (q.2 : ℝ) - 1) at he
    linarith)
  rcases p with ⟨s, r⟩
  rcases q with ⟨t, r'⟩
  dsimp at hr
  subst r'
  have he := congrArg (fun z : Region g => z.val.im) h
  change handleLower r + (handleUpper i r - handleLower r) * (s : ℝ) =
    handleLower r + (handleUpper i r - handleLower r) * (t : ℝ) at he
  exact Prod.ext (Subtype.ext (by nlinarith [handleLower_lt_upper i r])) rfl

/-- Distinct closed strips have disjoint images (X 1489–1496). -/
theorem handleStrips_disjoint {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Disjoint (range (handleStrip i)) (range (handleStrip j)) := by
  refine disjoint_left.mpr (fun z ⟨p, hp⟩ ⟨q, hq⟩ => ?_)
  have he := congrArg (fun z : Region g => z.val.re) (hp.trans hq.symm)
  change handleAbscissa i p.2 = handleAbscissa j q.2 at he
  have hi := abs_le.mp (offset_bounds p.2)
  have hj := abs_le.mp (offset_bounds q.2)
  have hs := cutAbscissa_separated hij
  dsimp [handleAbscissa] at he
  rcases le_abs.mp hs with hs | hs <;> linarith

/-- A product neighborhood of the original disk in the actual solid
(X 1489–1496). The final parameter is transverse to the disk. -/
def closedCutHandle {g : ℕ} (i : Fin g) : C((I × I) × I, Solid g) :=
  ⟨fun p => productHomeomorph g (handleStrip i (p.1.1, p.2), p.1.2),
    (productHomeomorph g).continuous.comp (by fun_prop)⟩

/-- Each whole product neighborhood is embedded and closed (X 1489–1496). -/
theorem closedCutHandle_isClosedEmbedding {g : ℕ} (i : Fin g) :
    IsClosedEmbedding (closedCutHandle i) := by
  apply (closedCutHandle i).continuous.isClosedEmbedding
  intro p q h
  have he := (productHomeomorph g).injective h
  have hs := handleStrip_injective i (congrArg Prod.fst he)
  rcases p with ⟨⟨s, t⟩, r⟩
  rcases q with ⟨⟨s', t'⟩, r'⟩
  simp only [Prod.mk.injEq] at he hs ⊢
  exact ⟨⟨hs.1, he.2⟩, hs.2⟩

/-- The original cutting disk is exactly the middle disk of its new product
neighborhood, with its original two parameters (X 1489–1496). -/
theorem closedCutHandle_middle {g : ℕ} (i : Fin g) (q : I × I) :
    closedCutHandle i (q, ⟨1 / 2, by norm_num⟩) = cutDisk i q := by
  apply congrArg (productHomeomorph g)
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  apply Complex.ext
  · norm_num [handleStrip, handlePoint, handleAbscissa, cutArc, cutPoint]
  · norm_num [handleStrip, handlePoint, handleLower, handleUpper, handleAbscissa,
      cutArc, cutPoint, cutHeight, cutTop]

/-- The actual closed disk neighborhoods are pairwise disjoint (X 1489–1496). -/
theorem closedCutHandles_disjoint {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Disjoint (range (closedCutHandle i)) (range (closedCutHandle j)) := by
  refine disjoint_left.mpr (fun z ⟨p, hp⟩ ⟨q, hq⟩ => ?_)
  have he := congrArg Prod.fst ((productHomeomorph g).injective (hp.trans hq.symm))
  exact disjoint_left.mp (handleStrips_disjoint hij)
    ⟨(p.1.1, p.2), rfl⟩ ⟨(q.1.1, q.2), he.symm⟩

/-- The closed strip is exactly the part of the region above its hole and
between the two vertical tangent lines (X 1489–1496). -/
theorem mem_range_handleStrip {g : ℕ} (i : Fin g) (z : Region g) :
    z ∈ range (handleStrip i) ↔
      |z.val.re - cutAbscissa i| ≤ 1 ∧ 0 ≤ z.val.im := by
  constructor
  · rintro ⟨⟨s, r⟩, rfl⟩
    refine ⟨?_, (Real.sqrt_nonneg _).trans (point_height_bounds i s r).1⟩
    simpa only [handleStrip, ContinuousMap.coe_mk, handlePoint, handleAbscissa,
      add_sub_cancel_left] using offset_bounds r
  · rintro ⟨hx, hy⟩
    let r : I := ⟨(z.val.re - cutAbscissa i + 1) / 2,
      by constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]⟩
    have hr : handleAbscissa i r = z.val.re := by dsimp [handleAbscissa, r]; ring
    have hoff : 2 * (r : ℝ) - 1 = z.val.re - cutAbscissa i := by dsimp [r]; ring
    have hl : handleLower r ≤ z.val.im := by
      have hs := Real.sq_sqrt (sub_nonneg.mpr (offset_sq r))
      have hn := own_norm_sq i z.val
      have hg := z.property.2 i
      change (Real.sqrt (1 - (2 * (r : ℝ) - 1) ^ 2)) ^ 2 = _ at hs
      rw [hoff] at hs
      have hsq : 1 ≤ ‖z.val - holeCenter i‖ ^ 2 :=
        one_le_pow₀ hg
      have hp : 0 ≤ handleLower r := Real.sqrt_nonneg _
      change Real.sqrt (1 - (2 * (r : ℝ) - 1) ^ 2) ≤ z.val.im
      rw [hoff]
      nlinarith [Real.sqrt_nonneg (1 - (z.val.re - cutAbscissa i) ^ 2)]
    have hu : z.val.im ≤ handleUpper i r := by
      have hn := norm_sq z.val
      have hg := z.property.1
      have hs : ‖z.val‖ ^ 2 ≤ outerRadius g ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by unfold outerRadius; positivity)).mpr hg
      have he : handleUpper i r ^ 2 = outerRadius g ^ 2 - z.val.re ^ 2 := by
        unfold handleUpper
        rw [hr]
        exact Real.sq_sqrt (by nlinarith [sq_nonneg z.val.im])
      have hp : 0 ≤ handleUpper i r := Real.sqrt_nonneg _
      nlinarith
    let s : I := ⟨(z.val.im - handleLower r) / (handleUpper i r - handleLower r),
      ⟨div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr (handleLower_lt_upper i r)).le,
        (div_le_one (sub_pos.mpr (handleLower_lt_upper i r))).mpr (by linarith)⟩⟩
    refine ⟨(s, r), Subtype.ext (Complex.ext hr ?_)⟩
    change handleLower r + (handleUpper i r - handleLower r) *
      ((z.val.im - handleLower r) / (handleUpper i r - handleLower r)) = z.val.im
    field_simp [(sub_pos.mpr (handleLower_lt_upper i r)).ne']
    ring

/-- The planar core remaining after the relative interiors of the strips
are removed (X 1489–1496). -/
def PlanarCore (g : ℕ) : Set (Region g) :=
  {z | ∀ i : Fin g, 1 ≤ |z.val.re - cutAbscissa i| ∨ z.val.im ≤ 0}

/-- The planar core is closed, including both sides of every strip
(X 1489–1496). -/
theorem isClosed_planarCore (g : ℕ) : IsClosed (PlanarCore g) := by
  simpa only [PlanarCore, ofPred_forall, ofPred_or] using
    (isClosed_iInter fun i : Fin g =>
    (isClosed_le continuous_const (by fun_prop :
      Continuous (fun z : Region g => |z.val.re - cutAbscissa i|))).union
        (isClosed_le (by fun_prop : Continuous (fun z : Region g => z.val.im)) continuous_const))

/-- The planar core is compact (X 1489–1496). -/
theorem isCompact_planarCore (g : ℕ) : IsCompact (PlanarCore g) := by
  let : CompactSpace (Region g) := isCompact_iff_compactSpace.mp (isCompact_region g)
  exact (isClosed_planarCore g).isCompact

/-- A strip meets the planar core precisely along its two vertical sides
(X 1489–1496). -/
theorem handleStrip_mem_core_iff {g : ℕ} (i : Fin g) (s r : I) :
    handleStrip i (s, r) ∈ PlanarCore g ↔ r = 0 ∨ r = 1 := by
  have hre : (handleStrip i (s, r)).val.re - cutAbscissa i = 2 * (r : ℝ) - 1 := by
    simp [handleStrip, handlePoint, handleAbscissa]
  constructor
  · intro h
    have hi := h i
    rw [hre] at hi
    have ho := abs_le.mp (offset_bounds r)
    have hend : |2 * (r : ℝ) - 1| = 1 := by
      rcases hi with hi | hi
      · exact (offset_bounds r).antisymm hi
      · have hl : handleLower r = 0 := le_antisymm
          (le_trans (point_height_bounds i s r).1 hi) (Real.sqrt_nonneg _)
        have he := Real.sq_sqrt (sub_nonneg.mpr (offset_sq r))
        change handleLower r ^ 2 = _ at he
        rw [hl] at he
        exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by nlinarith [sq_abs (2 * (r : ℝ) - 1)])
    rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp hend with h | h
    · exact Or.inr (Subtype.ext (by change (r : ℝ) = 1; linarith))
    · exact Or.inl (Subtype.ext (by change (r : ℝ) = 0; linarith))
  · intro hr j
    by_cases hij : i = j
    · subst j
      left
      rw [hre]
      rcases hr with rfl | rfl <;> norm_num
    · left
      have hs := cutAbscissa_separated hij
      have ho := abs_le.mp (offset_bounds r)
      change 1 ≤ |handleAbscissa i r - cutAbscissa j|
      dsimp [handleAbscissa]
      rcases le_abs.mp hs with h | h
      · exact (show 1 ≤ cutAbscissa i + (2 * (r : ℝ) - 1) - cutAbscissa j by linarith).trans
          (le_abs_self _)
      · exact (show 1 ≤ -(cutAbscissa i + (2 * (r : ℝ) - 1) - cutAbscissa j) by linarith).trans
          (neg_le_abs _)

/-- Every point is in the planar core or in a closed strip (X 1489–1496). -/
theorem core_or_strip {g : ℕ} (z : Region g) :
    z ∈ PlanarCore g ∨ ∃ i, z ∈ range (handleStrip i) := by
  by_cases h : z ∈ PlanarCore g
  · exact Or.inl h
  · right
    simp only [PlanarCore, mem_ofPred_eq, not_forall, not_or, not_le] at h
    obtain ⟨i, hi, hy⟩ := h
    exact ⟨i, (mem_range_handleStrip i z).mpr ⟨hi.le, hy.le⟩⟩

/-- The compact core in the actual smooth solid (X 1489–1496). -/
def SolidCore (g : ℕ) : Set (Solid g) :=
  {x | ((productHomeomorph g).symm x).1 ∈ PlanarCore g}

/-- The solid core retains precisely the planar core and the full interval
factor (X 1489–1496). -/
def solidCoreHomeomorph (g : ℕ) : (PlanarCore g × I) ≃ₜ SolidCore g where
  toFun p := ⟨productHomeomorph g (p.1.val, p.2), by
    change ((productHomeomorph g).symm (productHomeomorph g (p.1.val, p.2))).1 ∈ PlanarCore g
    simpa only [Homeomorph.symm_apply_apply] using p.1.property⟩
  invFun x := (⟨((productHomeomorph g).symm x.val).1, x.property⟩,
    ((productHomeomorph g).symm x.val).2)
  left_inv p := by simp
  right_inv x := Subtype.ext ((productHomeomorph g).apply_symm_apply x.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual product handles and compact core give the closed decomposition
used by the van Kampen theorem of #2064 (X 1489–1496). -/
def cutClosedHandles (g : ℕ) :
    OAI.AlgebraicTopology.VanKampen.ClosedHandles (Fin g) (I × I) (Solid g) where
  core := SolidCore g
  isCompact_core := by
    let : CompactSpace (PlanarCore g) := isCompact_iff_compactSpace.mp (isCompact_planarCore g)
    let : CompactSpace (SolidCore g) := (solidCoreHomeomorph g).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  handle := closedCutHandle
  embedding i := (closedCutHandle_isClosedEmbedding i).isEmbedding
  disjoint _ _ hij := closedCutHandles_disjoint hij
  covers x := by
    rcases core_or_strip ((productHomeomorph g).symm x).1 with h | ⟨i, p, hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, ((p.1, ((productHomeomorph g).symm x).2), p.2),
        by change productHomeomorph g (handleStrip i p, _) = x
           rw [hp]; exact (productHomeomorph g).apply_symm_apply x⟩
  attaches i p := by
    change ((productHomeomorph g).symm (productHomeomorph g _)).1 ∈ PlanarCore g ↔ _
    rw [Homeomorph.symm_apply_apply]
    exact handleStrip_mem_core_iff i p.1.1 p.2

/-- The relative interior of each closed disk neighborhood is open in the
actual solid (X 1489–1496). The interval endpoints alone are omitted. -/
theorem isOpen_cutHandleInterior {g : ℕ} (i : Fin g) :
    IsOpen ((cutClosedHandles g).intervalImage i 0 1) :=
  (cutClosedHandles g).isOpen_intervalImage i le_rfl le_rfl

/-- Every point of the original disk is in the open interior of its actual
product neighborhood (X 1489–1496). -/
theorem cutDisk_mem_handleInterior {g : ℕ} (i : Fin g) (q : I × I) :
    cutDisk i q ∈ (cutClosedHandles g).intervalImage i 0 1 := by
  refine ⟨(q, ⟨1 / 2, by norm_num⟩), ?_, closedCutHandle_middle i q⟩
  change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
  norm_num

end ExoticS4.KnotBar.PlanarHandlebody
