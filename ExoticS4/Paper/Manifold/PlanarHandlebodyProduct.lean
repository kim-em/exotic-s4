import ExoticS4.Paper.Manifold.SmoothPlanarHandlebody

/-!
# Topology of the explicit smooth planar thickening

For X 1489–1496 the upper rounded face is a graph over the entire planar
region. Its height gives a homeomorphism of the smooth solid with the planar
region times an interval. This does not yet compare the C7 pants coordinates
or the co-core basis of the separate explicit handle attachment.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem glue_strict : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro a ha b hb hab
  change (0 : ℝ) ≤ a at ha
  rcases eq_or_lt_of_le ha with rfl | ha
  · simpa using expNegInvGlue.pos_of_pos hab
  · simp only [expNegInvGlue, ite_eq_right ha.not_ge, ite_eq_right (ha.trans hab).not_ge]
    exact Real.exp_lt_exp.mpr (neg_lt_neg ((inv_lt_inv₀ (ha.trans hab) ha).mpr hab))

private theorem reaches {g : ℕ} {z : ℂ} (hz : z ∈ Region g) :
    ∃ t ∈ Icc (1 : ℝ) 2, expNegInvGlue (t ^ 2 - 1) = planar g z := by
  refine intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    ((expNegInvGlue.contDiff (n := 1)).continuous.comp (by fun_prop)).continuousOn ⟨?_, ?_⟩
  · simpa using (planar_nonneg g z).mpr hz
  · norm_num [Function.comp_def, expNegInvGlue]
    linarith [planar_lt_half hz, Real.add_one_le_exp (-(1 : ℝ) / 3)]

private def UpperFace (g : ℕ) : Set (ℂ × ℝ) :=
  {x | equation g x = 0 ∧ 1 ≤ x.2}

private instance (g : ℕ) : CompactSpace (UpperFace g) :=
  (isCompact_iff_compactSpace (s := UpperFace g)).mp
    (((isCompact_region g).prod (isCompact_Icc (a := (1 : ℝ)) (b := 2))).of_isClosed_subset
      ((isClosed_eq (equation_smooth g).continuous continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
      (fun _ hx ↦ ⟨(equation_nonpos_bounds hx.1.le).1, hx.2,
        (equation_nonpos_bounds hx.1.le).2.2⟩))

private def upperProjection (g : ℕ) (x : UpperFace g) : Region g :=
  ⟨x.val.1, (equation_nonpos_bounds x.property.1.le).1⟩

private theorem upperProjection_continuous (g : ℕ) : Continuous (upperProjection g) :=
  (continuous_fst.comp continuous_subtypeVal).subtype_mk _

private theorem upperProjection_injective (g : ℕ) : Injective (upperProjection g) := by
  rintro ⟨⟨z, t⟩, ht⟩ ⟨⟨w, u⟩, hu⟩ he
  have hzw : z = w := congrArg Subtype.val he
  subst w
  have hsq : t ^ 2 - 1 = u ^ 2 - 1 := glue_strict.injOn
    (show t ^ 2 - 1 ∈ Ici (0 : ℝ) from by change 0 ≤ t ^ 2 - 1; nlinarith [show 1 ≤ t from ht.2])
    (show u ^ 2 - 1 ∈ Ici (0 : ℝ) from by change 0 ≤ u ^ 2 - 1; nlinarith [show 1 ≤ u from hu.2])
    ((sub_eq_zero.mp ht.1).trans (sub_eq_zero.mp hu.1).symm)
  exact Subtype.ext (Prod.ext rfl
    ((sq_eq_sq₀ (le_trans zero_le_one ht.2) (le_trans zero_le_one hu.2)).mp
      (sub_left_inj.mp hsq)))

private theorem upperProjection_surjective (g : ℕ) : Surjective (upperProjection g) := by
  rintro ⟨z, hz⟩
  obtain ⟨t, ht, he⟩ := reaches hz
  exact ⟨⟨(z, t), sub_eq_zero.mpr he, ht.1⟩, rfl⟩

private def upperHomeomorph (g : ℕ) : UpperFace g ≃ₜ Region g :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (upperProjection g)
      ⟨upperProjection_injective g, upperProjection_surjective g⟩)
    (upperProjection_continuous g)

/-- The unique positive height of the upper rounded face (X 1489–1496). -/
def height (g : ℕ) (z : Region g) : ℝ := ((upperHomeomorph g).symm z).val.2

/-- The upper face height is continuous, even at every circular wall
(X 1489–1496). -/
theorem height_continuous (g : ℕ) : Continuous (height g) :=
  (continuous_snd.comp continuous_subtypeVal).comp (upperHomeomorph g).symm.continuous

/-- Every vertical fibre has strictly positive length (X 1489–1496). -/
theorem one_le_height (g : ℕ) (z : Region g) : 1 ≤ height g z :=
  ((upperHomeomorph g).symm z).property.2

/-- The height is a solution of the actual defining equation (X 1489–1496). -/
theorem height_equation (g : ℕ) (z : Region g) :
    expNegInvGlue (height g z ^ 2 - 1) = planar g z.val :=
  (sub_eq_zero.mp ((upperHomeomorph g).symm z).property.1).trans
    (congrArg (planar g) (congrArg Subtype.val ((upperHomeomorph g).apply_symm_apply z)))

/-- Each vertical fibre of the smooth solid is the closed interval prescribed
by its upper rounded face (X 1489–1496). -/
theorem fibre_iff (g : ℕ) (z : Region g) (t : ℝ) :
    equation g (z.val, t) ≤ 0 ↔ |t| ≤ height g z := by
  constructor
  · intro ht
    by_contra! hb
    have hsq : height g z ^ 2 < t ^ 2 := by
      simpa only [sq_abs] using
        (sq_lt_sq₀ (zero_le_one.trans (one_le_height g z)) (abs_nonneg t)).mpr hb
    have hlt := glue_strict
      (show height g z ^ 2 - 1 ∈ Ici (0 : ℝ) from by
        change 0 ≤ height g z ^ 2 - 1
        nlinarith [one_le_height g z])
      (show t ^ 2 - 1 ∈ Ici (0 : ℝ) from by
        change 0 ≤ t ^ 2 - 1
        nlinarith [one_le_height g z])
      (sub_lt_sub_right hsq 1)
    exact (not_lt_of_ge (sub_nonpos.mp ht)) ((height_equation g z) ▸ hlt)
  · intro ht
    have hsq : t ^ 2 ≤ height g z ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg t) (zero_le_one.trans (one_le_height g z))).mpr ht
    exact sub_nonpos.mpr
      ((expNegInvGlue.monotone (sub_le_sub_right hsq 1)).trans_eq (height_equation g z))

private instance (g : ℕ) : CompactSpace (Region g) :=
  (isCompact_iff_compactSpace (s := Region g)).mp (isCompact_region g)

/-- Rescale the entire interval fibre by its continuous positive height
(X 1489–1496). -/
def productToSolid (g : ℕ) (q : Region g × unitInterval) : Solid g :=
  ⟨(q.1.val, (2 * (q.2 : ℝ) - 1) * height g q.1), (fibre_iff g q.1 _).mpr (by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans (one_le_height g q.1))]
    have hc : |2 * (q.2 : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [q.2.property.1], by linarith [q.2.property.2]⟩
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc (zero_le_one.trans (one_le_height g q.1)))⟩

private theorem productToSolid_continuous (g : ℕ) : Continuous (productToSolid g) :=
  ((continuous_subtypeVal.comp continuous_fst).prodMk
    (((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const).mul
      ((height_continuous g).comp continuous_fst))).subtype_mk _

private theorem productToSolid_injective (g : ℕ) : Injective (productToSolid g) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ he
  have hz : z = w := Subtype.ext (congrArg (fun q : Solid g ↦ q.val.1) he)
  subst w
  have hst : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 :=
    mul_right_cancel₀ (zero_lt_one.trans_le (one_le_height g z)).ne'
      (congrArg (fun q : Solid g ↦ q.val.2) he)
  exact Prod.ext rfl (Subtype.ext (by linarith))

private theorem productToSolid_surjective (g : ℕ) : Surjective (productToSolid g) := by
  rintro ⟨⟨z, t⟩, ht⟩
  let w : Region g := ⟨z, (equation_nonpos_bounds ht).1⟩
  have hf := abs_le.mp ((fibre_iff g w t).mp ht)
  have hq : t / height g w ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ (zero_lt_one.trans_le (one_le_height g w))).mpr
        (by simpa only [neg_one_mul] using hf.1),
      (div_le_one (zero_lt_one.trans_le (one_le_height g w))).mpr hf.2⟩
  let s : unitInterval := ⟨(t / height g w + 1) / 2,
    by constructor <;> linarith [hq.1, hq.2]⟩
  refine ⟨(w, s), Subtype.ext (Prod.ext rfl ?_)⟩
  change (2 * ((t / height g w + 1) / 2) - 1) * height g w = t
  field_simp [(zero_lt_one.trans_le (one_le_height g w)).ne']
  ring

/-- The explicit smooth solid is homeomorphic to the actual planar region
times a closed interval (X 1489–1496). No handlebody classification theorem or
smoothing of corners is used. -/
def productHomeomorph (g : ℕ) : (Region g × unitInterval) ≃ₜ Solid g :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (productToSolid g)
      ⟨productToSolid_injective g, productToSolid_surjective g⟩)
    (productToSolid_continuous g)

/-- The interval coordinate maps to its prescribed rescaled height
(X 1489–1496). -/
theorem productHomeomorph_apply (g : ℕ) (z : Region g) (s : unitInterval) :
    (productHomeomorph g (z, s)).val = (z.val, (2 * (s : ℝ) - 1) * height g z) := rfl

/-- The circular walls retain height one in the product identification
(X 1489–1496). -/
theorem height_eq_one_iff (g : ℕ) (z : Region g) : height g z = 1 ↔ planar g z.val = 0 := by
  rw [← height_equation, expNegInvGlue.zero_iff_nonpos]
  constructor <;> intro h <;> nlinarith [one_le_height g z]

/-- The regular boundary has the two graph faces and the central circular
walls, with their actual height coordinates (X 1489–1496). -/
theorem equation_zero_iff (g : ℕ) (z : Region g) (t : ℝ) :
    equation g (z.val, t) = 0 ↔
      |t| = height g z ∨ planar g z.val = 0 ∧ |t| ≤ 1 := by
  constructor
  · intro ht
    by_cases hp : planar g z.val = 0
    · exact Or.inr ⟨hp, (height_eq_one_iff g z).mpr hp ▸ (fibre_iff g z t).mp ht.le⟩
    · have htpos : 0 < t ^ 2 - 1 := lt_of_not_ge fun hn ↦
        hp ((sub_eq_zero.mp ht).symm.trans (expNegInvGlue.zero_of_nonpos hn))
      have harg : t ^ 2 - 1 = height g z ^ 2 - 1 := glue_strict.injOn htpos.le
        (show height g z ^ 2 - 1 ∈ Ici (0 : ℝ) from by
          change 0 ≤ height g z ^ 2 - 1
          nlinarith [one_le_height g z])
        ((sub_eq_zero.mp ht).trans (height_equation g z).symm)
      exact Or.inl ((sq_eq_sq₀ (abs_nonneg t) (zero_le_one.trans (one_le_height g z))).mp
        (by simpa only [sq_abs] using (sub_left_inj.mp harg)))
  · rintro (he | ⟨hp, ht⟩)
    · have hsq : t ^ 2 = height g z ^ 2 :=
        (sq_abs t).symm.trans (congrArg (fun r : ℝ ↦ r ^ 2) he)
      exact sub_eq_zero.mpr
        ((congrArg (fun r : ℝ ↦ expNegInvGlue (r - 1)) hsq).trans (height_equation g z))
    · have hsq : t ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          (sq_le_sq₀ (abs_nonneg t) (zero_le_one : (0 : ℝ) ≤ 1)).mpr ht
      exact sub_eq_zero.mpr
        ((expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hsq)).trans hp.symm)

private theorem interval_endpoints_iff (s : unitInterval) :
    |2 * (s : ℝ) - 1| = 1 ↔ s = 0 ∨ s = 1 := by
  rw [abs_eq (zero_le_one : (0 : ℝ) ≤ 1)]
  simp only [Subtype.ext_iff]
  change (2 * (s : ℝ) - 1 = 1 ∨ 2 * (s : ℝ) - 1 = -1) ↔ (s : ℝ) = 0 ∨ (s : ℝ) = 1
  constructor <;> rintro (h | h) <;>
    first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- The product homeomorphism identifies exactly the two planar faces and
circular walls with the regular boundary (X 1489–1496). -/
theorem product_boundary_iff (g : ℕ) (z : Region g) (s : unitInterval) :
    equation g (productHomeomorph g (z, s)).val = 0 ↔
      (s = 0 ∨ s = 1) ∨ planar g z.val = 0 := by
  rw [productHomeomorph_apply, equation_zero_iff, abs_mul,
    abs_of_nonneg (zero_le_one.trans (one_le_height g z))]
  constructor
  · rintro (he | hp)
    · exact Or.inl ((interval_endpoints_iff s).mp
        (mul_right_cancel₀ (zero_lt_one.trans_le (one_le_height g z)).ne'
          (he.trans (one_mul (height g z)).symm)))
    · exact Or.inr hp.1
  · rintro (he | hp)
    · exact Or.inl ((congrArg (fun r : ℝ ↦ r * height g z)
        ((interval_endpoints_iff s).mpr he)).trans (one_mul _))
    · refine Or.inr ⟨hp, ?_⟩
      rw [(height_eq_one_iff g z).mpr hp, mul_one]
      exact abs_le.mpr ⟨by linarith [s.property.1], by linarith [s.property.2]⟩

/-- The sharp product boundary: two endpoint faces and all circular walls
(X 1489–1496). -/
def SharpBoundary (g : ℕ) : Set (Region g × unitInterval) :=
  {q | (q.2 = 0 ∨ q.2 = 1) ∨ planar g q.1.val = 0}

/-- The entire sharp product boundary is homeomorphic to the intrinsic smooth
boundary, retaining the product coordinates on every circular wall
(X 1489–1496). The C7 pants identification is still a separate construction. -/
def sharpBoundaryHomeomorph (g : ℕ) :
    SharpBoundary g ≃ₜ (𝓡∂ (2 + 1)).boundary (Solid g) :=
  (productHomeomorph g).subtype fun q ↦
    (product_boundary_iff g q.1 q.2).symm.trans
      (mem_boundary_iff g (productHomeomorph g q)).symm

/-- On each circular wall the full closed interval coordinate is unchanged,
apart from the affine change from `[0,1]` to `[-1,1]` (X 1489–1496). -/
theorem productHomeomorph_wall (g : ℕ) (z : Region g) (s : unitInterval)
    (hz : planar g z.val = 0) :
    (productHomeomorph g (z, s)).val = (z.val, 2 * (s : ℝ) - 1) := by
  rw [productHomeomorph_apply, (height_eq_one_iff g z).mpr hz, mul_one]

end ExoticS4.KnotBar.PlanarHandlebody
