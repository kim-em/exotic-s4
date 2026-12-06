module

public import ExoticS4.Paper.Manifold.ProductBarThetaBand
import all ExoticS4.Paper.Manifold.ProductBarThetaBand
import all ExoticS4.Paper.Manifold.ProductBarCore
import all ExoticS4.Paper.Manifold.ProductBarTorus
public import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Basic
import all TauCeti.Topology.JordanCurve.Path
import ExoticS4.Paper.Manifold.PathSquare

/-!
# The parametrized outside boundary of the theta band

Starting at the upper right corner, follow the long arc of the upper attaching
parallel, descend the left side of the band, take the long lower arc backwards,
and return on the right side (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private def edge (right : Bool) : Width := ⟨if right then 1/16 else -(1/16), by
  cases right <;> norm_num⟩

private def level (upper : Bool) : I := if upper then 0 else 1

private def offset (upper : Bool) : Circle :=
  if upper then attachmentParallel⁻¹ else attachmentParallel

private def bank (upper : Bool) (u : Circle) : RoundedBoundary :=
  liftStrip upper (u * offset upper, ⟨if upper then 3/5 else -(3/5), by cases upper <;> norm_num⟩)

private theorem bank_continuous (upper : Bool) : Continuous (bank upper) :=
  (liftStrip_continuous upper).comp ((continuous_id.mul continuous_const).prodMk continuous_const)

private theorem parallel_end (s : Bool) :
    parallel ⟨if s then 3/5 else -(3/5), by cases s <;> norm_num⟩ =
      (offset s)⁻¹ := by
  have hs : Real.sqrt (1 - (3/5 : ℝ)^2) = 4/5 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
    norm_num
  cases s
  · change parallel _ = attachmentParallel⁻¹
    apply Circle.ext
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext (by simpa [parallel, attachmentParallel] using hs) rfl
  · change parallel _ = (attachmentParallel⁻¹)⁻¹
    rw [inv_inv]
    exact Circle.ext (Complex.ext hs rfl)

private theorem bank_torus (upper : Bool) (u : Circle) :
    (bank upper u).val.val.1 = if upper then (u * offset upper, (offset upper)⁻¹)
      else ((offset upper)⁻¹, u * offset upper) := by
  cases upper
  · exact Prod.ext (parallel_end false) rfl
  · exact Prod.ext rfl (parallel_end true)

private theorem bank_foot (upper : Bool) (s : Width) :
    bank upper (phase s ^ 2) = point (s, level upper) := by
  have htor : (bank upper (phase s ^ 2)).val.val.1 = (point (s, level upper)).val.val.1 := by
    rw [bank_torus]
    change _ = (phase s * direction (s, level upper), phase s * (direction (s, level upper))⁻¹)
    rw [show direction (s, level upper) = _ from direction_foot upper s]
    cases upper <;> simp [foot, offset, pow_two, mul_left_comm, mul_comm]
  have h₁ := height_sq (bank upper (phase s ^ 2))
  have h₂ := height_sq (point (s, level upper))
  rw [htor] at h₁
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext htor ?_
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₂.symm)
  apply hs.resolve_right
  cases upper
  · change -1 * Real.sqrt _ ≠ -height (s, 1)
    simp only [height, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_sub, neg_neg]
    exact ne_of_lt (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (footHeight_pos false s))
  · change 1 * Real.sqrt _ ≠ -height (s, 0)
    simp only [height, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul]
    exact ne_of_gt (lt_of_lt_of_le (neg_neg_of_pos (footHeight_pos true s)) (Real.sqrt_nonneg _))

private def angle (s : Width) : ℝ := 2 * Real.arcsin s.val

private theorem phase_angle (s : Width) : Circle.exp (angle s) = phase s ^ 2 := by
  have hh : Circle.exp (Real.arcsin s.val) = phase s := by
    apply Circle.ext
    apply Complex.ext
    · simp [Circle.coe_exp, Complex.exp_re, Real.cos_arcsin, phase]
    · simp [Circle.coe_exp, Complex.exp_im, Real.sin_arcsin (by linarith [s.property.1])
        (by linarith [s.property.2]), phase]
  simp [angle, two_mul, Circle.exp_add, hh, pow_two]

private def alpha := angle (edge true)

private theorem angle_left : angle (edge false) = -alpha := by
  simp [alpha, angle, edge, Real.arcsin_neg]

private def longAngle (t : I) : ℝ := (1 - t.val) * alpha + t.val * (2 * Real.pi - alpha)

private def bankPath (upper : Bool) :
    Path (point (edge true, level upper)) (point (edge false, level upper)) where
  toFun t := bank upper (Circle.exp (longAngle t))
  continuous_toFun := (bank_continuous upper).comp
    (Circle.exp.continuous.comp (by unfold longAngle; fun_prop))
  source' := by simp [longAngle, alpha, phase_angle, bank_foot]
  target' := by
    simp only [longAngle, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul, ← angle_left,
      phase_angle, bank_foot]

private def sidePath (right : Bool) :
    Path (point (edge right, level true)) (point (edge right, level false)) where
  toFun t := point (edge right, t)
  continuous_toFun := point_continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Upper right corner of the attached rectangle (X l.1620–1624). -/
def outerBase : RoundedBoundary := point (edge true, level true)

/-- Follow the four arcs of the unrounded outer cuff, based at its upper right corner
(X l.1619–1624). The two long arcs traverse the two annuli in opposite directions. -/
def outerPath : Path outerBase outerBase :=
  (((bankPath true).trans (sidePath false)).trans (bankPath false).symm).trans (sidePath true).symm

/-- Circle parametrization of the unrounded band-sum curve (X l.1619–1624). -/
def outerCuff : C(Circle, RoundedBoundary) := outerPath.toCircle

private theorem alpha_bounds : 0 < alpha ∧ alpha ≤ Real.pi / 3 := by
  have he := Real.arcsin_sin (x := Real.pi / 6)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_six] at he
  change 0 < 2 * Real.arcsin (1/16) ∧ 2 * Real.arcsin (1/16) ≤ Real.pi / 3
  exact ⟨mul_pos (by norm_num) (Real.arcsin_pos.mpr (by norm_num)),
    by linarith [Real.arcsin_le_arcsin (by norm_num : (1/16 : ℝ) ≤ 1/2)]⟩

private theorem bank_injective (u : Bool) : Function.Injective (bank u) := fun a b h => by
  have hh := congrArg (fun q : RoundedBoundary => q.val.val.1) h
  rw [bank_torus, bank_torus] at hh
  cases u
  · exact mul_right_cancel (congrArg Prod.snd hh)
  · exact mul_right_cancel (congrArg Prod.fst hh)

private theorem longAngle_mem (t : I) :
    longAngle t ∈ Icc alpha (2 * Real.pi - alpha) := by
  have h : 0 < 2 * Real.pi - 2 * alpha := by linarith [alpha_bounds.2, Real.pi_pos]
  constructor <;> unfold longAngle <;>
    nlinarith [mul_nonneg t.property.1 h.le, mul_nonneg (sub_nonneg.mpr t.property.2) h.le]

private theorem bankPath_injective (u : Bool) : Function.Injective (bankPath u) := by
  intro t s he
  have heq := Circle.exp_injOn_Icc (by linarith [alpha_bounds.1] :
    (2 * Real.pi - alpha) - alpha < 2 * Real.pi) (longAngle_mem t) (longAngle_mem s)
    (bank_injective u he)
  have hd : 0 < 2 * Real.pi - 2 * alpha := by linarith [alpha_bounds.2, Real.pi_pos]
  apply Subtype.ext
  apply mul_left_cancel₀ hd.ne'
  unfold longAngle at heq
  linarith only [heq]

private theorem bank_mem (u : Bool) (t : I) : bankPath u t ∈ annulus u :=
  (liftStrip_range u) ▸ mem_range_self _

private theorem side_injective (r : Bool) : Function.Injective (sidePath r) :=
  fun _ _ h => congrArg Prod.snd (point_injective h)

private theorem disjoint_banks : Disjoint (range (bankPath true)) (range (bankPath false)) :=
  annuli_disjoint.mono (range_subset_iff.mpr (bank_mem true))
    (range_subset_iff.mpr (bank_mem false))

private theorem disjoint_sides : Disjoint (range (sidePath false)) (range (sidePath true)) :=
  disjoint_left.mpr fun _ ⟨s, hs⟩ ⟨t, ht⟩ => by
    have he := congrArg (fun p : Width × I => p.1.val) (point_injective (hs.trans ht.symm))
    norm_num [edge] at he

private theorem bank_meets_side (u r : Bool) :
    range (bankPath u) ∩ range (sidePath r) = {point (edge r, level u)} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨s, hs⟩, t, rfl⟩
    change (bankPath u) s = point (edge r, t) at hs
    have ht := (meets_annulus (edge r, t) u).mp (hs ▸ bank_mem u s)
    exact congrArg (fun z : I => point (edge r, z)) ht
  · apply singleton_subset_iff.mpr
    refine ⟨?_, ⟨level u, rfl⟩⟩
    cases r
    · exact ⟨1, (bankPath u).target⟩
    · exact ⟨0, (bankPath u).source⟩

private def firstThree := ((bankPath true).trans (sidePath false)).trans (bankPath false).symm

private theorem firstThree_injective : Function.Injective firstThree :=
  Path.injective_trans_trans (bankPath_injective true) (side_injective false)
    (Path.injective_symm_iff.mpr (bankPath_injective false)) (bank_meets_side true false)
    (by rw [Path.symm_range, inter_comm, bank_meets_side])
    (by rw [Path.symm_range]; exact disjoint_banks)

private theorem closing_intersection :
    range firstThree ∩ range (sidePath true) =
      {point (edge true, level true), point (edge true, level false)} := by
  simp only [firstThree, Path.trans_range, Path.symm_range, union_inter_distrib_right,
    bank_meets_side, disjoint_sides.inter_eq, union_empty, singleton_union]

/-- The circle parametrization is an embedding, including at the four unsmoothed
corners where the long arcs and the band sides join (X l.1620–1624). -/
theorem outerCuff_isEmbedding : IsEmbedding outerCuff := by
  apply outerCuff.continuous.isClosedEmbedding _ |>.isEmbedding
  intro a b hab
  obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective a
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective b
  change outerPath.toCircle _ = outerPath.toCircle _ at hab
  rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle] at hab
  change (firstThree.trans (sidePath true).symm) s =
    (firstThree.trans (sidePath true).symm) t at hab
  rw [Path.trans_apply, Path.trans_apply] at hab
  split_ifs at hab with hs ht ht
  · have h : (2 : ℝ) * s = 2 * t := congrArg Subtype.val (firstThree_injective hab)
    exact congrArg TauCeti.unitToCircle (Subtype.ext (by linarith : s.val = t.val))
  · rcases TauCeti.eq_zero_and_eq_zero_or_eq_one_and_eq_one_of_apply_eq
      firstThree_injective (side_injective true) closing_intersection hab with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · have ha : (2 : ℝ)*s = 0 := congrArg Subtype.val h₀
      have hb : 1 - (2*(t:ℝ)-1) = 0 := congrArg Subtype.val h₁
      have hs' : s = 0 := Subtype.ext (by change s.val = 0; linarith)
      have ht' : t = 1 := Subtype.ext (by change t.val = 1; linarith)
      simp [hs', ht']
    · have ha : (2 : ℝ)*s = 1 := congrArg Subtype.val h₀
      have hb : 1 - (2*(t:ℝ)-1) = 1 := congrArg Subtype.val h₁
      exact congrArg TauCeti.unitToCircle (Subtype.ext (by linarith : s.val = t.val))
  · rcases TauCeti.eq_zero_and_eq_zero_or_eq_one_and_eq_one_of_apply_eq
      firstThree_injective (side_injective true) closing_intersection hab.symm with
       ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · have ha : (2 : ℝ)*t = 0 := congrArg Subtype.val h₀
      have hb : 1 - (2*(s:ℝ)-1) = 0 := congrArg Subtype.val h₁
      have ht' : t = 0 := Subtype.ext (by change t.val = 0; linarith)
      have hs' : s = 1 := Subtype.ext (by change s.val = 1; linarith)
      simp [hs', ht']
    · have ha : (2 : ℝ)*t = 1 := congrArg Subtype.val h₀
      have hb : 1 - (2*(s:ℝ)-1) = 1 := congrArg Subtype.val h₁
      exact congrArg TauCeti.unitToCircle (Subtype.ext (by linarith : s.val = t.val))
  · have h : 1 - (2*(s:ℝ)-1) = 1 - (2*(t:ℝ)-1) := congrArg Subtype.val (side_injective true hab)
    exact congrArg TauCeti.unitToCircle (Subtype.ext (by linarith : s.val = t.val))

/-- The attaching parallel of either closed annulus (X l.1620–1623). -/
def attachingRim (upper : Bool) : Set RoundedBoundary := range (bank upper)

/-- The attaching interval with its two corners removed (X l.1620–1623). -/
def openFoot (upper : Bool) : Set RoundedBoundary :=
  (fun s => point (s, level upper)) '' {s : Width | -(1/16 : ℝ) < s.val ∧ s.val < 1/16}

private theorem angle_open :
    angle '' {s : Width | -(1/16 : ℝ) < s.val ∧ s.val < 1/16} = Ioo (-alpha) alpha := by
  let f (x : ℝ) := 2 * Real.arcsin x
  have mono : StrictMonoOn f (Icc (-(1/16 : ℝ)) (1/16)) :=
    fun x hx y hy h => mul_lt_mul_of_pos_left (Real.strictMonoOn_arcsin
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h)
      (by norm_num)
  have he := (show Continuous f from
    continuous_const.mul Real.continuous_arcsin).continuousOn.image_Ioo_of_strictMonoOn
    (by norm_num : -(1/16 : ℝ) ≤ 1/16) mono
  have hl : f (-(1/16 : ℝ)) = -alpha := angle_left
  ext x
  change _ ↔ x ∈ Ioo (-alpha) (f (1/16))
  rw [← hl, ← he]
  exact ⟨fun ⟨s, hs, he⟩ => ⟨s.val, hs, he⟩,
    fun ⟨t, ht, he⟩ => ⟨⟨t, ht.1.le, ht.2.le⟩, ht, he⟩⟩

private theorem longAngle_range : range longAngle = Icc alpha (2 * Real.pi - alpha) := by
  refine (range_subset_iff.mpr longAngle_mem).antisymm fun x hx => ?_
  have hd : 0 < 2 * Real.pi - alpha - alpha := by linarith [alpha_bounds.2, Real.pi_pos]
  let t : I := ⟨(x-alpha)/(2*Real.pi-alpha-alpha), div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_one hd).mpr (by linarith [hx.2])⟩
  refine ⟨t, ?_⟩
  change (1 - (x-alpha)/_) * alpha + (x-alpha)/_ * _ = x
  field_simp
  linarith only

private theorem complementary_angles :
    Circle.exp '' Icc alpha (2 * Real.pi - alpha) = (Circle.exp '' Ioo (-alpha) alpha)ᶜ := by
  apply compl_injective
  rw [TauCeti.compl_circleExp_image_Icc, compl_compl]
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v - 2 * Real.pi, ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      by convert Circle.exp_add_two_pi (v - 2 * Real.pi) |>.symm using 1; ring_nf⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v + 2 * Real.pi, ⟨by linarith [hv.1], by linarith [hv.2]⟩, Circle.exp_add_two_pi _⟩

private theorem range_bankPath (u : Bool) : range (bankPath u) = attachingRim u \ openFoot u := by
  have hf : openFoot u = bank u '' (Circle.exp '' Ioo (-alpha) alpha) := by
    rw [← angle_open, image_image, image_image]
    apply image_congr
    exact fun s _ => (phase_angle s) ▸ (bank_foot u s).symm
  change range (fun t => bank u (Circle.exp (longAngle t))) = _
  rw [range_comp', range_comp', longAngle_range, complementary_angles,
    image_compl_eq_range_sdiff_image
    (bank_injective u), hf, attachingRim]

/-- The outer boundary traverses both band sides and exactly the surviving part of
each attaching parallel. All four corners are retained (X l.1620–1624). -/
theorem outerCuff_range :
    range outerCuff =
      (((attachingRim true \ openFoot true) ∪
        range (fun t : I => point (⟨-(1/16), by norm_num⟩,t))) ∪
        (attachingRim false \ openFoot false)) ∪
        range (fun t : I => point (⟨1/16, by norm_num⟩,t)) := by
  have hr : range outerCuff = range outerPath := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      exact ⟨t, (outerPath.toCircle_unitToCircle t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, outerPath.toCircle_unitToCircle t⟩
  erw [hr, outerPath, Path.trans_range, Path.trans_range, Path.trans_range, Path.symm_range,
    Path.symm_range, range_bankPath, range_bankPath]
  rfl

end ExoticS4.KnotBar.ProductBar.ThetaBand
