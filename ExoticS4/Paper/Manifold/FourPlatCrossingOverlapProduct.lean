import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapPunctures
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv

/-!
# Height-preserving products for the four-plat crossing overlap

A radial chart identifies the inside disk with the plane and the outside
with a cylinder. In each chart the two punctures move along one fixed
line. A height-dependent affine change in that real coordinate sends
them to the fixed ordered positions 0 and 1.
-/

open TauCeti Set Topology Metric
open scoped Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def normalizeTwo {B : Type} [TopologicalSpace B] (u v : C(Height,ℝ))
    (h : ∀ a, u a < v a) : Height × (ℝ × B) ≃ₜ Height × (ℝ × B) where
  toFun q := (q.1, ((q.2.1 - u q.1) / (v q.1 - u q.1), q.2.2))
  invFun q := (q.1, (u q.1 + (v q.1 - u q.1) * q.2.1, q.2.2))
  left_inv := by
    rintro ⟨a,x,b⟩
    have hn := (sub_pos.mpr (h a)).ne'
    have he : u a + (v a - u a) * ((x - u a) / (v a - u a)) = x := by field_simp; ring
    simp [he]
  right_inv := by
    rintro ⟨a,x,b⟩
    have hn := (sub_pos.mpr (h a)).ne'
    have he : (u a + (v a - u a) * x - u a) / (v a - u a) = x := by field_simp; ring
    change (a, ((u a + (v a - u a) * x - u a) / (v a - u a), b)) = (a, x, b)
    rw [he]
  continuous_toFun := by
    have hne (q : Height × (ℝ × B)) : v q.1 - u q.1 ≠ 0 := (sub_pos.mpr (h q.1)).ne'
    fun_prop (disch := exact hne _)
  continuous_invFun := by fun_prop

private theorem normalizeTwo_mem_pair {B : Type} [TopologicalSpace B] (u v : C(Height,ℝ))
    (h : ∀ a, u a < v a) (b : B) (q : Height × (ℝ × B)) :
    (normalizeTwo u v h q).2 ∈ ({((0 : ℝ),b),(1,b)} : Set (ℝ × B)) ↔ q.2 ∈ ({(u q.1,b),(v q.1,b)} : Set (ℝ × B)) := by
  have hn := (sub_pos.mpr (h q.1)).ne'
  change ((q.2.1 - u q.1) / (v q.1 - u q.1), q.2.2) ∈
      ({((0 : ℝ),b),(1,b)} : Set (ℝ × B)) ↔
    (q.2.1,q.2.2) ∈ ({(u q.1,b),(v q.1,b)} : Set (ℝ × B))
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨he,hb⟩ | ⟨he,hb⟩)
    · exact Or.inl ⟨by linarith [(div_eq_iff hn).1 he], hb⟩
    · exact Or.inr ⟨by linarith [(div_eq_iff hn).1 he], hb⟩
  · rintro (⟨he,hb⟩ | ⟨he,hb⟩)
    · exact Or.inl ⟨by rw [he, sub_self, zero_div], hb⟩
    · exact Or.inr ⟨by rw [he, div_self hn], hb⟩

private abbrev Disc := ball (-1 : ℂ) 1
private abbrev Outer := (closedBall (-1 : ℂ) 1)ᶜ
private abbrev UnitDirection := sphere (0 : ℂ) 1

/-- The positive real direction in the outside cylinder. -/
def unitDirectionOne : UnitDirection := ⟨1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private def insideBallChart : ℂ ≃ₜ Disc :=
  (Homeomorph.Set.univ ℂ).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (-1 : ℂ) 1)).symm.trans
      (((OpenPartialHomeomorph.univBall (-1 : ℂ) 1).toHomeomorphSourceTarget).trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (-1 : ℂ) one_pos))))

private def insidePlaneChart : (ℝ × ℝ) ≃ₜ Disc :=
  Complex.equivRealProdCLM.symm.toHomeomorph.trans insideBallChart

private def insideLine (r : ℝ) : ℝ := (1 - r) / √(1 - (1 - r) ^ 2)

private theorem insideLine_strictAnti {r s : ℝ} (hr : 0 < r) (hs : s < 1) (hrs : r < s) :
    insideLine s < insideLine r := by
  have hp : 0 < √(1 - (1 - r) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hq : 0 < √(1 - (1 - s) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hle : √(1 - (1 - r) ^ 2) ≤ √(1 - (1 - s) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have hsq := (sq_lt_sq₀ (by linarith : 0 ≤ 1 - s) (by linarith : 0 ≤ 1 - r)).2
      (show 1 - s < 1 - r by linarith)
    linarith
  unfold insideLine
  exact ((div_le_div_of_nonneg_left (by linarith : 0 ≤ 1 - s) hp hle)).trans_lt
    (div_lt_div_of_pos_right (by linarith) hp)

private theorem negative_mem_disc {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ((-r : ℝ) : ℂ) ∈ Disc := by
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

private theorem insidePlaneChart_symm_negative {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    insidePlaneChart.symm ⟨((-r : ℝ) : ℂ), negative_mem_disc hr h1⟩ = (insideLine r,0) := by
  change Complex.equivRealProdCLM ((OpenPartialHomeomorph.univBall (-1 : ℂ) 1).symm ((-r : ℝ) : ℂ)) = _
  rw [OpenPartialHomeomorph.univBall_symm_apply one_pos]
  have hd : dist (((-r : ℝ) : ℂ)) (-1) = 1 - r := by
    rw [dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    ring
  change Complex.equivRealProdCLM ((√(1 ^ 2 - dist (((-r : ℝ) : ℂ)) (-1) ^ 2))⁻¹ •
    (((-r : ℝ) : ℂ) - (-1))) = _
  rw [hd]
  simp only [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.real_smul, ← Complex.ofReal_mul]
  change ((√(1 ^ 2 - (1 - r) ^ 2))⁻¹ * (-r + 1), (0 : ℝ)) = _
  apply Prod.ext
  · simp [insideLine, div_eq_mul_inv, sub_eq_add_neg, add_comm, mul_comm]
  · rfl

private def outsidePoint (q : ℝ × UnitDirection) : ℂ :=
  (1 + Real.exp q.1) • (q.2 : ℂ) - 1

private theorem outsidePoint_norm (q : ℝ × UnitDirection) : ‖outsidePoint q + 1‖ = 1 + Real.exp q.1 := by
  rw [outsidePoint, sub_add_cancel, norm_smul, norm_eq_of_mem_sphere q.2,
    Real.norm_of_nonneg (by positivity), mul_one]

private theorem outsidePoint_embedding : IsEmbedding outsidePoint := by
  let scale : ℝ → ℝ := fun t ↦ 1 + Real.exp t
  have hscale : IsOpenEmbedding scale :=
    (Homeomorph.addLeft (1 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp
  have he : IsEmbedding (fun q : UnitDirection × ℝ ↦ scale q.2 • (q.1 : ℂ)) :=
    (hscale.smul_coe_sphere (fun t ↦ by change 0 < 1 + Real.exp t; positivity)).isEmbedding
  have h := (Homeomorph.subRight (1 : ℂ)).isEmbedding.comp
    (he.comp (Homeomorph.prodComm ℝ UnitDirection).isEmbedding)
  exact h

private theorem outsidePoint_range : range outsidePoint = Outer := by
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    simp only [Outer, mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le, outsidePoint_norm]
    linarith [Real.exp_pos q.1]
  · intro hw
    have h : 1 < ‖w + 1‖ := by simpa [Outer, mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hw
    have hh : 0 < ‖w + 1‖ := zero_lt_one.trans h
    let u : UnitDirection := ⟨‖w + 1‖⁻¹ • (w + 1), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne'])⟩
    refine ⟨(Real.log (‖w + 1‖ - 1),u), ?_⟩
    change (1 + Real.exp (Real.log (‖w + 1‖ - 1))) • (‖w + 1‖⁻¹ • (w + 1)) - 1 = w
    rw [Real.exp_log (sub_pos.mpr h), show 1 + (‖w + 1‖ - 1) = ‖w + 1‖ by ring,
      smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel_right]

private def outsideCylinderChart : (ℝ × UnitDirection) ≃ₜ Outer :=
  outsidePoint_embedding.toHomeomorph.trans (Homeomorph.setCongr outsidePoint_range)

private theorem positive_mem_outer {r : ℝ} (hr : 0 < r) : (r : ℂ) ∈ Outer := by
  rw [Outer, mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity), not_le]
  linarith

private theorem outsideCylinderChart_symm_positive {r : ℝ} (hr : 0 < r) :
    outsideCylinderChart.symm ⟨(r : ℂ), positive_mem_outer hr⟩ = (Real.log r,unitDirectionOne) := by
  apply outsideCylinderChart.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change (r : ℂ) = (1 + Real.exp (Real.log r)) • (1 : ℂ) - 1
  rw [Real.exp_log hr, Complex.real_smul, mul_one]
  push_cast
  ring

/-- One spatial side of the physical crossing overlap. -/
abbrev Side (D : Set ℂ) := {x : ChartLinkComplement // x ∈ crossingOverlap ∧ x.val.1 ∈ D}

private theorem mk_mem_chart (w : ℂ) (h : Height) (hw : w ∉ strandSlice h.val)
    (hside : ‖w + 1‖ ≠ 1) : (w,h.val) ∈ ChartLinkComplement := by
  rintro (⟨z,hz⟩ | ⟨z,hz⟩)
  · exact hw ⟨z,hz⟩
  · have he : (z : ℂ) - 1 = w := congrArg Prod.fst hz
    exact hside (by rw [← he, sub_add_cancel, Circle.norm_coe])

private theorem side_height {D : Set ℂ} (x : Side D) : x.val.val.2 ∈ Height := by
  have hh : |x.val.val.2| < 1 / 12 := x.property.1.1
  obtain ⟨ha,hb⟩ := abs_lt.mp hh
  exact ⟨by linarith,hb⟩

private def reorderSide {D : Set ℂ} (hD : ∀ w ∈ D, ‖w + 1‖ ≠ 1) :
    {q : Height × D // q.2.val ∉ strandSlice q.1.val} ≃ₜ Side D where
  toFun q :=
    ⟨⟨(q.val.2.val,q.val.1.val), mk_mem_chart _ _ q.property (hD _ q.val.2.property)⟩,
      ⟨⟨(show |q.val.1.val| < 1 / 12 from
          abs_lt.mpr ⟨by linarith [q.val.1.property.1],q.val.1.property.2⟩),
           hD _ q.val.2.property⟩, q.val.2.property⟩⟩
  invFun x :=
    ⟨(⟨x.val.val.2,side_height x⟩,⟨x.val.val.1,x.property.2⟩), fun hx ↦ x.val.property (Or.inl hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact (((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    let hx : Continuous (fun x : Side D ↦ x.val.val) := continuous_subtypeVal.comp continuous_subtypeVal
    exact (((continuous_snd.comp hx).subtype_mk _).prodMk
      ((continuous_fst.comp hx).subtype_mk _)).subtype_mk _

private def withHeight {B : Type} [TopologicalSpace B] (U : Set B) :
    Height × U ≃ₜ {q : Height × B // q.2 ∈ U} where
  toFun q := ⟨(q.1,q.2.val),q.2.property⟩
  invFun q := (q.val.1,⟨q.val.2,q.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)

private def sideChart {B : Type} [TopologicalSpace B] {D : Set ℂ}
    (chart : ℝ × B ≃ₜ D) (u v : C(Height,ℝ)) (h : ∀ a, u a < v a) (b : B)
    (hD : ∀ w ∈ D, ‖w + 1‖ ≠ 1)
    (hpuncture : ∀ (a : Height) (x : ℝ × B),
      (chart x).val ∈ strandSlice a.val ↔ x ∈ ({(u a,b),(v a,b)} : Set (ℝ × B))) :
    Height × ↥({((0 : ℝ),b),(1,b)} : Set (ℝ × B))ᶜ ≃ₜ Side D :=
  (withHeight _).trans (((normalizeTwo u v h).subtype
    (fun q ↦ (not_congr (normalizeTwo_mem_pair u v h b q)).symm)).symm.trans
    ((((Homeomorph.refl Height).prodCongr chart).subtype
      (fun q ↦ (not_congr (hpuncture q.1 q.2)).symm)).trans (reorderSide hD)))

private theorem chartPunctures {B : Type} [TopologicalSpace B] {D : Set ℂ}
    (e : ℝ × B ≃ₜ D) {h : Height} {a b : ℂ} {u v : ℝ × B}
    (hset : D ∩ strandSlice h.val = {a,b}) (hu : (e u).val = a) (hv : (e v).val = b)
    (x : ℝ × B) : (e x).val ∈ strandSlice h.val ↔ x ∈ ({u,v} : Set (ℝ × B)) := by
  constructor
  · intro hx
    have hh : (e x).val ∈ D ∩ strandSlice h.val := ⟨(e x).property,hx⟩
    rw [hset, mem_insert_iff, mem_singleton_iff] at hh
    rcases hh with ha | hb
    · exact Or.inl (e.injective (Subtype.ext (ha.trans hu.symm)))
    · exact Or.inr (e.injective (Subtype.ext (hb.trans hv.symm)))
  · intro hx
    have hh : (e x).val ∈ D ∩ strandSlice h.val := by
      rw [hset]
      rcases hx with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hv
    exact hh.2

private theorem insideLine_continuous (f : C(Height,ℝ)) (hf : ∀ a, 0 < f a ∧ f a < 1) :
    Continuous fun a ↦ insideLine (f a) := by
  have h (a : Height) : √(1 - (1 - f a) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [(hf a).1,(hf a).2])).ne'
  unfold insideLine
  fun_prop (disch := exact h _)

private def insideLeft : C(Height,ℝ) :=
  ⟨fun h ↦ insideLine (outer h), insideLine_continuous ⟨outer,continuous_outer⟩
    fun h ↦ ⟨(inner_outer_bounds h).1.trans (inner_outer_bounds h).2.1,(inner_outer_bounds h).2.2⟩⟩

private def insideRight : C(Height,ℝ) :=
  ⟨fun h ↦ insideLine (inner h), insideLine_continuous ⟨inner,continuous_inner⟩
    fun h ↦ ⟨(inner_outer_bounds h).1,(inner_outer_bounds h).2.1.trans (inner_outer_bounds h).2.2⟩⟩

private def outsideLeft : C(Height,ℝ) :=
  ⟨fun h ↦ Real.log (inner h), Real.continuousOn_log.comp_continuous continuous_inner
    fun h ↦ (inner_outer_bounds h).1.ne'⟩

private def outsideRight : C(Height,ℝ) :=
  ⟨fun h ↦ Real.log (outer h), Real.continuousOn_log.comp_continuous continuous_outer
    fun h ↦ ((inner_outer_bounds h).1.trans (inner_outer_bounds h).2.1).ne'⟩

/-- The normalized horizontal model for the inside crossing overlap. -/
abbrev InsideModel := ↥({((0 : ℝ),(0 : ℝ)),(1,0)} : Set (ℝ × ℝ))ᶜ

/-- The normalized horizontal model for the outside crossing overlap. -/
abbrev OutsideModel := ↥({((0 : ℝ),unitDirectionOne),(1,unitDirectionOne)} : Set (ℝ × UnitDirection))ᶜ

/-- The inside overlap component is the open height interval times a twice-punctured plane. -/
def insideProduct :
    Height × InsideModel ≃ₜ Side (ball (-1 : ℂ) 1) :=
  sideChart insidePlaneChart insideLeft insideRight
    (fun h ↦ insideLine_strictAnti (inner_outer_bounds h).1 (inner_outer_bounds h).2.2
      (inner_outer_bounds h).2.1) 0
    (fun w hw ↦ (show ‖w + 1‖ < 1 by simpa [mem_ball,dist_eq_norm,sub_neg_eq_add] using hw).ne)
    (fun h x ↦ by
      obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
      have ha := congrArg (fun z ↦ (insidePlaneChart z).val)
        (insidePlaneChart_symm_negative (hi.trans hio) ho)
      have hb := congrArg (fun z ↦ (insidePlaneChart z).val)
        (insidePlaneChart_symm_negative hi (hio.trans ho))
      rw [Homeomorph.apply_symm_apply] at ha hb
      exact chartPunctures insidePlaneChart (inside_punctures h) ha.symm hb.symm x)

/-- The outside overlap component is the open height interval times a twice-punctured cylinder. -/
def outsideProduct :
    Height × OutsideModel ≃ₜ Side ((closedBall (-1 : ℂ) 1)ᶜ) :=
  sideChart outsideCylinderChart outsideLeft outsideRight
    (fun h ↦ Real.log_lt_log (inner_outer_bounds h).1 (inner_outer_bounds h).2.1) unitDirectionOne
    (fun w hw ↦ (show 1 < ‖w + 1‖ by simpa [Outer,mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hw).ne')
    (fun h x ↦ by
      obtain ⟨hi,hio,_⟩ := inner_outer_bounds h
      have ha := congrArg (fun z ↦ (outsideCylinderChart z).val) (outsideCylinderChart_symm_positive hi)
      have hb := congrArg (fun z ↦ (outsideCylinderChart z).val)
        (outsideCylinderChart_symm_positive (hi.trans hio))
      rw [Homeomorph.apply_symm_apply] at ha hb
      exact chartPunctures outsideCylinderChart (outside_punctures h) ha.symm hb.symm x)

theorem insideProduct_height (q : Height × InsideModel) : (insideProduct q).val.val.2 = q.1.val := rfl

theorem outsideProduct_height (q : Height × OutsideModel) : (outsideProduct q).val.val.2 = q.1.val := rfl

/-- In the exterior product, a point at radial distance `1 + r` and direction `u` has the
normalized logarithmic radius and the same direction (X, lines 947–955). -/
theorem outsideProduct_symm_radial
    (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : ℂ) 1) (hx : x.val.val.1 = (1 + r) • (u : ℂ) - 1) :
    let h := (outsideProduct.symm x).1
    (outsideProduct.symm x).2.val =
      ((Real.log r - Real.log (inner h)) / (Real.log (outer h) - Real.log (inner h)), u) := by
  have he : outsideCylinderChart.symm ⟨x.val.val.1, x.property.2⟩ = (Real.log r, u) := by
    apply outsideCylinderChart.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change x.val.val.1 = (1 + Real.exp (Real.log r)) • (u : ℂ) - 1
    rw [Real.exp_log hr, hx]
  let h : Height := ⟨x.val.val.2, side_height x⟩
  change (((outsideCylinderChart.symm ⟨x.val.val.1, x.property.2⟩).1 - Real.log (inner h)) /
      (Real.log (outer h) - Real.log (inner h)),
      (outsideCylinderChart.symm ⟨x.val.val.1, x.property.2⟩).2) = _
  rw [he]
  rfl

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
