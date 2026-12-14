import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapProduct
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup

/-!
# Free groups of the physical crossing overlap

The inner component reduces to the twice-punctured plane. Exponential
polar coordinates on the outer component give the plane with punctures
at zero, one, and exp one. Split it across the gap between zero and one.
The overlap is the convex vertical strip inside that gap.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative Metric
open scoped Real Monoid.Coprod

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private abbrev Direction := sphere (0 : ℂ) 1
private abbrev PuncturedPlane := {z : ℂ // z ≠ 0}
private abbrev ThreePointPlane := {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (Real.exp 1 : ℝ)}

private def insideModelChart : InsideModel ≃ₜ ThricePuncturedSphere :=
  Complex.equivRealProdCLM.symm.toHomeomorph.subtype fun q ↦ by
    change q ∈ ({((0 : ℝ),(0 : ℝ)),(1,0)} : Set (ℝ × ℝ))ᶜ ↔
      (Complex.equivRealProdCLM.symm q ≠ 0 ∧ Complex.equivRealProdCLM.symm q ≠ 1)
    have h₀ : Complex.equivRealProdCLM.symm q = 0 ↔ q = (0,0) :=
      (Complex.equivRealProdCLM.symm.injective.eq_iff' (by simp))
    have h₁ : Complex.equivRealProdCLM.symm q = 1 ↔ q = (1,0) :=
      (Complex.equivRealProdCLM.symm.injective.eq_iff' (by simp [Complex.equivRealProdCLM_symm_apply]))
    rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, ne_eq, ne_eq, h₀, h₁]

private def polarParameter : ℝ × Direction ≃ₜ Direction × ℝ :=
  (Homeomorph.prodComm ℝ Direction).trans
    ((Homeomorph.refl Direction).prodCongr (Homeomorph.addRight (1 : ℝ)))

private theorem expPolar_range : range (polar (V := ℂ)) = {z : ℂ | z ≠ 0} :=
  Set.ext fun _ ↦ ⟨fun ⟨q,hq⟩ ↦ hq ▸ polar_ne_zero q, mem_range_polar⟩

private def expCylinder : ℝ × Direction ≃ₜ PuncturedPlane :=
  polarParameter.trans ((isOpenEmbedding_polar (V := ℂ)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr expPolar_range))

private theorem expCylinder_apply (q : ℝ × Direction) :
    (expCylinder q : ℂ) = Real.exp q.1 • (q.2 : ℂ) := by
  change Real.exp (q.1 + 1 - 1) • (q.2 : ℂ) = _
  rw [add_sub_cancel_right]

private theorem expCylinder_zero_one : (expCylinder (0,unitDirectionOne) : ℂ) = 1 := by
  rw [expCylinder_apply, Real.exp_zero, one_smul]
  rfl

private theorem expCylinder_one_one : (expCylinder (1,unitDirectionOne) : ℂ) = (Real.exp 1 : ℝ) := by
  rw [expCylinder_apply]
  change Real.exp 1 • (1 : ℂ) = _
  simp [Complex.real_smul]

private def outsideModelChart : OutsideModel ≃ₜ ThreePointPlane :=
  (expCylinder.subtype (q := fun w : PuncturedPlane ↦ w.val ≠ 1 ∧ w.val ≠ (Real.exp 1 : ℝ)) (fun q ↦ by
    change q ∈ ({((0 : ℝ),unitDirectionOne),(1,unitDirectionOne)} : Set (ℝ × Direction))ᶜ ↔
      (expCylinder q : ℂ) ≠ 1 ∧ (expCylinder q : ℂ) ≠ (Real.exp 1 : ℝ)
    have h₀ : (expCylinder q : ℂ) = 1 ↔ q = (0,unitDirectionOne) := by
      rw [← expCylinder_zero_one, Subtype.coe_inj, expCylinder.injective.eq_iff]
    have h₁ : (expCylinder q : ℂ) = (Real.exp 1 : ℝ) ↔ q = (1,unitDirectionOne) := by
      rw [← expCylinder_one_one, Subtype.coe_inj, expCylinder.injective.eq_iff]
    rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, ne_eq, ne_eq, h₀, h₁])).trans
    { toFun := fun z ↦ ⟨z.val.val,z.val.property,z.property⟩
      invFun := fun z ↦ ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }

private abbrev leftHalf := {z : ThreePointPlane | (z : ℂ).re < 1}
private abbrev rightHalf := {z : ThreePointPlane | 0 < (z : ℂ).re}

private theorem exp_one_gt_one : (1 : ℝ) < Real.exp 1 := by
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)

private def splitPoint : ThreePointPlane :=
  ⟨(1 / 2 : ℝ),by
    simp only [ne_eq, Complex.ofReal_eq_zero, Complex.ofReal_eq_one, Complex.ofReal_inj]
    constructor
    · norm_num
    · exact ⟨by norm_num, (show (1 / 2 : ℝ) < Real.exp 1 by linarith [exp_one_gt_one]).ne⟩⟩

private theorem splitPoint_left : splitPoint ∈ leftHalf := by change (1 / 2 : ℝ) < 1; norm_num

private theorem splitPoint_right : splitPoint ∈ rightHalf := by change (0 : ℝ) < 1 / 2; norm_num

private def negLogHalf : Iio (1 : ℝ) ≃ₜ ℝ where
  toFun x := -Real.log (1 - x.val)
  invFun y := ⟨1 - Real.exp (-y),by change 1 - Real.exp (-y) < 1; linarith [Real.exp_pos (-y)]⟩
  left_inv x := by
    apply Subtype.ext
    change 1 - Real.exp (-(-Real.log (1 - x.val))) = x.val
    rw [neg_neg, Real.exp_log (sub_pos.mpr (show x.val < 1 from x.property))]
    ring
  right_inv y := by
    change -Real.log (1 - (1 - Real.exp (-y))) = y
    rw [sub_sub_cancel, Real.log_exp, neg_neg]
  continuous_toFun := by
    exact (Real.continuousOn_log.comp_continuous (continuous_const.sub continuous_subtypeVal)
      (fun x ↦ (sub_pos.mpr (show x.val < 1 from x.property)).ne')).neg
  continuous_invFun := (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).subtype_mk
    (fun y ↦ show 1 - Real.exp (-y) < 1 by linarith [Real.exp_pos (-y)])

private def logHalf : Ioi (0 : ℝ) ≃ₜ ℝ where
  toFun x := Real.log x.val
  invFun y := ⟨Real.exp y,Real.exp_pos y⟩
  left_inv x := Subtype.ext (Real.exp_log x.property)
  right_inv := Real.log_exp
  continuous_toFun := Real.continuousOn_log.comp_continuous continuous_subtypeVal (fun x ↦ x.property.ne')
  continuous_invFun := Real.continuous_exp.subtype_mk _

private theorem negLogHalf_eq_zero (x : Iio (1 : ℝ)) : negLogHalf x = 0 ↔ x.val = 0 := by
  have he : negLogHalf ⟨0,by norm_num⟩ = (0 : ℝ) := by change -Real.log (1 - 0) = 0; simp
  calc
    negLogHalf x = 0 ↔ negLogHalf x = negLogHalf ⟨0,by norm_num⟩ := by rw [he]
    _ ↔ x.val = 0 := negLogHalf.injective.eq_iff.trans Subtype.ext_iff

private theorem logHalf_eq_zero (x : Ioi (0 : ℝ)) : logHalf x = 0 ↔ x.val = 1 := by
  have he : logHalf ⟨1,by norm_num⟩ = (0 : ℝ) := Real.log_one
  calc
    logHalf x = 0 ↔ logHalf x = logHalf ⟨1,by norm_num⟩ := by rw [he]
    _ ↔ x.val = 1 := logHalf.injective.eq_iff.trans Subtype.ext_iff

private theorem logHalf_eq_one (x : Ioi (0 : ℝ)) : logHalf x = 1 ↔ x.val = Real.exp 1 := by
  have he : logHalf ⟨Real.exp 1, Real.exp_pos 1⟩ = (1 : ℝ) := Real.log_exp _
  calc
    logHalf x = 1 ↔ logHalf x = logHalf ⟨Real.exp 1, Real.exp_pos 1⟩ := by rw [he]
    _ ↔ x.val = Real.exp 1 := logHalf.injective.eq_iff.trans Subtype.ext_iff

private def leftHalfChart : leftHalf ≃ₜ PuncturedPlane where
  toFun z := ⟨⟨negLogHalf ⟨z.val.val.re,z.property⟩,z.val.val.im⟩,by
    intro he
    have hz : z.val.val.re = 0 := (negLogHalf_eq_zero _).mp (congrArg Complex.re he)
    have hi : z.val.val.im = 0 := congrArg Complex.im he
    exact z.val.property.1 (Complex.ext hz hi)⟩
  invFun w := ⟨⟨⟨(negLogHalf.symm w.val.re).val,w.val.im⟩,by
    have hx : (negLogHalf.symm w.val.re).val < 1 := (negLogHalf.symm w.val.re).property
    refine ⟨?_,?_,?_⟩
    · intro he
      have hh := (negLogHalf_eq_zero (negLogHalf.symm w.val.re)).2 (congrArg Complex.re he)
      rw [Homeomorph.apply_symm_apply] at hh
      have hi : w.val.im = 0 := congrArg Complex.im he
      exact w.property (Complex.ext hh hi)
    · intro he
      exact hx.ne (congrArg Complex.re he)
    · intro he
      have hr : (negLogHalf.symm w.val.re).val = Real.exp 1 := congrArg Complex.re he
      linarith [exp_one_gt_one]⟩, (negLogHalf.symm w.val.re).property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Complex.ext
    · exact congrArg Subtype.val (negLogHalf.symm_apply_apply ⟨z.val.val.re,z.property⟩)
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · exact negLogHalf.apply_symm_apply z.val.re
    · rfl
  continuous_toFun := by
    let hx : Continuous (fun z : leftHalf ↦ z.val.val) := continuous_subtypeVal.comp continuous_subtypeVal
    exact ((Complex.equivRealProdCLM.symm.continuous.comp
      ((negLogHalf.continuous.comp ((Complex.continuous_re.comp hx).subtype_mk _)).prodMk
        (Complex.continuous_im.comp hx)))).subtype_mk _
  continuous_invFun := by
    have hx := Complex.continuous_re.comp (continuous_subtypeVal : Continuous ((↑) : PuncturedPlane → ℂ))
    exact (((Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_subtypeVal.comp (negLogHalf.symm.continuous.comp hx)).prodMk
        (Complex.continuous_im.comp continuous_subtypeVal)))).subtype_mk _).subtype_mk _

private def rightHalfChart : rightHalf ≃ₜ ThricePuncturedSphere where
  toFun z := ⟨⟨logHalf ⟨z.val.val.re,z.property⟩,z.val.val.im⟩,by
    constructor
    · intro he
      have hz := (logHalf_eq_zero ⟨z.val.val.re,z.property⟩).mp (congrArg Complex.re he)
      have hi : z.val.val.im = 0 := congrArg Complex.im he
      exact z.val.property.2.1 (Complex.ext hz hi)
    · intro he
      have hz := (logHalf_eq_one ⟨z.val.val.re,z.property⟩).mp (congrArg Complex.re he)
      have hi : z.val.val.im = 0 := congrArg Complex.im he
      exact z.val.property.2.2 (Complex.ext hz hi)⟩
  invFun w := ⟨⟨⟨(logHalf.symm w.val.re).val,w.val.im⟩,by
    have hx : 0 < (logHalf.symm w.val.re).val := (logHalf.symm w.val.re).property
    refine ⟨?_,?_,?_⟩
    · intro he
      exact hx.ne' (congrArg Complex.re he)
    · intro he
      have hh := (logHalf_eq_zero (logHalf.symm w.val.re)).2 (congrArg Complex.re he)
      rw [Homeomorph.apply_symm_apply] at hh
      have hi : w.val.im = 0 := congrArg Complex.im he
      exact w.property.1 (Complex.ext hh hi)
    · intro he
      have hz := congrArg Complex.re he
      change (logHalf.symm w.val.re).val = Real.exp 1 at hz
      have hh := (logHalf_eq_one (logHalf.symm w.val.re)).2 hz
      rw [Homeomorph.apply_symm_apply] at hh
      have hi : w.val.im = 0 := congrArg Complex.im he
      exact w.property.2 (Complex.ext hh hi)⟩, (logHalf.symm w.val.re).property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Complex.ext
    · exact congrArg Subtype.val (logHalf.symm_apply_apply ⟨z.val.val.re,z.property⟩)
    · rfl
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · exact logHalf.apply_symm_apply z.val.re
    · rfl
  continuous_toFun := by
    let hx : Continuous (fun z : rightHalf ↦ z.val.val) := continuous_subtypeVal.comp continuous_subtypeVal
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((logHalf.continuous.comp ((Complex.continuous_re.comp hx).subtype_mk _)).prodMk
        (Complex.continuous_im.comp hx))).subtype_mk _
  continuous_invFun := by
    have hx := Complex.continuous_re.comp (continuous_subtypeVal : Continuous ((↑) : ThricePuncturedSphere → ℂ))
    exact ((Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_subtypeVal.comp (logHalf.symm.continuous.comp hx)).prodMk
        (Complex.continuous_im.comp continuous_subtypeVal))).subtype_mk _).subtype_mk _

private theorem leftHalf_open : IsOpen leftHalf :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtypeVal) continuous_const

private theorem rightHalf_open : IsOpen rightHalf :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtypeVal)

private theorem half_cover : leftHalf ∪ rightHalf = univ := by
  ext z
  change ((z : ℂ).re < 1 ∨ 0 < (z : ℂ).re) ↔ True
  constructor
  · intro _
    trivial
  · intro _
    by_cases h : (z : ℂ).re < 1
    · exact Or.inl h
    · right
      linarith

private theorem puncturedPlane_pathConnected : PathConnectedSpace PuncturedPlane := by
  let e := sphereCircleHomeomorph (0 : ℂ) one_pos
  let : PathConnectedSpace Direction := e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact expCylinder.surjective.pathConnectedSpace expCylinder.continuous

private theorem leftHalf_pathConnected : IsPathConnected leftHalf := by
  let := puncturedPlane_pathConnected
  let : PathConnectedSpace leftHalf := leftHalfChart.symm.surjective.pathConnectedSpace
    leftHalfChart.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private theorem rightHalf_pathConnected : IsPathConnected rightHalf := by
  let : PathConnectedSpace rightHalf := rightHalfChart.symm.surjective.pathConnectedSpace
    rightHalfChart.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private theorem threePointPlane_pathConnected : PathConnectedSpace ThreePointPlane := by
  rw [pathConnectedSpace_iff_univ, ← half_cover]
  exact leftHalf_pathConnected.union rightHalf_pathConnected ⟨splitPoint,splitPoint_left,splitPoint_right⟩

private theorem half_inter_simplyConnected : IsSimplyConnected (leftHalf ∩ rightHalf) := by
  have he : IsEmbedding ((↑) : ThreePointPlane → ℂ) := IsEmbedding.subtypeVal
  rw [← he.isSimplyConnected_image]
  have himage : ((↑) : ThreePointPlane → ℂ) '' (leftHalf ∩ rightHalf) = {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hl,hr⟩, rfl⟩
      exact ⟨hr,hl⟩
    · rintro ⟨ha,hb⟩
      have hz : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (Real.exp 1 : ℝ) := by
        refine ⟨?_,?_,?_⟩ <;> intro he
        · rw [he, Complex.zero_re] at ha
          linarith
        · rw [he, Complex.one_re] at hb
          linarith
        · rw [he, Complex.ofReal_re] at hb
          linarith [exp_one_gt_one]
      exact ⟨⟨z,hz⟩,⟨hb,ha⟩,rfl⟩
  rw [himage]
  have hconv : Convex ℝ {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  let := hconv.contractibleSpace ⟨(1 / 2 : ℝ),by norm_num⟩
  exact SimplyConnectedSpace.ofContractible _

private def insidePlaneGroup (x : ThricePuncturedSphere) :
    FundamentalGroup ThricePuncturedSphere x ≃* FreeGroup (Fin 2) :=
  (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x ThricePuncturedSphere.basePt)).trans
    ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup

private def puncturedPlaneGroup (x : PuncturedPlane) :
    FundamentalGroup PuncturedPlane x ≃* Multiplicative ℤ := by
  let e := expCylinder.symm.trans ((Homeomorph.refl ℝ).prodCongr (sphereCircleHomeomorph (0 : ℂ) one_pos))
  letI : Unique (FundamentalGroup ℝ (e x).1) := uniqueOfSubsingleton 1
  exact (FundamentalGroup.homeomorphMulEquiv e x).trans
    ((FundamentalGroup.prodMulEquiv (e x).1 (e x).2).trans
      (MulEquiv.uniqueProd.trans (Circle.fundamentalGroupMulEquiv (e x).2)))

private def rankThreeCoprod : (Multiplicative ℤ ∗ FreeGroup (Fin 2)) ≃* FreeGroup (Fin 3) := by
  let f : (Multiplicative ℤ ∗ FreeGroup (Fin 2)) →* FreeGroup (Fin 3) :=
    Monoid.Coprod.lift (zpowersHom _ (FreeGroup.of 0)) (FreeGroup.map Fin.succ)
  let g : FreeGroup (Fin 3) →* (Multiplicative ℤ ∗ FreeGroup (Fin 2)) :=
    FreeGroup.lift (Fin.cases (Monoid.Coprod.inl (ofAdd 1)) (Monoid.Coprod.inr ∘ FreeGroup.of))
  refine MonoidHom.toMulEquiv f g ?_ ?_
  · apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro n
      change g (f (Monoid.Coprod.inl n)) = Monoid.Coprod.inl n
      change g ((FreeGroup.of (0 : Fin 3)) ^ n.toAdd) = _
      rw [map_zpow, show g (FreeGroup.of 0) = Monoid.Coprod.inl (ofAdd 1) by simp [g],
        ← map_zpow]
      have hn : (ofAdd (1 : ℤ)) ^ n.toAdd = n := by
        apply toAdd.injective
        simp [toAdd_zpow]
      rw [hn]
    · apply FreeGroup.ext_hom
      intro n
      change g (f (Monoid.Coprod.inr (FreeGroup.of n))) = Monoid.Coprod.inr (FreeGroup.of n)
      simp [f,g]
  · apply FreeGroup.ext_hom
    intro i
    refine Fin.cases ?_ (fun n ↦ ?_) i
    · simp [f,g]
    · simp [f,g]

private def splitGroup :
    FundamentalGroup ThreePointPlane splitPoint ≃*
      FundamentalGroup leftHalf ⟨splitPoint,splitPoint_left⟩ ∗
        FundamentalGroup rightHalf ⟨splitPoint,splitPoint_right⟩ :=
  (vanKampenEquiv
    (by rw [leftHalf_open.interior_eq,rightHalf_open.interior_eq,half_cover])
    leftHalf_pathConnected rightHalf_pathConnected half_inter_simplyConnected splitPoint_left splitPoint_right).symm

private def outsidePlaneGroup (x : ThreePointPlane) :
    FundamentalGroup ThreePointPlane x ≃* FreeGroup (Fin 3) := by
  letI := threePointPlane_pathConnected
  let l := (FundamentalGroup.homeomorphMulEquiv leftHalfChart ⟨splitPoint,splitPoint_left⟩).trans
    (puncturedPlaneGroup _)
  let r := (FundamentalGroup.homeomorphMulEquiv rightHalfChart ⟨splitPoint,splitPoint_right⟩).trans
    (insidePlaneGroup _)
  let e : (FundamentalGroup leftHalf ⟨splitPoint,splitPoint_left⟩ ∗
      FundamentalGroup rightHalf ⟨splitPoint,splitPoint_right⟩) ≃*
        (Multiplicative ℤ ∗ FreeGroup (Fin 2)) :=
    MonoidHom.toMulEquiv (Monoid.Coprod.map l.toMonoidHom r.toMonoidHom)
      (Monoid.Coprod.map l.symm.toMonoidHom r.symm.toMonoidHom)
      (by ext <;> simp) (by ext <;> simp)
  exact (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x splitPoint)).trans
    (splitGroup.trans (e.trans rankThreeCoprod))

private def removeHeight {B : Type} [TopologicalSpace B] (q : Height × B) :
    FundamentalGroup (Height × B) q ≃* FundamentalGroup B q.2 := by
  letI := (convex_Ioo (-1 / 12 : ℝ) (1 / 12)).contractibleSpace ⟨q.1.val,q.1.property⟩
  letI : Unique (FundamentalGroup Height q.1) := uniqueOfSubsingleton 1
  exact (FundamentalGroup.prodMulEquiv q.1 q.2).trans MulEquiv.uniqueProd

private theorem crossingMark_radius_true : ‖(crossingMark true).val.1 + 1‖ = 11 / 12 := by
  change ‖(11 / 12 : ℝ) • Complex.I - 1 + 1‖ = _
  rw [sub_add_cancel, norm_smul, Complex.norm_I, mul_one]
  norm_num

private theorem crossingMark_radius_false : ‖(crossingMark false).val.1 + 1‖ = 13 / 12 := by
  change ‖(13 / 12 : ℝ) • Complex.I - 1 + 1‖ = _
  rw [sub_add_cancel, norm_smul, Complex.norm_I, mul_one]
  norm_num

/-- The actual inside marking of the two-object van Kampen square. -/
def insideMark : Side (ball (-1 : ℂ) 1) :=
  ⟨crossingMark true, by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change |(0 : ℝ)| < 1 / 12
      norm_num
    · change ‖(crossingMark true).val.1 + 1‖ ≠ 1
      rw [crossingMark_radius_true]
      norm_num
    · rw [mem_ball,dist_eq_norm,sub_neg_eq_add,crossingMark_radius_true]
      norm_num⟩

/-- The actual outside marking of the two-object van Kampen square. -/
def outsideMark : Side ((closedBall (-1 : ℂ) 1)ᶜ) :=
  ⟨crossingMark false, by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change |(0 : ℝ)| < 1 / 12
      norm_num
    · change ‖(crossingMark false).val.1 + 1‖ ≠ 1
      rw [crossingMark_radius_false]
      norm_num
    · rw [mem_compl_iff,mem_closedBall,dist_eq_norm,sub_neg_eq_add,crossingMark_radius_false]
      norm_num⟩

/-- At every physical basepoint, the inside crossing overlap has free group of rank two. -/
def insideGroup (x : Side (ball (-1 : ℂ) 1)) : FundamentalGroup _ x ≃* FreeGroup (Fin 2) :=
  (FundamentalGroup.homeomorphMulEquiv insideProduct.symm x).trans
    ((removeHeight _).trans ((FundamentalGroup.homeomorphMulEquiv insideModelChart _).trans (insidePlaneGroup _)))

/-- At every physical basepoint, the outside crossing overlap has free group of rank three. -/
def outsideGroup (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) :
    FundamentalGroup _ x ≃* FreeGroup (Fin 3) :=
  (FundamentalGroup.homeomorphMulEquiv outsideProduct.symm x).trans
    ((removeHeight _).trans ((FundamentalGroup.homeomorphMulEquiv outsideModelChart _).trans (outsidePlaneGroup _)))

/-- The interior component of the crossing overlap is path-connected (X l.947–955). -/
theorem inside_overlap_pathConnected : PathConnectedSpace (Side (ball (-1 : ℂ) 1)) := by
  let : ContractibleSpace Height :=
    (convex_Ioo (-1 / 12 : ℝ) (1 / 12)).contractibleSpace ⟨0, by norm_num⟩
  let : PathConnectedSpace InsideModel :=
    insideModelChart.symm.surjective.pathConnectedSpace insideModelChart.symm.continuous
  exact insideProduct.surjective.pathConnectedSpace insideProduct.continuous

/-- The exterior component of the crossing overlap is path-connected (X l.947–955). -/
theorem outside_overlap_pathConnected : PathConnectedSpace (Side ((closedBall (-1 : ℂ) 1)ᶜ)) := by
  let : ContractibleSpace Height :=
    (convex_Ioo (-1 / 12 : ℝ) (1 / 12)).contractibleSpace ⟨0, by norm_num⟩
  let := threePointPlane_pathConnected
  let : PathConnectedSpace OutsideModel :=
    outsideModelChart.symm.surjective.pathConnectedSpace outsideModelChart.symm.continuous
  exact outsideProduct.surjective.pathConnectedSpace outsideProduct.continuous

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
