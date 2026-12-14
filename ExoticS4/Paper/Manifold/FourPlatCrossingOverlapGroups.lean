import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapProduct
import ExoticS4.Paper.Manifold.FourPlatCrossingPeripheralWinding
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup

/-!
# Free groups of the physical crossing overlap

The inner component reduces to the twice-punctured plane. Exponential
polar coordinates on the outer component give the plane with punctures
at zero, one, and exp one. Split it across the gap between zero and one.
The overlap is the convex vertical strip inside that gap.
-/

open TauCeti Set Topology FundamentalGroup Multiplicative Metric
open scoped Real Monoid.Coprod unitInterval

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

private def splitRightFree
    (a : Path (rightHalfChart ⟨splitPoint, splitPoint_right⟩) ThricePuncturedSphere.basePt) :
    FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩ ≃* FreeGroup (Fin 2) :=
  (FundamentalGroup.homeomorphMulEquiv rightHalfChart ⟨splitPoint,splitPoint_right⟩).trans
    ((fundamentalGroupMulEquivOfPath a).trans
      ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup)

private def splitGroupFree
    (l : FundamentalGroup leftHalf ⟨splitPoint, splitPoint_left⟩ ≃* Multiplicative ℤ)
    (r : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩ ≃* FreeGroup (Fin 2)) :
    FundamentalGroup ThreePointPlane splitPoint ≃* FreeGroup (Fin 3) := by
  let e : (FundamentalGroup leftHalf ⟨splitPoint,splitPoint_left⟩ ∗
      FundamentalGroup rightHalf ⟨splitPoint,splitPoint_right⟩) ≃*
        (Multiplicative ℤ ∗ FreeGroup (Fin 2)) :=
    MonoidHom.toMulEquiv (Monoid.Coprod.map l.toMonoidHom r.toMonoidHom)
      (Monoid.Coprod.map l.symm.toMonoidHom r.symm.toMonoidHom)
      (by ext <;> simp) (by ext <;> simp)
  exact splitGroup.trans (e.trans rankThreeCoprod)

private def outsidePlaneGroup (x : ThreePointPlane) :
    FundamentalGroup ThreePointPlane x ≃* FreeGroup (Fin 3) := by
  letI := threePointPlane_pathConnected
  let l := (FundamentalGroup.homeomorphMulEquiv leftHalfChart ⟨splitPoint,splitPoint_left⟩).trans
    (puncturedPlaneGroup _)
  let r := (FundamentalGroup.homeomorphMulEquiv rightHalfChart ⟨splitPoint,splitPoint_right⟩).trans
    (insidePlaneGroup _)
  exact (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x splitPoint)).trans
    (splitGroupFree l r)

private def removeHeight {B : Type} [TopologicalSpace B] (q : Height × B) :
    FundamentalGroup (Height × B) q ≃* FundamentalGroup B q.2 := by
  letI := (convex_Ioo (-1 / 12 : ℝ) (1 / 12)).contractibleSpace ⟨q.1.val,q.1.property⟩
  letI : Unique (FundamentalGroup Height q.1) := uniqueOfSubsingleton 1
  exact (FundamentalGroup.prodMulEquiv q.1 q.2).trans MulEquiv.uniqueProd

private theorem removeHeight_apply {B : Type} [TopologicalSpace B] (q : Height × B)
    (γ : FundamentalGroup (Height × B) q) :
    removeHeight q γ = FundamentalGroup.map ContinuousMap.snd q γ := rfl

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

/-- Forget height and express the outside overlap in the complex plane punctured at
`0, 1, exp 1` (X, lines 947–955). -/
private def outsidePlaneProjection :
    C(Side ((closedBall (-1 : ℂ) 1)ᶜ), ThreePointPlane) :=
  outsideModelChart.toContinuousMap.comp
    (ContinuousMap.snd.comp outsideProduct.symm.toContinuousMap)

/-- Complex coordinate on the normalized outside overlap (X, lines 947–955). -/
def outsidePlaneCoordinate : C(Side ((closedBall (-1 : ℂ) 1)ᶜ), ℂ) :=
  ⟨fun x ↦ (outsidePlaneProjection x).val,
    continuous_subtypeVal.comp outsidePlaneProjection.continuous⟩

/-- The normalized complex coordinate is the product of the exponentiated radial coordinate
and the original angular direction (X, lines 947–955). -/
theorem outsidePlaneCoordinate_apply (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) :
    outsidePlaneCoordinate x =
      Real.exp (outsideProduct.symm x).2.val.1 • ((outsideProduct.symm x).2.val.2 : ℂ) :=
  expCylinder_apply (outsideProduct.symm x).2.val

private abbrev puncturedLeftHalf : Set ℂ := {z : ℂ | z.re < 1} \ {0}

private def leftHalfForget : leftHalf ≃ₜ puncturedLeftHalf where
  toFun z := ⟨z.val.val, z.property, z.val.property.1⟩
  invFun z := by
    have hr : z.val.re < 1 := z.property.1
    refine ⟨⟨z.val, z.property.2, fun he ↦ hr.ne (congrArg Complex.re he), ?_⟩, hr⟩
    intro he
    rw [he, Complex.ofReal_re] at hr
    exact exp_one_gt_one.not_gt hr
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private def leftHalfWinding (x : leftHalf) :
    FundamentalGroup leftHalf x ≃* Multiplicative ℤ := by
  let V : Set ℂ := {z : ℂ | z.re < 1}
  have hs : StarConvex ℝ (0 : ℂ) V := (convex_halfSpace_re_lt 1).starConvex (by simp)
  have hr : sphere (0 : ℂ) (1 / 2) ⊆ V := by
    intro z hz
    change z.re < 1
    have hnorm := mem_sphere_zero_iff_norm.mp hz
    linarith [Complex.re_le_norm z]
  exact (FundamentalGroup.homeomorphMulEquiv leftHalfForget x).trans
    ((MulEquiv.ofBijective (FundamentalGroup.map ((0 : ℂ).directionFrom V) (leftHalfForget x))
      (hs.fundamentalGroup_map_directionFrom_bijective (by norm_num) hr _)).trans
        (Circle.fundamentalGroupMulEquiv _))

private theorem leftHalfWinding_circle {x : leftHalf} (q : Path x x) {R φ : ℝ}
    (hq : ∀ t : unitInterval, (q t).val.val = circleMap 0 R (φ + 2 * Real.pi * t)) :
    leftHalfWinding x (FundamentalGroup.fromPath (.mk q)) = ofAdd 1 := by
  let V : Set ℂ := {z : ℂ | z.re < 1}
  let l := q.map leftHalfForget.continuous
  simp only [leftHalfWinding, MulEquiv.trans_apply, FundamentalGroup.homeomorphMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl]
  change Circle.fundamentalGroupMulEquiv _ (FundamentalGroup.fromPath
    (.mk (l.map ((0 : ℂ).directionFrom V).continuous))) = _
  rw [Circle.fundamentalGroupMulEquiv_fromPath]
  exact congrArg ofAdd (Complex.degree_map_directionFrom_of_eq_circleMap l hq)

private theorem splitGroup_map_left (g : FundamentalGroup leftHalf ⟨splitPoint, splitPoint_left⟩) :
    splitGroup (FundamentalGroup.map (ContinuousMap.subtypeVal leftHalf) _ g) =
      Monoid.Coprod.inl g := by
  apply splitGroup.symm.injective
  erw [MulEquiv.symm_apply_apply]
  exact (vanKampenLift_apply_inl leftHalf rightHalf splitPoint
    splitPoint_left splitPoint_right).symm

private theorem splitGroupFree_map_left
    (l : FundamentalGroup leftHalf ⟨splitPoint, splitPoint_left⟩ ≃* Multiplicative ℤ)
    (r : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩ ≃* FreeGroup (Fin 2))
    (g : FundamentalGroup leftHalf ⟨splitPoint, splitPoint_left⟩) (hg : l g = ofAdd 1) :
    splitGroupFree l r (FundamentalGroup.map (ContinuousMap.subtypeVal leftHalf) _ g) =
      FreeGroup.of 0 := by
  let k := Monoid.Coprod.map l.toMonoidHom r.toMonoidHom
  change rankThreeCoprod (k (splitGroup (FundamentalGroup.map (ContinuousMap.subtypeVal leftHalf)
    _ g))) = _
  erw [splitGroup_map_left]
  have hk : k (Monoid.Coprod.inl g) = Monoid.Coprod.inl (l g) := by
    simp [k]
  rw [hk, hg]
  change (FreeGroup.of (0 : Fin 3)) ^ (1 : ℤ) = _
  simp


private def outsideLeftPath (x : leftHalf) (hi : 0 < x.val.val.im) :
    Path x ⟨splitPoint, splitPoint_left⟩ := by
  let w (t : I) : ℂ := ⟨(1 - t.val) * x.val.val.re + t.val / 2, (1 - t.val) * x.val.val.im⟩
  have h₀ : w 0 = x.val.val := Complex.ext (by simp [w]) (by simp [w])
  have h₁ : w 1 = splitPoint.val := Complex.ext (by simp [w, splitPoint]) (by simp [w, splitPoint])
  have hr (t : I) : (w t).re < 1 := by
    have h : x.val.val.re < 1 := x.property
    change (1 - t.val) * x.val.val.re + t.val / 2 < 1
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h.le), t.property.1]
  have hw (t : I) : w t ≠ 0 ∧ w t ≠ 1 ∧ w t ≠ (Real.exp 1 : ℝ) := by
    by_cases ht : t = 1
    · simpa only [ht, h₁] using splitPoint.property
    · have hlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ ht (Subtype.ext he))
      have him : 0 < (w t).im := mul_pos (sub_pos.mpr hlt) hi
      refine ⟨?_, ?_, ?_⟩ <;> intro he
      all_goals
        have h := congrArg Complex.im he
        simp only [Complex.zero_im, Complex.one_im, Complex.ofReal_im] at h
        linarith
  have hc : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : I ↦ ((1 - t.val) * x.val.val.re + t.val / 2,
        (1 - t.val) * x.val.val.im)) from by fun_prop)
  exact
    { toFun := fun t ↦ ⟨⟨w t, hw t⟩, hr t⟩
      continuous_toFun := (hc.subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext h₀)
      target' := Subtype.ext (Subtype.ext h₁) }

private def outsideRightPath :
    Path (rightHalfChart ⟨splitPoint, splitPoint_right⟩) ThricePuncturedSphere.basePt := by
  let a := rightHalfChart ⟨splitPoint, splitPoint_right⟩
  let b := ThricePuncturedSphere.basePt
  let w (t : I) : ℂ := ⟨(1 - t.val) * a.val.re + t.val * b.val.re, t.val * (1 - t.val)⟩
  have h₀ : w 0 = a.val := Complex.ext (by simp [w]) (by simp [w]; rfl)
  have h₁ : w 1 = b.val := Complex.ext (by simp [w])
    (by simp [w, b, ThricePuncturedSphere.coe_basePt])
  have hw (t : I) : w t ≠ 0 ∧ w t ≠ 1 := by
    by_cases ht₀ : t = 0
    · simpa only [ht₀, h₀] using a.property
    by_cases ht₁ : t = 1
    · simpa only [ht₁, h₁] using b.property
    have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he ↦ ht₀ (Subtype.ext he.symm))
    have hlt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ ht₁ (Subtype.ext he))
    have him : 0 < (w t).im := mul_pos hp (sub_pos.mpr hlt)
    exact ⟨fun he ↦ by simp [he] at him, fun he ↦ by simp [he] at him⟩
  exact
    { toFun := fun t ↦ ⟨w t, hw t⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (show Continuous (fun t : I ↦ ((1 - t.val) * a.val.re + t.val * b.val.re,
            t.val * (1 - t.val))) from by fun_prop)
      source' := Subtype.ext h₀
      target' := Subtype.ext h₁ }

private theorem rightPeripheral_class (i : Fin 2) :
    FundamentalGroup.fromPath (.mk (rightPeripheral i)) =
      ThricePuncturedSphere.peripheralBasis i := by
  fin_cases i <;> simp [rightPeripheral] <;> rfl

private def outsideRightPeripheralAtSplit (i : Fin 2) :
    Path (⟨splitPoint, splitPoint_right⟩ : rightHalf) ⟨splitPoint, splitPoint_right⟩ :=
  ((outsideRightPath.trans ((rightPeripheral i).trans outsideRightPath.symm)).map
    rightHalfChart.symm.continuous).cast (rightHalfChart.symm_apply_apply _).symm
      (rightHalfChart.symm_apply_apply _).symm

private theorem outsideRightFree_apply_peripheral (i : Fin 2) :
    splitRightFree outsideRightPath
      (FundamentalGroup.fromPath (.mk (outsideRightPeripheralAtSplit i))) = FreeGroup.of i := by
  have hp : (outsideRightPeripheralAtSplit i).map rightHalfChart.continuous =
      outsideRightPath.trans ((rightPeripheral i).trans outsideRightPath.symm) := by
    apply Path.ext
    funext t
    change rightHalfChart (rightHalfChart.symm
      ((outsideRightPath.trans ((rightPeripheral i).trans outsideRightPath.symm)) t)) = _
    exact rightHalfChart.apply_symm_apply _
  simp only [splitRightFree, MulEquiv.trans_apply, FundamentalGroup.homeomorphMulEquiv_apply,
    FundamentalGroup.mapOfEq_rfl]
  change ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup
    (fundamentalGroupMulEquivOfPath outsideRightPath (FundamentalGroup.fromPath
      (.mk ((outsideRightPeripheralAtSplit i).map rightHalfChart.continuous)))) = _
  rw [hp]
  have h := fundamentalGroupMulEquivOfPath_symm_apply outsideRightPath
    (FundamentalGroup.fromPath (.mk (rightPeripheral i)))
  rw [← show (fundamentalGroupMulEquivOfPath outsideRightPath).symm
      (FundamentalGroup.fromPath (.mk (rightPeripheral i))) =
      FundamentalGroup.fromPath (.mk (outsideRightPath.trans
        ((rightPeripheral i).trans outsideRightPath.symm))) from h]
  rw [MulEquiv.apply_symm_apply, rightPeripheral_class]
  exact ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup_peripheralBasis i


private def outsideCoords (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) :
    FundamentalGroup _ x ≃* FundamentalGroup _ (outsidePlaneProjection x) :=
  (FundamentalGroup.homeomorphMulEquiv outsideProduct.symm x).trans
    ((removeHeight _).trans (FundamentalGroup.homeomorphMulEquiv outsideModelChart _))

private theorem outsideCoords_apply {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)} (p : Path x x) :
    outsideCoords x (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.fromPath (.mk (p.map outsidePlaneProjection.continuous)) := by
  let x' := outsideProduct.symm x
  change FundamentalGroup.homeomorphMulEquiv outsideModelChart x'.2
    (removeHeight x' (FundamentalGroup.homeomorphMulEquiv outsideProduct.symm x
      (FundamentalGroup.fromPath (.mk p)))) = _
  erw [FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl,
    removeHeight_apply, FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_rfl]
  rfl

private def basedSplitGroup {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)}
    {hx : outsidePlaneProjection x ∈ leftHalf}
    (a : Path (⟨outsidePlaneProjection x, hx⟩ : leftHalf) ⟨splitPoint, splitPoint_left⟩)
    (r : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩ ≃* FreeGroup (Fin 2)) :
    FundamentalGroup _ x ≃* FreeGroup (Fin 3) :=
  let l := (fundamentalGroupMulEquivOfPath a).symm.trans (leftHalfWinding _)
  let c := fundamentalGroupMulEquivOfPath (a.map (ContinuousMap.subtypeVal leftHalf).continuous)
  (outsideCoords x).trans (c.trans (splitGroupFree l r))


private theorem splitGroup_map_right
    (g : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩) :
    splitGroup (FundamentalGroup.map (ContinuousMap.subtypeVal rightHalf) _ g) =
      Monoid.Coprod.inr g := by
  apply splitGroup.symm.injective
  erw [MulEquiv.symm_apply_apply]
  exact (vanKampenLift_apply_inr leftHalf rightHalf splitPoint
    splitPoint_left splitPoint_right).symm

private theorem splitGroupFree_map_right
    (l : FundamentalGroup leftHalf ⟨splitPoint, splitPoint_left⟩ ≃* Multiplicative ℤ)
    (r : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩ ≃* FreeGroup (Fin 2))
    (g : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩) (i : Fin 2)
    (hg : r g = FreeGroup.of i) :
    splitGroupFree l r (FundamentalGroup.map (ContinuousMap.subtypeVal rightHalf) _ g) =
      FreeGroup.of i.succ := by
  let k := Monoid.Coprod.map l.toMonoidHom r.toMonoidHom
  change rankThreeCoprod (k (splitGroup (FundamentalGroup.map (ContinuousMap.subtypeVal rightHalf)
    _ g))) = _
  erw [splitGroup_map_right]
  have hk : k (Monoid.Coprod.inr g) = Monoid.Coprod.inr (r g) := by simp [k]
  rw [hk, hg]
  change FreeGroup.map Fin.succ (FreeGroup.of i) = _
  simp

private def outsideSection (h : Height) :
    C(ThreePointPlane, Side ((closedBall (-1 : ℂ) 1)ᶜ)) :=
  outsideProduct.toContinuousMap.comp
    ⟨fun z ↦ (h, outsideModelChart.symm z),
      continuous_const.prodMk outsideModelChart.symm.continuous⟩

private theorem outsideSection_at (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) :
    outsideSection (outsideProduct.symm x).1 (outsidePlaneProjection x) = x := by
  change outsideProduct ((outsideProduct.symm x).1,
    outsideModelChart.symm (outsideModelChart (outsideProduct.symm x).2)) = x
  rw [Homeomorph.symm_apply_apply]
  exact outsideProduct.apply_symm_apply x

private theorem outsidePlaneProjection_section (h : Height) (z : ThreePointPlane) :
    outsidePlaneProjection (outsideSection h z) = z := by
  change outsideModelChart ((outsideProduct.symm
    (outsideProduct (h, outsideModelChart.symm z))).2) = z
  rw [Homeomorph.symm_apply_apply]
  exact outsideModelChart.apply_symm_apply z

private def outsideLeftBasing
    {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)}
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im) :
    Path (⟨outsidePlaneProjection x, hx⟩ : leftHalf) ⟨splitPoint, splitPoint_left⟩ :=
  outsideLeftPath _ hi

private def outsidePlanePeripheral {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)}
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im) (i : Fin 2) :
    Path (outsidePlaneProjection x) (outsidePlaneProjection x) :=
  let a := (outsideLeftBasing hx hi).map (ContinuousMap.subtypeVal leftHalf).continuous
  let m := (outsideRightPeripheralAtSplit i).map (ContinuousMap.subtypeVal rightHalf).continuous
  a.trans (m.trans a.symm)

/-- The positive peripheral loops of the right factor pulled back at the original height.
The common path to the split point is a straight segment above the real axis. The path from
the split point to the half-plane marking passes above the first puncture in the right
coordinates (X, lines 947–955 and 1034–1039). -/
def outsidePeripheralLoop (x : Side ((closedBall (-1 : ℂ) 1)ᶜ))
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im) (i : Fin 2) :
    Path x x :=
  ((outsidePlanePeripheral hx hi i).map (outsideSection (outsideProduct.symm x).1).continuous).cast
    (outsideSection_at x).symm (outsideSection_at x).symm

/-- The free basis obtained from left-half winding and the two positive right-factor peripheral
loops with the same basing (X, lines 947–955 and 1034–1039). -/
def outsidePeripheralGroup (x : Side ((closedBall (-1 : ℂ) 1)ᶜ))
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im) :
    FundamentalGroup _ x ≃* FreeGroup (Fin 3) :=
  basedSplitGroup (outsideLeftBasing hx hi) (splitRightFree outsideRightPath)

/-- The chosen positive peripheral loops map to the last two free generators
(X, lines 947–955 and 1034–1039). -/
theorem outsidePeripheralGroup_apply_peripheral (x : Side ((closedBall (-1 : ℂ) 1)ᶜ))
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im) (i : Fin 2) :
    outsidePeripheralGroup x hx hi
      (FundamentalGroup.fromPath (.mk (outsidePeripheralLoop x hx hi i))) =
      FreeGroup.of i.succ := by
  let a := outsideLeftBasing hx hi
  let c := fundamentalGroupMulEquivOfPath (a.map (ContinuousMap.subtypeVal leftHalf).continuous)
  let l := (fundamentalGroupMulEquivOfPath a).symm.trans (leftHalfWinding _)
  let g := FundamentalGroup.fromPath (.mk (outsideRightPeripheralAtSplit i))
  let m := FundamentalGroup.map (ContinuousMap.subtypeVal rightHalf) _ g
  let P := outsidePlanePeripheral hx hi i
  have hp : (outsidePeripheralLoop x hx hi i).map outsidePlaneProjection.continuous = P := by
    apply Path.ext
    funext t
    change outsidePlaneProjection (outsideSection (outsideProduct.symm x).1 (P t)) = P t
    exact outsidePlaneProjection_section _ _
  have hb : c.symm m = FundamentalGroup.fromPath (.mk P) := by
    dsimp only [c]
    erw [fundamentalGroupMulEquivOfPath_symm_apply]
    rfl
  change splitGroupFree l (splitRightFree outsideRightPath)
    (c (outsideCoords x (FundamentalGroup.fromPath (.mk (outsidePeripheralLoop x hx hi i))))) = _
  erw [outsideCoords_apply, hp, ← hb, MulEquiv.apply_symm_apply]
  exact splitGroupFree_map_right l _ g i (outsideRightFree_apply_peripheral i)


private theorem path_trans_im_nonneg {P : Set ℂ} {x y z : P}
    {a : Path x y} {b : Path y z}
    (ha : ∀ t, 0 ≤ (a t).val.im) (hb : ∀ t, 0 ≤ (b t).val.im) (t : I) :
    0 ≤ (a.trans b t).val.im := by
  rw [Path.trans_apply]
  split
  · exact ha _
  · exact hb _

private theorem whiskered_homotopic_trans {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) {m : Path y y} {n : Path z z}
    (h : m.Homotopic (q.trans (n.trans q.symm))) :
    (p.trans (m.trans p.symm)).Homotopic ((p.trans q).trans (n.trans (p.trans q).symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have he := Path.Homotopic.Quotient.eq.mpr h
  simp only [Path.Homotopic.Quotient.mk_trans] at he
  rw [he, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]

private theorem chart_symm_map_cast {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x y : X} (p : Path (e x) (e y)) :
    (((p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply y).symm).map e.continuous) = p := by
  apply Path.ext
  funext t
  exact e.apply_symm_apply (p t)

private theorem homotopic_of_homeomorph_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x y : X} (p q : Path x y)
    (h : (p.map e.continuous).Homotopic (q.map e.continuous)) : p.Homotopic q := by
  have H := (h.map e.symm.toContinuousMap).pathCast
    (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  have E (w : Path x y) :
      (((w.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm) = w :=
    Path.ext (funext fun t ↦ e.symm_apply_apply (w t))
  erw [E p, E q] at H
  exact H

/-- The complex coordinate in the right factor of the outside overlap, with the two
positive punctures at `0` and `1` (X, lines 947–955 and 1034–1039). -/
def outsideRightPlaneCoordinate (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) : ℂ :=
  ⟨Real.log (outsidePlaneCoordinate x).re, (outsidePlaneCoordinate x).im⟩

private theorem outsideLeftBasing_im_nonneg {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)}
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im) (t : I) :
    0 ≤ (outsideLeftBasing hx hi t).val.val.im := by
  change 0 ≤ (1 - t.val) * (outsidePlaneCoordinate x).im
  exact mul_nonneg (sub_nonneg.mpr t.property.2) hi.le

private theorem outsideRightPath_im_nonneg (t : I) : 0 ≤ (outsideRightPath t).val.im :=
  mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)

private theorem outsidePlaneProjection_map_peripheral
    (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) (hx : (outsidePlaneCoordinate x).re < 1)
    (hi : 0 < (outsidePlaneCoordinate x).im) (i : Fin 2) :
    (outsidePeripheralLoop x hx hi i).map outsidePlaneProjection.continuous =
      outsidePlanePeripheral hx hi i := by
  apply Path.ext
  funext t
  exact outsidePlaneProjection_section _ _

private theorem threePointPlane_mem_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (Real.exp 1 : ℝ)} := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  all_goals rw [he] at hz
  all_goals simp only [Complex.zero_im, Complex.one_im, Complex.ofReal_im, lt_self_iff_false] at hz

/-- Two points in one original exterior slice with nonnegative normalized imaginary coordinates
can be joined through that same closed upper region (X, lines 947–955 and 1034–1039). -/
theorem exists_outsidePath_im_nonneg
    {x y : Side ((closedBall (-1 : ℂ) 1)ᶜ)} (hh : x.val.val.2 = y.val.val.2)
    (hx : 0 ≤ (outsidePlaneCoordinate x).im) (hy : 0 ≤ (outsidePlaneCoordinate y).im) :
    ∃ a : Path x y, ∀ t, 0 ≤ (outsidePlaneCoordinate (a t)).im := by
  obtain ⟨b, hb⟩ := exists_path_im_nonneg
    (P := {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (Real.exp 1 : ℝ)})
    threePointPlane_mem_of_im_pos (x := outsidePlaneProjection x) (y := outsidePlaneProjection y)
    hx hy
  let h := (outsideProduct.symm x).1
  have he : h = (outsideProduct.symm y).1 := by
    apply Subtype.ext
    dsimp only [h]
    rw [← outsideProduct_height (outsideProduct.symm x),
      ← outsideProduct_height (outsideProduct.symm y),
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hh]
  have ey : outsideSection h (outsidePlaneProjection y) = y := by
    rw [he, outsideSection_at]
  let a := (b.map (outsideSection h).continuous).cast (outsideSection_at x).symm ey.symm
  refine ⟨a, fun t ↦ ?_⟩
  change 0 ≤ (outsidePlaneProjection (outsideSection h (b t))).val.im
  rw [outsidePlaneProjection_section]
  exact hb t


/-- Given a basepoint `x` with `(outsidePlaneCoordinate x).re < 1` and
`0 < (outsidePlaneCoordinate x).im`, an access path `p` from `x` to `y` with nonnegative
normalized imaginary coordinate, a loop `m` at `y` in the right half `re > 0` staying within
distance `1` of `rightPuncture i` in right-factor coordinates, and a loop `q` in
`ℂ \ {rightPuncture i}` with the same right-factor coordinates and winding number `1` about
`rightPuncture i`, `outsidePeripheralGroup x hx hi` maps `[p * m * p⁻¹]` to `FreeGroup.of i.succ`
(X, lines 947–955 and 1034–1039). -/
theorem outsidePeripheralGroup_apply_of_winding
    {x y : Side ((closedBall (-1 : ℂ) 1)ᶜ)} (hx : (outsidePlaneCoordinate x).re < 1)
    (hi : 0 < (outsidePlaneCoordinate x).im) (i : Fin 2)
    (p : Path x y) (m : Path y y)
    (hp : ∀ t, 0 ≤ (outsidePlaneCoordinate (p t)).im)
    (hr : ∀ t, 0 < (outsidePlaneCoordinate (m t)).re)
    (hm : ∀ t, dist (outsideRightPlaneCoordinate (m t)) (rightPuncture i) < 1)
    {z : ↥((univ : Set ℂ) \ {rightPuncture i})} (q : Path z z)
    (hq : ∀ t, (q t).val = outsideRightPlaneCoordinate (m t))
    (hw : Circle.degree (q.map ((rightPuncture i).directionFrom univ).continuous) = 1) :
    outsidePeripheralGroup x hx hi (FundamentalGroup.fromPath (.mk (p.trans (m.trans p.symm)))) =
      FreeGroup.of i.succ := by
  let Y : rightHalf := ⟨outsidePlaneProjection y, by
    change 0 < (outsidePlaneCoordinate y).re
    simpa only [m.source] using hr 0⟩
  let μ : Path Y Y := (m.map outsidePlaneProjection.continuous).codRestrict
    (x := Y) (y := Y) hr
  let μ' := μ.map rightHalfChart.continuous
  have hy : 0 ≤ (rightHalfChart Y).val.im := by
    change 0 ≤ (outsidePlaneCoordinate y).im
    simpa only [p.target] using hp 1
  obtain ⟨b, hb, hloop⟩ := exists_upper_path_trans_rightPeripheral i μ' hy hm q hq hw
  let a := outsideLeftBasing hx hi
  let a' := a.map (ContinuousMap.subtypeVal leftHalf).continuous
  let b' : Path (⟨splitPoint, splitPoint_right⟩ : rightHalf) Y :=
    ((outsideRightPath.trans b).map rightHalfChart.symm.continuous).cast
      (rightHalfChart.symm_apply_apply _).symm (rightHalfChart.symm_apply_apply _).symm
  let B := b'.map (ContinuousMap.subtypeVal rightHalf).continuous
  let α := a'.trans B
  have hB (t : I) : 0 ≤ (B t).val.im := by
    change 0 ≤ ((outsideRightPath.trans b) t).val.im
    exact path_trans_im_nonneg (P := {z : ℂ | z ≠ 0 ∧ z ≠ 1})
      (a := outsideRightPath) (b := b) outsideRightPath_im_nonneg hb _
  have hα : (p.map outsidePlaneProjection.continuous).Homotopic α :=
    homotopic_of_im_nonneg
      (P := {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (Real.exp 1 : ℝ)})
      threePointPlane_mem_of_im_pos _ α hp
      (path_trans_im_nonneg (P := {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (Real.exp 1 : ℝ)})
        (a := a') (b := B) (outsideLeftBasing_im_nonneg hx hi) hB)
  have hmem : (outsideRightPeripheralAtSplit i).Homotopic (b'.trans (μ.trans b'.symm)) := by
    apply homotopic_of_homeomorph_map rightHalfChart
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    have hb' : b'.map rightHalfChart.continuous = outsideRightPath.trans b :=
      chart_symm_map_cast rightHalfChart _
    have hstd : (outsideRightPeripheralAtSplit i).map rightHalfChart.continuous =
        outsideRightPath.trans ((rightPeripheral i).trans outsideRightPath.symm) :=
      chart_symm_map_cast rightHalfChart _
    rw [hb', hstd]
    exact whiskered_homotopic_trans outsideRightPath b hloop
  have hh := hmem.map (ContinuousMap.subtypeVal rightHalf)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hh
  have hstd : (outsidePlanePeripheral hx hi i).Homotopic
      (α.trans ((m.map outsidePlaneProjection.continuous).trans α.symm)) :=
    whiskered_homotopic_trans a' B hh
  have hphys : (p.trans (m.trans p.symm)).map outsidePlaneProjection.continuous =
      (p.map outsidePlaneProjection.continuous).trans
        ((m.map outsidePlaneProjection.continuous).trans
          (p.map outsidePlaneProjection.continuous).symm) := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  have he : FundamentalGroup.fromPath (.mk (p.trans (m.trans p.symm))) =
      FundamentalGroup.fromPath (.mk (outsidePeripheralLoop x hx hi i)) := by
    apply (outsideCoords x).injective
    rw [outsideCoords_apply, outsideCoords_apply, outsidePlaneProjection_map_peripheral, hphys]
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
      ((hα.hcomp ((Path.Homotopic.refl _).hcomp hα.symm₂)).trans hstd.symm))
  rw [he]
  exact outsidePeripheralGroup_apply_peripheral x hx hi i


private theorem basedSplitGroup_apply_circle {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)}
    (hx : outsidePlaneProjection x ∈ leftHalf)
    (a : Path (⟨outsidePlaneProjection x, hx⟩ : leftHalf) ⟨splitPoint, splitPoint_left⟩)
    (r : FundamentalGroup rightHalf ⟨splitPoint, splitPoint_right⟩ ≃* FreeGroup (Fin 2))
    (p : Path x x) {R φ : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hp : ∀ t : I, outsidePlaneCoordinate (p t) = circleMap 0 R (φ + 2 * Real.pi * t)) :
    basedSplitGroup a r (FundamentalGroup.fromPath (.mk p)) = FreeGroup.of 0 := by
  let q := p.map outsidePlaneProjection.continuous
  have hq (t : unitInterval) : (q t).val = circleMap 0 R (φ + 2 * Real.pi * t) := hp t
  have hm (t : unitInterval) : q t ∈ leftHalf := by
    change (q t).val.re < 1
    have hnorm : ‖(q t).val‖ = R := by
      rw [hq]
      rw [norm_circleMap_zero, abs_of_pos hR]
    exact (Complex.re_le_norm _).trans_lt (hnorm ▸ hR₁)
  let y : leftHalf := ⟨outsidePlaneProjection x, hx⟩
  let Q : Path y y :=
    { toFun := fun t ↦ ⟨q t, hm t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  let incl := ContinuousMap.subtypeVal leftHalf
  let l := (fundamentalGroupMulEquivOfPath a).symm.trans (leftHalfWinding y)
  let g := FundamentalGroup.fromPath (.mk Q)
  have hc : outsideCoords x (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.map incl y g := by
    rw [outsideCoords_apply]
    rfl
  have hl : l (fundamentalGroupMulEquivOfPath a g) = ofAdd 1 := by
    change leftHalfWinding y ((fundamentalGroupMulEquivOfPath a).symm
      (fundamentalGroupMulEquivOfPath a g)) = _
    rw [MulEquiv.symm_apply_apply]
    exact leftHalfWinding_circle Q hq
  change splitGroupFree l r (fundamentalGroupMulEquivOfPath (a.map incl.continuous)
    (outsideCoords x (FundamentalGroup.fromPath (.mk p)))) = _
  erw [hc]
  rw [← map_fundamentalGroupMulEquivOfPath incl a g]
  exact splitGroupFree_map_left l r _ hl


/-- Given a basepoint `x` with `(outsidePlaneCoordinate x).re < 1` and
`0 < (outsidePlaneCoordinate x).im`, and a loop `p` at `x` whose normalized coordinate traces
a positive circle of radius `0 < R < 1` about `0`, `outsidePeripheralGroup x hx hi` maps `[p]`
to `FreeGroup.of 0` (X, lines 947–955 and 1034–1039). -/
theorem outsidePeripheralGroup_apply_circle {x : Side ((closedBall (-1 : ℂ) 1)ᶜ)}
    (hx : (outsidePlaneCoordinate x).re < 1) (hi : 0 < (outsidePlaneCoordinate x).im)
    (p : Path x x) {R φ : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hp : ∀ t : I, outsidePlaneCoordinate (p t) = circleMap 0 R (φ + 2 * Real.pi * t)) :
    outsidePeripheralGroup x hx hi (FundamentalGroup.fromPath (.mk p)) = FreeGroup.of 0 :=
  basedSplitGroup_apply_circle hx (outsideLeftBasing hx hi) _ p hR hR₁ hp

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
