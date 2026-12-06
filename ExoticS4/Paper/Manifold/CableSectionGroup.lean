import ExoticS4.Paper.Manifold.CableBoundaryCollars
import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# An open cover of the C cable section for van Kampen

The left part of the orbit disk contains the cone point and contracts radially to it.
The right part is a product over a convex disk segment punctured at the ordinary hole.
Their intersection is a product over the strip between the two real-part cuts.
This is the cover for the generation statement in X l.786–787.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Topology
open scoped ContinuousMap unitInterval

namespace ExoticS4.KnotBar.CableBar

private def orbitDisk : TopologicalSpace.Opens ℂ :=
  ⟨ball 1 (3 / 2), isOpen_ball⟩

private theorem sectionOrbit_mem_disk (p : Section) : sectionOrbit p.val ∈ orbitDisk := by
  change dist (sectionOrbit p.val) 1 < 3 / 2
  rw [dist_eq_norm]
  exact p.property.1

private def coneBase : TopologicalSpace.Opens ℂ :=
  orbitDisk ⊓ ⟨{z | z.re < 2}, isOpen_lt Complex.continuous_re continuous_const⟩

private def holeDisc : TopologicalSpace.Opens ℂ :=
  orbitDisk ⊓ ⟨{z | 1 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩

/-- The ordinary-puncture side of the orbit disk, with the hole removed. -/
def holeBase : TopologicalSpace.Opens ℂ :=
  holeDisc ⊓ ⟨{z | z ≠ 2}, isOpen_ne_fun continuous_id continuous_const⟩

private def middleBase : TopologicalSpace.Opens ℂ :=
  holeDisc ⊓ ⟨{z | z.re < 2}, isOpen_lt Complex.continuous_re continuous_const⟩

/-- The part of the C cable section containing the exceptional circle. -/
def coneSide : TopologicalSpace.Opens Section := cuffRegion coneBase

/-- The part of the C cable section about the ordinary hole. -/
def holeSide : TopologicalSpace.Opens Section := cuffRegion holeBase

private theorem convex_coneBase : Convex ℝ (coneBase : Set ℂ) :=
  (convex_ball _ _).inter (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear _)

private theorem convex_holeDisc : Convex ℝ (holeDisc : Set ℂ) :=
  (convex_ball _ _).inter (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _)

private theorem convex_middleBase : Convex ℝ (middleBase : Set ℂ) :=
  convex_holeDisc.inter (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear _)

private theorem zero_mem_coneBase : (0 : ℂ) ∈ coneBase := by
  change (0 : ℂ) ∈ ball 1 (3 / 2) ∧ (0 : ℂ).re < 2
  norm_num [mem_ball, dist_eq_norm]

private def contractCone (t : I) (p : coneSide) : coneSide := by
  let r := (t : ℝ)
  let q : ℂ × Circle := (r • p.val.val.1, p.val.val.2)
  have h : sectionOrbit q ∈ coneBase := by
    have hscale := (convex_coneBase.starConvex zero_mem_coneBase).smul_mem
      p.property (sq_nonneg r) (show r ^ 2 ≤ 1 by nlinarith [t.property.1, t.property.2])
    change sectionOrbit q ∈ (coneBase : Set ℂ)
    simpa only [q, sectionOrbit, Complex.real_smul, mul_pow, Complex.ofReal_pow,
      mul_assoc] using hscale
  refine ⟨⟨q, ?_⟩, h⟩
  refine ⟨?_, ?_⟩
  · have hball : sectionOrbit q ∈ ball (1 : ℂ) (3 / 2) := h.1
    simpa only [mem_ball, dist_eq_norm] using hball
  · intro he
    have hr := h.2
    rw [he] at hr
    norm_num at hr

private def coneAxisPoint (u : Circle) : coneSide :=
  ⟨⟨(0, u), by
    change ‖sectionOrbit (0, u) - 1‖ < 3 / 2 ∧ sectionOrbit (0, u) ≠ 2
    norm_num [sectionOrbit]⟩, by
    change sectionOrbit (0, u) ∈ coneBase
    simpa only [sectionOrbit, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
      using zero_mem_coneBase⟩

/-- Radial contraction onto the actual exceptional circle, including the
original angular coordinate on the axis (X l.786–787). -/
def coneSideEquiv : coneSide ≃ₕ Circle where
  toFun := ⟨fun p ↦ p.val.val.2,
    continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)⟩
  invFun := ⟨coneAxisPoint,
    ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun p ↦ contractCone p.1 p.2
    continuous_toFun := by
      have ht : Continuous (fun p : I × coneSide ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have hz : Continuous (fun p : I × coneSide ↦ p.2.val.val.1) :=
        continuous_fst.comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
      have hu : Continuous (fun p : I × coneSide ↦ p.2.val.val.2) :=
        continuous_snd.comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
      exact (((ht.smul hz).prodMk hu).subtype_mk _).subtype_mk _
    map_zero_left := by
      intro p
      apply Subtype.ext
      apply Subtype.ext
      change ((0 : ℝ) • p.val.val.1, p.val.val.2) = (0, p.val.val.2)
      rw [zero_smul]
    map_one_left := by
      intro p
      apply Subtype.ext
      apply Subtype.ext
      change ((1 : ℝ) • p.val.val.1, p.val.val.2) = p.val.val
      rw [one_smul] }⟩
  right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id Circle)

private def positiveRoot : C(holeBase, ℂ) :=
  ⟨fun z ↦ (Real.sqrt ‖z.val‖ : ℂ),
    Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp continuous_subtypeVal.norm)⟩

private theorem holeBase_ne_zero (z : holeBase) : z.val ≠ 0 := by
  have h : 1 < z.val.re := z.property.1.2
  intro he
  norm_num [he] at h

private def holeProduct : holeSide ≃ₜ holeBase × Circle :=
  cuffProduct holeBase_ne_zero positiveRoot
    (fun z ↦ by
      change ‖((Real.sqrt ‖z.val‖ : ℝ) : ℂ)‖ ^ 2 = ‖z.val‖
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (norm_nonneg _)])
    (fun z ↦ ⟨by
      have h : z.val ∈ ball (1 : ℂ) (3 / 2) := z.property.1.1
      simpa only [mem_ball, dist_eq_norm] using h, z.property.2⟩)

private theorem holeSphere_subset : sphere (2 : ℂ) (1 / 8) ⊆ holeDisc := by
  intro z hz
  have hr : ‖z - 2‖ = 1 / 8 := by simpa [mem_sphere, dist_eq_norm] using hz
  change z ∈ ball (1 : ℂ) (3 / 2) ∧ 1 < z.re
  constructor
  · rw [mem_ball, dist_eq_norm, show z - 1 = (z - 2) + 1 by ring]
    exact (norm_add_le _ _).trans_lt (by rw [hr, norm_one]; norm_num)
  · have h := Complex.abs_re_le_norm (z - 2)
    rw [hr, Complex.sub_re] at h
    norm_num at h
    linarith [(abs_le.mp h).1]

private theorem puncture_mem_holeDisc : (2 : ℂ) ∈ holeDisc := by
  change (2 : ℂ) ∈ ball 1 (3 / 2) ∧ 1 < (2 : ℂ).re
  norm_num [mem_ball, dist_eq_norm, show (2 : ℂ) - 1 = 1 by norm_num]

private theorem pathConnected_holeBase : PathConnectedSpace holeBase :=
  (convex_holeDisc.starConvex puncture_mem_holeDisc).pathConnectedSpace_diff_singleton
    (by norm_num [Complex.rank_real_complex]) (by norm_num) holeSphere_subset

private def middleProduct : ↥((coneSide : Set Section) ∩ holeSide) ≃ₜ middleBase × Circle :=
  let h : ↥((coneSide : Set Section) ∩ holeSide) ≃ₜ
      {p : holeSide // p.val ∈ coneSide} :=
    { toFun := fun p ↦ ⟨⟨p.val, p.property.2⟩, p.property.1⟩
      invFun := fun p ↦ ⟨p.val.val, p.property, p.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtypeVal.subtype_mk _ }
  let e := holeProduct.subtype
    (p := fun p : holeSide ↦ p.val ∈ coneSide)
    (q := fun p : holeBase × Circle ↦ p.1.val.re < 2) (by
      intro p
      change sectionOrbit p.val.val ∈ coneBase ↔ (sectionOrbit p.val.val).re < 2
      exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨sectionOrbit_mem_disk p.val, hm⟩⟩)
  let m : {p : holeBase × Circle // p.1.val.re < 2} ≃ₜ middleBase × Circle :=
    { toFun := fun p ↦ (⟨p.val.1.val, p.val.1.property.1, p.property⟩, p.val.2)
      invFun := fun p ↦ ⟨(⟨p.1.val, p.1.property.1, fun he ↦ by
        have hr := p.1.property.2
        change p.1.val.re < 2 at hr
        rw [he] at hr
        norm_num at hr⟩, p.2), p.1.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk _)
          |>.prodMk (continuous_snd.comp continuous_subtypeVal)
      continuous_invFun := (((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd).subtype_mk _ }
  h.trans (e.trans m)

private theorem middleBase_nonempty : (middleBase : Set ℂ).Nonempty := by
  refine ⟨(3 / 2 : ℂ), ?_⟩
  change ((3 / 2 : ℂ) ∈ ball 1 (3 / 2) ∧ 1 < (3 / 2 : ℂ).re) ∧ (3 / 2 : ℂ).re < 2
  norm_num [mem_ball, dist_eq_norm, show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num,
    norm_div, Complex.norm_ofNat]

/-- The two opened parts of the actual weighted cable generate its fundamental
group at a common marking (X l.786–787). -/
theorem cableCover_generate (p : Section) (hc : p ∈ coneSide) (hh : p ∈ holeSide) :
    (FundamentalGroup.map (ContinuousMap.subtypeVal (coneSide : Set Section)) ⟨p, hc⟩).range ⊔
      (FundamentalGroup.map (ContinuousMap.subtypeVal (holeSide : Set Section)) ⟨p, hh⟩).range =
        ⊤ := by
  let : PathConnectedSpace coneSide := coneSideEquiv.symm.pathConnectedSpace
  let : PathConnectedSpace holeBase := pathConnected_holeBase
  let : PathConnectedSpace holeSide := holeProduct.symm.pathConnectedSpace
  let : PathConnectedSpace middleBase :=
    isPathConnected_iff_pathConnectedSpace.mp
      (convex_middleBase.isPathConnected middleBase_nonempty)
  let : PathConnectedSpace ↥((coneSide : Set Section) ∩ holeSide) :=
    middleProduct.symm.pathConnectedSpace
  apply TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top _ _ _ _ hc hh
  · rw [coneSide.isOpen.interior_eq, holeSide.isOpen.interior_eq]
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : (sectionOrbit x.val).re < 2
    · exact Or.inl ⟨sectionOrbit_mem_disk x, hx⟩
    · exact Or.inr ⟨⟨sectionOrbit_mem_disk x, (show (1 : ℝ) < 2 by norm_num).trans_le
        (le_of_not_gt hx)⟩, x.property.2⟩
  · exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  · exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  · exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private abbrev fixedRight {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (b : B) : C(A, A × B) := ⟨fun a ↦ (a, b), continuous_id.prodMk continuous_const⟩

private abbrev fixedLeft {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) : C(B, A × B) := ⟨fun b ↦ (a, b), continuous_const.prodMk continuous_id⟩

private theorem range_product_le {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (f : C(A × B, X)) (a : A) (b : B) :
    (FundamentalGroup.map f (a, b)).range ≤
      (FundamentalGroup.map (f.comp (fixedRight b)) a).range ⊔
        (FundamentalGroup.map (f.comp (fixedLeft a)) b).range := by
  rintro _ ⟨g, rfl⟩
  let γ : Path (a, b) (a, b) := Quotient.out (FundamentalGroup.toPath g)
  let α := γ.map continuous_fst
  let β := γ.map continuous_snd
  have hprod : α.prod β = γ := Path.ext (funext fun _ ↦ Prod.eta _)
  have h : ((α.prod (Path.refl b)).trans ((Path.refl a).prod β)).Homotopic γ := by
    rw [Path.trans_prod_eq_prod_trans, ← hprod]
    obtain ⟨Hα⟩ := Path.Homotopic.trans_refl α
    obtain ⟨Hβ⟩ := Path.Homotopic.refl_trans β
    exact ⟨Path.Homotopic.prodHomotopy Hα Hβ⟩
  let gα : FundamentalGroup (A × B) (a, b) :=
    FundamentalGroup.map (fixedRight b) a (FundamentalGroup.fromPath (.mk α))
  let gβ : FundamentalGroup (A × B) (a, b) :=
    FundamentalGroup.map (fixedLeft a) b (FundamentalGroup.fromPath (.mk β))
  have he : FundamentalGroup.fromPath (.mk ((α.prod (Path.refl b)).trans
      ((Path.refl a).prod β))) = g := by
    rw [Path.Homotopic.Quotient.eq.mpr h]
    exact FundamentalGroup.fromPath_mk_out g
  have hmul : FundamentalGroup.fromPath (.mk ((α.prod (Path.refl b)).trans
      ((Path.refl a).prod β))) = gβ * gα := rfl
  rw [← he, hmul, map_mul]
  have hleft : (FundamentalGroup.map f (a, b)) gα ∈
      (FundamentalGroup.map (f.comp (fixedRight b)) a).range :=
    ⟨FundamentalGroup.fromPath (.mk α), by
      rw [FundamentalGroup.map_comp]
      rfl⟩
  have hright : (FundamentalGroup.map f (a, b)) gβ ∈
      (FundamentalGroup.map (f.comp (fixedLeft a)) b).range :=
    ⟨FundamentalGroup.fromPath (.mk β), by
      rw [FundamentalGroup.map_comp]
      rfl⟩
  exact mul_mem (Subgroup.mem_sup_right hright) (Subgroup.mem_sup_left hleft)

private abbrev includeCone : C(coneSide, Section) := ContinuousMap.subtypeVal _
private abbrev includeHole : C(holeSide, Section) := ContinuousMap.subtypeVal _

/-- The normalized C section over the ordinary-puncture side, with transverse phase. -/
abbrev holeInclusion : C(holeBase × Circle, Section) :=
  includeHole.comp holeProduct.symm.toContinuousMap

/-- A regular orbit lies on the puncture side when its real part is greater
than one (X l.786–787). -/
theorem mem_holeBase_of_bounds {z : ℂ} (h : ‖z - 1‖ < 3 / 2) (hr : 1 < z.re)
    (hn : z ≠ 2) : z ∈ holeBase :=
  ⟨⟨by change z ∈ ball (1 : ℂ) (3 / 2); rwa [mem_ball, dist_eq_norm], hr⟩, hn⟩

/-- In the puncture-side product the circle coordinate is the inverse of the
transverse phase, with positive radial normalization (X l.786–791). -/
theorem holeInclusion_transverse (p : holeBase × Circle) :
    (holeInclusion p).val.1 = (Real.sqrt ‖p.1.val‖ : ℂ) / (p.2 : ℂ) := rfl

/-- The puncture-side product preserves its orbit coordinate. -/
theorem holeInclusion_orbit (p : holeBase × Circle) :
    sectionOrbit (holeInclusion p).val = p.1.val :=
  congrArg (fun q : holeBase × Circle ↦ q.1.val) (holeProduct.apply_symm_apply p)

/-- A point over the overlapping strip belongs to the cone side. -/
theorem holeInclusion_mem_coneSide (a : holeBase) (ha : a.val.re < 2) (b : Circle) :
    holeInclusion (a, b) ∈ coneSide := by
  change sectionOrbit (holeInclusion (a, b)).val ∈ coneBase
  rw [holeInclusion_orbit]
  exact ⟨a.property.1.1, ha⟩

/-- In the C section the circle over the puncture-side basepoint is already in
the cone-side image. Thus the exceptional circle and the image of the ordinary
orbit meridian suffice to generate (X l.786–787). -/
theorem cableCover_cone_hole_generators (a : holeBase) (ha : a.val.re < 2) (b : Circle) :
    let p := holeInclusion (a, b)
    let i := FundamentalGroup.map includeCone ⟨p, holeInclusion_mem_coneSide a ha b⟩
    let j := FundamentalGroup.map (holeInclusion.comp (fixedRight b)) a
    i.range ⊔ j.range = ⊤ := by
  intro p i j
  have hh : p ∈ holeSide := (holeProduct.symm (a, b)).property
  have h := cableCover_generate p (holeInclusion_mem_coneSide a ha b) hh
  have hfull :
      (FundamentalGroup.map includeHole ⟨p, hh⟩).range =
        (FundamentalGroup.map holeInclusion (a, b)).range := by
    have he : (FundamentalGroup.map holeProduct.symm.toContinuousMap (a, b)).range = ⊤ := by
      apply MonoidHom.range_eq_top.mpr
      intro g
      let e := FundamentalGroup.homeomorphMulEquiv holeProduct.symm (a, b)
      obtain ⟨k, hk⟩ := e.surjective g
      have hmap := FundamentalGroup.homeomorphMulEquiv_apply holeProduct.symm (a, b) k
      rw [FundamentalGroup.mapOfEq_rfl] at hmap
      exact ⟨k, hmap.symm.trans hk⟩
    change (FundamentalGroup.map includeHole ⟨p, hh⟩).range =
      (FundamentalGroup.map (includeHole.comp holeProduct.symm.toContinuousMap) (a, b)).range
    rw [FundamentalGroup.map_comp, ← MonoidHom.map_range, he, Subgroup.map_top]
    rfl
  have hfiber :
      (FundamentalGroup.map (holeInclusion.comp (fixedLeft a)) b).range ≤ i.range := by
    let f : C(Circle, coneSide) :=
      ⟨fun u ↦ ⟨holeInclusion (a, u), holeInclusion_mem_coneSide a ha u⟩,
        (holeInclusion.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    change (FundamentalGroup.map (includeCone.comp f) b).range ≤ i.range
    rw [FundamentalGroup.map_comp]
    rintro _ ⟨g, rfl⟩
    exact ⟨FundamentalGroup.map f b g, rfl⟩
  have hj : (FundamentalGroup.map holeInclusion (a, b)).range ≤ i.range ⊔ j.range :=
    (range_product_le holeInclusion a b).trans (sup_le le_sup_right (hfiber.trans le_sup_left))
  apply top_unique
  have hle : i.range ⊔ (FundamentalGroup.map includeHole ⟨p, hh⟩).range ≤ i.range ⊔ j.range :=
    sup_le le_sup_left (hfull.symm ▸ hj)
  exact h ▸ hle

private abbrev punctureStar := convex_holeDisc.starConvex puncture_mem_holeDisc

private def cableSpherePoint : sphere (2 : ℂ) (1 / 8) :=
  ⟨15 / 8, by
    rw [mem_sphere, dist_eq_norm, show (15 / 8 : ℂ) - 2 = -(1 / 8) by norm_num]
    norm_num [norm_div, Complex.norm_ofNat]⟩

private abbrev cablePunctureMark : holeBase :=
  punctureStar.sphereHomotopyEquiv (by norm_num) holeSphere_subset cableSpherePoint

private theorem cablePunctureMark_re : cablePunctureMark.val.re < 2 := by
  change (15 / 8 : ℂ).re < 2
  norm_num

/-- A point of the actual C section over the leftmost point on the small
positive meridian circle about the ordinary puncture (X l.786–787). -/
abbrev cableGenerationBase : Section := holeInclusion (cablePunctureMark, 1)

private abbrev coneMark : coneSide :=
  ⟨cableGenerationBase, holeInclusion_mem_coneSide _ cablePunctureMark_re _⟩

private def coneDegrees : FundamentalGroup coneSide coneMark ≃* Multiplicative ℤ :=
  (coneSideEquiv.fundamentalGroupMulEquiv coneMark).trans (Circle.fundamentalGroupMulEquiv _)

private def holeDegrees : FundamentalGroup holeBase cablePunctureMark ≃* Multiplicative ℤ :=
  punctureStar.fundamentalGroupMulEquivInt (by norm_num) holeSphere_subset cableSpherePoint

private abbrev coneToCable := FundamentalGroup.map includeCone coneMark
private abbrev holeToCable :=
  FundamentalGroup.map (holeInclusion.comp (fixedRight (1 : Circle))) cablePunctureMark

/-- The generator coming from one positive turn of the exceptional circle.
The degree is read in the annular coordinate of the cone-side contraction. -/
def cableConeGenerator : FundamentalGroup Section cableGenerationBase :=
  coneToCable (coneDegrees.symm (Multiplicative.ofAdd 1))

/-- The generator coming from one positive meridian of the ordinary hole.
The product lift holds transverse phase fixed. -/
def cableHoleGenerator : FundamentalGroup Section cableGenerationBase :=
  holeToCable (holeDegrees.symm (Multiplicative.ofAdd 1))

private theorem range_eq_closure_degree_one {G H : Type*} [Group G] [Group H]
    (f : G →* H) (e : G ≃* Multiplicative ℤ) :
    f.range = Subgroup.closure {f (e.symm (Multiplicative.ofAdd 1))} := by
  have he := e.zpowers_eq_top_of_apply_eq_ofAdd_one
    (e.apply_symm_apply (Multiplicative.ofAdd 1))
  rw [MonoidHom.range_eq_map, ← he, MonoidHom.map_zpowers, Subgroup.zpowers_eq_closure]

/-- The normalized C cable seam is generated by the two positive loops from
the exceptional and ordinary ends (X l.786–787). -/
theorem cableSection_generate :
    Subgroup.closure {cableConeGenerator, cableHoleGenerator} = ⊤ := by
  have hs : ({cableConeGenerator, cableHoleGenerator} :
      Set (FundamentalGroup Section cableGenerationBase)) =
      {cableConeGenerator} ∪ {cableHoleGenerator} := by
    ext x
    rfl
  have hq : coneToCable.range = Subgroup.closure {cableConeGenerator} :=
    range_eq_closure_degree_one coneToCable coneDegrees
  have hy : holeToCable.range = Subgroup.closure {cableHoleGenerator} :=
    range_eq_closure_degree_one holeToCable holeDegrees
  rw [hs, Subgroup.closure_union, ← hq, ← hy]
  exact cableCover_cone_hole_generators cablePunctureMark cablePunctureMark_re 1

/-- A point with orbit real part below two lies in the cone-side chart. -/
theorem mem_coneSide_of_bounds {p : Section} (h : ‖sectionOrbit p.val - 1‖ < 3 / 2)
    (hr : (sectionOrbit p.val).re < 2) : p ∈ coneSide :=
  ⟨by change sectionOrbit p.val ∈ ball (1 : ℂ) (3 / 2); rwa [mem_ball, dist_eq_norm], hr⟩

/-- The annular projection on the cone side. Its degree measures the exceptional
turn (X l.786–787). -/
abbrev conePhase : C(coneSide, Circle) := coneSideEquiv.toFun

/-- The direction from the ordinary puncture used to read its winding. -/
abbrev holeDirection : C(holeBase, Circle) := (2 : ℂ).directionFrom holeDisc

/-- The ordinary winding is the phase around the puncture at two. -/
theorem holeDirection_coe (p : holeBase) :
    (holeDirection p : ℂ) = PantsShear.phase (p.val - 2) :=
  Complex.coe_directionFrom_apply 2 holeDisc p

/-- A positive exceptional turn and a positive ordinary meridian at any shared
marking of the two charts generate the section group (X l.786–787). -/
theorem cableSection_generate_at (a : holeBase) (ha : a.val.re < 2) (b : Circle)
    (γ : Path (⟨holeInclusion (a, b), holeInclusion_mem_coneSide a ha b⟩ : coneSide)
      ⟨holeInclusion (a, b), holeInclusion_mem_coneSide a ha b⟩)
    (δ : Path a a) (hγ : Circle.degree (γ.map conePhase.continuous) = 1)
    (hδ : Circle.degree (δ.map holeDirection.continuous) = 1) :
    Subgroup.closure {pathClass (γ.map includeCone.continuous),
      pathClass (δ.map (holeInclusion.comp (fixedRight b)).continuous)} = ⊤ := by
  let p := holeInclusion (a, b)
  let pCone : coneSide := ⟨p, holeInclusion_mem_coneSide a ha b⟩
  let i := FundamentalGroup.map includeCone pCone
  let j := FundamentalGroup.map (holeInclusion.comp (fixedRight b)) a
  let eq := (coneSideEquiv.fundamentalGroupMulEquiv pCone).trans
    (Circle.fundamentalGroupMulEquiv (conePhase pCone))
  let ey : FundamentalGroup holeBase a ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective (FundamentalGroup.map holeDirection a)
    (punctureStar.fundamentalGroup_map_directionFrom_bijective (by norm_num) holeSphere_subset
      a)).trans (Circle.fundamentalGroupMulEquiv (holeDirection a))
  have hq : eq (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd 1 := by
    dsimp only [eq, MulEquiv.trans_apply]
    rw [ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_apply]
    change Circle.fundamentalGroupMulEquiv (conePhase pCone)
      (FundamentalGroup.map conePhase pCone (FundamentalGroup.fromPath (.mk γ))) = _
    rw [TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath, hγ]
  have hy : ey (FundamentalGroup.fromPath (.mk δ)) = Multiplicative.ofAdd 1 := by
    change Circle.fundamentalGroupMulEquiv (holeDirection a)
      (FundamentalGroup.map holeDirection a (FundamentalGroup.fromPath (.mk δ))) = _
    rw [TauCeti.FundamentalGroup.map_fromPath, Circle.fundamentalGroupMulEquiv_fromPath, hδ]
  have hqRange := range_eq_closure_degree_one i eq
  have hyRange := range_eq_closure_degree_one j ey
  rw [← hq, MulEquiv.symm_apply_apply, TauCeti.FundamentalGroup.map_fromPath] at hqRange
  rw [← hy, MulEquiv.symm_apply_apply, TauCeti.FundamentalGroup.map_fromPath] at hyRange
  have hgen := cableCover_cone_hole_generators a ha b
  change i.range ⊔ j.range = ⊤ at hgen
  rw [hqRange, hyRange] at hgen
  let loopQ : Path p p := γ.map includeCone.continuous
  let loopY : Path p p := δ.map (holeInclusion.comp (fixedRight b)).continuous
  let gq : FundamentalGroup Section p := FundamentalGroup.fromPath (.mk loopQ)
  let gy : FundamentalGroup Section p := FundamentalGroup.fromPath (.mk loopY)
  change Subgroup.closure {gq} ⊔ Subgroup.closure {gy} = ⊤ at hgen
  rw [← Subgroup.closure_union] at hgen
  change Subgroup.closure {pathClass loopQ, pathClass loopY} = ⊤
  let e : PathGroup Section p ≃* FundamentalGroup Section p := pathGroupEquiv
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [Subgroup.map_top_of_surjective _ e.surjective, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
    e, pathGroupEquiv_pathClass]
  change Subgroup.closure {gq⁻¹, gy⁻¹} = ⊤
  rw [← Set.inv_singleton, ← Set.inv_insert, Subgroup.closure_inv]
  simpa only [Set.singleton_union] using hgen

end ExoticS4.KnotBar.CableBar
