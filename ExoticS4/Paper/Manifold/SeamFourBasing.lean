import ExoticS4.Paper.Manifold.SeamBasing
import ExoticS4.Paper.Manifold.GlobalBarTransport

/-!
# The regular fiber of the stationary B seam

The small positive circle in the stationary B chart represents the marked
base loop `b=x₄` (X l.505–511, 588, 732–738). Once the cable transport gives
`[b,p²]=1`, the image of the actual reversed B collar in bar 45 is abelian
(X l.746–760, 793–802).
-/

set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private theorem in_baseB_of_left {w : ℂ} (h : w ∈ leftBaseB) : w ∈ baseB :=
  ⟨ne_of_lt h.1, h.2.imp id Or.inl⟩

private noncomputable def bUpperTail : Path wUL (meridianTop 0) :=
  Path.segment wUL (meridianTop 0)

private noncomputable def bLowerTail : Path wLL (meridianBottom 0) :=
  Path.segment wLL (meridianBottom 0)

private theorem bUpperTail_overlap (t : I) :
    (bUpperTail t).re < 1 / 2 ∧ 0 < (bUpperTail t).im := by
  change (Path.segment wUL (meridianTop 0) t).re < 1 / 2 ∧
    0 < (Path.segment wUL (meridianTop 0) t).im
  rw [segment_re, segment_im]
  norm_num [wUL, meridianTop]
  constructor <;> linarith [t.property.1, t.property.2]

private theorem bLowerTail_overlap (t : I) :
    (bLowerTail t).re < 1 / 2 ∧ (bLowerTail t).im < 0 := by
  change (Path.segment wLL (meridianBottom 0) t).re < 1 / 2 ∧
    (Path.segment wLL (meridianBottom 0) t).im < 0
  rw [segment_re, segment_im]
  norm_num [wLL, meridianBottom]
  constructor <;> linarith [t.property.1, t.property.2]

private theorem bSemicircleLeft_mem (t : I) : meridianLeft 0 t ∈ leftBaseB := by
  have hr := meridianLeft_re_le 0 t
  refine ⟨by linarith, ?_⟩
  by_cases h : (meridianLeft 0 t).im = 0
  · right
    have h' := re_eq_sub_of_left_radius (meridianLeft_radius 0 t) (meridianLeft_re_le 0 t) h
    norm_num [h']
  · exact .inl h

private theorem bSemicircleRight_mem (t : I) : meridianRight 0 t ∈ baseA := by
  by_cases h : (meridianRight 0 t).im = 0
  · right
    have h' := re_eq_add_of_right_radius (meridianRight_radius 0 t) (meridianRight_re_ge 0 t) h
    norm_num [h']
  · exact .inl h

private theorem bUpperTail_memA (t : I) : bUpperTail t ∈ baseA :=
  .inl (bUpperTail_overlap t).2.ne'

private theorem bLowerTail_memA (t : I) : bLowerTail t ∈ baseA :=
  .inl (bLowerTail_overlap t).2.ne

private theorem bUpperTail_memB (t : I) : bUpperTail t ∈ leftBaseB :=
  ⟨(bUpperTail_overlap t).1, .inl (bUpperTail_overlap t).2.ne'⟩

private theorem bLowerTail_memB (t : I) : bLowerTail t ∈ leftBaseB :=
  ⟨(bLowerTail_overlap t).1, .inl (bLowerTail_overlap t).2.ne⟩

private theorem bSegment_memB (t : I) : Path.segment wUL wLL t ∈ leftBaseB := by
  have hr : (Path.segment wUL wLL t).re = -1 / 4 := by
    rw [segment_re]
    norm_num [wUL, wLL]
  exact ⟨by rw [hr]; norm_num, .inr (by rw [hr]; norm_num)⟩

private theorem basB_fixed_homotopic {a b : ℂ} (u v : Path a b)
    (hu : ∀ t, u t ∈ leftBaseB) (hv : ∀ t, v t ∈ leftBaseB)
    (ha : a.re ≠ 1 / 2 ∧ a.im ≠ 0) (hb : b.re ≠ 1 / 2 ∧ b.im ≠ 0) :
    (basB fiberBase_notMem u (fun t ↦ in_baseB_of_left (hu t)) ha hb
      (pw_fiberBase (-1) a) (pw_fiberBase (-1) b)).Homotopic
    (basB fiberBase_notMem v (fun t ↦ in_baseB_of_left (hv t)) ha hb
      (pw_fiberBase (-1) a) (pw_fiberBase (-1) b)) :=
  (pathOn_homotopic_of_starConvex starConvex_leftBaseB
    (continuousOn_ptB.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw ↦ ⟨fiberBase_notMem, in_baseB_of_left hw⟩)) u v hu hv).pathCast
        (ptA_eq_ptB_of_fixed fiberBase_notMem ha (pw_fiberBase (-1) a))
        (ptA_eq_ptB_of_fixed fiberBase_notMem hb (pw_fiberBase (-1) b))

private noncomputable def bLeft : Path (ptA (fiberBase, meridianTop 0))
    (ptA (fiberBase, meridianBottom 0)) :=
  basB fiberBase_notMem (meridianLeft 0)
    (fun t ↦ in_baseB_of_left (bSemicircleLeft_mem t))
    (by norm_num [meridianTop]) (by norm_num [meridianBottom])
    (pw_fiberBase (-1) _) (pw_fiberBase (-1) _)

private noncomputable def bRight : Path (ptA (fiberBase, meridianBottom 0))
    (ptA (fiberBase, meridianTop 0)) :=
  basA fiberBase_notMem (meridianRight 0) bSemicircleRight_mem

private noncomputable def bTail : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, meridianTop 0)) :=
  basA fiberBase_notMem bUpperTail bUpperTail_memA

private noncomputable def bLower : Path (ptA (fiberBase, wLL))
    (ptA (fiberBase, meridianBottom 0)) :=
  basA fiberBase_notMem bLowerTail bLowerTail_memA

private theorem bTail_as_B :
    bTail = basB fiberBase_notMem bUpperTail
      (fun t ↦ in_baseB_of_left (bUpperTail_memB t))
      (by norm_num [wUL]) (by norm_num [meridianTop])
      (pw_fiberBase (-1) _) (pw_fiberBase (-1) _) :=
  basA_eq_basB fiberBase_notMem _ _ _ _ _ _ _
    (fun t ↦ ⟨(bUpperTail_overlap t).1.ne, (bUpperTail_overlap t).2.ne'⟩)
    (fun t ↦ pw_fiberBase (-1) (bUpperTail t))

private theorem bLower_as_B :
    bLower = basB fiberBase_notMem bLowerTail
      (fun t ↦ in_baseB_of_left (bLowerTail_memB t))
      (by norm_num [wLL]) (by norm_num [meridianBottom])
      (pw_fiberBase (-1) _) (pw_fiberBase (-1) _) :=
  basA_eq_basB fiberBase_notMem _ _ _ _ _ _ _
    (fun t ↦ ⟨(bLowerTail_overlap t).1.ne, (bLowerTail_overlap t).2.ne⟩)
    (fun t ↦ pw_fiberBase (-1) (bLowerTail t))

private noncomputable def bTriangleLeft : Path (ptA (fiberBase, wUL)) (ptA (fiberBase, wLL)) :=
  basB fiberBase_notMem (Path.segment wUL wLL)
    (fun t ↦ in_baseB_of_left (bSegment_memB t))
    (by norm_num [wUL]) (by norm_num [wLL])
    (pw_fiberBase (-1) _) (pw_fiberBase (-1) _)

private noncomputable def bTriangleRight : Path (ptA (fiberBase, wLL)) (ptA (fiberBase, wUL)) :=
  (basA fiberBase_notMem (Path.segment wLL wMid) segB₂_mem).trans
    (basA fiberBase_notMem (Path.segment wMid wUL) segB₃_mem)

private theorem bSquare_left :
    (bTail.trans bLeft).Homotopic (bTriangleLeft.trans bLower) := by
  rw [bTail_as_B, bLower_as_B, bLeft, bTriangleLeft, ← basB_trans, ← basB_trans]
  exact basB_fixed_homotopic _ _ (path_trans_mem _ _ bUpperTail_memB bSemicircleLeft_mem)
    (path_trans_mem _ _ bSegment_memB bLowerTail_memB) _ _

private theorem bSquare_right :
    (bLower.trans bRight).Homotopic (bTriangleRight.trans bTail) := by
  rw [bLower, bRight, bTriangleRight, bTail, ← basA_trans, ← basA_trans, ← basA_trans]
  exact basA_homotopic fiberBase_notMem _ _ _ _

private theorem bLoop_triangle : loopB.Homotopic (bTriangleLeft.trans bTriangleRight) :=
  Path.Homotopic.trans_assoc _ _ _

private theorem bCircle_basing :
    (bTail.trans (bLeft.trans bRight)).Homotopic (loopB.trans bTail) := by
  refine (Path.Homotopic.trans_assoc bTail bLeft bRight).symm.trans ?_
  refine (bSquare_left.hcomp (.refl bRight)).trans ?_
  refine (Path.Homotopic.trans_assoc bTriangleLeft bLower bRight).trans ?_
  refine ((Path.Homotopic.refl bTriangleLeft).hcomp bSquare_right).trans ?_
  refine (Path.Homotopic.trans_assoc bTriangleLeft bTriangleRight bTail).symm.trans ?_
  exact bLoop_triangle.symm.hcomp (.refl bTail)


open BarPantsCollar

private noncomputable abbrev BRadius := Ioo (0 : ℝ) (1 / 4)

private theorem fiberBase_seamFour : 2 < ‖fiberBase‖ :=
  (show (2 : ℝ) < |fiberBase.im| by norm_num [fiberBase]).trans_le (Complex.abs_im_le_norm _)

private noncomputable def bCircleCoord (p : Circle × BRadius) : ℂ × ℂ :=
  (fiberBase, (p.2.val : ℂ) * (p.1 : ℂ))

private theorem bCircleCoord_region (p : Circle × BRadius) : bCircleCoord p ∈ seamFourRegion :=
  ⟨fiberBase_seamFour,
    show 0 < ‖(bCircleCoord p).2 - 0‖ ∧ ‖(bCircleCoord p).2 - 0‖ < 1 / 4 from
      by
        simpa only [bCircleCoord, sub_zero, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.property.1] using
          (show 0 < p.2.val ∧ p.2.val < 1 / 4 from p.2.property)⟩

private noncomputable def bCircleMap : C(Circle × BRadius, OSpace) :=
  ⟨fun p ↦ seamFourChart.symm (bCircleCoord p),
    seamFourChart.continuousOn_symm.comp_continuous (by unfold bCircleCoord; fun_prop)
      (fun p ↦ (seamFourChart_target.symm ▸
        ⟨⟨fiberBase_notMem, (bCircleCoord_region p).1⟩, (bCircleCoord_region p).2⟩))⟩

private noncomputable def topDirection : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

private noncomputable def bReference : Circle × BRadius := (topDirection, ⟨1 / 8, by norm_num⟩)

private theorem bReference_eq :
    bCircleMap bReference = bundleInclusion (ptA (fiberBase, meridianTop 0)) :=
  (congrArg seamFourChart.symm
    (show bCircleCoord bReference = (fiberBase, meridianTop 0) from
      Prod.ext rfl (by norm_num [bCircleCoord, bReference, topDirection, meridianTop, mul_comm,
        div_eq_mul_inv]))).trans
    (stationaryRegionOSpaceChart_symm_ptA
      ⟨fiberBase_notMem, .inl (by norm_num [meridianTop])⟩
      ⟨fiberBase_seamFour, by norm_num [baseEndAnnulus, meridianTop, Complex.norm_div]⟩)

private theorem bReference_left (t : I) :
    seamFourChart.symm (fiberBase, meridianLeft 0 t) =
      bundleInclusion (ptB (fiberBase, meridianLeft 0 t)) :=
  stationaryRegionOSpaceChart_symm_ptB
    ⟨fiberBase_notMem, in_baseB_of_left (bSemicircleLeft_mem t)⟩
    ⟨fiberBase_seamFour,
      show 0 < ‖meridianLeft 0 t - 0‖ ∧ ‖meridianLeft 0 t - 0‖ < 1 / 4 from
        by rw [← Complex.ofReal_zero, meridianLeft_radius]; norm_num⟩

private theorem bReference_right (t : I) :
    seamFourChart.symm (fiberBase, meridianRight 0 t) =
      bundleInclusion (ptA (fiberBase, meridianRight 0 t)) :=
  stationaryRegionOSpaceChart_symm_ptA ⟨fiberBase_notMem, bSemicircleRight_mem t⟩
    ⟨fiberBase_seamFour,
      show 0 < ‖meridianRight 0 t - 0‖ ∧ ‖meridianRight 0 t - 0‖ < 1 / 4 from
        by rw [← Complex.ofReal_zero, meridianRight_radius]; norm_num⟩

private theorem bReference_baseCircle (t : I) :
    (bCircleCoord (circleFiberAt bReference t)).2 =
      ((meridianLeft 0).trans (meridianRight 0)) t := by
  rw [← meridianCircle_eq_trans]
  change ((1 / 8 : ℝ) : ℂ) * (↑(Circle.expLoop t * topDirection) : ℂ) = _
  rw [Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp]
  change ((1 / 8 : ℝ) : ℂ) * (Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I) * Complex.I) =
    (↑(0 : ℝ) : ℂ) + Complex.I / 8 * Complex.exp (↑(2 * Real.pi * (t : ℝ)) * Complex.I)
  push_cast
  ring

private theorem bReference_loop :
    (circleFiberAt bReference).map bCircleMap.continuous =
      ((bLeft.trans bRight).map bundleInclusion.continuous).cast bReference_eq bReference_eq :=
  Path.ext (funext fun t ↦ by
    change seamFourChart.symm (fiberBase, (bCircleCoord (circleFiberAt bReference t)).2) =
      bundleInclusion ((bLeft.trans bRight) t)
    rw [bReference_baseCircle]
    simp only [Path.trans_apply]
    split
    · exact bReference_left _
    · exact bReference_right _)

private noncomputable def bReferenceTail : Path oBase (bCircleMap bReference) :=
  (bTail.map bundleInclusion.continuous).cast rfl bReference_eq

private theorem bReference_basing :
    PathGroup.conjPath bReferenceTail (PathGroup.map bCircleMap bReference
      (pathClass (circleFiberAt bReference))) = pathClass oLoopB := by
  rw [PathGroup.map_pathClass, bReference_loop]
  apply conjPath_eq_of_homotopic
  let α : Path oBase (bundleInclusion (ptA (fiberBase, meridianTop 0))) :=
    bTail.map bundleInclusion.continuous
  let β := (bLeft.trans bRight).map bundleInclusion.continuous
  have h : ((oLoopB.trans α).cast rfl bReference_eq).Homotopic
      ((α.trans β).cast rfl bReference_eq) := by
    have h₀ := bCircle_basing.symm.map bundleInclusion
    have hLeft : (loopB.trans bTail).map bundleInclusion.continuous = oLoopB.trans α :=
      Path.map_trans loopB bTail bundleInclusion.continuous
    have hRight : (bTail.trans (bLeft.trans bRight)).map bundleInclusion.continuous =
        α.trans β :=
      Path.map_trans bTail (bLeft.trans bRight) bundleInclusion.continuous
    have h₁ : (oLoopB.trans α).Homotopic (α.trans β) :=
      hRight ▸ hLeft ▸ h₀
    exact h₁.pathCast rfl bReference_eq
  rw [Path.cast_trans oLoopB α rfl rfl bReference_eq,
    Path.cast_trans α β rfl bReference_eq bReference_eq, Path.cast_rfl_rfl] at h
  exact h

private noncomputable def bCollarPoint : Domain :=
  (topDirection,
    (⟨outerFiberInv fiberBase, outerFiberInv_mem fiberBase_notMem fiberBase_seamFour⟩, 0))

private noncomputable def bCollarRadius : BRadius :=
  ⟨baseSeamRadius bCollarPoint.2.1 0, baseSeamRadius_pos bCollarPoint.2.1.property 0,
    (baseSeamRadius_lt_bound bCollarPoint.2.1.property 0).trans
      (by nlinarith [pantsTaper_lt_one (bCollarPoint.2.1 : ℂ)])⟩

private theorem bCircleMap_eq_seamFourCollar (v : Circle) :
    bCircleMap (v, bCollarRadius) = seamFourMap (v, bCollarPoint.2) :=
  congrArg seamFourChart.symm (calc
    bCircleCoord (v, bCollarRadius) = seamFourCoord (v, bCollarPoint.2) :=
      Prod.ext (outerFiberMap_inv fiberBase_seamFour).symm rfl
    _ = seamFourParam (v, bCollarPoint.2) := (seamFourParam_apply _).symm)

private theorem bCollarPoint_eq :
    bCircleMap (topDirection, bCollarRadius) = seamFourMap bCollarPoint :=
  bCircleMap_eq_seamFourCollar topDirection

private noncomputable def bRadialPath : Path bReference (topDirection, bCollarRadius) :=
  letI : PathConnectedSpace BRadius :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / 4)).isPathConnected
        ⟨bReference.2.val, bReference.2.property⟩)
  (Path.refl topDirection).prod (PathConnectedSpace.joined bReference.2 bCollarRadius).somePath

private noncomputable def bCollarTail : Path (bCircleMap bReference) (seamFourMap bCollarPoint) :=
  (bRadialPath.map bCircleMap.continuous).cast rfl bCollarPoint_eq.symm

private theorem bCollar_transport :
    PathGroup.conjPath bCollarTail (PathGroup.map seamFourMap bCollarPoint
      (pathClass (circleFiberAt bCollarPoint))) =
        PathGroup.map bCircleMap bReference (pathClass (circleFiberAt bReference)) := by
  have h := congrArg (PathGroup.map bCircleMap bReference) (conjPath_circleFiberAt bRadialPath)
  rw [PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass] at h
  rw [PathGroup.map_pathClass, PathGroup.conjPath_pathClass, ← h]
  apply congrArg pathClass
  apply Path.ext
  funext t
  simp only [Path.trans_apply, Path.symm_apply, bCollarTail, Path.cast_coe,
    Path.map_coe, Function.comp_apply]
  split_ifs <;> try rfl
  exact (bCircleMap_eq_seamFourCollar _).symm

/-- There is an approach to every actual unreversed B collar point whose positive
regular fiber is the marked loop `b=x₄` in O (X l.505–511, 588, 732–738). -/
theorem seamFour_regularFiber_basing (p : Domain) :
    ∃ η : Path oBase (seamFourMap p),
      PathGroup.conjPath η (PathGroup.map seamFourMap p (pathClass (circleFiberAt p))) =
        pathClass oLoopB := by
  let γ := (PathConnectedSpace.joined bCollarPoint p).somePath
  refine ⟨bReferenceTail.trans (bCollarTail.trans (γ.map seamFourMap.continuous)), ?_⟩
  simp only [PathGroup.conjPath_trans]
  rw [← PathGroup.map_conjPath, conjPath_circleFiberAt, bCollar_transport]
  exact bReference_basing


/-- Once the cable gives `[b,p²]=1`, the elements of the core image that
commute with `b` commute pairwise (X l.793–802). If any such element lies
in the odd coset of `L`, then `p` commutes with `b`, so `q=p`.
This gives the B-seam commutation directly from its regular fiber. -/
theorem commute_in_core_of_commute_b {G : Type*} [Group G] {p q y b x₅ u v : G}
    (h : Pi1.BundleRel p q y b x₅) (hbp : Commute b (p ^ 2))
    (hu : u ∈ Pi1.imageP p q y b) (hv : v ∈ Pi1.imageP p q y b)
    (hub : Commute u b) (hvb : Commute v b) : Commute u v := by
  have hsq := h.sq_eq hbp
  by_cases hpb : Commute p b
  · have hqp : q = p := h.conj_b_p.symm.trans hpb.symm.mul_inv_cancel
    have hyp : y * p * y⁻¹ = p := by
      simpa only [hqp, mul_inv_cancel, mul_one, one_mul] using h.conj_y_p' hsq
    have hpy : Commute p y := (show Commute y p from mul_inv_eq_iff_eq_mul.mp hyp).symm
    simp only [Pi1.imageP, hqp, Set.insert_idem] at hu hv
    refine Pi1.commute_of_mem_closure ?_ hu hv
    intro s hs t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    all_goals first
      | exact Commute.refl _
      | exact hpb
      | exact hpb.symm
      | exact hpy
      | exact hpy.symm
      | exact h.comm_b_y
      | exact h.comm_b_y.symm
  · have hbl : b ∈ Pi1.subL p q y b := Subgroup.subset_closure (by simp)
    have hL {a : G} (ha : a ∈ Pi1.imageP p q y b) (hab : Commute a b) : a ∈ Pi1.subL p q y b := by
      refine (h.mem_subL_or hsq ha).resolve_right fun hap ↦ hpb ?_
      have hc := hab.inv_left.mul_left (h.comm_subL hsq hbp hap hbl)
      rw [← mul_assoc, inv_mul_cancel, one_mul] at hc
      simpa only [inv_inv] using hc.inv_left
    exact h.comm_subL hsq hbp (hL hu hub) (hL hv hvb)

/-- The geometric B seam has abelian image whenever cable transport has given
`[b,p²]=1` in the target. The based class of the B fiber is computed on the
actual collar (X l.746–760, 793–802). -/
theorem seamFour_abelianImage_of_cable {G : Type*} [Group G]
    (φ : PathGroup OSpace oBase →* G)
    (hbp : Commute (φ (pathClass oLoopB)) (φ (pathClass oLoopP) ^ 2)) (p : Domain) :
    ∃ η : Path oBase (seamFourMap p),
      ∀ u v : PathGroup Domain p,
      Commute (φ (PathGroup.conjPath η (PathGroup.map seamFourMap p u)))
        (φ (PathGroup.conjPath η (PathGroup.map seamFourMap p v))) := by
  obtain ⟨η, hη⟩ := seamFour_regularFiber_basing p
  let F := φ.comp ((PathGroup.conjPath η).toMonoidHom.comp (PathGroup.map seamFourMap p))
  have hf : F (pathClass (circleFiberAt p)) = φ (pathClass oLoopB) := congrArg φ hη
  have hc (u : PathGroup Domain p) : Commute (F u) (φ (pathClass oLoopB)) :=
    hf ▸ (circleFiberAt_commute p u).symm.map F
  have hm (u : PathGroup Domain p) :
      F u ∈ Pi1.imageP (φ (pathClass oLoopP)) (φ (pathClass oLoopQ))
        (φ (pathClass oLoopY)) (φ (pathClass oLoopB)) := by
    rw [ospace_imageP_map_eq_range]
    exact ⟨_, rfl⟩
  exact ⟨η, fun u v ↦ commute_in_core_of_commute_b (bundleRel_map φ ospace_bundleRel)
    hbp (hm u) (hm v) (hc u) (hc v)⟩


open BarAttachment

private theorem commute_change_basing {X G : Type*} [TopologicalSpace X] [Group G]
    {x y : X} (φ : PathGroup X x →* G) (α β : Path x y) {u v : PathGroup X y}
    (h : Commute (φ (PathGroup.conjPath α u)) (φ (PathGroup.conjPath α v))) :
    Commute (φ (PathGroup.conjPath β u)) (φ (PathGroup.conjPath β v)) := by
  let k := β.trans α.symm
  have hEq (g : PathGroup X y) :
      φ (PathGroup.conjPath β g) =
        φ (pathClass k) * φ (PathGroup.conjPath α g) * (φ (pathClass k))⁻¹ := by
    have h₀ : PathGroup.conjPath β g = PathGroup.conjPath k (PathGroup.conjPath α g) := by
      rw [show k = β.trans α.symm from rfl, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
        MulEquiv.symm_apply_apply]
    rw [h₀, PathGroup.conjPath_loop_apply, map_mul, map_mul, map_inv]
  rw [hEq u, hEq v]
  exact Pi1.commute_conj h _

private noncomputable def bReverseMap : C(Domain, Domain) :=
  ⟨barFortyFiveReverse, barFortyFiveReverseDiffeomorph.toHomeomorph.continuous⟩

private theorem bReverseMap_externalBase :
    bReverseMap (legParamBase 2) = legParamBase 2 := barFortyFiveReverse_legParamBase 2

/-- After cable transport yields `[b,p²]=1`, the reversed B collar of the
actual bar 45 attachment has abelian image with any basing (X l.746–760, 793–802). -/
theorem barFortyFive_B_image_abelian {G : Type*} [Group G]
    (H : KnotBarPiece) (a b : Fin 2 → ℤ) :
    let S := barFortyFiveSeamPair
    let f := coreMap S H a b
    let p := legParamBase 2
    let B := seamMap S H a b 0
    ∀ (φ : PathGroup (BarFortyFiveSpace H a b) (f oBase) →* G),
      let i := φ.comp (PathGroup.map f oBase)
      Commute (i (pathClass oLoopB)) (i (pathClass oLoopP) ^ 2) →
      ∀ (β : Path (f oBase) (B p)) (u v : PathGroup Domain p),
        Commute (φ (PathGroup.conjPath β (PathGroup.map B p u)))
          (φ (PathGroup.conjPath β (PathGroup.map B p v))) := by
  intro S f p B φ i hbp β u v
  obtain ⟨η, hComm⟩ := seamFour_abelianImage_of_cable i hbp p
  have hBase : f (seamFourMap p) = B p := barFortyFiveSeamFour_legParamBase H a b 2
  let α := (η.map f.continuous).cast rfl hBase.symm
  let R := PathGroup.mapOfEq bReverseMap bReverseMap_externalBase
  have hMap (g : PathGroup Domain p) :
      φ (PathGroup.conjPath α (PathGroup.map B p g)) =
        i (PathGroup.conjPath η (PathGroup.map seamFourMap p (R g))) := by
    obtain ⟨γ, rfl⟩ := pathClass_surjective p g
    change φ (PathGroup.conjPath α (PathGroup.map B p (pathClass γ))) =
      φ (PathGroup.map f oBase
        (PathGroup.conjPath η (PathGroup.map seamFourMap p (R (pathClass γ)))))
    simp only [R, PathGroup.map_pathClass, PathGroup.mapOfEq_pathClass,
      PathGroup.conjPath_pathClass]
    apply congrArg (fun γ' : Path (f oBase) (f oBase) ↦ φ (pathClass γ'))
    apply Path.ext
    funext t
    simp only [α, Path.trans_apply, Path.symm_apply, Path.cast_coe,
      Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl
  exact commute_change_basing φ α β (by rw [hMap u, hMap v]; exact hComm (R u) (R v))

end ExoticS4.KnotBar
