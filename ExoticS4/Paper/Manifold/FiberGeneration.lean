/-
Generation of the punctured fiber by the Artin meridians of X l.734–745.
-/
module

public import ExoticS4.Paper.Manifold.FiberMeridians

import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.CoverGeneration
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex

/-!
# The marked meridians generate the bundle fiber

Cover the punctured plane by three sets, each the upper half-plane together with a vertical strip
containing just one puncture, and remove that puncture. Their intersections are path connected.
Each piece is a punctured star-convex domain and contains the specified straight Artin tail and
small circle. The winding number of that circle is one, so van Kampen gives generation by the
three marked loops of X l.734–745.
-/

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar
noncomputable section

private def center (i : Fin 3) : ℝ := 2 * (i.val : ℝ) - 1

private def strip (i : Fin 3) : Set ℝ :=
  (if i = 0 then univ else Ioi (center i - 3 / 2)) ∩
    (if i = 2 then univ else Iio (center i + 3 / 2))

private theorem mem_strip (i : Fin 3) (x : ℝ) : x ∈ strip i ↔
    (i = 0 ∨ center i - 3 / 2 < x) ∧ (i = 2 ∨ x < center i + 3 / 2) := by
  by_cases h₀ : i = 0 <;> by_cases h₂ : i = 2 <;> simp [strip, h₀, h₂]

private def upper : Set ℂ := {z | 0 < z.im}

private def meridianRegion (i : Fin 3) : Set ℂ := upper ∪ Complex.re ⁻¹' strip i

private def meridianPiece (i : Fin 3) : Set ↥(puncturesᶜ : Set ℂ) :=
  Subtype.val ⁻¹' meridianRegion i

private theorem convex_strip (i : Fin 3) : Convex ℝ (strip i) := by
  apply Convex.inter
  · split <;> first | exact convex_univ | exact convex_Ioi _
  · split <;> first | exact convex_univ | exact convex_Iio _

private theorem isOpen_strip (i : Fin 3) : IsOpen (strip i) := by
  apply IsOpen.inter
  · split <;> first | exact isOpen_univ | exact isOpen_Ioi
  · split <;> first | exact isOpen_univ | exact isOpen_Iio

private theorem center_mem_strip (i : Fin 3) : center i ∈ strip i :=
  (mem_strip _ _).2 ⟨.inr (by linarith), .inr (by linarith)⟩

private theorem sphere_subset_meridianRegion (i : Fin 3) :
    Metric.sphere (center i : ℂ) (1 / 8) ⊆ meridianRegion i := by
  intro z hz
  have hnorm := Complex.abs_re_le_norm (z - (center i : ℂ))
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  rw [hz, Complex.sub_re, Complex.ofReal_re, abs_le] at hnorm
  exact .inr ((mem_strip i _).2 ⟨.inr (by linarith), .inr (by linarith)⟩)

private theorem convex_upper : Convex ℝ upper :=
  (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm

private theorem convex_vertical (i : Fin 3) : Convex ℝ (Complex.re ⁻¹' strip i) :=
  (convex_strip i).linear_preimage Complex.reLm

private theorem starConvex_meridianRegion (i : Fin 3) :
    StarConvex ℝ (center i : ℂ) (meridianRegion i) := by
  intro z hz a b ha hb hab
  have hcenter : (center i : ℂ) ∈ Complex.re ⁻¹' strip i := by
    simpa using center_mem_strip i
  rcases hz with hu | hs
  · rcases hb.eq_or_lt with rfl | hb
    · have ha' : a = 1 := by linarith
      subst a
      simpa only [zero_smul, one_smul, add_zero] using
        (show (center i : ℂ) ∈ meridianRegion i from .inr hcenter)
    · left
      change 0 < (a • (center i : ℂ) + b • z).im
      have him := (show 0 < z.im from hu)
      simpa [Complex.add_im, Complex.real_smul, Complex.mul_im] using mul_pos hb him
  · exact .inr (convex_vertical i hcenter hs ha hb hab)

private theorem isOpen_meridianRegion (i : Fin 3) : IsOpen (meridianRegion i) :=
  (isOpen_lt continuous_const Complex.continuous_im).union
    ((isOpen_strip i).preimage Complex.continuous_re)

private theorem meridianRegion_cover (z : ℂ) : ∃ i, z ∈ meridianRegion i := by
  rcases lt_or_ge z.re (1 / 2) with h | h
  · refine ⟨0, .inr ((mem_strip 0 _).2 ⟨.inl rfl, .inr ?_⟩)⟩
    norm_num [center]
    linarith
  · rcases lt_or_ge z.re (5 / 2) with h' | h'
    · refine ⟨1, .inr ((mem_strip 1 _).2 ⟨.inr ?_, .inr ?_⟩)⟩
      · norm_num [center]
        linarith
      · norm_num [center]
        linarith
    · refine ⟨2, .inr ((mem_strip 2 _).2 ⟨.inr ?_, .inl rfl⟩)⟩
      norm_num [center]
      linarith

private theorem center_mem_punctures (i : Fin 3) : (center i : ℂ) ∈ punctures := by
  fin_cases i <;> norm_num [center, punctures]

private theorem exists_center_of_mem_punctures {z : ℂ} (hz : z ∈ punctures) :
    ∃ i, (center i : ℂ) = z := by
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by norm_num [center]⟩
  · exact ⟨1, by norm_num [center]⟩
  · exact ⟨2, by norm_num [center]⟩

private theorem center_notMem_other_region {i j : Fin 3} (h : i ≠ j) :
    (center i : ℂ) ∉ meridianRegion j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    norm_num [meridianRegion, upper, mem_strip, center]

private theorem region_diff_subset_fiber (i : Fin 3) :
    meridianRegion i \ {(center i : ℂ)} ⊆ puncturesᶜ := by
  intro z hz hpuncture
  obtain ⟨j, rfl⟩ := exists_center_of_mem_punctures hpuncture
  rcases eq_or_ne j i with rfl | h
  · exact hz.2 rfl
  · exact center_notMem_other_region h hz.1

private def meridianPieceHomeomorph (i : Fin 3) :
    ↥(meridianPiece i) ≃ₜ ↥(meridianRegion i \ {(center i : ℂ)}) where
  toFun z := ⟨z.val.val, z.property, fun h ↦ z.val.property
    (h.symm ▸ center_mem_punctures i)⟩
  invFun z := ⟨⟨z.val, region_diff_subset_fiber i z.property⟩, z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem isPathConnected_meridianPiece (i : Fin 3) :
    IsPathConnected (meridianPiece i) := by
  have := (starConvex_meridianRegion i).pathConnectedSpace_diff_singleton
    (by norm_num [Complex.rank_real_complex]) (by norm_num) (sphere_subset_meridianRegion i)
  exact isPathConnected_iff_pathConnectedSpace.2 (meridianPieceHomeomorph i).symm.pathConnectedSpace

private theorem isPathConnected_upper_union_preimage {s : Set ℝ} (hs : Convex ℝ s) :
    IsPathConnected (upper ∪ Complex.re ⁻¹' s) := by
  have hupper : IsPathConnected upper := convex_upper.isPathConnected
    ⟨Complex.I, by simp [upper]⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simpa using hupper
  · let z : ℂ := (r : ℂ) + Complex.I
    have hzs : z ∈ Complex.re ⁻¹' s := by simpa [z] using hr
    have hzu : z ∈ upper := by simp [z, upper]
    exact hupper.union ((hs.linear_preimage Complex.reLm).isPathConnected ⟨z, hzs⟩) ⟨z, hzu, hzs⟩

private theorem isPathConnected_meridianPiece_inter (i j : Fin 3) :
    IsPathConnected (meridianPiece i ∩ meridianPiece j) := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using isPathConnected_meridianPiece i
  · have hsub : meridianRegion i ∩ meridianRegion j ⊆ puncturesᶜ := by
      intro z hz hpuncture
      obtain ⟨k, rfl⟩ := exists_center_of_mem_punctures hpuncture
      rcases eq_or_ne k i with rfl | hki
      · exact center_notMem_other_region hij hz.2
      · exact center_notMem_other_region hki hz.1
    have hpc : IsPathConnected (meridianRegion i ∩ meridianRegion j) := by
      change IsPathConnected ((upper ∪ Complex.re ⁻¹' strip i) ∩ (upper ∪ Complex.re ⁻¹' strip j))
      rw [← union_inter_distrib_left, ← preimage_inter]
      exact isPathConnected_upper_union_preimage ((convex_strip i).inter (convex_strip j))
    exact hpc.preimage_coe hsub

private theorem in_region_diff_of_im_pos (i : Fin 3) {z : ℂ} (hz : 0 < z.im) :
    z ∈ meridianRegion i \ {(center i : ℂ)} :=
  ⟨Or.inl hz, fun he ↦ by simp [mem_singleton_iff.mp he] at hz⟩

private def meridianRegionBase (i : Fin 3) : ↥(meridianRegion i \ {(center i : ℂ)}) :=
  ⟨fiberBase, in_region_diff_of_im_pos i (by norm_num [fiberBase])⟩

private def meridianRegionTop (i : Fin 3) : ↥(meridianRegion i \ {(center i : ℂ)}) :=
  ⟨meridianTop (center i), in_region_diff_of_im_pos i (by norm_num [meridianTop])⟩

private def localTail (i : Fin 3) : Path (meridianRegionBase i) (meridianRegionTop i) :=
  (meridianTail (center i)).codRestrict fun t ↦
    in_region_diff_of_im_pos i (meridianTail_im_pos _ t)

private theorem meridianCircle_mem_region_diff (i : Fin 3) (t : I) :
    meridianCircle (center i) t ∈ meridianRegion i \ {(center i : ℂ)} :=
  ⟨sphere_subset_meridianRegion i
      (by simpa [dist_eq_norm] using meridianCircle_radius (center i) t),
    fun h ↦ by simpa [mem_singleton_iff.mp h] using meridianCircle_radius (center i) t⟩

private def localCircle (i : Fin 3) : Path (meridianRegionTop i) (meridianRegionTop i) :=
  (meridianCircle (center i)).codRestrict (meridianCircle_mem_region_diff i)

private abbrev meridianDirection (i : Fin 3) := (center i : ℂ).directionFrom (meridianRegion i)

private theorem localCircle_degree (i : Fin 3) :
    Circle.degree ((localCircle i).map (meridianDirection i).continuous) = 1 := by
  refine Complex.degree_map_directionFrom_of_eq_circleMap (r := 1 / 8) (φ := Real.pi / 2)
    (localCircle i) ?_
  intro t
  erw [localCircle, Path.codRestrict_coe]
  simp only [meridianCircle, circleMap, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I]
  change (_ : ℂ) + Complex.I / 8 * _ = _
  ring

private def localMeridian (i : Fin 3) : Path (meridianRegionBase i) (meridianRegionBase i) :=
  basedLoop (localTail i) (localCircle i)

private theorem zpowers_localMeridian (i : Fin 3) :
    Subgroup.zpowers (FundamentalGroup.fromPath (.mk (localMeridian i))) = ⊤ := by
  apply Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one (d := meridianDirection i)
    ((starConvex_meridianRegion i).fundamentalGroup_map_directionFrom_bijective
      (by norm_num) (sphere_subset_meridianRegion i) (meridianRegionBase i)).injective
  simp only [localMeridian, basedLoop, Path.map_trans]
  rw [Circle.degree_eq_of_homotopic (Path.Homotopic.trans_assoc _ _ _)]
  simpa using (Circle.degree_symm_trans_trans ((localCircle i).map (meridianDirection i).continuous)
    ((localTail i).map (meridianDirection i).continuous).symm).trans (localCircle_degree i)

/-- The basepoint in the punctured fiber used by the Artin meridians of X l.734–745. -/
public abbrev puncturedFiberBase : ↥(puncturesᶜ : Set ℂ) := ⟨fiberBase, fiberBase_notMem⟩

/-- Restriction of the marked Artin path to the punctured fiber (X l.734–745). -/
public def fiberMeridian (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Path puncturedFiberBase puncturedFiberBase :=
  (artinMeridian c).codRestrict (artinMeridian_notMem hc)

@[simp] public theorem fiberMeridian_map (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    (fiberMeridian c hc).map continuous_subtypeVal = artinMeridian c :=
  Path.map_codRestrict (x := puncturedFiberBase) (y := puncturedFiberBase) _ _

private theorem center_cases (i : Fin 3) : center i = -1 ∨ center i = 1 ∨ center i = 3 := by
  fin_cases i <;> norm_num [center]

private def localInclusion (i : Fin 3) :
    C(↥(meridianRegion i \ {(center i : ℂ)}), ↥(puncturesᶜ : Set ℂ)) :=
  ContinuousMap.inclusion (region_diff_subset_fiber i)

private theorem localMeridian_maps_to_fiber (i : Fin 3) :
    (localMeridian i).map (localInclusion i).continuous =
      fiberMeridian (center i) (center_cases i) := by
  have h : (localMeridian i).map continuous_subtypeVal = artinMeridian (center i) := by
    have htail : (localTail i).map continuous_subtypeVal = meridianTail (center i) :=
      Path.map_codRestrict (x := meridianRegionBase i) (y := meridianRegionTop i) _ _
    have hcircle : (localCircle i).map continuous_subtypeVal = meridianCircle (center i) :=
      Path.map_codRestrict (x := meridianRegionTop i) (y := meridianRegionTop i) _ _
    simp only [localMeridian, artinMeridian, basedLoop, Path.map_trans, ← Path.map_symm,
      htail, hcircle]
    rfl
  refine Path.ext (funext fun t ↦ Subtype.ext ?_)
  erw [fiberMeridian, Path.codRestrict_coe]
  exact congrArg (fun γ : Path fiberBase fiberBase ↦ γ t) h

private theorem base_mem_meridianPiece (i : Fin 3) : puncturedFiberBase ∈ meridianPiece i :=
  (meridianRegionBase i).property.1

private abbrev fiberMeridianClass (i : Fin 3) :=
  FundamentalGroup.fromPath (.mk (fiberMeridian (center i) (center_cases i)))

private abbrev pieceGroupMap (i : Fin 3) :=
  FundamentalGroup.map (ContinuousMap.subtypeVal (meridianPiece i))
    ⟨puncturedFiberBase, base_mem_meridianPiece i⟩

private theorem pieceGroupMap_range (i : Fin 3) :
    (pieceGroupMap i).range = Subgroup.zpowers (fiberMeridianClass i) := by
  let e := meridianPieceHomeomorph i
  let x : meridianPiece i := ⟨puncturedFiberBase, base_mem_meridianPiece i⟩
  let g := FundamentalGroup.map (localInclusion i) (e.toContinuousMap x)
  have heq : ⇑(FundamentalGroup.homeomorphMulEquiv e x) =
      ⇑(FundamentalGroup.map e.toContinuousMap x) := funext fun γ ↦
    (FundamentalGroup.homeomorphMulEquiv_apply e x γ).trans
      (DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl e.toContinuousMap) γ)
  have he : (FundamentalGroup.map e.toContinuousMap x).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (heq ▸ (FundamentalGroup.homeomorphMulEquiv e x).surjective)
  have hcomp : pieceGroupMap i = g.comp (FundamentalGroup.map e.toContinuousMap x) :=
    FundamentalGroup.map_comp (localInclusion i) e.toContinuousMap x
  erw [hcomp, MonoidHom.range_comp, he, Subgroup.map_top]
  change (FundamentalGroup.map (localInclusion i) (meridianRegionBase i)).range = _
  rw [MonoidHom.range_eq_map, ← zpowers_localMeridian i, MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers <| (TauCeti.FundamentalGroup.map_fromPath _ _ _).trans <|
    congrArg (fun γ ↦ FundamentalGroup.fromPath (.mk γ)) (localMeridian_maps_to_fiber i)

/-- The three specified Artin meridians generate the fundamental group of the fiber
(X l.734–745). Their straight tails are kept in the common upper half-plane. -/
public theorem fiberMeridians_generate : Subgroup.closure
    {FundamentalGroup.fromPath (.mk (fiberMeridian (-1) (.inl rfl))),
      FundamentalGroup.fromPath (.mk (fiberMeridian 1 (.inr (.inl rfl)))),
      FundamentalGroup.fromPath (.mk (fiberMeridian 3 (.inr (.inr rfl))))} = ⊤ := by
  have hcover (z : ↥(puncturesᶜ : Set ℂ)) : ∃ i, meridianPiece i ∈ 𝓝 z := by
    obtain ⟨i, hi⟩ := meridianRegion_cover z.val
    exact ⟨i, ((isOpen_meridianRegion i).preimage continuous_subtypeVal).mem_nhds hi⟩
  have htop := TauCeti.FundamentalGroup.iSup_range_map_subtypeVal_eq_top (U := meridianPiece)
    (x := puncturedFiberBase) hcover base_mem_meridianPiece
    fun i j _ ↦ isPathConnected_meridianPiece_inter i j
  change (⨆ i, (pieceGroupMap i).range) =
    (⊤ : Subgroup (FundamentalGroup _ puncturedFiberBase)) at htop
  rw [← top_le_iff, ← htop]
  refine iSup_le fun i ↦ ?_
  rw [pieceGroupMap_range, Subgroup.zpowers_le]
  apply Subgroup.subset_closure
  fin_cases i <;> norm_num [fiberMeridianClass, center]

end

end ExoticS4.KnotBar
