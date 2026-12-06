/-
The global half-space atlas of a punctured filling carrier (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.InputDefining
public import ExoticS4.Lib.Movie.OrientationContinuity
public import TauCeti.Geometry.Manifold.Orientation.Pullback

/-! The finite input balls are removed from the actual regular continuation. -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- The radial direction has zero normal derivative and ball derivative two.
This is regularity on the surface, rather than ambient regularity (F l.590-598). -/
theorem input_radial_derivatives (F : Filling H W o c) (i : Fin F.n)
    (g : InputBallFunction (F.chart i)) (y : E4) (hy : y ∈ linkSupport (F.link i)) :
    ∃ v : TangentSpace (𝓡 4) (F.chart i y),
      mvfderiv (𝓡 4) F.surface.f (F.chart i y) v = 0 ∧
      mvfderiv (𝓡 4) g.function (F.chart i y) v = 2 := by
  obtain ⟨U, hU, hBU, -, hlocal⟩ := F.isBallChart i
  have hβ := (hlocal y (hBU (sphere_subset_closedBall hy.2))).1
  have hc := (subset_of_mem_nhdsSet (F.collar i)) hy.2
  have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy.2
  have hyS := (hc.2 hn.ge).mpr hy.1
  have hnormal := (F.isFramedSurface.contMDiffAt hyS).mdifferentiableAt (by simp)
  have hsf : (F.surface.f ∘ F.chart i) =ᶠ[𝓝 y] (F.link i).f :=
    ((F.collar i).filter_mono (nhds_le_nhdsSet hy.2)).mono fun _ h => h.1
  let r := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm y
  refine ⟨mfderiv (𝓡 4) (𝓡 4) (F.chart i) y r, ?_, ?_⟩
  · rw [← mvfderiv_comp_apply y hnormal (hβ.mdifferentiableAt (by simp)) r, hsf.mvfderiv_eq]
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, r,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      framedLink_fderiv_radial (F.link i) hy.1
  · rw [← mvfderiv_comp_apply y (g.function.contMDiff.mdifferentiableAt (by simp))
      (hβ.mdifferentiableAt (by simp)) r]
    change mvfderiv (𝓡 4) (fun z => g.function (F.chart i z)) y r = 2
    rw [(g.radial y (sphere_subset_closedBall hy.2)).mvfderiv_eq]
    change mvfderiv (𝓡 4) (fun z : E4 => ‖z‖ ^ 2 - 1) y r = 2
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, r,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderiv_sub_const, (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv,
      smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hn]
    norm_num

namespace RegularContinuation

variable {S : SurfaceData W} {hole : Set W} (C : RegularContinuation S hole)

/-- A tangent direction with nonzero scalar derivative proves regularity on the
actual continued sheet. The tangent-kernel equation supplies its lift. -/
theorem regular_restrict_of_tangent (g : C^∞⟮𝓡 4, W; 𝓘(ℝ), ℝ⟯)
    (x : C.sheet.carrier) (v : TangentSpace (𝓡 4) (x : W))
    (hv : mvfderiv (𝓡 4) S.f (x : W) v = 0)
    (hg : mvfderiv (𝓡 4) g (x : W) v ≠ 0) : letI := C.chartedSpace
      IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (fun y : C.sheet.carrier => g y) x := by
  let := C.chartedSpace
  have := C.isManifold
  have hv' : v ∈ (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).ker := by
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (S.f (x : W))).injective
      (hv.trans (map_zero _).symm)
  have hrange := C.range_mfderiv x
  obtain ⟨w, hw⟩ := (show v ∈
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : C.sheet.carrier → W) x).range from
    hrange.symm ▸ hv')
  change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : C.sheet.carrier → W) x w = v at hw
  refine isRegularPoint_iff_mvfderiv_ne_zero.mpr fun hzero => hg ?_
  change mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (g ∘ (Subtype.val : C.sheet.carrier → W)) x = 0 at hzero
  simpa only [mvfderiv_comp_apply x (g.contMDiff.mdifferentiableAt (by simp))
    (C.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp)) w, hw,
    zero_apply] using congrArg (fun D => D w) hzero

end RegularContinuation

/-- On a carrier boundary, the radial ball equation restricts regularly to the
continued sheet, with no extra transversality hypothesis (F l.590-598). -/
theorem regular_input_restrict (F : Filling H W o c)
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (i : Fin F.n) (g : InputBallFunction (F.chart i)) (x : C.sheet.carrier)
    (hx : (x : W) ∈ F.surface.carrier) (hzero : g.function x = 0) : letI := C.chartedSpace
      IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (fun y : C.sheet.carrier => g.function y) x := by
  obtain ⟨y, hy, heq⟩ := (Set.ext_iff.mp g.zero (x : W)).mp hzero
  have hc := (subset_of_mem_nhdsSet (F.collar i)) hy
  have hcone : y ∈ (F.link i).cone :=
    (hc.2 (mem_sphere_zero_iff_norm.mp hy).ge).mp (heq.symm ▸ hx)
  have ht : ∃ v : TangentSpace (𝓡 4) (x : W),
      mvfderiv (𝓡 4) F.surface.f (x : W) v = 0 ∧
      mvfderiv (𝓡 4) g.function (x : W) v = 2 := by
    exact heq ▸ input_radial_derivatives F i g y ⟨hcone, hy⟩
  obtain ⟨v, hv, hg⟩ := ht
  exact C.regular_restrict_of_tangent g.function x v hv (hg ▸ two_ne_zero)

/-- With disjoint nonpositive loci, a finite product is nonnegative exactly outside
all negative loci. In particular no parity assumption about the number of holes is used. -/
theorem prod_nonneg_iff_of_disjoint {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hd : ∀ i j, i ≠ j → f i ≤ 0 → 0 < f j) :
    0 ≤ ∏ i, f i ↔ ∀ i, 0 ≤ f i := by
  classical
  refine ⟨?_, fun h => Finset.prod_nonneg (fun i _ => h i)⟩
  intro hp i
  by_contra hi
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_pos fun j hj => hd i j (Finset.mem_erase.mp hj).1.symm (le_of_not_ge hi)
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at hp
  exact (not_le_of_gt (mul_neg_of_neg_of_pos (lt_of_not_ge hi) hpos)) hp

/-- Multiplication by a nonzero smooth factor preserves regularity at a zero. -/
theorem regularPoint_mul_of_zero {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace A] {I : ModelWithCorners ℝ E A} [TopologicalSpace M] [ChartedSpace A M]
    {f q : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hq : ContMDiffAt I 𝓘(ℝ) ∞ q x) (hz : f x = 0) (hn : q x ≠ 0)
    (hr : IsRegularPoint I 𝓘(ℝ) f x) : IsRegularPoint I 𝓘(ℝ) (f * q) x := by
  refine isRegularPoint_iff_mvfderiv_ne_zero.mpr fun h =>
    (isRegularPoint_iff_mvfderiv_ne_zero.mp hr) ?_
  rw [mvfderiv_mul (hf.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)),
    hz, zero_smul, zero_add, smul_eq_zero] at h
  exact h.resolve_left hn

namespace FillingCut

variable (F : Filling H W o c) (g : ∀ i, InputBallFunction (F.chart i))

/-- Disjoint closed input balls force every other factor to be strictly positive. -/
theorem other_pos (x : W) (i j : Fin F.n) (hij : i ≠ j) (hi : (g i).function x ≤ 0) :
    0 < (g j).function x := by
  exact lt_of_not_ge fun hj => Set.disjoint_left.mp (F.disjoint hij)
    ((Set.ext_iff.mp (g i).nonpos x).mp hi) ((Set.ext_iff.mp (g j).nonpos x).mp hj)

/-- A finite product, positive away from the input balls. -/
def product (x : W) : ℝ := ∏ i, (g i).function x

/-- Nonnegative product means precisely that the point avoids every open hole. -/
theorem product_nonneg (x : W) : 0 ≤ product F g x ↔
    x ∉ ⋃ i, F.chart i '' ball (0 : E4) 1 := by
  rw [product, prod_nonneg_iff_of_disjoint _ (other_pos F g x)]
  simpa only [mem_iUnion, not_exists, mem_ofPred_eq, not_lt] using
    (forall_congr' fun i => not_congr (Set.ext_iff.mp (g i).negative x))

/-- The global product is smooth even where no input chart is defined. -/
theorem smooth_product : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (product F g) :=
  ContMDiff.prod fun i _ => (g i).function.contMDiff

/-- Its zero set is exactly the disjoint union of the specified input spheres. -/
theorem product_zero (x : W) : product F g x = 0 ↔
    x ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1 := by
  simp only [product, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, mem_iUnion]
  exact exists_congr fun i => Set.ext_iff.mp (g i).zero x

variable (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))

/-- Use the constructed regular-level atlas on the original continuation. -/
local instance : ChartedSpace (Fin 2 → ℝ) C.sheet.carrier := C.chartedSpace
local instance : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ C.sheet.carrier := C.isManifold

/-- One smooth scalar cut on the entire continued sheet. -/
def cut (x : C.sheet.carrier) : ℝ := -product F g x

/-- Smoothness holds on the whole continued sheet. -/
theorem smooth_cut : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ (cut F g C) :=
  (smooth_product F g).neg.comp C.isSmoothEmbedding.contMDiff

/-- The scalar sublevel has precisely the original punctured carrier. -/
theorem cut_nonpos (x : C.sheet.carrier) : cut F g C x ≤ 0 ↔ (x : W) ∈ F.surface.carrier := by
  simpa only [cut, neg_nonpos, C.carrier_iff (x : W), x.property.1, x.property.2,
    true_and] using product_nonneg F g (x : W)

/-- The scalar cut is regular at every boundary point of the punctured carrier. -/
theorem regular_cut : IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (cut F g C) 0 := by
  classical
  refine isRegularValue_iff.mpr fun x hx => ?_
  have hcarrier := (cut_nonpos F g C x).mp hx.le
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp
    (show ∏ i, (g i).function (x : W) = 0 from neg_eq_zero.mp hx)
  let q : C.sheet.carrier → ℝ := fun y => -(∏ j ∈ Finset.univ.erase i, (g j).function y)
  have hq : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ q :=
    (ContMDiff.prod fun j _ => (g j).function.contMDiff.comp C.isSmoothEmbedding.contMDiff).neg
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, (g j).function (x : W) :=
    Finset.prod_pos fun j hj => other_pos F g x i j (Finset.mem_erase.mp hj).1.symm hi.le
  have heq : cut F g C = (fun y : C.sheet.carrier => (g i).function y) * q := by
    funext y
    simpa only [cut, product, Pi.mul_apply, q, neg_mul_eq_mul_neg] using
      (congrArg Neg.neg
        (Finset.mul_prod_erase Finset.univ (fun j => (g j).function (y : W))
          (Finset.mem_univ i))).symm
  rw [heq]
  exact regularPoint_mul_of_zero
    (((g i).function.contMDiff.comp C.isSmoothEmbedding.contMDiff) x) (hq x) hi
    (neg_ne_zero.mpr hpos.ne') (regular_input_restrict F C i (g i) x hcarrier hi)

/-- The scalar sublevel and the original carrier have the same ambient points and
subspace topology. -/
def carrierHomeomorph : F.surface.carrier ≃ₜ {x : C.sheet.carrier | cut F g C x ≤ 0} where
  toFun x := ⟨⟨x, ((C.carrier_iff x).mp x.property).1,
      ((C.carrier_iff x).mp x.property).2.1⟩, (cut_nonpos F g C _).mpr x.property⟩
  invFun x := ⟨x.val.val, (cut_nonpos F g C x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The preferred half-space atlas on the scalar sublevel of the continuation. -/
@[instance_reducible]
def sublevelChartedSpace : ChartedSpace (EuclideanHalfSpace 2)
    {x : C.sheet.carrier | cut F g C x ≤ 0} :=
  scalarRegularSublevelChartedSpace ((smooth_cut F g C).of_le (by simp))
    (regular_cut F g C) (by simp)

/-- Use the regular scalar cut's half-space atlas on the continuation sublevel. -/
local instance : ChartedSpace (EuclideanHalfSpace 2)
    {x : C.sheet.carrier | cut F g C x ≤ 0} := sublevelChartedSpace F g C

/-- The finite scalar cut gives a smooth manifold with boundary. -/
theorem sublevel_isManifold :
    IsManifold (𝓡∂ 2) ∞ {x : C.sheet.carrier | cut F g C x ≤ 0} :=
  isManifold_scalarRegularSublevel (regular_cut F g C) (by simp) (by simp) (smooth_cut F g C)

local instance : IsManifold (𝓡∂ 2) ∞ {x : C.sheet.carrier | cut F g C x ≤ 0} :=
  sublevel_isManifold F g C

/-- F l.590-598: one global half-space atlas on the original punctured filling
carrier. The carrier, defining map, balls, links and labels are unchanged. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) F.surface.carrier :=
  (carrierHomeomorph F g C).pullbackChartedSpace

/-- The actual punctured carrier is a smooth surface with boundary. -/
theorem isManifold : letI := chartedSpace F g C
    IsManifold (𝓡∂ 2) ∞ F.surface.carrier :=
  (carrierHomeomorph F g C).pullback_isManifold (𝓡∂ 2) ∞

/-- The unchanged inclusion into the continuation, including its boundary. -/
def toContinuation (x : F.surface.carrier) : C.sheet.carrier :=
  (carrierHomeomorph F g C x).val

/-- The original punctured carrier includes smoothly in the uncut continuation. -/
theorem toContinuation_contMDiff : letI := chartedSpace F g C
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) ∞
    (toContinuation F g C) := by
  let := chartedSpace F g C
  let := sublevelChartedSpace F g C
  have h := (contMDiff_subtypeVal_scalarRegularSublevel (n := 1)
    (regular_cut F g C) (by simp) (by simp) (smooth_cut F g C)).comp
      ((carrierHomeomorph F g C).pullbackDiffeomorph (𝓡∂ 2) ∞).contMDiff
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  convert h using 1
  rfl

/-- Cutting out the input balls does not change any tangent plane, including at
boundary points. -/
theorem toContinuation_isInvertible (x : F.surface.carrier) : letI := chartedSpace F g C
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) (toContinuation F g C) x).IsInvertible := by
  let := chartedSpace F g C
  let := sublevelChartedSpace F g C
  have h := ((carrierHomeomorph F g C).pullbackDiffeomorph (𝓡∂ 2) ∞).isLocalDiffeomorph x
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  exact isInvertible_mfderiv_comp
    (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (n := 1)
      ((smooth_cut F g C).of_le (by simp)) (regular_cut F g C) (by simp)
      ((carrierHomeomorph F g C) x))
    (h.isInvertible_mfderiv (by simp))

/-- The original carrier includes smoothly in the original four-manifold. -/
theorem contMDiff_coe : letI := chartedSpace F g C
    ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : F.surface.carrier → W) := by
  let := chartedSpace F g C
  exact C.isSmoothEmbedding.contMDiff.comp (toContinuation_contMDiff F g C)

/-- The tangent plane remains exactly the kernel of the original defining map,
at input boundaries as well as interior points. -/
theorem range_mfderiv (x : F.surface.carrier) : letI := chartedSpace F g C
    (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x).range =
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (x : W)).ker := by
  let := chartedSpace F g C
  have hcomp := mfderiv_comp x
    (C.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    ((toContinuation_contMDiff F g C).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x = _ at hcomp
  rw [hcomp]
  change LinearMap.range
    ((mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : C.sheet.carrier → W)
      (toContinuation F g C x)).toLinearMap.comp
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℝ) (toContinuation F g C) x).toLinearMap) = _
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (toContinuation_isInvertible F g C x).surjective)]
  exact C.range_mfderiv (toContinuation F g C x)

/-- The inclusion has injective differential, including on the manifold boundary. -/
theorem injective_mfderiv (x : F.surface.carrier) : letI := chartedSpace F g C
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x) := by
  let := chartedSpace F g C
  have hcomp := mfderiv_comp x
    (C.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    ((toContinuation_contMDiff F g C).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x = _ at hcomp
  rw [hcomp]
  exact (C.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp)
    (toContinuation F g C x)).comp (toContinuation_isInvertible F g C x).injective

/-- The manifold boundary consists exactly of the points on the supplied input
spheres. There are no artificial boundaries where local charts overlap. -/
theorem mem_boundary (x : F.surface.carrier) : letI := chartedSpace F g C
    x ∈ (𝓡∂ 2).boundary F.surface.carrier ↔
      (x : W) ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1 := by
  let := chartedSpace F g C
  have := isManifold F g C
  let := sublevelChartedSpace F g C
  have h := (((carrierHomeomorph F g C).pullbackDiffeomorph (𝓡∂ 2) ∞).isLocalDiffeomorph x
    |>.isBoundaryPoint_iff (by simp))
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h
  have hb := Set.ext_iff.mp (boundary_scalarRegularSublevel (n := 1)
    (regular_cut F g C) (by simp) (by simp) (smooth_cut F g C))
      ((carrierHomeomorph F g C) x)
  exact h.trans (hb.trans (neg_eq_zero.trans (product_zero F g (x : W))))

/-- The punctured carrier has the continuous tangent-first orientation, inherited
through the unchanged tangent plane of its regular continuation (F l.596-598). -/
def orientation : letI := chartedSpace F g C
    TauCeti.Manifold.Orientation (𝓡∂ 2) F.surface.carrier (Fin 2) :=
  letI := chartedSpace F g C
  haveI := isManifold F g C
  (C.orientation o).pullback ((toContinuation_contMDiff F g C).of_le (by simp))
    (toContinuation_isInvertible F g C) (by simp)

/-- The inclusion into the continuation preserves its framing-induced orientation. -/
theorem toContinuation_orientationPreserving (x : F.surface.carrier) :
    letI := chartedSpace F g C
    haveI := isManifold F g C
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientation F g C) (C.orientation o) (toContinuation F g C) x :=
  letI := chartedSpace F g C
  haveI := isManifold F g C
  TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback (C.orientation o)
    ((toContinuation_contMDiff F g C).of_le (by simp))
    (toContinuation_isInvertible F g C) (by simp) x

/-- GM.3 parameter families and GM.6 chart comparisons can test smoothness in the
ambient four-manifold, also at input boundaries. This characterizes the assembled
atlas independently of the auxiliary ball defining functions. -/
theorem contMDiffOn_iff_coe {E A X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace A] {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    (f : X → F.surface.carrier) (s : Set X) : letI := chartedSpace F g C
    ContMDiffOn J (𝓡∂ 2) ∞ f s ↔
      ContMDiffOn J (𝓡 4) ∞ ((Subtype.val : F.surface.carrier → W) ∘ f) s := by
  let := chartedSpace F g C
  let := sublevelChartedSpace F g C
  have h1 := Diffeomorph.contMDiffOn_diffeomorph_comp_iff
    ((carrierHomeomorph F g C).pullbackDiffeomorph (𝓡∂ 2) ∞) (I' := J) (f := f) (s := s) le_rfl
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h1
  have h2 := contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff (n := 1)
    (regular_cut F g C) (by simp) (by simp) (smooth_cut F g C) le_rfl
    (J := J) (g := (carrierHomeomorph F g C) ∘ f) (t := s)
  have h3 := C.isSmoothEmbedding.contMDiffOn_iff_comp
    (f := (Subtype.val : {x : C.sheet.carrier | cut F g C x ≤ 0} → C.sheet.carrier) ∘
      ((carrierHomeomorph F g C) ∘ f)) (s := s) (I := J)
  convert h1.symm.trans (h2.symm.trans h3) using 1
  rfl

end FillingCut

variable [T2Space W] [SecondCountableTopology W]

/-- F l.590-598: every original labelled filling has a global oriented smooth
half-space atlas on its punctured carrier, with the exact input boundary and original
normal differential. No compatible atlas or tubular/collar extension is supplied. -/
theorem exists_fillingSurfaceAtlas (F : Filling H W o c) :
    ∃ a : ChartedSpace (EuclideanHalfSpace 2) F.surface.carrier, letI := a
      IsManifold (𝓡∂ 2) ∞ F.surface.carrier ∧
      ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : F.surface.carrier → W) ∧
      (∀ x : F.surface.carrier,
        Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x)) ∧
      (∀ x : F.surface.carrier,
        (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x).range =
          (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (x : W)).ker) ∧
      (∀ x : F.surface.carrier, x ∈ (𝓡∂ 2).boundary F.surface.carrier ↔
        (x : W) ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1) ∧
      Nonempty (TauCeti.Manifold.Orientation (𝓡∂ 2) F.surface.carrier (Fin 2)) := by
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  let g := fun i => (exists_inputBallFunction (F.isBallChart i)).some
  exact ⟨FillingCut.chartedSpace F g C, FillingCut.isManifold F g C,
    FillingCut.contMDiff_coe F g C, FillingCut.injective_mfderiv F g C,
    FillingCut.range_mfderiv F g C, FillingCut.mem_boundary F g C,
    ⟨FillingCut.orientation F g C⟩⟩

end ExoticS4.Movie
