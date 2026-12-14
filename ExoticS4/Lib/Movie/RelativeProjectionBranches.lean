module

public import ExoticS4.Lib.Movie.FlagAdaptedSource
public import ExoticS4.Lib.Movie.SphericalCobordismMorse
import ExoticS4.Lib.Movie.DistinctHeightRealization
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
import ExoticS4.Lib.Movie.ProjectionDividedDifference
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Relative transversality at projection branches -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology NNReal

local notation "E" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "W" => FlagProjectionSpace
local notation "I" => 𝓘(ℝ, FlagSourcePlane)
local notation "J" => 𝓘(ℝ, FlagAmbientSpace)
local notation "Q" => 𝓘(ℝ, FlagProjectionSpace)

private def height : W →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def heightDepth : V →L[ℝ] E :=
  (height.comp (ContinuousLinearMap.fst ℝ W ℝ)).prod (ContinuousLinearMap.snd ℝ W ℝ)

private def projectedPlane : W →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private def planar : V →L[ℝ] E :=
  projectedPlane.comp (ContinuousLinearMap.fst ℝ W ℝ)

private def planarLift : E →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) |>.prod 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The derivative of the two planar coordinates in the depth direction at
fixed movie height. At a projection branch of regular height, height and depth
are local source coordinates (F l.587–601). -/
@[no_expose] def projectionDepthDerivative (e : M → V) (x : M) : E :=
  mfderiv I I (planar ∘ e) x ((mfderiv I I (heightDepth ∘ e) x).inverse (0, 1))

variable [IsManifold I ∞ M]

private theorem exists_heightDepth_coordinates {e : M → V}
    (he : Manifold.IsSmoothEmbedding I J ∞ e) {x : M}
    (hBranch : ¬ Injective (mfderiv I Q (fun y => (e y).1) x))
    (hHeight : mfderiv I 𝓘(ℝ) (fun y => (e y).1.2.2) x ≠ 0) :
    IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x := by
  have he' := he.contMDiff.mdifferentiableAt (x := x) (by simp)
  let P := ContinuousLinearMap.fst ℝ W ℝ
  have hD (L : V →L[ℝ] E) : mfderiv I I (L ∘ e) x = L.comp (mfderiv I J e x) := by
    rw [mfderiv_comp x (L.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0)) he',
      ContinuousLinearMap.mfderiv_eq]
    rfl
  have hP : mfderiv I Q (P ∘ e) x = P.comp (mfderiv I J e x) := by
    rw [mfderiv_comp x (P.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0)) he',
      ContinuousLinearMap.mfderiv_eq]
    rfl
  have hH : mfderiv I 𝓘(ℝ) ((height.comp P) ∘ e) x =
      height.comp (P.comp (mfderiv I J e x)) := by
    rw [mfderiv_comp x ((height.comp P).contDiff.contMDiff.mdifferentiableAt
      (by simp : ∞ ≠ 0)) he', ContinuousLinearMap.mfderiv_eq]
    rfl
  have hInjective := injective_branchSourceCoordinates (mfderiv I J e x) height
    (he.isImmersion.mfderiv_injective (by simp) x) (hP ▸ hBranch) (hH ▸ hHeight)
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (heightDepth.contDiff.contMDiff.comp he.contMDiff).contMDiffOn
    isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp)
    ((hD heightDepth).symm ▸ hInjective) rfl

omit [IsManifold I ∞ M] in
private theorem slope_in_coordinates_at {e : M → V} (he : ContMDiff I J ∞ e) {x : M}
    (hC : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x)
    {y : M} (hy : y ∈ hC.localInverse.target) :
    projectionDepthDerivative e y =
      fderiv ℝ (planar ∘ e ∘ hC.localInverse) (heightDepth (e y)) (0, 1) := by
  let c : M → E := heightDepth ∘ e
  let g : E → M := hC.localInverse
  have hcy : c y ∈ hC.localInverse.source := by
    change (heightDepth ∘ e) y ∈ hC.localInverse.source
    rw [hC.eqOn_localInverse_symm hy]
    exact hC.localInverse.map_target hy
  have hLeft : g (c y) = y := hC.localInverse_left_inv hy
  have hDiff := hC.localInverse.contMDiffOn.mdifferentiableOn (by simp) _ hcy
  have hDiff' : MDifferentiableAt I I g (c y) :=
    hDiff.mdifferentiableAt (hC.localInverse.open_source.mem_nhds hcy)
  let DP (z : M) : E →L[ℝ] E := mfderiv I I (planar ∘ e) z
  let DC (z : M) : E →L[ℝ] E := mfderiv I I c z
  let v : E := mfderiv I I g (c y) (0, 1)
  have hSlope : fderiv ℝ ((planar ∘ e) ∘ g) (c y) (0, 1) = DP (g (c y)) v := by
    have hd := mfderiv_comp (c y)
      ((planar.contDiff.contMDiff.comp he).mdifferentiableAt (by simp)) hDiff'
    have hh := DFunLike.congr_fun hd ((0, 1) : E)
    change _ = DP (g (c y)) v at hh
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hLoc : IsLocalDiffeomorphAt I I ∞ c y :=
    isLocalDiffeomorphAt_of_eqOn hy hC.eqOn_localInverse_symm
  have hv : DC (g (c y)) v = (0, 1) :=
    hC.mfderiv_apply_mfderiv_localInverse_apply (by simp) hcy ((0, 1) : E)
  rw [hLeft] at hv hSlope
  have hv' : (DC y).inverse (0, 1) = v :=
    (hLoc.isInvertible_mfderiv (by simp)).inverse_apply_eq.mpr hv.symm
  exact (congrArg (DP y) hv').trans hSlope.symm

omit [IsManifold I ∞ M] in
private theorem smooth_projectionDepthDerivative {e : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (hC : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x) :
    ContMDiffAt I I ∞ (projectionDepthDerivative e) x := by
  let g := planar ∘ e ∘ hC.localInverse
  have hg : ContDiffOn ℝ ∞ g hC.localInverse.source :=
    ((planar.contDiff.contMDiff.comp he).comp_contMDiffOn hC.localInverse.contMDiffOn).contDiffOn
  have hd := (hg.fderiv_of_isOpen hC.localInverse.open_source
    (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiffOn_const
      (g := fun _ => ((0, 1) : E))
  have hdAt := hd.contDiffAt (hC.localInverse.open_source.mem_nhds hC.localInverse_mem_source)
  apply ((hdAt.contMDiffAt).comp x (heightDepth.contDiff.contMDiff.comp he).contMDiffAt)
    |>.congr_of_eventuallyEq
  exact Filter.Eventually.mono (p := fun y => y ∈ hC.localInverse.target)
    (hC.localInverse.open_target.mem_nhds hC.localInverse_mem_target)
    (fun _ hy => slope_in_coordinates_at he hC hy)

omit [IsManifold I ∞ M] in
private theorem mfderiv_linear_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} (he : ContMDiff I J ∞ e) (A : V →L[ℝ] F) (x : M) :
    (mfderiv I 𝓘(ℝ, F) (A ∘ e) x : E →L[ℝ] F) = A.comp (mfderiv I J e x) := by
  rw [mfderiv_comp x (A.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0))
    (he.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
  rfl

omit [IsManifold I ∞ M] in
/-- In local height and depth coordinates, a branch is a zero of the planar
depth derivative (F l.587–601). -/
theorem branch_iff_depthDerivative_zero {e : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (hC : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x) :
    (¬ Injective (mfderiv I Q (fun y => (e y).1) x)) ↔ projectionDepthDerivative e x = 0 := by
  change IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x at hC
  let D : E →L[ℝ] V := mfderiv I J e x
  let P := ContinuousLinearMap.fst ℝ W ℝ
  let L := heightDepth.comp D
  have hL : L.IsInvertible := by
    have hh := hC.isInvertible_mfderiv (by simp)
    change (mfderiv I I (heightDepth ∘ e) x : E →L[ℝ] E).IsInvertible at hh
    rwa [mfderiv_linear_comp he heightDepth x] at hh
  unfold projectionDepthDerivative
  change ¬ Injective (mfderiv I Q (P ∘ e) x : E →L[ℝ] W) ↔
    (mfderiv I I (planar ∘ e) x : E →L[ℝ] E)
      ((mfderiv I I (heightDepth ∘ e) x : E →L[ℝ] E).inverse (0, 1)) = 0
  rw [mfderiv_linear_comp he P x, mfderiv_linear_comp he planar x,
    mfderiv_linear_comp he heightDepth x]
  change ¬ Injective (P.comp D) ↔ planar (D (L.inverse (0, 1))) = 0
  constructor
  · intro hInj
    by_contra hSlope
    apply hInj
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have hwH : (L w).1 = 0 := congrArg height hw
    have hwD : L w = (L w).2 • ((0, 1) : E) := by
      exact Prod.ext (by simpa using hwH) (by simp)
    have hw' := congrArg L.inverse hwD
    rw [hL.inverse_apply_self, map_smul] at hw'
    have hwP : planar (D w) = 0 := congrArg
      (fun z : W => ((z.1, z.2.1) : E)) hw
    rw [hw', map_smul, map_smul, smul_eq_zero] at hwP
    exact hw'.trans (by rw [hwP.resolve_right hSlope, zero_smul])
  · intro hSlope hInj
    let v := L.inverse (0, 1)
    have hv : L v = (0, 1) := hL.self_apply_inverse _
    have hZero : P (D v) = 0 :=
      Prod.ext (congrArg (fun z : E => z.1) hSlope)
        (Prod.ext (congrArg (fun z : E => z.2) hSlope) (congrArg Prod.fst hv))
    have hv₀ := (injective_iff_map_eq_zero (P.comp D)).mp hInj v hZero
    rw [hv₀, map_zero] at hv
    exact one_ne_zero (congrArg Prod.snd hv).symm

omit [IsManifold I ∞ M] in
private theorem depthDerivative_add_shear {e g : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (hC : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x)
    (hHD : heightDepth ∘ g = heightDepth ∘ e) (v : E)
    (hPlanar : planar ∘ g =ᶠ[𝓝 x] fun y => planar (e y) + (e y).2 • v) :
    projectionDepthDerivative g x = projectionDepthDerivative e x + v := by
  let D : E →L[ℝ] E := mfderiv I I (heightDepth ∘ e) x
  let w := D.inverse (0, 1)
  let s := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have h_s : mfderiv I I (s ∘ (heightDepth ∘ e)) x = s.comp D := by
    rw [mfderiv_comp x (s.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0))
      ((heightDepth.contDiff.contMDiff.comp he).mdifferentiableAt (by simp)),
      ContinuousLinearMap.mfderiv_eq]
    rfl
  let f : M → E := (planar ∘ e) + s ∘ (heightDepth ∘ e)
  let DP : E →L[ℝ] E := mfderiv I I (planar ∘ e) x
  have h_eq : (mfderiv I I (planar ∘ g) x : E →L[ℝ] E) = mfderiv I I f x := by
    have hGerm : planar ∘ g =ᶠ[𝓝 x] f := hPlanar
    have hh := hGerm.mfderiv_eq («I» := I) (I' := I)
    exact hh
  have h_add : (mfderiv I I (planar ∘ g) x : E →L[ℝ] E) =
      DP + s.comp D := by
    rw [h_eq]
    have h := mvfderiv_add ((planar.contDiff.contMDiff.comp he).mdifferentiableAt (x := x)
      (by simp)) ((s.contDiff.contMDiff.comp
        (heightDepth.contDiff.contMDiff.comp he)).mdifferentiableAt (by simp))
    exact h.trans (congrArg (DP + ·) h_s)
  have hw : D w = (0, 1) := (hC.isInvertible_mfderiv (by simp)).self_apply_inverse _
  unfold projectionDepthDerivative
  rw [hHD]
  change (mfderiv I I (planar ∘ g) x : E →L[ℝ] E) w =
    DP w + v
  exact (congrArg (fun A : E →L[ℝ] E => A w) h_add).trans (by simp [hw, s])

/-- A relative supported planar shear makes the projection branch equation
transverse to zero on a compact surface. The movie height and depth are fixed.
A branch in the protected exterior or at a critical point of movie height
must first be ruled out (F l.587–601). -/
theorem exists_relativeTransverseProjectionBranches {e : M → V}
    (he : Manifold.IsSmoothEmbedding I J ∞ e) {A : Set M} (hA : IsCompact A)
    {U : Set V} (hU : IsOpen U)
    (hInterior : ∀ x ∈ A, ¬ Injective (mfderiv I Q (fun y => (e y).1) x) → e x ∈ U)
    (hHeight : ∀ x ∈ A, ¬ Injective (mfderiv I Q (fun y => (e y).1) x) →
      mfderiv I 𝓘(ℝ) (fun y => (e y).1.2.2) x ≠ 0) :
    ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧ K ⊆ U ∧
      (∀ t y, y ∉ K → Φ (t, y) = y) ∧
      (∀ t y, (Φ (t, y)).1.2.2 = y.1.2.2 ∧ (Φ (t, y)).2 = y.2) ∧
      let g := Φ.final ∘ e
      let B := {x ∈ A | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
      B.Finite ∧ ∀ x ∈ B,
        IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
        projectionDepthDerivative g x = 0 ∧
        IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
  let := he.isEmbedding.secondCountableTopology
  let P := ContinuousLinearMap.fst ℝ W ℝ
  let q : M → W := P ∘ e
  have hq := P.contDiff.contMDiff.comp he.contMDiff
  let R : Set M := {x | Injective (mfderiv I Q q x)}
  have hR : IsOpen R :=
    isOpen_iff_mem_nhds.mpr fun x hx =>
      hq.contMDiffAt.eventually_injective_mfderiv_of_injective (by simp : 1 ≤ (∞ : ℕ∞ω)) hx
  let C := A \ R
  have hC : IsCompact C := hA.diff hR
  let S : Set M := {x | IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hx => hx.eventually
  have hCS : C ⊆ S := fun x hx =>
    exists_heightDepth_coordinates he hx.2 (hHeight x hx.1 hx.2)
  obtain ⟨β, hβ, hβOne, hβc, hβU, _⟩ :=
    (hC.image he.isEmbedding.continuous).exists_contMDiff_one_nhds_tsupport_subset J hU
      (image_subset_iff.mpr fun x hx => hInterior x hx.1 hx.2)
  obtain ⟨B₀, hB₀, hCB₀, hβB₀⟩ := mem_nhdsSet_iff_exists.mp hβOne
  let N := S ∩ e ⁻¹' B₀
  have hN : IsOpen N := hS.inter (hB₀.preimage he.isEmbedding.continuous)
  have hCN : C ⊆ N := fun x hx => ⟨hCS hx, hCB₀ (mem_image_of_mem e hx)⟩
  let b (y : V) := β y * y.2
  have hb : ContDiff ℝ ∞ b := hβ.contDiff.mul contDiff_snd
  have hbc : HasCompactSupport b := hβc.mul_right (f' := Prod.snd)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hbc hb (by simp)
  let F (v : E) (x : M) := e x + b (e x) • planarLift v
  have hF : ContMDiff ((I).prod I) J ∞ (uncurry F) :=
    (he.contMDiff.comp contMDiff_snd).add
      ((hb.contMDiff.comp (he.contMDiff.comp contMDiff_snd)).smul
        (planarLift.contDiff.contMDiff.comp contMDiff_fst))
  have hF₀ : F 0 = e := by
    funext x
    simp only [F, map_zero, smul_zero, add_zero]
  have hRegular : ∀ᶠ v : E in 𝓝 0, ∀ x ∈ A \ N,
      Injective (mfderiv I Q (fun y => (F v y).1) x) :=
    eventually_forall_injective_mfderiv_of_isCompact
      (fun x _ => (P.contDiff.contMDiff.comp hF).contMDiffAt)
      (by simp : 1 ≤ (∞ : ℕ∞ω)) (hA.diff hN) (fun x hx => by
        rw [hF₀]
        by_contra h
        exact hx.2 (hCN ⟨hx.1, h⟩))
  let D := projectionDepthDerivative e
  let Bad : Set M := {x ∈ S | ¬ IsRegularPoint I I D x}
  have hNull : IsNullSet I (D '' Bad) :=
    isNullSet_image_of_not_isRegularPoint_of_contMDiffAt (n := ∞) (by simp)
      (fun x hx => smooth_projectionDepthDerivative he.contMDiff hx.1) (fun _ hx => hx.2)
  have hSmall : ∀ᶠ v : E in 𝓝 0, ‖planarLift v‖₊ * L < 1 :=
    ((continuous_nnNorm.comp planarLift.continuous).mul_const L).continuousAt.eventually
      (gt_mem_nhds (by simp))
  have hDense : Dense {v : E | -v ∉ D '' Bad} := hNull.dense_compl.preimage
    (Homeomorph.neg E).isOpenMap
  obtain ⟨v, hv, hSmallV, hRegularV⟩ :=
    hDense.inter_nhds_nonempty (hSmall.and hRegular)
  let u (y : V) := b y • planarLift v
  have hu : ContDiff ℝ ∞ u := hb.smul contDiff_const
  have hLip : LipschitzWith (‖planarLift v‖₊ * L) u := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, show u y - u z = (b y - b z) • planarLift v from
      (sub_smul (b y) (b z) (planarLift v)).symm, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    simpa only [NNReal.coe_mul, coe_nnNorm, mul_comm ‖planarLift v‖, mul_assoc] using
      mul_le_mul_of_nonneg_right (hL.dist_le_mul y z) (norm_nonneg (planarLift v))
  obtain ⟨Φ, hΦ⟩ := exists_displacementDiffeotopy hu hLip hSmallV
  let g := Φ.final ∘ e
  have hg : ContMDiff I J ∞ g := Φ.final.contMDiff.comp he.contMDiff
  have hgv : g = F v := by
    funext x
    rw [show g x = Φ.final (e x) from rfl, Diffeotopy.final_apply, hΦ, Set.Icc.coe_one,
      Real.smoothTransition.one, one_smul]
  have hHD : heightDepth ∘ g = heightDepth ∘ e := by
    rw [hgv]
    funext x
    apply Prod.ext
    · change (e x).1.2.2 + b (e x) * 0 = (e x).1.2.2
      ring
    · change (e x).2 + b (e x) * 0 = (e x).2
      ring
  have hSlope (x : M) (hx : x ∈ N) : projectionDepthDerivative g x = D x + v := by
    refine depthDerivative_add_shear he.contMDiff hx.1 hHD v ?_
    filter_upwards [((hB₀.preimage he.isEmbedding.continuous).mem_nhds hx.2)] with y hy
    change planar (g y) = _
    rw [congrFun hgv y]
    change planar (e y + b (e y) • planarLift v) = _
    rw [map_add, map_smul, show planar (planarLift v) = v from rfl]
    simp only [b, show β (e y) = 1 from hβB₀ hy, one_mul]
  let B := {x ∈ A | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
  have hB : B ⊆ N := fun x hx => by
    by_contra h
    exact hx.2 (hgv.symm ▸ hRegularV x ⟨hx.1, h⟩)
  have hBranch (x : M) (hx : x ∈ B) :
      IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) x ∧
      projectionDepthDerivative g x = 0 ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
    have hxN := hB hx
    have hC' : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) x := hHD.symm ▸ hxN.1
    have hz := (branch_iff_depthDerivative_zero hg hC').mp hx.2
    have hD : IsRegularPoint I I D x := by
      by_contra h
      exact hv ⟨x, ⟨hxN.1, h⟩, eq_neg_of_add_eq_zero_left ((hSlope x hxN).symm.trans hz)⟩
    have hDloc : IsLocalDiffeomorphAt I I ∞ D x :=
      isLocalDiffeomorphAt_of_injective_mfderiv
        (fun y hy => (smooth_projectionDepthDerivative he.contMDiff hy).contMDiffWithinAt)
        hS hxN.1 BoundarylessManifold.isInteriorPoint (by simp)
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr
          (isRegularPoint_iff.mp hD)) rfl
    let tr : E ≃ₘ^∞⟮I, I⟯ E :=
      { toEquiv := Equiv.addRight v
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
    exact ⟨hC', hz, (IsLocalDiffeomorphAt.comp (hf := hDloc)
      (hg := tr.isLocalDiffeomorph _)).congr_of_eventuallyEq
        ((hN.eventually_mem hxN).mono fun y hy => hSlope y hy)⟩
  have hFinite : B.Finite := finite_of_locally_finite_on_compact hA
    (fun _ hx => hx.1) fun x hx => by
      by_cases hxB : x ∈ B
      · obtain ⟨O, hO, hInj⟩ := (hBranch x hxB).2.2.exists_mem_nhds_injOn
        refine ⟨O, hO, ?_⟩
        apply (finite_singleton x).subset
        intro y hy
        exact hInj hy.2 (mem_of_mem_nhds hO)
          ((hBranch y hy.1).2.1.trans (hBranch x hxB).2.1.symm)
      · have hxReg : Injective (mfderiv I Q (fun y => (g y).1) x) :=
          not_not.mp fun hh => hxB ⟨hx, hh⟩
        have hNear := (P.contDiff.contMDiff.comp hg).contMDiffAt
          |>.eventually_injective_mfderiv_of_injective (by simp : 1 ≤ (∞ : ℕ∞ω)) hxReg
        refine ⟨_, hNear, finite_empty.subset ?_⟩
        exact fun y hy => (hy.1.2 hy.2).elim
  refine ⟨Φ, tsupport β, hβc.isCompact, hβU, ?_, ?_, hFinite, hBranch⟩
  · intro t y hy
    simp only [hΦ, u, b, image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_smul, smul_zero,
      add_zero]
  · intro t y
    rw [hΦ]
    constructor <;> change _ + Real.smoothTransition (t : ℝ) * (b y * 0) = _ <;> ring

omit [IsManifold I ∞ M] in
/-- The planar depth derivative in local height and depth coordinates is the
ordinary partial derivative of a local extension of the planar graph (F l.587–601). -/
theorem projectionDepthDerivative_in_planarGraph {e : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (hC : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x)
    {z : E} (hz : z ∈ hC.localInverse.source) {f : E → E}
    (hEq : f =ᶠ[𝓝 z] fun w => ((e (hC.localInverse w)).1.1, (e (hC.localInverse w)).1.2.1)) :
    fderiv ℝ f z (0, 1) = projectionDepthDerivative e (hC.localInverse z) := by
  change IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x at hC
  have h := slope_in_coordinates_at he hC (hC.localInverse.map_source hz)
  rw [show heightDepth (e (hC.localInverse z)) = z from hC.localInverse_right_inv hz] at h
  exact (congrArg (fun L : E →L[ℝ] E => L (0, 1)) hEq.fderiv_eq).trans h.symm

open ProjectionDividedDifference in
private theorem exists_dividedDifference_graph {f : E → E} (hf : ContDiff ℝ ∞ f) {q : E}
    (hZero : fderiv ℝ f q (0, 1) = 0)
    (hReg : (fderiv ℝ (fun z => fderiv ℝ f z (0, 1)) q).IsInvertible) :
    ∃ m : ℝ → E, m 0 = q ∧ ContDiffAt ℝ ∞ m 0 ∧
      ∀ᶠ z : E × ℝ in 𝓝 (q, 0), dividedDifference f z = 0 ↔ m z.2 = z.1 := by
  let D : ℝ × E → E := fun z => dividedDifference f z.swap
  have hD : ContDiff ℝ ∞ D :=
    (smooth_dividedDifference hf).comp (contDiff_snd.prodMk contDiff_fst)
  have hDiag : (fun z : E => D (0, z)) = fun z => fderiv ℝ f z (0, 1) :=
    funext fun z => dividedDifference_diagonal f z.1 z.2
  have hInv : (fderiv ℝ D (0, q) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    rw [← fderiv_slice_right (hD.differentiable (by simp) (0, q)), hDiag]
    exact hReg
  let h := hD.contDiffAt (x := (0, q))
  have h0 : D (0, q) = 0 := (congrFun hDiag q).trans hZero
  refine ⟨h.implicitFunction (by simp) hInv, h.implicitFunction_apply_self (by simp) hInv,
    h.contDiffAt_implicitFunction (by simp) hInv, ?_⟩
  have hh := h.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  rw [h0] at hh
  exact (continuous_swap.tendsto' (q, 0) (0, q) rfl).eventually hh

open ProjectionDividedDifference in
omit [IsManifold I ∞ M] in
/-- At a transverse zero of the branch equation, all local ordered double points
are given by one smooth curve parametrized by signed half the depth difference.
The midpoint at zero separation is the actual branch point in movie-height and
depth coordinates (F l.599–601). -/
theorem exists_projectionBranch_double_curve {e : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (hC : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x)
    (hZero : projectionDepthDerivative e x = 0)
    (hReg : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) x) :
    ∃ m : ℝ → E, m 0 = ((e x).1.2.2, (e x).2) ∧ ContDiffAt ℝ ∞ m 0 ∧
      ∀ᶠ z : E × ℝ in 𝓝 (((e x).1.2.2, (e x).2), 0),
        z.2 ≠ 0 →
        let yPlus := hC.localInverse (z.1.1, z.1.2 + z.2)
        let yMinus := hC.localInverse (z.1.1, z.1.2 - z.2)
        yPlus ≠ yMinus ∧ ((e yPlus).1 = (e yMinus).1 ↔ m z.2 = z.1) := by
  change IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ e) x at hC
  let c : M → E := heightDepth ∘ e
  let q := c x
  let p : E → E := planar ∘ e ∘ hC.localInverse
  have hp : ContDiffOn ℝ ∞ p hC.localInverse.source :=
    ((planar.contDiff.contMDiff.comp he).comp_contMDiffOn hC.localInverse.contMDiffOn).contDiffOn
  have hq : q ∈ hC.localInverse.source := hC.localInverse_mem_source
  have hx : hC.localInverse q = x := hC.localInverse_left_inv hC.localInverse_mem_target
  obtain ⟨f, hf, -, hfp⟩ := exists_contDiff_extension_near_compact hp
    hC.localInverse.open_source (isCompact_singleton (x := q)) (singleton_subset_iff.mpr hq)
  have hEq : f =ᶠ[𝓝 q] p := hfp q (mem_singleton _)
  have hDerivative : (fun z => fderiv ℝ f z (0, 1)) =ᶠ[𝓝 q]
      projectionDepthDerivative e ∘ hC.localInverse := by
    filter_upwards [hEq.eventuallyEq_nhds, hC.localInverse.open_source.mem_nhds hq] with z hz hs
    exact projectionDepthDerivative_in_planarGraph he hC hs hz
  have hBack : IsLocalDiffeomorphAt I I ∞ hC.localInverse q :=
    isLocalDiffeomorphAt_of_eqOn hq (fun _ _ => rfl)
  have hReg' : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) (hC.localInverse q) :=
    hx.symm ▸ hReg
  have hLocal : IsLocalDiffeomorphAt I I ∞ (fun z => fderiv ℝ f z (0, 1)) q :=
    (IsLocalDiffeomorphAt.comp (hf := hBack) (hg := hReg')).congr_of_eventuallyEq hDerivative
  have hLin := hLocal.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hLin
  have hz : fderiv ℝ f q (0, 1) = 0 :=
    hDerivative.eq_of_nhds.trans ((congrArg (projectionDepthDerivative e)
      (hC.localInverse_left_inv hC.localInverse_mem_target)).trans hZero)
  obtain ⟨m, hm, hms, hGraph⟩ := exists_dividedDifference_graph hf hz hLin
  refine ⟨m, hm, hms, ?_⟩
  let plus (z : E × ℝ) : E := (z.1.1, z.1.2 + z.2)
  let minus (z : E × ℝ) : E := (z.1.1, z.1.2 - z.2)
  have hPlus : Tendsto plus (𝓝 (q, 0)) (𝓝 q) :=
    (show Continuous plus by fun_prop).tendsto' _ _ (by simp [plus])
  have hMinus : Tendsto minus (𝓝 (q, 0)) (𝓝 q) :=
    (show Continuous minus by fun_prop).tendsto' _ _ (by simp [minus])
  have hSource : ∀ᶠ y in 𝓝 q, y ∈ hC.localInverse.source :=
    hC.localInverse.open_source.mem_nhds hq
  have hNear := hSource.and hEq
  filter_upwards [hGraph, hPlus.eventually hNear, hMinus.eventually hNear]
    with z hGraph hzPlus hzMinus hu
  have hpPlus : c (hC.localInverse (plus z)) = plus z := hC.localInverse_right_inv hzPlus.1
  have hpMinus : c (hC.localInverse (minus z)) = minus z := hC.localInverse_right_inv hzMinus.1
  have hHeight : (e (hC.localInverse (plus z))).1.2.2 =
      (e (hC.localInverse (minus z))).1.2.2 :=
    (congrArg Prod.fst hpPlus).trans (congrArg Prod.fst hpMinus).symm
  have hPair : hC.localInverse (plus z) ≠ hC.localInverse (minus z) := by
    intro h
    have hh := congrArg Prod.snd (hpPlus.symm.trans ((congrArg c h).trans hpMinus))
    exact hu (by change z.1.2 + z.2 = z.1.2 - z.2 at hh; linarith)
  refine ⟨hPair, ?_⟩
  change (e (hC.localInverse (plus z))).1 = (e (hC.localInverse (minus z))).1 ↔ _
  have hPa : (e (hC.localInverse (plus z))).1 = (e (hC.localInverse (minus z))).1 ↔
      f (plus z) = f (minus z) := by
    rw [hzPlus.2, hzMinus.2]
    constructor
    · exact congrArg projectedPlane
    · intro hh
      exact Prod.ext (congrArg (fun z : E => z.1) hh)
        (Prod.ext (congrArg (fun z : E => z.2) hh) hHeight)
  rw [hPa, ← sub_eq_zero]
  change centeredDifference f z = 0 ↔ _
  exact (centeredDifference_eq_zero_iff hf _ _ _ hu).trans hGraph

omit [IsManifold I ∞ M] in
/-- A transverse branch is the diagonal limit of actual distinct source
pairs with equal projection on the continued sheet (F l.599–601). -/
theorem projectionBranch_mem_closure_double_points {e : M → V} (he : ContMDiff I J ∞ e)
    {x : M} (hC : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x)
    (hZero : projectionDepthDerivative e x = 0)
    (hReg : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) x) :
    (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (e z.1).1 = (e z.2).1} := by
  obtain ⟨m, hm, hSmooth, hPair⟩ := exists_projectionBranch_double_curve he hC hZero hReg
  let inv : E → M := hC.localInverse
  let plus (u : ℝ) : E := ((m u).1, (m u).2 + u)
  let minus (u : ℝ) : E := ((m u).1, (m u).2 - u)
  let q : E := ((e x).1.2.2, (e x).2)
  have hInv : Tendsto inv (𝓝 q) (𝓝 x) := by
    have hqx : inv q = x := hC.localInverse_left_inv hC.localInverse_mem_target
    rw [← hqx]
    exact hC.contMDiffAt_localInverse.continuousAt
  have hPlusC : ContinuousAt plus 0 :=
    hSmooth.continuousAt.fst.prodMk (hSmooth.continuousAt.snd.add continuousAt_id)
  have hMinusC : ContinuousAt minus 0 :=
    hSmooth.continuousAt.fst.prodMk (hSmooth.continuousAt.snd.sub continuousAt_id)
  have hPlus : Tendsto plus (𝓝 0) (𝓝 q) :=
    (show plus 0 = q by simp [plus, hm, q]) ▸ hPlusC.tendsto
  have hMinus : Tendsto minus (𝓝 0) (𝓝 q) :=
    (show minus 0 = q by simp [minus, hm, q]) ▸ hMinusC.tendsto
  have hLim : Tendsto (fun u => (inv (plus u), inv (minus u))) (𝓝[≠] (0 : ℝ)) (𝓝 (x, x)) :=
    ((hInv.comp hPlus).prodMk_nhds (hInv.comp hMinus)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hLim ?_
  have hmc : ContinuousAt (fun u => (m u, u)) 0 :=
    hSmooth.continuousAt.prodMk continuousAt_id
  have hmc' : Tendsto (fun u => (m u, u)) (𝓝 0) (𝓝 (q, 0)) :=
    (show (m 0, (0 : ℝ)) = (q, 0) from congrArg (fun z => (z, 0)) hm) ▸ hmc.tendsto
  have ht := hmc'.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  filter_upwards [ht.eventually hPair, self_mem_nhdsWithin] with u hu hn
  exact ⟨(hu hn).1, (hu hn).2.mpr rfl⟩

/-- Distinct pairs with equal projection cannot approach a diagonal point
where the projected differential is injective (F l.599–601). -/
theorem notMem_closure_projectionDouble_points {f : M → W} (hf : ContMDiff I Q ∞ f)
    {x : M} (hx : Injective (mfderiv I Q f x)) :
    (x, x) ∉ closure {z : M × M | z.1 ≠ z.2 ∧ f z.1 = f z.2} := by
  let c := chartAt E x
  let p := c x
  have hxC : x ∈ c.source := mem_chart_source E x
  have hp : p ∈ c.target := c.map_source hxC
  have hLocal := contDiffOn_comp_chartAt_symm hf x
  obtain ⟨g, hg, -, hEq⟩ := exists_contDiff_extension_near_compact hLocal c.open_target
    (isCompact_singleton (x := p)) (singleton_subset_iff.mpr hp)
  have hNear : g =ᶠ[𝓝 p] f ∘ c.symm := hEq p (mem_singleton _)
  have hD : Injective (fderiv ℝ g p) := by
    rw [hNear.fderiv_eq, fderiv_comp_chartAt_symm]
    exact hx
  obtain ⟨U, hU, hInj⟩ := (hg.contDiffAt (x := p)).contDiffWithinAt
    |>.exists_nhdsWithin_injOn (by simp) (convex_univ (𝕜 := ℝ)) (mem_univ p)
      uniqueDiffWithinAt_univ (by rwa [fderivWithin_univ])
  have hU' : U ∈ 𝓝 p := by simpa only [nhdsWithin_univ] using hU
  have hAt (y : M) (hy : y = x) :
      ∀ᶠ z in 𝓝 y, z ∈ c.source ∧ c z ∈ U ∧ g (c z) = f z := by
    subst y
    filter_upwards [c.open_source.mem_nhds hxC, (c.continuousAt hxC).tendsto hU',
      (c.continuousAt hxC).tendsto hNear] with z hz hzU hzEq
    exact ⟨hz, hzU, hzEq.trans (congrArg f (c.left_inv hz))⟩
  have hNo : ∀ᶠ z : M × M in 𝓝 (x, x),
      z ∉ {z : M × M | z.1 ≠ z.2 ∧ f z.1 = f z.2} := by
    filter_upwards [(continuous_fst.tendsto (x, x)).eventually (hAt x rfl),
      (continuous_snd.tendsto (x, x)).eventually (hAt x rfl)] with z h₁ h₂ hz
    exact hz.1 (c.injOn h₁.1 h₂.1 (hInj h₁.2.1 h₂.2.1
      (h₁.2.2.trans (hz.2.trans h₂.2.2.symm))))
  intro h
  obtain ⟨z, hn, hz⟩ := mem_closure_iff_nhds.mp h _ hNo
  exact hn hz

omit [IsManifold I ∞ M] in
/-- Local coordinates supplied by the two planar coordinates imply that the
projection retaining movie height is immersive (F l.587–601). -/
theorem injective_projection_mfderiv_of_planar_localDiffeomorph {e : M → V}
    (he : ContMDiff I J ∞ e) {x : M}
    (h : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.1, (e y).1.2.1)) x) :
    Injective (mfderiv I Q (fun y => (e y).1) x) := by
  let π := ContinuousLinearMap.fst ℝ W ℝ
  have hi := h.isInvertible_mfderiv (by simp)
  change (mfderiv I I (projectedPlane ∘ (π ∘ e)) x : E →L[ℝ] E).IsInvertible at hi
  rw [mfderiv_comp x
    (projectedPlane.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0))
    ((π.contDiff.contMDiff.comp he).mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq] at hi
  exact (show Injective (projectedPlane ∘ (mfderiv I Q (π ∘ e) x : E →L[ℝ] W)) from
    hi.bijective.injective).of_comp

omit [IsManifold I ∞ M] in
/-- A constant translation in movie height preserves the transverse branch
equation and translates the height-depth coordinates (F l.587–601). -/
theorem projectionBranch_translateHeight {e g : M → V} {x : M} {v : ℝ}
    (h : g =ᶠ[𝓝 x] fun y => e y + (((0, (0, v)), 0) : V))
    (hCoord : IsLocalDiffeomorphAt I I ∞ (fun y => ((e y).1.2.2, (e y).2)) x)
    (hZero : projectionDepthDerivative e x = 0)
    (hReg : IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative e) x) :
    IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
      projectionDepthDerivative g x = 0 ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
  let d : V := ((0, (0, v)), 0)
  let tr : E ≃ₘ^∞⟮I, I⟯ E :=
    { toEquiv := Equiv.addRight (heightDepth d)
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  have hC : IsLocalDiffeomorphAt I I ∞ (heightDepth ∘ g) x :=
    (IsLocalDiffeomorphAt.comp (hf := hCoord) (hg := tr.isLocalDiffeomorph _)).congr_of_eventuallyEq
      (h.mono fun y hy => by
        change heightDepth (g y) = heightDepth (e y) + heightDepth d
        rw [hy, map_add])
  have hDeriv (L : V →L[ℝ] E) :
      ∀ᶠ y in 𝓝 x, mfderiv I I (L ∘ g) y = mfderiv I I (L ∘ e) y := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    have hL : L ∘ g =ᶠ[𝓝 y] fun z => (L ∘ e) z + L d :=
      hy.mono fun z hz => by
        change L (g z) = L (e z) + L d
        rw [hz, map_add]
    ext u
    exact (mvfderiv_apply_eq_mfderiv_apply (L ∘ g) y u).symm.trans
      ((DFunLike.congr_fun (hL.mvfderiv_eq.trans (mvfderiv_add_const (L ∘ e) (L d) y)) u).trans
        (mvfderiv_apply_eq_mfderiv_apply (L ∘ e) y u))
  have hSlope : projectionDepthDerivative g =ᶠ[𝓝 x] projectionDepthDerivative e := by
    filter_upwards [hDeriv planar, hDeriv heightDepth] with y hp hh
    unfold projectionDepthDerivative
    rw [hp, hh]
    rfl
  exact ⟨hC, hSlope.eq_of_nhds.trans hZero, hReg.congr_of_eventuallyEq hSlope⟩

namespace SphericalCobordism

open SmoothSphericalCrossings

local notation "AllRadii" => (⊤ : TopologicalSpace.Opens ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- On any closed band strictly inside the fitted end collars, a supported
planar perturbation of the actual spherical cobordism makes the branch equation
transverse and the branch set finite. The movie retains its Morse heights,
the isolated Morse fibers, and each full ordered equation on the end collars
(F l.587–605, 1272–1283). -/
theorem exists_projectedShell_with_transverse_branches {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (c₀ c₁ : ℝ) (A : PolePlacement AllRadii)
      (C₀ C₁ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (_ : IsManifold I ∞ M) (F : FlagFamily M),
      1 / 2 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧
      ∀ a b : ℝ, c₀ < a → b < c₁ →
        ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧
          (∀ y ∈ K, y.1.2.2 ∈ Ioo c₀ c₁) ∧ (∀ t y, y ∉ K → Φ (t, y) = y) ∧
          let T := (S.projectedFlagShell A p.point).map Φ.final.toEquiv
          let g := Φ.final ∘ F.embed 0
          let H := fun x => (g x).1.2.2
          let G := fun x => ((g x).1.1, (g x).1.2.1)
          let P := criticalPoints I H ∩ F.core
          let B := {x ∈ F.core ∩ H ⁻¹' Icc a b | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
          g '' F.core = T.carrier ∧ IsMorseOn I H F.core ∧ P.Finite ∧ InjOn H P ∧
          (∀ x ∈ P, IsLocalDiffeomorphAt I I ∞ G x) ∧
          (∀ x ∈ P, ∀ y ∈ F.core, (g y).1 = (g x).1 → y = x) ∧
          (∀ (r : AllRadii), (r : ℝ) ∈ Icc (1 / 2 : ℝ) c₀ → ∀ y,
            let z := sphericalFlagCoordinates (r, C₀ y)
            (z ∈ T.carrier ↔ y ∈ range (point source p)) ∧ T.f z = normalEquation source p y) ∧
          (∀ (r : AllRadii), (r : ℝ) ∈ Icc c₁ 1 → ∀ y,
            let z := sphericalFlagCoordinates (r, C₁ y)
            (z ∈ T.carrier ↔ y ∈ range (point target q)) ∧ T.f z = normalEquation target q y) ∧
          (∀ x ∈ F.core ∩ H ⁻¹' Icc a b,
            (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (g z.1).1 = (g z.2).1} ↔ x ∈ B) ∧
          H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core ∧
          B.Finite ∧ ∀ x ∈ B,
            IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
            projectionDepthDerivative g x = 0 ∧
            IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
  obtain ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, Φ₀, K₀, hlo, hmid, hhi, hK₀, hK₀U,
    hFix₀, hImage, hMorse, hFinite, hDistinct, hLocal, hLeft, hRight, hIsolated, hSat⟩ :=
    S.exists_projectedShell_with_distinct_morse_heights_saturated p q
  let := tM
  let := cM
  let := iM
  let e := Φ₀.final ∘ F.embed 0
  let H := fun x => (e x).1.2.2
  let G := fun x => ((e x).1.1, (e x).1.2.1)
  let P := criticalPoints I H ∩ F.core
  let π := ContinuousLinearMap.fst ℝ W ℝ
  have hs : ContMDiff I J ∞ (F.embed 0) :=
    F.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : Manifold.IsSmoothEmbedding I J ∞ e :=
    Φ₀.final.isSmoothEmbedding_comp (by simp)
      ⟨hs.isImmersion_of_injective_mfderiv (by simp) (F.immersion 0), F.embedding 0⟩
  let := he.isEmbedding.t2Space
  have hFiber (x : M) (hx : x ∈ P) (y : M) (hy : y ∈ F.core)
      (heq : (e y).1 = (e x).1) : y = x := by
    by_contra hn
    obtain ⟨O, _, hxO, hO⟩ := hIsolated x hx {y}ᶜ isClosed_singleton.isOpen_compl
      (Ne.symm hn)
    have hyO : (e y).1 ∈ O := heq.symm ▸ (show (e x).1 ∈ O from hxO)
    exact (hO ⟨hy, hyO⟩) rfl
  refine ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, hlo, hmid, hhi, ?_⟩
  intro a b ha hb
  let D := (π ∘ e) '' P
  let U : Set V := {z | z.1.2.2 ∈ Ioo c₀ c₁} \ π ⁻¹' D
  have hD : IsClosed D := (hFinite.image _).isClosed
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst.snd.snd).sdiff
    (hD.preimage π.continuous)
  let C := F.core ∩ H ⁻¹' Icc a b
  have hC : IsCompact C := F.compact_core.inter_right
    (isClosed_Icc.preimage he.isEmbedding.continuous.fst.snd.snd)
  have hImm (x : M) (hx : x ∈ P) : Injective (mfderiv I Q (π ∘ e) x) :=
    injective_projection_mfderiv_of_planar_localDiffeomorph he.contMDiff (hLocal x hx)
  obtain ⟨Ψ, K₁, hK₁, hK₁U, hFix₁, hHeightDepth, hBranchFinite, hBranches⟩ :=
    exists_relativeTransverseProjectionBranches he hC hU
      (fun x hx hSing => ⟨⟨ha.trans_le hx.2.1, hx.2.2.trans_lt hb⟩,
        fun ⟨y, hy, heq⟩ => hSing (hImm x ((hFiber y hy x hx.1 heq.symm).symm ▸ hy))⟩)
      (fun x hx hSing hCrit => hSing
        (hImm x ⟨mem_criticalPoints_iff_mfderiv_eq_zero.mpr hCrit, hx.1⟩))
  let Φ := Φ₀.trans Ψ
  let g := Φ.final ∘ F.embed 0
  have hΦ : Φ.final = Φ₀.final.trans Ψ.final := Diffeotopy.final_trans _ _
  have hg : g = Ψ.final ∘ e := by
    change (Φ.final ∘ F.embed 0) = _
    rw [hΦ, Diffeomorph.coe_trans]
    rfl
  have hSameHeight : (fun x => (g x).1.2.2) = H := by
    rw [hg]
    funext x
    change (Ψ.final (e x)).1.2.2 = (e x).1.2.2
    rw [Diffeotopy.final_apply]
    exact (hHeightDepth 1 (e x)).1
  have hFix (y : V) (hy : y ∉ U) : Ψ.final y = y :=
    (Diffeotopy.final_apply Ψ y).trans (hFix₁ 1 y (fun hyK => hy (hK₁U hyK)))
  have hFixInv (y : V) (hy : y ∉ U) : Ψ.final.symm y = y :=
    Ψ.final.symm_apply_eq.mpr (hFix y hy).symm
  have hCritOutside (x : M) (hx : x ∈ P) : e x ∉ U :=
    fun h => h.2 (mem_image_of_mem (π ∘ e) hx)
  refine ⟨Φ, K₀ ∪ K₁, hK₀.union hK₁,
    union_subset (fun y hy => hK₀U y hy) (hK₁U.trans sdiff_subset), ?_, ?_⟩
  · intro t y hy
    rw [Diffeotopy.trans_apply, hFix₀ t y (fun h => hy (Or.inl h))]
    exact hFix₁ t y (fun h => hy (Or.inr h))
  dsimp only
  change g '' F.core = _ ∧ _
  rw [hSameHeight]
  refine ⟨?_, hMorse, hFinite, hDistinct, ?_, ?_, ?_, ?_, ?_, hSat, ?_⟩
  · rw [hg, image_comp, hImage]
    change Ψ.final '' (Φ₀.final '' (S.projectedFlagShell A p.point).carrier) =
      Φ.final '' (S.projectedFlagShell A p.point).carrier
    rw [hΦ, Diffeomorph.coe_trans, image_comp]
  · intro x hx
    have hNear : ∀ᶠ y in 𝓝 x, e y ∉ K₁ :=
      ((hK₁.isClosed.isOpen_compl.preimage he.isEmbedding.continuous).eventually_mem
        (fun h => hCritOutside x hx (hK₁U h)))
    apply (hLocal x hx).congr_of_eventuallyEq
    exact hNear.mono fun y hy => by
      change ((g y).1.1, (g y).1.2.1) = _
      rw [show g y = Ψ.final (e y) from congrFun hg y,
        (Diffeotopy.final_apply Ψ (e y)).trans (hFix₁ 1 _ hy)]
      rfl
  · intro x hx y hy hEq
    have hgx : g x = e x := (congrFun hg x).trans (hFix _ (hCritOutside x hx))
    change (g y).1 = (g x).1 at hEq
    have hOutside : g y ∉ U := fun hz => hz.2 (show (g y).1 ∈ D from
      hEq.symm ▸ (hgx.symm ▸ (show (e x).1 ∈ D from mem_image_of_mem (π ∘ e) hx)))
    have hgy : g y = e y := (hFixInv (g y) hOutside).symm.trans
      ((congrArg Ψ.final.symm (congrFun hg y)).trans (Ψ.final.symm_apply_apply _))
    exact hFiber x hx y hy (by simpa only [hgx, hgy] using hEq)
  · intro r hr y
    let z := sphericalFlagCoordinates (r, C₀ y)
    have hf := hFixInv z (fun h => (not_lt_of_ge hr.2) h.1.1)
    have hFinal : Φ.final.symm z = Φ₀.final.symm z := by
      rw [hΦ, Diffeomorph.symm_trans', Diffeomorph.coe_trans]
      exact congrArg Φ₀.final.symm hf
    have h := hLeft r hr y
    simp only [SurfaceData.mem_map_carrier, SurfaceData.map_f] at h ⊢
    change (Φ.final.symm z ∈ (S.projectedFlagShell A p.point).carrier ↔ _) ∧
      (S.projectedFlagShell A p.point).f (Φ.final.symm z) = _
    rwa [hFinal]
  · intro r hr y
    let z := sphericalFlagCoordinates (r, C₁ y)
    have hf := hFixInv z (fun h => (not_lt_of_ge hr.1) h.1.2)
    have hFinal : Φ.final.symm z = Φ₀.final.symm z := by
      rw [hΦ, Diffeomorph.symm_trans', Diffeomorph.coe_trans]
      exact congrArg Φ₀.final.symm hf
    have h := hRight r hr y
    simp only [SurfaceData.mem_map_carrier, SurfaceData.map_f] at h ⊢
    change (Φ.final.symm z ∈ (S.projectedFlagShell A p.point).carrier ↔ _) ∧
      (S.projectedFlagShell A p.point).f (Φ.final.symm z) = _
    rwa [hFinal]
  · have hgSmooth : ContMDiff I J ∞ g := Φ.final.contMDiff.comp hs
    intro x hx
    change (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (g z.1).1 = (g z.2).1} ↔
      x ∈ {x ∈ C | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
    constructor
    · intro h
      exact ⟨hx, fun hInj => notMem_closure_projectionDouble_points
        (π.contDiff.contMDiff.comp hgSmooth) hInj h⟩
    · rw [hg]
      intro hxB
      obtain ⟨hCoord, hZero, hReg⟩ := hBranches x hxB
      exact projectionBranch_mem_closure_double_points (Ψ.final.contMDiff.comp he.contMDiff)
        hCoord hZero hReg
  · let B := {x ∈ C | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
    change B.Finite ∧ ∀ x ∈ B,
      IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
      projectionDepthDerivative g x = 0 ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x
    unfold B
    rw [hg]
    exact ⟨hBranchFinite, hBranches⟩

end SphericalCobordism

end ExoticS4.Movie
