module

public import ExoticS4.Lib.Movie.SphericalCobordismAssembly
public import ExoticS4.Lib.Movie.CutMorse
import ExoticS4.Lib.Movie.DistinctHeightRealization
import ExoticS4.Lib.Movie.MorseProjectionIsolation
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-! # Relative Morse heights on the spherical projection -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function Filter TauCeti
open scoped ContDiff Manifold Topology NNReal

local notation "Ambient" => FlagAmbientSpace
local notation "I" => 𝓘(ℝ, FlagSourcePlane)
local notation "J" => 𝓘(ℝ, FlagAmbientSpace)
local notation "AllRadii" => (⊤ : TopologicalSpace.Opens ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def movieHeight : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ))

private def plane : Ambient →L[ℝ] FlagSourcePlane :=
  let P := ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp P).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp P))

private def planarLift : FlagSourcePlane →L[ℝ] Ambient :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) |>.prod 0

private theorem exists_planar_shear (D : FlagSourcePlane →L[ℝ] Ambient) (hD : Injective D)
    (h₀ : movieHeight.comp D = 0) :
    ∃ w : FlagSourcePlane, ∀ t : ℝ, t ≠ 0 →
      Injective
        ((plane + (ContinuousLinearMap.snd ℝ FlagProjectionSpace ℝ).smulRight (t • w)).comp D) := by
  let P := plane.comp D
  let depth := ContinuousLinearMap.snd ℝ FlagProjectionSpace ℝ
  by_cases hp : Injective P
  · exact ⟨0, fun t _ => by simpa only [smul_zero, ContinuousLinearMap.smulRight_zero, add_zero]
      using hp⟩
  have hRange : LinearMap.range P.toLinearMap ≠ ⊤ := fun h =>
    hp (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h))
  obtain ⟨w, hw⟩ := SetLike.exists_notMem_of_ne_top _ hRange
  refine ⟨w, fun t ht => (injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  have heq : P x + (depth (D x) * t) • w = 0 := by
    simpa only [P, depth, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_smul] using hx
  have hcoeff : depth (D x) * t = 0 := by
    by_contra hn
    have hmem : (depth (D x) * t) • w ∈ LinearMap.range P.toLinearMap := by
      rw [eq_neg_of_add_eq_zero_right heq, ← map_neg]
      exact LinearMap.mem_range_self P.toLinearMap (-x)
    exact hw (((LinearMap.range P.toLinearMap).smul_mem_iff hn).mp hmem)
  have hp₀ : plane (D x) = 0 := by
    simpa only [P, ContinuousLinearMap.comp_apply, hcoeff, zero_smul, add_zero] using heq
  have hx₀ : (D x).1.1 = 0 := congrArg (fun (z : FlagSourcePlane) => z.1) hp₀
  have hy₀ : (D x).1.2.1 = 0 := congrArg (fun (z : FlagSourcePlane) => z.2) hp₀
  have hh₀ : (D x).1.2.2 = 0 := DFunLike.congr_fun h₀ x
  have hd₀ : (D x).2 = 0 := (mul_eq_zero.mp hcoeff).resolve_right ht
  apply hD
  rw [map_zero]
  exact Prod.ext (Prod.ext hx₀ (Prod.ext hy₀ hh₀)) hd₀

private theorem criticalPoints_in_open_of_fixed_exterior
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {e : M → Ambient} (he : Continuous e) {P : Set M}
    {U K : Set Ambient} (hK : IsCompact K) (hKU : K ⊆ U)
    (hregular : criticalPoints I (fun x => movieHeight (e x)) ∩ P ⊆ e ⁻¹' U)
    (φ : Ambient ≃ₘ^∞⟮J, J⟯ Ambient) (hFix : ∀ y ∉ K, φ y = y) :
    criticalPoints I (fun x => movieHeight (φ (e x))) ∩ P ⊆ (φ ∘ e) ⁻¹' U := by
  intro x hx
  by_contra hOut
  have heq : φ (e x) = e x :=
    φ.injective (hFix (φ (e x)) (fun h => hOut (hKU h)))
  have heOut : e x ∉ U := fun hxU => hOut (show φ (e x) ∈ U from heq.symm ▸ hxU)
  have hOutside : ∀ᶠ z in 𝓝 x, e z ∉ K :=
    (hK.isClosed.isOpen_compl.preimage he).mem_nhds
      (show e x ∉ K from fun hz => heOut (hKU hz))
  have hSame : (fun z => movieHeight (φ (e z))) =ᶠ[𝓝 x] (fun z => movieHeight (e z)) :=
    hOutside.mono fun z hz => congrArg movieHeight (hFix (e z) hz)
  exact heOut (hregular ⟨hSame.mem_criticalPoints_iff.mp hx.1, hx.2⟩)

private theorem height_regular_of_segment
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {e : M → Ambient} (he : Manifold.IsSmoothEmbedding I J ∞ e)
    {x : M} {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    {c : ℝ → Ambient} (hc : ContDiff ℝ ∞ c) (hx : c r = e x)
    (hImage : MapsTo c (Icc a b) (range e))
    (hHeight : ∀ t ∈ Icc a b, movieHeight (c t) = t) :
    x ∉ criticalPoints I (fun z => movieHeight (e z)) := by
  classical
  let g (t : ℝ) : M := if ht : t ∈ Icc a b then (hImage ht).choose else x
  have hLift (t : ℝ) (ht : t ∈ Icc a b) : e (g t) = c t := by
    simpa only [g, dite_eq_left ht] using (hImage ht).choose_spec
  have hgx : g r = x := he.isEmbedding.injective ((hLift r hr).trans hx)
  have hgc : ContMDiffWithinAt 𝓘(ℝ) J ∞ (e ∘ g) (Icc a b) r :=
    (hc.contMDiff r).contMDiffWithinAt.congr (fun t ht => hLift t ht) (hLift r hr)
  have hg := he.contMDiffWithinAt_iff_comp.mpr hgc
  have hh : ContMDiff I 𝓘(ℝ) ∞ (fun z => movieHeight (e z)) :=
    movieHeight.contDiff.contMDiff.comp he.contMDiff
  intro hcrit
  have hd := (hh.mdifferentiableAt (x := g r) (by simp)).hasMFDerivAt
  have hz : mfderiv I 𝓘(ℝ) (fun z => movieHeight (e z)) (g r) = 0 :=
    hgx.symm ▸ (mem_criticalPoints_iff_mfderiv_eq_zero.mp hcrit)
  rw [hz] at hd
  have hdg := hd.comp_hasMFDerivWithinAt r (hg.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hd₀ : HasDerivWithinAt (fun t => movieHeight (e (g t))) 0 (Icc a b) r := by
    rw [ContinuousLinearMap.zero_comp] at hdg
    have hF := hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hdg
    change HasFDerivWithinAt (fun t => movieHeight (e (g t))) (0 : ℝ →L[ℝ] ℝ) (Icc a b) r at hF
    simpa only [hasDerivWithinAt_iff_hasFDerivWithinAt, ContinuousLinearMap.toSpanSingleton_zero]
      using hF
  have hd₁ : HasDerivWithinAt (fun t => movieHeight (e (g t))) 1 (Icc a b) r :=
    (hasDerivWithinAt_id r (Icc a b)).congr_of_mem
      (fun t ht => (congrArg movieHeight (hLift t ht)).trans (hHeight t ht)) hr
  have hUnique := uniqueDiffOn_Icc hab r hr
  exact zero_ne_one ((hd₀.derivWithin hUnique).symm.trans (hd₁.derivWithin hUnique))

private theorem height_regular_on_product
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {e : M → Ambient} (he : Manifold.IsSmoothEmbedding I J ∞ e) {K : Set M}
    {T : Set (AllRadii × E3)} (hImage : e '' K = sphericalFlagCoordinates '' T)
    {a b : ℝ} (hab : a < b) (C : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {L : Set E3}
    (hProduct : ∀ (r : AllRadii), (r : ℝ) ∈ Icc a b → ∀ y, (r, C y) ∈ T ↔ y ∈ L)
    {x : M} (hx : x ∈ K) (hBand : movieHeight (e x) ∈ Icc a b) :
    x ∉ criticalPoints I (fun z => movieHeight (e z)) := by
  have hmem : e x ∈ sphericalFlagCoordinates '' T := hImage ▸ mem_image_of_mem e hx
  obtain ⟨⟨r, z⟩, hz, heq⟩ := hmem
  have hHeight : movieHeight (sphericalFlagCoordinates (r, z)) = (r : ℝ) := rfl
  have hr : (r : ℝ) ∈ Icc a b := by simpa only [← heq, hHeight] using hBand
  let c (t : ℝ) : Ambient := ((z 0, z 1, t), z 2)
  have hc : ContDiff ℝ ∞ c :=
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).prodMk contDiff_const
  have hy : C.symm z ∈ L := (hProduct r hr _).mp (by simpa only [C.apply_symm_apply] using hz)
  refine height_regular_of_segment he hab hr hc heq (fun t ht => ?_) (fun _ _ => rfl)
  let s : AllRadii := ⟨t, trivial⟩
  have hsz : (s, z) ∈ T := by
    simpa only [C.apply_symm_apply] using (hProduct s ht (C.symm z)).mpr hy
  have hct : c t ∈ e '' K := hImage.symm ▸ ⟨(s, z), hsz, rfl⟩
  exact image_subset_range e K hct

private theorem exists_relative_distinct_morse_heights
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] [IsManifold I ∞ M]
    {e : M → Ambient} (he : Manifold.IsSmoothEmbedding I J ∞ e)
    {P : Set M} (hP : IsCompact P) {U : Set Ambient} (hU : IsOpen U)
    (hregular : criticalPoints I (fun x => movieHeight (e x)) ∩ P ⊆ e ⁻¹' U) :
    ∃ (Φ : Diffeotopy J ∞ Ambient) (K : Set Ambient), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      IsMorseOn I (fun x => movieHeight (Φ.final (e x))) P ∧
      InjOn (fun x => movieHeight (Φ.final (e x)))
        (criticalPoints I (fun x => movieHeight (Φ.final (e x))) ∩ P) := by
  let := he.isEmbedding.t2Space
  let := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  let v : Ambient := ((0, 0, 1), 0)
  have hv : movieHeight v = 1 := rfl
  let lift : ℝ →L[ℝ] Ambient := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x => movieHeight (e x), movieHeight.contDiff.contMDiff.comp he.contMDiff⟩
  have hf : IsMorseOn I f (P \ e ⁻¹' U) :=
    isMorseOn_iff_criticalPoints.mpr ⟨f.contMDiff.contMDiffOn,
      fun x hx hcrit => (hx.2 (hregular ⟨hcrit, hx.1⟩)).elim⟩
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallRelativeAmbientMorseOn he f hP hU hf (‖lift‖₊ + 1)⁻¹ (by positivity)
  have hsmall : ‖lift‖₊ * k < 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) (zero_le : 0 ≤ k)).trans_lt
      ((lt_inv_mul_iff₀ (by positivity : 0 < ‖lift‖₊ + 1)).mp (by simpa using hk))
  obtain ⟨Φ, hΦ⟩ := exists_displacementDiffeotopy (u := lift ∘ δ)
    (lift.contDiff.comp hδ) (lift.lipschitzWith.comp hδlip) hsmall
  have hfix (t : unitInterval) (y : Ambient) (hy : y ∉ tsupport δ) : Φ (t, y) = y := by
    simp only [hΦ, comp_apply, image_eq_zero_of_notMem_tsupport hy, map_zero, smul_zero, add_zero]
  let g : M → Ambient := Φ.final ∘ e
  have hg := Φ.final.isSmoothEmbedding_comp (by simp) he
  have hgHeight : (fun x => movieHeight (g x)) = (fun x => f x + δ (e x)) := by
    funext x
    simp only [g, comp_apply, Diffeotopy.final_apply, hΦ, Set.Icc.coe_one,
      Real.smoothTransition.one, one_smul, map_add, lift, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, map_smul, hv, smul_eq_mul, mul_one, f, ContMDiffMap.coeFn_mk]
  have hgRegular : criticalPoints I (fun x => movieHeight (g x)) ∩ P ⊆ g ⁻¹' U :=
    criticalPoints_in_open_of_fixed_exterior he.isEmbedding.continuous hδc.isCompact hδs hregular
      Φ.final (fun y hy => by simpa only [Diffeotopy.final_apply] using hfix 1 y hy)
  obtain ⟨Ψ, K, hK, hKU, hΨ, _, _, hm', _, hDistinct, _⟩ :=
    exists_relativeEmbeddedDistinctHeights ⟨g, hg.contMDiff⟩ hg movieHeight v hv hP
      (hgHeight.symm ▸ hm) hU hgRegular finite_empty 1 zero_lt_one
  refine ⟨Φ.trans Ψ, tsupport δ ∪ K, hδc.isCompact.union hK, union_subset hδs hKU, ?_, ?_, ?_⟩
  · intro t y hy
    rw [Diffeotopy.trans_apply, hfix t y (fun h => hy (Or.inl h))]
    exact hΨ t y (fun h => hy (Or.inr h))
  · simpa only [Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply, g, ContMDiffMap.coeFn_mk]
      using hm'
  · simpa only [Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply, g, ContMDiffMap.coeFn_mk]
      using hDistinct

private theorem exists_planar_perturbation_at_height_critical_points
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {e : M → Ambient} (he : Manifold.IsSmoothEmbedding I J ∞ e)
    {P : Set M} (hP : P.Finite) {U : Set Ambient} (hU : IsOpen U)
    (hPU : e '' P ⊆ U) (hcrit : P ⊆ criticalPoints I (fun x => movieHeight (e x))) :
    ∃ (Φ : Diffeotopy J ∞ Ambient) (K : Set Ambient), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ (∀ t y, movieHeight (Φ (t, y)) = movieHeight y) ∧
      ∀ x ∈ P, Injective (mfderiv I I (fun z => plane (Φ.final (e z))) x) := by
  let depth := ContinuousLinearMap.snd ℝ FlagProjectionSpace ℝ
  let D (x : M) := mfderiv I J e x
  have hD (x : M) (hx : x ∈ P) : movieHeight.comp (D x) = 0 := by
    have hz := mem_criticalPoints_iff_mfderiv_eq_zero.mp (hcrit hx)
    rw [show (fun z => movieHeight (e z)) = movieHeight ∘ e from rfl,
      mfderiv_comp x (movieHeight.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0))
        (he.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq] at hz
    exact hz
  choose w hw using fun y : e '' P =>
    exists_planar_shear (D y.property.choose)
      (he.isImmersion.mfderiv_injective (by simp) _) (hD _ y.property.choose_spec.1)
  obtain ⟨u₁, hu₁, hu₁c, hu₁s, hu₁g⟩ :=
    exists_supportedFiniteGerms (hP.image e) hU hPU (fun y => (w y).1)
  obtain ⟨u₂, hu₂, hu₂c, hu₂s, hu₂g⟩ :=
    exists_supportedFiniteGerms (hP.image e) hU hPU (fun y => (w y).2)
  let K := tsupport u₁ ∪ tsupport u₂
  have hK : IsCompact K := hu₁c.isCompact.union hu₂c.isCompact
  let u (y : Ambient) := planarLift (depth y • (u₁ y, u₂ y))
  have hu : ContDiff ℝ ∞ u := planarLift.contDiff.comp (depth.contDiff.smul (hu₁.prodMk hu₂))
  have huK (y : Ambient) (hy : y ∉ K) : u y = 0 := by
    have hzero : (u₁ y, u₂ y) = (0 : FlagSourcePlane) := Prod.ext
      (image_eq_zero_of_notMem_tsupport (f := u₁) (fun h => hy (Or.inl h)))
      (image_eq_zero_of_notMem_tsupport (f := u₂) (fun h => hy (Or.inr h)))
    simp only [u, hzero, smul_zero, map_zero]
  have huc : HasCompactSupport u :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy => by_contra (fun hyK => hy (huK y hyK))) hK.isClosed)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport huc hu (by simp)
  let τ : ℝ≥0 := (L + 1)⁻¹
  have hτ : (τ : ℝ) ≠ 0 := by positivity
  have hLip : ‖(τ : ℝ)‖₊ * L < 1 := by
    rw [NNReal.nnNorm_eq, mul_comm, show τ = (L + 1)⁻¹ from rfl]
    exact (mul_lt_mul_of_pos_right (lt_add_one L) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  obtain ⟨Φ, hΦ⟩ := exists_displacementDiffeotopy
    (hu.const_smul (τ : ℝ)) ((lipschitzWith_smul (τ : ℝ)).comp hL) hLip
  refine ⟨Φ, K, hK, union_subset hu₁s hu₂s, ?_, ?_, ?_⟩
  · intro t y hy
    rw [hΦ, huK y hy]
    simp
  · intro t y
    rw [hΦ, map_add, map_smul, map_smul]
    change movieHeight y + Real.smoothTransition (t : ℝ) • ((τ : ℝ) • 0) = _
    simp
  · intro x hx
    let y : e '' P := ⟨e x, mem_image_of_mem e hx⟩
    have hy : y.property.choose = x := he.isEmbedding.injective y.property.choose_spec.2
    let shear := plane + depth.smulRight ((τ : ℝ) • w y)
    have hNear : (fun z => plane (Φ.final z)) =ᶠ[𝓝 (e x)] shear :=
      ((hu₁g y).and (hu₂g y)).mono fun z hz => by
        change plane (Φ.final z) = shear z
        rw [Diffeotopy.final_apply, hΦ, Set.Icc.coe_one, Real.smoothTransition.one, one_smul,
          map_add, map_smul]
        have hvalue : plane (u z) = depth z • w y :=
          show depth z • (u₁ z, u₂ z) = depth z • w y from
            congrArg (depth z • ·) (Prod.ext hz.1 hz.2)
        rw [hvalue, smul_comm (τ : ℝ) (depth z)]
        rfl
    have hEq := hNear.comp_tendsto (he.isEmbedding.continuous.continuousAt (x := x)).tendsto
    change Injective (mfderiv I I ((fun z => plane (Φ.final z)) ∘ e) x)
    rw [hEq.mfderiv_eq,
      mfderiv_comp x (shear.contDiff.contMDiff.mdifferentiableAt (by simp : ∞ ≠ 0))
        (he.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
    exact (tangentSpaceCast I _ _).injective.comp (hy ▸ hw y (τ : ℝ) hτ)

namespace SphericalCobordism

open SmoothSphericalCrossings

/-- The actual spherical shell admits a compactly supported ambient motion between
its two fitted diagram collars. After the motion its single height has finitely
many nondegenerate critical points with pairwise distinct heights. The planar
coordinates are smooth local coordinates at each critical point. An open
neighborhood of its projection misses all sheets outside any prescribed open
source neighborhood of the critical point. The carrier and the ordered normal
equation of each prescribed diagram are fixed on its collar, including both cuts
(F l.582–605, 1272–1283). -/
theorem exists_projectedShell_with_distinct_morse_heights_saturated {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (c₀ c₁ : ℝ) (A : PolePlacement AllRadii)
      (C₀ C₁ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
      (_ : IsManifold I ∞ M) (F : FlagFamily M)
      (Φ : Diffeotopy J ∞ Ambient) (K : Set Ambient),
      let T := (S.projectedFlagShell A p.point).map Φ.final.toEquiv
      let H := fun x => (Φ.final (F.embed 0 x)).1.2.2
      let G := fun x => ((Φ.final (F.embed 0 x)).1.1, (Φ.final (F.embed 0 x)).1.2.1)
      1 / 2 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧
      IsCompact K ∧ (∀ y ∈ K, y.1.2.2 ∈ Ioo c₀ c₁) ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (Φ.final ∘ F.embed 0) '' F.core = T.carrier ∧
      IsMorseOn I H F.core ∧ (criticalPoints I H ∩ F.core).Finite ∧
      InjOn H (criticalPoints I H ∩ F.core) ∧
      (∀ x ∈ criticalPoints I H ∩ F.core, IsLocalDiffeomorphAt I I ∞ G x) ∧
      (∀ (r : AllRadii), (r : ℝ) ∈ Icc (1 / 2 : ℝ) c₀ → ∀ y,
        let z := sphericalFlagCoordinates (r, C₀ y)
        (z ∈ T.carrier ↔ y ∈ range (point source p)) ∧ T.f z = normalEquation source p y) ∧
      (∀ (r : AllRadii), (r : ℝ) ∈ Icc c₁ 1 → ∀ y,
        let z := sphericalFlagCoordinates (r, C₁ y)
        (z ∈ T.carrier ↔ y ∈ range (point target q)) ∧ T.f z = normalEquation target q y) ∧
      (∀ x ∈ criticalPoints I H ∩ F.core, ∀ W : Set M, IsOpen W → x ∈ W →
        ∃ V : Set FlagProjectionSpace, IsOpen V ∧ (Φ.final (F.embed 0 x)).1 ∈ V ∧
          F.core ∩ (fun y => (Φ.final (F.embed 0 y)).1) ⁻¹' V ⊆ W) ∧
      H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core := by
  obtain ⟨c₀, a, b, c₁, _, A, C₀, C₁, hlo, ha, hab, hb, hhi, _, hAvoid, h₀, h₁, _⟩ :=
    S.exists_projectedShell_with_fixed_diagrams p q
  have hmiddle : c₀ < c₁ := ha.trans (hab.trans hb)
  obtain ⟨M, tM, cM, iM, F, _, himage, hSaturated⟩ :=
    S.exists_stationary_projection_saturated A p.point (a := 1 / 2) (b := 1) le_rfl le_rfl hAvoid
  let := tM
  let := cM
  let := iM
  let e := F.embed 0
  have hSmooth : ContMDiff I J ∞ e :=
    F.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : Manifold.IsSmoothEmbedding I J ∞ e :=
    ⟨hSmooth.isImmersion_of_injective_mfderiv (by simp) (F.immersion 0), F.embedding 0⟩
  let T₀ := S.projectedShell A p.point
  have hImage : e '' F.core = sphericalFlagCoordinates '' T₀.carrier := by
    change F.embed 0 '' F.core = _
    rw [himage, show {z ∈ T₀.carrier | (z.1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1} = T₀.carrier from
      Subset.antisymm (fun _ hz => hz.1) (fun _ hz => ⟨hz, hz.1⟩)]
  let U := movieHeight ⁻¹' Ioo c₀ c₁
  have hregular : criticalPoints I (fun x => movieHeight (e x)) ∩ F.core ⊆ e ⁻¹' U := by
    rintro x ⟨hcrit, hx⟩
    obtain ⟨z, hz, hzEq⟩ := show e x ∈ sphericalFlagCoordinates '' T₀.carrier from
      hImage ▸ mem_image_of_mem e hx
    have ht : movieHeight (e x) ∈ Icc (1 / 2 : ℝ) 1 := by
      rw [← hzEq]
      exact hz.1
    by_contra h
    rcases not_and_or.mp (show ¬ (c₀ < movieHeight (e x) ∧ movieHeight (e x) < c₁)
      from h) with hLeft | hRight
    · exact height_regular_on_product he hImage hlo C₀
        (fun r hr y => (h₀ r hr y).1) hx ⟨ht.1, le_of_not_gt hLeft⟩ hcrit
    · exact height_regular_on_product he hImage hhi C₁
        (fun r hr y => (h₁ r hr y).1) hx ⟨le_of_not_gt hRight, ht.2⟩ hcrit
  have hU : IsOpen U := isOpen_Ioo.preimage movieHeight.continuous
  obtain ⟨Φ₀, K₀, hK₀, hK₀U, hFix₀, hm, hDistinct⟩ :=
    exists_relative_distinct_morse_heights he F.compact_core hU hregular
  let e₀ := Φ₀.final ∘ e
  let H₀ := fun x => movieHeight (e₀ x)
  let P := criticalPoints I H₀ ∩ F.core
  have he₀ := Φ₀.final.isSmoothEmbedding_comp (by simp) he
  have hP : P.Finite := finite_criticalPoints_inter_of_isMorseOn
    (movieHeight.contDiff.contMDiff.comp he₀.contMDiff) F.compact_core hm
  have hPU : e₀ '' P ⊆ U := by
    rw [image_subset_iff]
    exact criticalPoints_in_open_of_fixed_exterior he.isEmbedding.continuous hK₀ hK₀U hregular
      Φ₀.final (fun y hy => by simpa only [Diffeotopy.final_apply] using hFix₀ 1 y hy)
  obtain ⟨Ψ, K₁, hK₁, hK₁U, hFix₁, hHeight, hInjective⟩ :=
    exists_planar_perturbation_at_height_critical_points he₀ hP hU hPU inter_subset_left
  let Ξ := Φ₀.trans Ψ
  let e₁ := Ξ.final ∘ e
  have he₁ := Ξ.final.isSmoothEmbedding_comp (by simp) he
  let K' := K₀ ∪ K₁
  have hK' := hK₀.union hK₁
  have hK'U := union_subset hK₀U hK₁U
  have hFix' (t : unitInterval) (y : Ambient) (hy : y ∉ K') : Ξ (t, y) = y := by
    rw [Diffeotopy.trans_apply, hFix₀ t y (fun h => hy (Or.inl h))]
    exact hFix₁ t y (fun h => hy (Or.inr h))
  have hHeightEq : (fun x => movieHeight (e₁ x)) = H₀ := by
    funext x
    simpa only [Ξ, e₁, Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply,
      Diffeotopy.final_apply, H₀, e₀] using hHeight 1 (Φ₀.final (e x))
  have hLocal (x : M) (hx : x ∈ P) :
      IsLocalDiffeomorphAt I I ∞ (fun z => plane (e₁ z)) x := by
    have hInj : Injective (mfderiv I I (fun z => plane (e₁ z)) x) := by
      have hPlanarEq : (fun z => plane (e₁ z)) = fun z => plane (Ψ.final (e₀ z)) := by
        funext z
        change plane ((Φ₀.trans Ψ).final (e z)) = _
        rw [Diffeotopy.final_trans, Diffeomorph.coe_trans]
        rfl
      exact hPlanarEq.symm ▸ hInjective x hx
    exact isLocalDiffeomorphAt_of_injective_mfderiv
      (plane.contDiff.contMDiff.comp he₁.contMDiff).contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) hInj rfl
  have hPU' : e₁ '' (criticalPoints I (fun x => movieHeight (e₁ x)) ∩ F.core) ⊆ U :=
    image_subset_iff.mpr (criticalPoints_in_open_of_fixed_exterior he.isEmbedding.continuous
      hK' hK'U hregular Ξ.final
      (fun y hy => by simpa only [Diffeotopy.final_apply] using hFix' 1 y hy))
  obtain ⟨Ω, K₂, hK₂, hK₂U, hFix₂, hm₂, hCrit₂, hDistinct₂, hLocal₂, hUnique₂⟩ :=
    exists_relativeMorseProjectionIsolation he₁ F.compact_core hU
      (hHeightEq.symm ▸ hm) hPU' (hHeightEq.symm ▸ hDistinct)
      (fun x hx => hLocal x (by
        change x ∈ criticalPoints I (fun z => movieHeight (e₁ z)) ∩ F.core at hx
        rwa [hHeightEq] at hx))
  let Φ := Ξ.trans Ω
  let K := K' ∪ K₂
  have hK := hK'.union hK₂
  have hKU := union_subset hK'U hK₂U
  have hFix (t : unitInterval) (y : Ambient) (hy : y ∉ K) : Φ (t, y) = y := by
    rw [Diffeotopy.trans_apply, hFix' t y (fun h => hy (Or.inl h))]
    exact hFix₂ t y (fun h => hy (Or.inr h))
  have hMoved (x : M) : Φ.final (F.embed 0 x) = Ω.final (e₁ x) := by
    rw [show Φ = Ξ.trans Ω from rfl, Diffeotopy.final_trans, Diffeomorph.coe_trans]
    rfl
  have hMorse : IsMorseOn I (fun x => (Φ.final (F.embed 0 x)).1.2.2) F.core := by
    simpa only [hMoved] using hm₂
  have hCritical : criticalPoints I (fun x => (Φ.final (F.embed 0 x)).1.2.2) ∩ F.core = P := by
    change _ = criticalPoints I H₀ ∩ F.core
    simp only [hMoved, ← hHeightEq]
    exact hCrit₂
  let T := (S.projectedFlagShell A p.point).map Φ.final.toEquiv
  have hFinal (z : Ambient) (hz : z ∉ U) : Φ.final.symm z = z := by
    have hFixed : Φ.final z = z := by
      simpa only [Diffeotopy.final_apply] using hFix 1 z (fun h => hz (hKU h))
    exact (congrArg Φ.final.symm hFixed).symm.trans (Φ.final.symm_apply_apply z)
  have hCollar (z : AllRadii × E3) (hz : sphericalFlagCoordinates z ∉ U) :
      (sphericalFlagCoordinates z ∈ T.carrier ↔ z ∈ T₀.carrier) ∧
      T.f (sphericalFlagCoordinates z) = T₀.f z := by
    have hfixed : Φ.final.toEquiv.symm (sphericalFlagCoordinates z) =
        sphericalFlagCoordinates z := hFinal _ hz
    simpa only [T, SurfaceData.mem_map_carrier, SurfaceData.map_f, hfixed] using
      S.projectedFlagShell_at A p.point z
  refine ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, Φ, K, hlo, hmiddle, hhi, hK, hKU, hFix,
    ?_, hMorse, hCritical.symm ▸ hP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, hImage, ← S.projectedFlagShell_carrier]
    rfl
  · simpa only [hMoved] using hDistinct₂
  · simpa only [hMoved] using hLocal₂
  · intro r hr y
    have h := hCollar (r, C₀ y) (fun hz => (not_lt_of_ge hr.2) hz.1)
    exact ⟨h.1.trans (h₀ r hr y).1, h.2.trans (h₀ r hr y).2⟩
  · intro r hr y
    have h := hCollar (r, C₁ y) (fun hz => (not_lt_of_ge hr.1) hz.2)
    exact ⟨h.1.trans (h₁ r hr y).1, h.2.trans (h₁ r hr y).2⟩
  · intro x hx W hW hxW
    let π := fun z => (Φ.final (F.embed 0 z)).1
    have hπ : Continuous π :=
      continuous_fst.comp (Φ.final.continuous.comp he.isEmbedding.continuous)
    refine ⟨(π '' (F.core \ W))ᶜ, ((F.compact_core.diff hW).image hπ).isClosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨y, ⟨hy, hyW⟩, heq⟩
      have hx' : x ∈ criticalPoints I (fun z => (Ω.final (e₁ z)).1.2.2) ∩ F.core := by
        simpa only [hMoved] using hx
      have heq' : (Ω.final (e₁ y)).1 = (Ω.final (e₁ x)).1 := by
        simpa only [π, hMoved] using heq
      exact hyW ((hUnique₂ x hx' y hy heq').symm ▸ hxW)
    · intro y hy
      by_contra hyW
      exact hy.2 (mem_image_of_mem π ⟨hy.1, hyW⟩)
  · intro x hx
    apply hSaturated
    by_contra hOutside
    have hFixed : Φ.final (F.embed 0 x) = F.embed 0 x :=
      (Diffeotopy.final_apply Φ _).trans (hFix 1 _ (fun hk => hOutside
        ⟨hlo.le.trans (hKU hk).1.le, (hKU hk).2.le.trans hhi.le⟩))
    exact hOutside (by simpa only [mem_preimage, hFixed] using hx)

/-- Relative Morse projection with the original ordered diagram germs at both
collars (F l.582–605, 1272–1283). -/
theorem exists_projectedShell_with_distinct_morse_heights {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (c₀ c₁ : ℝ) (A : PolePlacement AllRadii)
      (C₀ C₁ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
      (_ : IsManifold I ∞ M) (F : FlagFamily M)
      (Φ : Diffeotopy J ∞ Ambient) (K : Set Ambient),
      let T := (S.projectedFlagShell A p.point).map Φ.final.toEquiv
      let H := fun x => (Φ.final (F.embed 0 x)).1.2.2
      let G := fun x => ((Φ.final (F.embed 0 x)).1.1, (Φ.final (F.embed 0 x)).1.2.1)
      1 / 2 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧
      IsCompact K ∧ (∀ y ∈ K, y.1.2.2 ∈ Ioo c₀ c₁) ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (Φ.final ∘ F.embed 0) '' F.core = T.carrier ∧
      IsMorseOn I H F.core ∧ (criticalPoints I H ∩ F.core).Finite ∧
      InjOn H (criticalPoints I H ∩ F.core) ∧
      (∀ x ∈ criticalPoints I H ∩ F.core, IsLocalDiffeomorphAt I I ∞ G x) ∧
      (∀ (r : AllRadii), (r : ℝ) ∈ Icc (1 / 2 : ℝ) c₀ → ∀ y,
        let z := sphericalFlagCoordinates (r, C₀ y)
        (z ∈ T.carrier ↔ y ∈ range (point source p)) ∧ T.f z = normalEquation source p y) ∧
      (∀ (r : AllRadii), (r : ℝ) ∈ Icc c₁ 1 → ∀ y,
        let z := sphericalFlagCoordinates (r, C₁ y)
        (z ∈ T.carrier ↔ y ∈ range (point target q)) ∧ T.f z = normalEquation target q y) ∧
      (∀ x ∈ criticalPoints I H ∩ F.core, ∀ W : Set M, IsOpen W → x ∈ W →
        ∃ V : Set FlagProjectionSpace, IsOpen V ∧ (Φ.final (F.embed 0 x)).1 ∈ V ∧
          F.core ∩ (fun y => (Φ.final (F.embed 0 y)).1) ⁻¹' V ⊆ W) := by
  obtain ⟨c₀, c₁, A, C₀, C₁, M, top, charts, smooth, F, Φ, K, ha, hab, hb, hK,
    hsupp, hfix, hcarrier, hMorse, hfinite, hdistinct, hcoords, h₀, h₁, hisolate, _⟩ :=
    S.exists_projectedShell_with_distinct_morse_heights_saturated p q
  exact ⟨c₀, c₁, A, C₀, C₁, M, top, charts, smooth, F, Φ, K, ha, hab, hb, hK,
    hsupp, hfix, hcarrier, hMorse, hfinite, hdistinct, hcoords, h₀, h₁, hisolate⟩

end SphericalCobordism

end ExoticS4.Movie
