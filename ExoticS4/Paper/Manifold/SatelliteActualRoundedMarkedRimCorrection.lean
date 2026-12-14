import ExoticS4.Paper.Manifold.SatelliteActualRoundedRimHalfRectangles
import ExoticS4.Paper.Manifold.SatelliteRimPatchMarkedTransfer

/-!
# Supported correction of the marked comparison along a regular rounded rim

Reparametrize one rectangle in a normalized pair of pants to obtain a marked
boundary homeomorphism that is a local diffeomorphism near a closed rim arc.
Paper X, §2.2, lines 649–656 and §2.4, lines 860–875, describes the marking.
The signed-depth coordinates and the supported correction are constructions of the formalization.
-/

open TauCeti Set Filter Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas DrilledTube

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance actualRoundedMarkedRimChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness of the compact bar atlas (Paper X, §2.4, lines 861–867). -/
local instance actualRoundedMarkedRimManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, §2.4, lines 861–867). -/
local instance actualRoundedMarkedRimBoundary (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Given the rescaled boundary formula on the chosen pair of pants, a regular
angular interval on which the exponential is injective, and a smooth angular
cutoff vanishing near the interval endpoints and equal to one on the core,
reparametrize one closed rectangle of the marked
boundary comparison. The replacement preserves every cuff parametrization. The
original rectangle has the prescribed outer seam parametrization. Over the central
subrectangle the new parametrization rescales the signed depth by a positive
constant in smooth wall coordinates (Paper X, §2.2, lines 649–656 and §2.4,
lines 860–875). -/
theorem exists_actual_rounded_marked_rim_correction (p : ℕ) (hp : Odd p) (e : Bool)
    (i : Fin 2) (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp)))
    (hM : ∀ z : planarPants, physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hinj : InjOn Circle.exp (Icc l u))
    (hreg : ∀ θ ∈ Icc l u,
      if decide (i = 1) then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (A Z d c : ℝ), l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < d ∧ d < R ∧ 0 < c ∧
      ∃ (old new : ClosedRimRectangle A Z (-d) d → planarPants)
        (native : ClosedRimRectangle A Z (-d) d → fullOuterSeamDomain)
        (B : ℝ × ℝ → planarPants),
        Nonempty (MarkedRimPatchComparison p hp i e M old new native) ∧
        IsOpen (markedRimPatch i old) ∧
        (∀ q, M (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q)) ∧
        (∀ q, ∃ x ∈ Ioo l u, (native q).val = (Circle.exp x, q.val.2)) ∧
        (∀ x ∈ Icc L U, ∀ t : ℝ, |t| ≤ d / 4 → ∃ q,
          (native q).val = (Circle.exp x, t) ∧ new q = B (x, c * t) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (x, c * t)) := by
  obtain ⟨B, F, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, hchart, hstraight, hdata⟩ :=
    exists_actual_rimPatch_straight_branches_chart p hp e (decide (i = 1)) n s E h₀ h₁
      hl hLU hu hreg hη hηv hzl hzu hcore hR
  obtain ⟨J, hJ, himg⟩ := hchart hinj
  have hF : F ∈ ({F, id} : Set _) := by simp
  have hI : id ∈ ({F, id} : Set _) := by simp
  obtain ⟨O, K, P, hP, hbd, hinv⟩ := exists_rimPatch_pasted_halfRectangles hd hstraight
    (fun v hv ↦ by
      have Hend := (hdata v hv).2.1 F hF
      have Hwall := (hdata v hv).2.1 id hI
      exact ⟨Hend.2.1.mpr, Hend.1.depth_neg.mpr, Hwall.1.depth_pos.mpr⟩)
  let Q := ClosedRimRectangle A Z (-d) d
  have hPv (q : Q) : P q ∈ Icc l u ×ˢ Icc (-d) d :=
    ⟨Ioo_subset_Icc_self (hP q).1.1, (hP q).1.2⟩
  have ho (q : Q) : O.paste q ∈ J.source := by
    rw [(hP q).2.2.1]
    split_ifs
    · exact (himg _ (hPv q)).2
    · exact (himg _ (hPv q)).1
  let z : Q := ⟨((A + Z) / 2, 0), ⟨by linarith, by linarith⟩, by linarith, hd.le⟩
  have hz : z ∈ RimRectangleInterior A Z (-d) d := by
    exact ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩, neg_lt_zero.mpr hd, hd⟩
  have heq := (rimRectangle_embeddings_common_image O.paste K.paste
    O.paste_closedEmbedding.isEmbedding K.paste_closedEmbedding.isEmbedding
    (O.paste_openInterior (neg_lt_zero.mpr hd) hd)
    (K.paste_openInterior (neg_lt_zero.mpr hd) hd) hbd
    ⟨z.val, ⟨z, hz, O.paste_zero z rfl⟩, ⟨z, hz, K.paste_zero z rfl⟩⟩).2
  have hn (q : Q) : K.paste q ∈ J.source := by
    obtain ⟨v, hv⟩ := heq.symm ▸ (mem_range_self q : K.paste q ∈ range K.paste)
    exact hv ▸ ho v
  choose native hnv hsrc hneg hpos using (fun q : Q ↦ (hdata (P q) (hPv q)).2.2)
  have hreplacement (q : Q) :
      fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E (native q) =
      J (O.paste q) := by
    rw [(hJ _ (ho q)).1, (hP q).2.2.1]
    split_ifs with h
    · exact hneg q ((hP q).2.1.trans_le h)
    · exact hpos q ((le_of_not_ge h).trans_eq (hP q).2.1.symm)
  refine ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, J ∘ O.paste, J ∘ K.paste, native, B,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply nonempty_markedRimPatchComparison_of_halfRectangles (hAL.trans (hLU.trans_lt hUZ))
      (neg_lt_zero.mpr hd) hd O K J ho hn hbd
    intro q
    rw [← hreplacement q]
    exact fullOuterSeamPantsReplacement_marks p hp e n s i E M hM (hsrc q)
  · apply isOpen_markedRimPatch
    rw [Function.comp_def, ← image_image (J : ℝ × ℝ → planarPants) O.paste]
    exact J.isOpen_image_of_subset_source (O.paste_openInterior (neg_lt_zero.mpr hd) hd)
      (by rintro _ ⟨q, _, rfl⟩; exact ho q)
  · intro q
    change M (pantsInclusion i (J (O.paste q))) = _
    rw [← hreplacement q]
    exact fullOuterSeamPantsReplacement_marks p hp e n s i E M hM (hsrc q)
  · intro q
    exact ⟨_, (hP q).1.1, (hnv q).trans (congrArg (fun t ↦ (Circle.exp (P q).1, t)) (hP q).2.1)⟩
  · intro x hx t ht
    have hv : (x, t) ∈ Icc l u ×ˢ Icc (-d) d :=
      ⟨⟨hl.le.trans hx.1, hx.2.trans hu.le⟩, abs_le.mp (ht.trans (by linarith))⟩
    have H := (hdata (x, t) hv).2.1
    have hm : (if t ≤ 0 then (F (x, t)).1 else x) ∈ Icc A Z := by
      split_ifs
      · exact Ioo_subset_Icc_self ((H F hF).2.2.2.1 hx)
      · exact ⟨hAL.le.trans hx.1, hx.2.trans hUZ.le⟩
    let q : Q := ⟨(_, t), hm, hv.2⟩
    have he : P q = (x, t) := hinv _ hv hm
    have hk : K.paste q = (x, c * t) := by
      rw [(hP q).2.2.2, he]
      split_ifs
      · exact (H F hF).2.2.2.2 hx ht
      · exact (H id hI).2.2.2.2 hx ht
    refine ⟨q, by simpa only [he] using hnv q, ?_, ?_⟩
    · exact (hJ _ (hn q)).1.trans (congrArg B hk)
    · exact hk ▸ (hJ _ (hn q)).2

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas DrilledTube
open private cover cover_local from ExoticS4.Paper.Manifold.SatelliteUniformRoundedRimCoordinates

/-- Given a common parametrization of the central rectangle in which the source
rescales signed depth by a positive constant in smooth wall coordinates, the
corrected comparison is a local diffeomorphism at the preimage of each outer
seam point over the open central rectangle (Paper X, §2.2, lines 649–656 and
§2.4, lines 860–875). -/
theorem MarkedRimPatchComparison.local_of_affine_depth_scaling
    {p : ℕ} {hp : Odd p} {e : Bool} {i : Fin 2}
    {M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp))}
    {A Z L U d c : ℝ} (hc : 0 < c)
    {old new : ClosedRimRectangle A Z (-d) d → planarPants}
    {native : ClosedRimRectangle A Z (-d) d → fullOuterSeamDomain}
    (C : MarkedRimPatchComparison p hp i e M old new native)
    {B : ℝ × ℝ → planarPants}
    (hcore : ∀ x ∈ Icc L U, ∀ t : ℝ, |t| ≤ d / 4 → ∃ q,
      (native q).val = (Circle.exp x, t) ∧ new q = B (x, c * t) ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (x, c * t))
    {x t : ℝ} (hx : x ∈ Ioo L U) (ht : |t| < d / 4)
    (w : fullOuterSeamDomain) (hw : w.val = (Circle.exp x, t)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
      (C.homeomorph.symm (fullOuterSeamMap p hp e w)) := by
  let V : TopologicalSpace.Opens (ℝ × ℝ) :=
    ⟨Ioo L U ×ˢ Ioo (-(d / 4)) (d / 4), isOpen_Ioo.prod isOpen_Ioo⟩
  let v : V := ⟨(x, t), hx, abs_lt.mp ht⟩
  choose ψ hψ hN hB using (fun q : V ↦ hcore q.val.1 (Ioo_subset_Icc_self q.property.1)
    q.val.2 (abs_lt.mpr q.property.2).le)
  have he : native (ψ v) = w := Subtype.ext ((hψ v).trans hw.symm)
  rw [← he]
  apply C.local_of_param ψ v
  · let scale : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
    let S := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr scale
    have H := (isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) v).comp
      (hg := S.toDiffeomorph.isLocalDiffeomorph v.val)
    have hS (z : ℝ × ℝ) : S z = (z.1, c * z.2) := by simp [S, scale, mul_comm]
    have HB : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (S v.val) := hS v.val ▸ hB v
    exact (H.comp (hg := HB)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (hN q).trans (congrArg B (hS q.val).symm))
  · let f := native ∘ ψ
    let j := (Subtype.val : fullOuterSeamDomain → Circle × ℝ)
    have H := (isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) v).comp
      (hg := cover_local v.val)
    have hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (j ∘ f) v :=
      H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ hψ q)
    exact IsLocalDiffeomorphAt.of_comp_left (f := j) hf
      (isLocalDiffeomorph_subtype_val («I» := (𝓡 1).prod 𝓘(ℝ, ℝ)) (n := ∞) (f v))
      (IsInducing.subtypeVal.continuousAt_iff.2 hf.contMDiffAt.continuousAt)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas DrilledTube

/-- Given the rescaled boundary formula on the chosen pair of pants, a regular
angular interval on which the exponential is injective, and a smooth angular
cutoff equal to zero near the interval endpoints and one near the closed core,
modify the marked boundary comparison on one open rim patch. The comparison
agrees with the original on the complement and at every phase of all three cuffs.
The original image of the patch lies in the prescribed open angular interval
with bounded signed depth. The corrected comparison is a local diffeomorphism
at the preimages of seam points of sufficiently small signed depth over the
closed core, including its endpoints (Paper X, §2.2, lines 649–656 and §2.4,
lines 860–875). -/
theorem exists_actual_rounded_single_rim_patch (p : ℕ) (hp : Odd p) (e : Bool)
    (i : Fin 2) (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    (M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp)))
    (hM : ∀ z : planarPants, physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hinj : InjOn Circle.exp (Icc l u))
    (hreg : ∀ θ ∈ Icc l u,
      if decide (i = 1) then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, ∀ᶠ y in 𝓝 x, η y = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (M' : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp))) (patch : Set MarkedSurface)
      (d : ℝ), IsOpen patch ∧ 0 < d ∧ d < R ∧ EqOn M' M patchᶜ ∧
        (∀ j w, M' (markedCuff j w) = M (markedCuff j w)) ∧
        (∀ z ∈ patch, ∃ (x : ℝ) (w : fullOuterSeamDomain), x ∈ Ioo l u ∧ |w.val.2| ≤ d ∧
          w.val.1 = Circle.exp x ∧ M z = fullOuterSeamMap p hp e w) ∧
        ∀ x ∈ Icc L U, ∀ (t : ℝ) (w : fullOuterSeamDomain), |t| < d / 4 →
          w.val = (Circle.exp x, t) → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M'
            (M'.symm (fullOuterSeamMap p hp e w)) := by
  obtain ⟨r, hr, hL⟩ := Metric.mem_nhds_iff.mp (hcore L ⟨le_rfl, hLU⟩)
  obtain ⟨k, hk, hU⟩ := Metric.mem_nhds_iff.mp (hcore U ⟨hLU, le_rfl⟩)
  let a := min r (L - l) / 2
  let b := min k (u - U) / 2
  have ha : 0 < a := half_pos (lt_min hr (sub_pos.mpr hl))
  have hb : 0 < b := half_pos (lt_min hk (sub_pos.mpr hu))
  have ha' : a < min r (L - l) := half_lt_self (lt_min hr (sub_pos.mpr hl))
  have hb' : b < min k (u - U) := half_lt_self (lt_min hk (sub_pos.mpr hu))
  have har := ha'.trans_le (min_le_left ..)
  have hal := ha'.trans_le (min_le_right ..)
  have hbk := hb'.trans_le (min_le_left ..)
  have hbu := hb'.trans_le (min_le_right ..)
  have he (x : ℝ) (hx : x ∈ Icc (L - a) (U + b)) : η x = 1 := by
    rcases lt_or_ge x L with h | h
    · apply hL
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1]
    rcases le_or_gt x U with h' | h'
    · exact (hcore x ⟨h, h'⟩).self_of_nhds
    · apply hU
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.2]
  obtain ⟨A, Z, d, c, _, _, _, _, hd, hdR, hc, old, new, native, B, ⟨C⟩,
    hpatch, hseam, hcoordinates, hcore'⟩ :=
    exists_actual_rounded_marked_rim_correction p hp e i n s E h₀ h₁ M hM
      (show l < L - a by linarith) (show L - a ≤ U + b by linarith) (show U + b < u by linarith)
      hinj hreg hη hηv hzl hzu he hR
  let patch := markedRimPatch i old
  refine ⟨C.homeomorph, patch, d, ?_, hd, hdR, C.outside, C.cuff, ?_, ?_⟩
  · exact hpatch
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, heq⟩ := hcoordinates q
    exact ⟨x, native q, hx, by rw [heq]; exact abs_le.mpr q.property.2,
      congrArg Prod.fst heq, hseam q⟩
  · intro x hx t w ht hw
    exact C.local_of_affine_depth_scaling hc hcore'
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ht w hw

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
