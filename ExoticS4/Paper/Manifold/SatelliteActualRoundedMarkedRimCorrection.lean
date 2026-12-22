import ExoticS4.Paper.Manifold.SatelliteActualRoundedRimHalfRectangles
import ExoticS4.Paper.Manifold.SatelliteRimPatchMarkedTransfer
import ExoticS4.Paper.Manifold.SatelliteAngularCutoffDisplacement
import Mathlib.Topology.MetricSpace.Thickening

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

open private cover_local from ExoticS4.Paper.Manifold.SatelliteUniformRoundedRimCoordinates
open private local_of_jacobian from ExoticS4.Paper.Manifold.SatelliteNontriangularRectangleEmbedding
open private openWallPantsInclusion_local from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal

/-- Given the lifted angular and signed-depth formula for a seam parametrization
on an open set, it is a local diffeomorphism (Paper X, §2.4, lines 860–875). -/
private theorem outerSeamParam_local {V : TopologicalSpace.Opens (ℝ × ℝ)} (v : V)
    {f : V → fullOuterSeamDomain}
    (hf : ∀ w : V, (f w).val = (Circle.exp w.val.1, w.val.2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ f v := by
  let j := (Subtype.val : fullOuterSeamDomain → Circle × ℝ)
  have H := (isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) v).comp
    (hg := cover_local v.val)
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (j ∘ f) v :=
    H.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
  exact IsLocalDiffeomorphAt.of_comp_left (f := j) h
    (isLocalDiffeomorph_subtype_val («I» := (𝓡 1).prod 𝓘(ℝ, ℝ)) (n := ∞) (f v))
    (IsInducing.subtypeVal.continuousAt_iff.2 h.contMDiffAt.continuousAt)

/-- Given the lifted angular coordinates on a closed rim rectangle, the original
and compressed parametrizations agree near a boundary point in the relative topology.
The angular cutoff vanishes near each angular side, and the depth cutoff is
constant near the extremal depths (Paper X, §2.4, lines 860–875). -/
private theorem rimPatch_eventuallyEq_at_boundary {l u A Z d c ε : ℝ} (hd : 0 < d)
    (hε : 0 < ε) {η : ℝ → ℝ} {F : (ℝ × ℝ) → ℝ × ℝ}
    (hside : ∀ v ∈ Icc l u ×ˢ Icc (-d) d, ∀ T ∈ ({F, id} : Set _),
      |(T v).1 - A| < ε ∨ |(T v).1 - Z| < ε → η v.1 = 0)
    {O K P : ClosedRimRectangle A Z (-d) d → ℝ × ℝ}
    (hPv : ∀ q, P q ∈ Icc l u ×ˢ Icc (-d) d) (hphase : ∀ q, (O q).1 = q.val.1)
    (hP : ∀ q, (P q).2 = q.val.2 ∧
      O q = (if q.val.2 ≤ 0 then F (P q) else P q) ∧
      K q = (if q.val.2 ≤ 0 then angularCompressLift c (angularCutoffDepth (d / 4) η) F (P q)
        else angularCompressLift c (angularCutoffDepth (d / 4) η) id (P q)))
    {q : ClosedRimRectangle A Z (-d) d}
    (hq : q.val ∉ OpenRimRectangle A Z (-d) d) : O =ᶠ[𝓝 q] K := by
  let Q := ClosedRimRectangle A Z (-d) d
  have hF : F ∈ ({F, id} : Set _) := by simp
  have hI : id ∈ ({F, id} : Set _) := by simp
  have hcoord : q.val.1 = A ∨ q.val.1 = Z ∨ q.val.2 = -d ∨ q.val.2 = d := by
    by_contra! h
    exact hq ⟨⟨lt_of_le_of_ne q.property.1.1 h.1.symm, lt_of_le_of_ne q.property.1.2 h.2.1⟩,
      lt_of_le_of_ne q.property.2.1 h.2.2.1.symm, lt_of_le_of_ne q.property.2.2 h.2.2.2⟩
  have hfst : Continuous (fun r : Q ↦ r.val.1) := continuous_fst.comp continuous_subtypeVal
  have hsnd : Continuous (fun r : Q ↦ r.val.2) := continuous_snd.comp continuous_subtypeVal
  have hnear : ∀ᶠ r : Q in 𝓝 q,
      |r.val.1 - A| < ε ∨ |r.val.1 - Z| < ε ∨ d / 2 < |r.val.2| := by
    rcases hcoord with h | h | h | h
    · exact (((hfst.continuousAt.sub continuousAt_const).abs).eventually_lt
        continuousAt_const (by simpa [h] using hε)).mono fun _ hv ↦ Or.inl hv
    · exact (((hfst.continuousAt.sub continuousAt_const).abs).eventually_lt
        continuousAt_const (by simpa [h] using hε)).mono fun _ hv ↦ Or.inr (Or.inl hv)
    · exact (continuousAt_const.eventually_lt hsnd.continuousAt.abs
        (by rw [h, abs_neg, abs_of_pos hd]; linarith)).mono fun _ hv ↦ Or.inr (Or.inr hv)
    · exact (continuousAt_const.eventually_lt hsnd.continuousAt.abs
        (by rw [h, abs_of_pos hd]; linarith)).mono fun _ hv ↦ Or.inr (Or.inr hv)
  filter_upwards [hnear] with r hr
  have hcompress (T : (ℝ × ℝ) → ℝ × ℝ) (hT : T ∈ ({F, id} : Set _))
      (hTr : (T (P r)).1 = r.val.1) :
      angularCompressLift c (angularCutoffDepth (d / 4) η) T (P r) = T (P r) := by
    rcases hr with hr | hr | hr
    · exact angularCompressLift_cutoff_zero _ _ _ _ _
        (hside _ (hPv r) T hT (Or.inl (hTr.symm ▸ hr)))
    · exact angularCompressLift_cutoff_zero _ _ _ _ _
        (hside _ (hPv r) T hT (Or.inr (hTr.symm ▸ hr)))
    · apply angularCompressLift_cutoff_outer _ _ _ _ _ (by positivity)
      rw [(hP r).1]
      linarith
  have hphase' := hphase r
  rw [(hP r).2.1] at hphase' ⊢
  rw [(hP r).2.2]
  by_cases h : r.val.2 ≤ 0
  · simp only [ite_eq_left h] at hphase' ⊢
    exact (hcompress F hF hphase').symm
  · simp only [ite_eq_right h] at hphase' ⊢
    exact (hcompress id hI hphase').symm

/-- Given an open parametrization of the normalized pants with the original
signed seam formula, the original marked comparison is a local diffeomorphism
at the corresponding preimage (Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
private theorem originalMarkedComparison_local_of_param
    (p : ℕ) (hp : Odd p) (e : Bool) (i : Fin 2) (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ)
    (M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp)))
    (hM : ∀ z : planarPants, physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    {V : TopologicalSpace.Opens (ℝ × ℝ)} (v : V)
    (w : V → fullOuterSeamDomain) (hw : ∀ z, (w z).val = (Circle.exp z.val.1, z.val.2))
    (hws : ∀ z, w z ∈ (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E).source)
    (f : V → planarPants) (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f v)
    (hformula : ∀ z, fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E (w z) = f z) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M (M.symm (fullOuterSeamMap p hp e (w v))) := by
  let G (z : V) := pantsInclusion i (f z)
  have hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G v :=
    hf.comp (hg := openWallPantsInclusion_local i (f v))
  have hmarks (z : V) : M (G z) = fullOuterSeamMap p hp e (w z) := by
    change M (pantsInclusion i (f z)) = fullOuterSeamMap p hp e (w z)
    rw [← hformula z]
    exact fullOuterSeamPantsReplacement_marks p hp e n s i E M hM (hws z)
  have hMG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (M ∘ G) v := by
    apply ((outerSeamParam_local v hw).comp
      (hg := fullOuterSeamMap_local p hp e (w v))).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall hmarks
  rw [← hmarks v, M.symm_apply_apply]
  exact IsLocalDiffeomorphAt.of_comp_right (f := M) (e := G) hMG hG

/-- Given a nonzero signed depth, there is an open neighborhood on the same
side of the seam (Paper X, §2.4, lines 860–875). -/
private theorem exists_signedDepth_neighborhood {t : ℝ} (ht : t ≠ 0) :
    ∃ S : Set ℝ, IsOpen S ∧ t ∈ S ∧ ∀ {y : ℝ}, y ∈ S → (y ≤ 0 ↔ t ≤ 0) := by
  by_cases h : t ≤ 0
  · refine ⟨Iio 0, isOpen_Iio, lt_of_le_of_ne h ht, fun {y} hy ↦ ?_⟩
    simp [h, (show y < 0 from hy).le]
  · refine ⟨Ioi 0, isOpen_Ioi, lt_of_not_ge h, fun {y} hy ↦ ?_⟩
    simp [h, not_le.mpr (show 0 < y from hy)]

/-- On a compact metric domain, sufficiently close points map into a prescribed open
neighborhood of the diagonal (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
private theorem exists_dist_lt_for_open_diagonal {E Y : Type*}
    [PseudoMetricSpace E] [TopologicalSpace Y] {S : Set E} (hS : IsCompact S)
    {f : E → Y} (hf : ContinuousOn f S) {W : Set (Y × Y)} (hW : IsOpen W)
    (hdiag : ∀ y, (y, y) ∈ W) :
    ∃ ε > 0, ∀ {x y}, x ∈ S → y ∈ S → dist x y < ε → (f x, f y) ∈ W := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let g : S → Y := fun x ↦ f x.val
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  let D : Set (S × S) := range (fun x : S ↦ (x, x))
  let V : Set (S × S) := (fun z : S × S ↦ (g z.1, g z.2)) ⁻¹' W
  have hD : IsCompact D := isCompact_range (continuous_id.prodMk continuous_id)
  have hV : IsOpen V := hW.preimage ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd))
  have hDV : D ⊆ V := by
    rintro _ ⟨x, rfl⟩
    exact hdiag (g x)
  obtain ⟨ε, hε, hsub⟩ := hD.exists_thickening_subset_open hV hDV
  refine ⟨ε, hε, fun {x y} hx hy hxy ↦ ?_⟩
  let a : S := ⟨x, hx⟩
  let b : S := ⟨y, hy⟩
  have h : (a, b) ∈ V := hsub (Metric.mem_thickening_iff.mpr ⟨(a, a), mem_range_self a, by
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist b a), dist_comm]
    exact hxy⟩)
  exact h

/-- The signed branch formulas give smooth local inverses on both closed half
rectangles at nonzero depth. At a rectangle edge, the ambient germ transfers
local invertibility to the corrected comparison
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
private theorem actualMarkedRim_local_at_nonzero_depth
    (p : ℕ) (hp : Odd p) (e : Bool) (i : Fin 2) (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ)
    (M : MarkedSurface ≃ₜ ↥((𝓡∂ 3).boundary (Bar p hp)))
    (hM : ∀ z : planarPants, physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    {l u A Z d c : ℝ} {η : ℝ → ℝ} {F : (ℝ × ℝ) → ℝ × ℝ} {B : ℝ × ℝ → planarPants}
    {O K : RimHalfRectangleEmbeddings A Z (-d) d} {P : ClosedRimRectangle A Z (-d) d → ℝ × ℝ}
    {J : OpenPartialHomeomorph (ℝ × ℝ) planarPants}
    {native : ClosedRimRectangle A Z (-d) d → fullOuterSeamDomain}
    (C : MarkedRimPatchComparison p hp i e M (J ∘ O.paste) (J ∘ K.paste) native)
    (hphase : ∀ q, (O.paste q).1 = q.val.1)
    (hP : ∀ q, P q ∈ Ioo l u ×ˢ Icc (-d) d ∧ (P q).2 = q.val.2 ∧
      O.paste q = (if q.val.2 ≤ 0 then F (P q) else P q) ∧
      K.paste q = (if q.val.2 ≤ 0 then angularCompressLift c (angularCutoffDepth (d / 4) η) F (P q)
        else angularCompressLift c (angularCutoffDepth (d / 4) η) id (P q)))
    (hinv : ∀ (v) (hv : v ∈ Icc l u ×ˢ Icc (-d) d)
      (h : (if v.2 ≤ 0 then (F v).1 else v.1) ∈ Icc A Z),
      P ⟨((if v.2 ≤ 0 then (F v).1 else v.1), v.2), h, hv.2⟩ = v)
    (hJ : ∀ v ∈ J.source, J v = B v ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v)
    (ho : ∀ q, O.paste q ∈ J.source) (hn : ∀ q, K.paste q ∈ J.source)
    {X Y : Set (ℝ × ℝ)} (hX : IsOpen X) (hRX : Icc l u ×ˢ Icc (-d) d ⊆ X)
    (hbranches : ∀ v ∈ X, ∀ T ∈ ({F, id} : Set _),
      ContDiffAt ℝ ∞ T v ∧ 0 < jacobian (fderiv ℝ T v) ∧ AngularCompressionOn (d / 4) c η T v)
    (hY : IsOpen Y) (hRY : Icc l u ×ˢ Icc (-d) d ⊆ Y)
    (hcal : ∀ v ∈ Y, ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
      q ∈ (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E).source ∧
      (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E q = B (F v)) ∧
      (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E q = B v))
    (hnv : ∀ q, (native q).val = (Circle.exp (P q).1, (P q).2))
    (hgerm : ∀ q, q.val ∉ OpenRimRectangle A Z (-d) d →
      BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp e (native q))) :
    ∀ q, q.val.2 ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M (M.symm (fullOuterSeamMap p hp e (native q))) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
        (C.homeomorph.symm (fullOuterSeamMap p hp e (native q))) := by
  let Q := ClosedRimRectangle A Z (-d) d
  have hPv (q : Q) : P q ∈ Icc l u ×ˢ Icc (-d) d :=
    ⟨Ioo_subset_Icc_self (hP q).1.1, (hP q).1.2⟩
  have holdLocal (q : Q) (ht : q.val.2 ≠ 0) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M
        (M.symm (fullOuterSeamMap p hp e (native q))) := by
    obtain ⟨S, hS, hqS, hsign⟩ := exists_signedDepth_neighborhood ht
    let T : (ℝ × ℝ) → ℝ × ℝ := if q.val.2 ≤ 0 then F else id
    have hT : T ∈ ({F, id} : Set _) := by
      dsimp [T]
      split <;> simp
    let V : TopologicalSpace.Opens (ℝ × ℝ) :=
      ⟨Y ∩ (univ ×ˢ S), hY.inter (isOpen_univ.prod hS)⟩
    let v : V := ⟨P q, hRY (hPv q), mem_univ _, (hP q).2.1.symm ▸ hqS⟩
    choose w hw hws hwneg hwpos using (fun z : V ↦ hcal z.val z.property.1)
    have hwv : w v = native q := Subtype.ext ((hw v).trans (hnv q).symm)
    have hformula (z : V) :
        fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E (w z) = B (T z.val) := by
      by_cases h : q.val.2 ≤ 0
      · simpa [T, h] using hwneg z ((hsign z.property.2.2).mpr h)
      · have hz : ¬z.val.2 ≤ 0 := fun hz ↦ h ((hsign z.property.2.2).mp hz)
        simpa [T, h] using hwpos z (le_of_not_ge hz)
    have hO : O.paste q = T (P q) := by
      rw [(hP q).2.2.1]
      by_cases h : q.val.2 ≤ 0 <;> simp [T, h]
    have hTdiff := local_of_jacobian hX
      (fun z hz ↦ (hbranches z hz T hT).1.contDiffWithinAt) (hRX (hPv q))
      (hbranches _ (hRX (hPv q)) T hT).2.1
    have hB := (hJ _ (ho q)).2
    rw [hO] at hB
    let f (z : V) := B (T z.val)
    have hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f v :=
      ((isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) v).comp
        (hg := hTdiff)).comp (hg := hB)
    rw [← hwv]
    exact originalMarkedComparison_local_of_param p hp e i n s E M hM v w hw hws f hf hformula
  intro q ht
  refine ⟨holdLocal q ht, ?_⟩
  by_cases hq : q.val ∈ OpenRimRectangle A Z (-d) d
  swap
  · exact (hgerm q hq).isLocalDiffeomorphAt_iff.mp (holdLocal q ht)
  obtain ⟨S, hS, hqS, hsign⟩ := exists_signedDepth_neighborhood ht
  let T : (ℝ × ℝ) → ℝ × ℝ := if q.val.2 ≤ 0 then F else id
  have hT : T ∈ ({F, id} : Set _) := by
    dsimp [T]
    split <;> simp
  let N := angularCompressLift c (angularCutoffDepth (d / 4) η) T
  have hNdiff : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ N (P q) :=
    AngularCompressionOn.localDiffeomorphAt (fun w hw ↦ (hbranches w hw T hT).2.2)
      hX (hRX (hPv q))
  have hOld (r : Q) (hr : r.val.2 ∈ S) : O.paste r = T (P r) := by
    rw [(hP r).2.2.1]
    by_cases h : q.val.2 ≤ 0 <;> simp [T, h, hsign hr]
  have hNew (r : Q) (hr : r.val.2 ∈ S) : K.paste r = N (P r) := by
    rw [(hP r).2.2.2]
    by_cases h : q.val.2 ≤ 0 <;> simp [N, T, h, hsign hr]
  have hTcont : ContinuousOn T X := fun w hw ↦
    (hbranches w hw T hT).1.continuousAt.continuousWithinAt
  let V : TopologicalSpace.Opens (ℝ × ℝ) :=
    ⟨(Ioo l u ×ˢ (Ioo (-d) d ∩ S)) ∩ (X ∩ T ⁻¹' (Ioo A Z ×ˢ (univ : Set ℝ))),
      (isOpen_Ioo.prod (isOpen_Ioo.inter hS)).inter
        (hTcont.isOpen_inter_preimage hX (isOpen_Ioo.prod isOpen_univ))⟩
  let v : V := ⟨P q, ⟨(hP q).1.1, by rw [(hP q).2.1]; exact ⟨hq.2, hqS⟩⟩,
    hRX (hPv q), ⟨by rw [← hOld q hqS, hphase q]; exact hq.1, mem_univ _⟩⟩
  have hv (w : V) : w.val ∈ Icc l u ×ˢ Icc (-d) d :=
    ⟨Ioo_subset_Icc_self w.property.1.1, Ioo_subset_Icc_self w.property.1.2.1⟩
  let ψ (w : V) : Q := ⟨((T w.val).1, w.val.2),
    Ioo_subset_Icc_self w.property.2.2.1, (hv w).2⟩
  have hpψ (w : V) : P (ψ w) = w.val := by
    have he : (if w.val.2 ≤ 0 then (F w.val).1 else w.val.1) = (T w.val).1 := by
      by_cases h : q.val.2 ≤ 0 <;> simp [T, h, hsign w.property.1.2.2]
    simpa only [he] using hinv w.val (hv w) (he.symm ▸ (ψ w).property.1)
  have hψv : ψ v = q :=
    Subtype.ext (Prod.ext ((congrArg Prod.fst (hOld q hqS)).symm.trans (hphase q)) (hP q).2.1)
  have hs (w : V) : (ψ w).val.2 ∈ S := w.property.1.2.2
  have hnative : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (native ∘ ψ) v :=
    outerSeamParam_local v (fun w ↦ by
      change (native (ψ w)).val = (Circle.exp w.val.1, w.val.2)
      rw [hnv, hpψ])
  have hval := isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) v
  have hJnew := (hJ _ (hn q)).2
  rw [hNew q hqS] at hJnew
  have hnew : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ((J ∘ K.paste) ∘ ψ) v := by
    apply ((hval.comp (hg := hNdiff)).comp (hg := hJnew)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun w ↦ by
      change J (K.paste (ψ w)) = B (N w.val)
      rw [(hJ _ (hn (ψ w))).1, hNew (ψ w) (hs w), hpψ w]
  have hNewLocal := C.local_of_param ψ v hnew hnative
  rwa [hψv] at hNewLocal

/-- Given a rescaled marked boundary comparison, a cutoff on a regular rim arc, and an
open neighborhood of the diagonal, reparametrize one rectangle while preserving the cuff
maps. The original rectangle has the prescribed outer seam parametrization. The corrected
parametrization rescales signed depth by a positive constant in smooth wall coordinates on
the central subrectangle. The edges parametrize the frontier and the two comparisons agree as germs
over the edges. They are local diffeomorphisms at the preimages of the same intrinsic seam
points throughout the closed rectangle at nonzero depth. The parametrizations agree at zero depth.
Both ordered pairs of their images under the reference comparison lie in the prescribed open
neighborhood of the diagonal (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_rounded_marked_rim_correction_small_displacement
    (p : ℕ) (hp : Odd p) (e : Bool)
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
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R)
    {V : Set (↥((𝓡∂ 3).boundary (Bar p hp)) × ↥((𝓡∂ 3).boundary (Bar p hp)))}
    (hV : IsOpen V) (hdiag : ∀ y, (y, y) ∈ V) :
    ∃ (A Z d c : ℝ), l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < d ∧ d < R ∧ 0 < c ∧
      ∃ (old new : ClosedRimRectangle A Z (-d) d → planarPants)
        (native : ClosedRimRectangle A Z (-d) d → fullOuterSeamDomain)
        (B : ℝ × ℝ → planarPants),
        ∃ C : MarkedRimPatchComparison p hp i e M old new native,
        IsOpen (markedRimPatch i old) ∧
        (∀ q, q.val.2 = 0 → old q = new q) ∧
        (∀ q, M (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q)) ∧
        (∀ q, ∃ x ∈ Ioo l u, (native q).val = (Circle.exp x, q.val.2)) ∧
        (∀ x ∈ Icc L U, ∀ t : ℝ, |t| ≤ d / 4 → ∃ q,
          (native q).val = (Circle.exp x, t) ∧ new q = B (x, c * t) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (x, c * t)) ∧
        (∀ q, let y := M (pantsInclusion i (old q))
          let y' := M (pantsInclusion i (new q))
          (y, y') ∈ V ∧ (y', y) ∈ V) ∧
        frontier (markedRimPatch i old) =
          (pantsInclusion i ∘ old) '' (RimRectangleInterior A Z (-d) d)ᶜ ∧
        (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d →
          BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp e (native q))) ∧
        ∀ q, q.val.2 ≠ 0 →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M
            (M.symm (fullOuterSeamMap p hp e (native q))) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp e (native q))) := by
  obtain ⟨B, F, A, Z, D, c, hlA, hAL, hUZ, hZu, hD, hDR, hc, hchart, hwidth⟩ :=
    exists_actual_rimPatch_straight_branches_for_small_widths
      p hp e (decide (i = 1)) n s E h₀ h₁ hl hLU hu hreg hη hηv hzl hzu hcore hR
  obtain ⟨J, hJ, himg⟩ := hchart hinj
  have hF : F ∈ ({F, id} : Set _) := by simp
  have hI : id ∈ ({F, id} : Set _) := by simp
  let S := Icc l u ×ˢ Icc (-D) D
  let K₀ := S ∪ F '' S
  let f := M ∘ pantsInclusion i ∘ J
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨_, ⟨_, _, hRS, hbranchesD⟩, _⟩ := hwidth D hD le_rfl
  have hcontF : ContinuousOn F S := fun v hv ↦
    (hbranchesD v (hRS hv) F hF).1.continuousAt.continuousWithinAt
  have hK₀ : IsCompact K₀ := hS.union (hS.image_of_continuousOn hcontF)
  have hK₀J : K₀ ⊆ J.source := union_subset (fun v hv ↦ (himg v hv).1)
    (image_subset_iff.mpr fun v hv ↦ (himg v hv).2)
  have hf : ContinuousOn f K₀ :=
    (M.continuous.comp (isOpenEmbedding_pantsInclusion i).continuous).comp_continuousOn
      (J.continuousOn.mono hK₀J)
  obtain ⟨ε, hε, hclose⟩ := exists_dist_lt_for_open_diagonal hK₀ hf hV hdiag
  obtain ⟨δF, hδF, _, hsmallF⟩ :=
    exists_angularCompressLift_cutoff_dist_lt isCompact_Icc hD hcontF c hε η (fun x _ ↦ hηv x)
  obtain ⟨δI, hδI, _, hsmallI⟩ :=
    exists_angularCompressLift_cutoff_dist_lt (C := Icc l u) isCompact_Icc hD continuousOn_id
      c hε η (fun x _ ↦ hηv x)
  let d := min (min δF δI) D
  have hd : 0 < d := lt_min (lt_min hδF hδI) (hD)
  have hdD : d ≤ D := min_le_right ..
  have hdR : d < R := hdD.trans_lt hDR
  have hdF : d ≤ δF := (min_le_left ..).trans (min_le_left ..)
  have hdI : d ≤ δI := (min_le_left ..).trans (min_le_right ..)
  obtain ⟨hstraight, ⟨X, hX, hRX, hbranches⟩, hdata, ⟨εside, hεside, hside⟩, ⟨Y, hY, hRY, hcal⟩⟩ :=
    hwidth d hd hdD
  obtain ⟨O, K, P, hphase, hP, hbd, hinv⟩ := exists_rimPatch_pasted_branches hd hstraight
    (fun v hv ↦ by
      have Hend := (hdata v hv).2.1 F hF
      have Hwall := (hdata v hv).2.1 id hI
      exact ⟨Hend.2.1.mpr, Hend.1.depth_neg.mpr, Hwall.1.depth_pos.mpr⟩)
  let Q := ClosedRimRectangle A Z (-d) d
  have hPv (q : Q) : P q ∈ Icc l u ×ˢ Icc (-d) d :=
    ⟨Ioo_subset_Icc_self (hP q).1.1, (hP q).1.2⟩
  have hPvD (q : Q) : P q ∈ S :=
    ⟨(hPv q).1, abs_le.mp ((abs_le.mpr (hPv q).2).trans hdD)⟩
  have hOV (q : Q) : O.paste q ∈ K₀ := by
    rw [(hP q).2.2.1]
    split_ifs
    · exact Or.inr (mem_image_of_mem F (hPvD q))
    · exact Or.inl (hPvD q)
  have ho (q : Q) : O.paste q ∈ J.source := hK₀J (hOV q)
  let z : Q := ⟨((A + Z) / 2, 0), ⟨by linarith, by linarith⟩, by linarith, hd.le⟩
  have hz : z ∈ RimRectangleInterior A Z (-d) d := by
    exact ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩, neg_lt_zero.mpr hd, hd⟩
  have heq := (rimRectangle_embeddings_common_image O.paste K.paste
    O.paste_closedEmbedding.isEmbedding K.paste_closedEmbedding.isEmbedding
    (O.paste_openInterior (neg_lt_zero.mpr hd) hd)
    (K.paste_openInterior (neg_lt_zero.mpr hd) hd) hbd
    ⟨z.val, ⟨z, hz, O.paste_zero z rfl⟩, ⟨z, hz, K.paste_zero z rfl⟩⟩).2
  have hKV (q : Q) : K.paste q ∈ K₀ := by
    obtain ⟨v, hv⟩ := heq.symm ▸ (mem_range_self q : K.paste q ∈ range K.paste)
    exact hv ▸ hOV v
  have hn (q : Q) : K.paste q ∈ J.source := hK₀J (hKV q)
  have hsmall (q : Q) : dist (K.paste q) (O.paste q) < ε := by
    rw [(hP q).2.2.1, (hP q).2.2.2]
    by_cases h : q.val.2 ≤ 0
    · simp only [ite_eq_left h]
      exact hsmallF _ _ ⟨(hPv q).1, abs_le.mp ((abs_le.mpr (hPv q).2).trans hdF)⟩
    · simp only [ite_eq_right h]
      exact hsmallI _ _ ⟨(hPv q).1, abs_le.mp ((abs_le.mpr (hPv q).2).trans hdI)⟩
  choose native hnv hsrc hneg hpos using (fun q : Q ↦ (hdata (P q) (hPv q)).2.2)
  have hreplacement (q : Q) :
      fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E (native q) = J (O.paste q) := by
    rw [(hJ _ (ho q)).1, (hP q).2.2.1]
    split_ifs with h
    · exact hneg q ((hP q).2.1.trans_le h)
    · exact hpos q ((le_of_not_ge h).trans_eq (hP q).2.1.symm)
  have hmark (q : Q) : M (pantsInclusion i (J (O.paste q))) =
      fullOuterSeamMap p hp e (native q) := by
    rw [← hreplacement q]
    exact fullOuterSeamPantsReplacement_marks p hp e n s i E M hM (hsrc q)
  obtain ⟨C⟩ := nonempty_markedRimPatchComparison_of_halfRectangles
    (hAL.trans (hLU.trans_lt hUZ)) (neg_lt_zero.mpr hd) hd O K J ho hn hbd hmark
  obtain ⟨hemb, himage⟩ := rimPatch_comp_openPartialHomeomorph J O.paste
    O.paste_closedEmbedding.isEmbedding (O.paste_openInterior (neg_lt_zero.mpr hd) hd) ho
  have hpatch := isOpen_markedRimPatch i _ himage
  have hfrontier := frontier_markedRimPatch (hAL.trans (hLU.trans_lt hUZ))
    ((neg_lt_zero.mpr hd).trans hd) i hemb hpatch
  have hgerm (q : Q) (hq : q.val ∉ OpenRimRectangle A Z (-d) d) :
      BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp e (native q)) := by
    apply C.germEq_at_seam hemb hmark
    filter_upwards [rimPatch_eventuallyEq_at_boundary hd hεside hside hPv hphase
      (fun r ↦ (hP r).2) hq] with r hr
    exact congrArg J hr
  refine ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, J ∘ O.paste, J ∘ K.paste, native, B,
    C, hpatch, fun q hq ↦ congrArg J ((O.paste_zero q hq).trans (K.paste_zero q hq).symm),
    hmark, ?_, ?_, ?_, hfrontier, hgerm, ?_⟩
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
  · intro q
    have hdist : dist (O.paste q) (K.paste q) < ε := by
      rw [dist_comm (O.paste q) (K.paste q)]
      exact hsmall q
    exact ⟨hclose (hOV q) (hKV q) hdist, hclose (hKV q) (hOV q) (hsmall q)⟩
  · exact actualMarkedRim_local_at_nonzero_depth p hp e i n s E M hM C hphase hP
      hinv hJ ho hn hX hRX hbranches hY hRY hcal hnv hgerm

/-- Given a rescaled marked boundary comparison and a cutoff on a regular rim arc,
reparametrize one rectangle while preserving the cuff maps. The
original rectangle has the prescribed outer seam parametrization, and the corrected one
rescales signed depth by a positive constant in smooth wall coordinates on the central
subrectangle. The edges parametrize the frontier and the two comparisons agree as germs
over the edges. They are local diffeomorphisms at the preimages of the same intrinsic seam
points throughout the closed rectangle at nonzero depth. The parametrizations agree at zero depth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_rounded_marked_rim_correction_with_edge_germs_and_zero_trace
    (p : ℕ) (hp : Odd p) (e : Bool)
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
        ∃ C : MarkedRimPatchComparison p hp i e M old new native,
        IsOpen (markedRimPatch i old) ∧
        (∀ q, q.val.2 = 0 → old q = new q) ∧
        (∀ q, M (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q)) ∧
        (∀ q, ∃ x ∈ Ioo l u, (native q).val = (Circle.exp x, q.val.2)) ∧
        (∀ x ∈ Icc L U, ∀ t : ℝ, |t| ≤ d / 4 → ∃ q,
          (native q).val = (Circle.exp x, t) ∧ new q = B (x, c * t) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (x, c * t)) ∧
        frontier (markedRimPatch i old) =
          (pantsInclusion i ∘ old) '' (RimRectangleInterior A Z (-d) d)ᶜ ∧
        (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d →
          BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp e (native q))) ∧
        ∀ q, q.val.2 ≠ 0 →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M
            (M.symm (fullOuterSeamMap p hp e (native q))) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp e (native q))) := by
  obtain ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, C,
    hpatch, hzero, hmark, hguard, hcore, _, hfrontier, hedge, hlocal⟩ :=
    exists_actual_rounded_marked_rim_correction_small_displacement
      p hp e i n s E h₀ h₁ M hM hl hLU hu hinj hreg hη hηv hzl hzu hcore hR
      isOpen_univ (fun _ ↦ mem_univ _)
  exact ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, C,
    hpatch, hzero, hmark, hguard, hcore, hfrontier, hedge, hlocal⟩

/-- Given a rescaled marked boundary comparison and a cutoff on a regular rim arc,
reparametrize one rectangle while preserving every cuff parametrization. The original rectangle
has the prescribed outer seam parametrization. Over the central subrectangle the
new parametrization rescales the signed depth by a positive constant in smooth
wall coordinates. The four edges parametrize the frontier of the open patch.
The comparisons have equal germs at the preimages of the same intrinsic seam
point on each angular and outer depth edge. They are local
diffeomorphisms at those preimages throughout the closed rectangle at nonzero depth
(Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
theorem exists_actual_rounded_marked_rim_correction_with_edge_germs
    (p : ℕ) (hp : Odd p) (e : Bool)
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
        ∃ C : MarkedRimPatchComparison p hp i e M old new native,
        IsOpen (markedRimPatch i old) ∧
        (∀ q, M (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q)) ∧
        (∀ q, ∃ x ∈ Ioo l u, (native q).val = (Circle.exp x, q.val.2)) ∧
        (∀ x ∈ Icc L U, ∀ t : ℝ, |t| ≤ d / 4 → ∃ q,
          (native q).val = (Circle.exp x, t) ∧ new q = B (x, c * t) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (x, c * t)) ∧
        frontier (markedRimPatch i old) =
          (pantsInclusion i ∘ old) '' (RimRectangleInterior A Z (-d) d)ᶜ ∧
        (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d →
          BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp e (native q))) ∧
        ∀ q, q.val.2 ≠ 0 →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M
            (M.symm (fullOuterSeamMap p hp e (native q))) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp e (native q))) := by
  obtain ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, C,
    hpatch, _, hrest⟩ :=
    exists_actual_rounded_marked_rim_correction_with_edge_germs_and_zero_trace
      p hp e i n s E h₀ h₁ M hM hl hLU hu hinj hreg hη hηv hzl hzu hcore hR
  exact ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, C, hpatch, hrest⟩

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
  obtain ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, C,
    hpatch, hmark, hcoordinates, hcore', _, _, _⟩ :=
    exists_actual_rounded_marked_rim_correction_with_edge_germs p hp e i n s E h₀ h₁ M hM
      hl hLU hu hinj hreg hη hηv hzl hzu hcore hR
  exact ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, ⟨C⟩,
    hpatch, hmark, hcoordinates, hcore'⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas DrilledTube
open private cover_local from ExoticS4.Paper.Manifold.SatelliteUniformRoundedRimCoordinates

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

/-- Given a regular lifted rim arc and an angular cutoff equal to one near the
closed core, one marked replacement preserves the forward and inverse germs
along the frontier of its patch. Both comparisons are local diffeomorphisms
at nonzero signed depth on the closed rectangle, and the replacement is a
local diffeomorphism over the central seam, including at depth zero
(Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
theorem exists_actual_rounded_single_rim_patch_with_edge_germs (p : ℕ) (hp : Odd p) (e : Bool)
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
    ∃ (A Z d : ℝ), l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < d ∧ d < R ∧
      ∃ (old new : ClosedRimRectangle A Z (-d) d → planarPants)
        (native : ClosedRimRectangle A Z (-d) d → fullOuterSeamDomain),
        ∃ C : MarkedRimPatchComparison p hp i e M old new native,
        IsOpen (markedRimPatch i old) ∧
        (∀ q, M (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q)) ∧
        (∀ q, ∃ x ∈ Ioo l u, (native q).val = (Circle.exp x, q.val.2)) ∧
        frontier (markedRimPatch i old) =
          (pantsInclusion i ∘ old) '' (RimRectangleInterior A Z (-d) d)ᶜ ∧
        (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d →
          BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp e (native q)) ∧
          M.symm =ᶠ[𝓝 (fullOuterSeamMap p hp e (native q))] C.homeomorph.symm) ∧
        (∀ q, q.val.2 ≠ 0 →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ M
            (M.symm (fullOuterSeamMap p hp e (native q))) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp e (native q)))) ∧
        ∀ x ∈ Icc L U, ∀ (t : ℝ) (w : fullOuterSeamDomain), |t| < d / 4 →
          w.val = (Circle.exp x, t) → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp e w)) := by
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
  obtain ⟨A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, old, new, native, B, C,
      hpatch, hseam, hcoordinates, hcore', hfrontier, hgerm, hdepth⟩ :=
    exists_actual_rounded_marked_rim_correction_with_edge_germs p hp e i n s E h₀ h₁ M hM
      (show l < L - a by linarith) (show L - a ≤ U + b by linarith) (show U + b < u by linarith)
      hinj hreg hη hηv hzl hzu he hR
  exact ⟨A, Z, d, hlA, by linarith, by linarith, hZu, hd, hdR, old, new, native, C,
    hpatch, hseam, hcoordinates, hfrontier,
    fun q hq ↦ ⟨hgerm q hq, (hgerm q hq).symm_eventuallyEq⟩, hdepth,
    fun x hx t w ht hw ↦ C.local_of_affine_depth_scaling hc hcore'
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ht w hw⟩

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
  obtain ⟨A, Z, d, _, _, _, _, hd, hdR, old, new, native, C, hpatch, hseam,
    hcoordinates, _, _, _, hlocal⟩ :=
    exists_actual_rounded_single_rim_patch_with_edge_germs p hp e i n s E h₀ h₁ M hM
      hl hLU hu hinj hreg hη hηv hzl hzu hcore hR
  refine ⟨C.homeomorph, markedRimPatch i old, d, hpatch, hd, hdR, C.outside, C.cuff, ?_, hlocal⟩
  rintro _ ⟨q, _, rfl⟩
  obtain ⟨x, hx, heq⟩ := hcoordinates q
  exact ⟨x, native q, hx, by rw [heq]; exact abs_le.mpr q.property.2,
    congrArg Prod.fst heq, hseam q⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
