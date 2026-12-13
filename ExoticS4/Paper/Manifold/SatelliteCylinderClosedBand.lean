import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.IsLocalHomeomorph.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Invertibility on the closed normalized collar band

A local diffeomorphism fixing the two boundary circles is bijective on the
closed band. Over each connected component away from the boundary circles
the compact band gives a covering. No sheet reaches either unbounded
exterior, and the fixed lower circle gives one interior sheet
(X, lines 652–656 and 864–883).
-/

open TauCeti Set Function Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev closedBand : Set Cylinder := Prod.snd ⁻¹' Icc (0 : ℝ) 1
private abbrev openBand : Set Cylinder := Prod.snd ⁻¹' Ioo (0 : ℝ) 1

private theorem covering_fiber_equiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {V : Set Y} (hV : IsPreconnected V) (hf : IsCoveringMapOn f V)
    {x y : Y} (hx : x ∈ V) (hy : y ∈ V) :
    Nonempty ((f ⁻¹' ({x} : Set Y)) ≃ (f ⁻¹' ({y} : Set Y))) := by
  let c (z : V) := Cardinal.mk (f ⁻¹' ({z.val} : Set Y))
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV
  have hc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).mpr fun z ↦ by
    obtain ⟨inst, U, hz, hU, hpre, H, hH⟩ := hf z.val z.property
    filter_upwards [(hU.preimage continuous_subtypeVal).mem_nhds
      (show z.val ∈ U from hz)] with w hw
    have he : IsEvenlyCovered f w.val (f ⁻¹' ({z.val} : Set Y)) :=
      ⟨inst, U, hw, hU, hpre, H, hH⟩
    exact Cardinal.mk_congr he.fiberHomeomorph.toEquiv.symm
  exact Cardinal.eq.mp (hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)

private theorem openBand_subset_closedBand : openBand ⊆ closedBand :=
  preimage_mono Ioo_subset_Icc_self

private theorem isOpen_openBand : IsOpen openBand := isOpen_Ioo.preimage continuous_snd

private theorem snd_preimage_eq_prod (S : Set ℝ) :
    (Prod.snd : Cylinder → ℝ) ⁻¹' S = (univ : Set Circle) ×ˢ S := by
  ext q
  simp

private theorem isPreconnected_depthBand {S : Set ℝ} (hS : IsPreconnected S) :
    IsPreconnected ((Prod.snd : Cylinder → ℝ) ⁻¹' S) := by
  rw [snd_preimage_eq_prod]
  exact isPreconnected_univ.prod hS

private theorem band_boundary_depth {q : Cylinder} (hq : q ∈ closedBand) (hi : q ∉ openBand) :
    q.2 = 0 ∨ q.2 = 1 := by
  change 0 ≤ q.2 ∧ q.2 ≤ 1 at hq
  by_contra! h
  exact hi ⟨lt_of_le_of_ne hq.1 h.1.symm, lt_of_le_of_ne hq.2 h.2⟩

private theorem localHomeomorphOn_bandInclusion :
    IsLocalHomeomorphOn (Subtype.val : closedBand → Cylinder) (Subtype.val ⁻¹' openBand) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (Subtype.val ⁻¹' openBand)).mpr
  intro x hx
  let U : Set closedBand := Subtype.val ⁻¹' openBand
  refine ⟨U, (isOpen_openBand.preimage continuous_subtypeVal).mem_nhds hx, ?_⟩
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
  have h : range (U.domRestrict (Subtype.val : closedBand → Cylinder)) = openBand := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property
    · intro hy
      exact ⟨⟨⟨y, openBand_subset_closedBand hy⟩, hy⟩, rfl⟩
  rw [h]
  exact isOpen_openBand

/-- A local diffeomorphism through the unit cylinder band that fixes both
boundary circles maps the closed band bijectively to itself
(X, lines 652–656 and 864–883). -/
theorem cylinder_bijOn_closedBand_of_fix_boundary {D : Cylinder → Cylinder}
    (hD : IsLocalDiffeomorphOn CylinderModel CylinderModel ∞ D closedBand)
    (hfix : ∀ w : Circle, D (w, 0) = (w, 0) ∧ D (w, 1) = (w, 1)) :
    BijOn D closedBand closedBand := by
  let f := closedBand.domRestrict D
  have hK : IsCompact closedBand := by
    rw [closedBand, snd_preimage_eq_prod]
    exact isCompact_univ.prod isCompact_Icc
  let : CompactSpace closedBand := isCompact_iff_compactSpace.mp hK
  have htop := hD.isLocalHomeomorphOn
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp htop.continuousOn
  have hboundary (q : Cylinder) (hq : q ∈ closedBand) (hi : q ∉ openBand) : D q = q := by
    obtain h | h := band_boundary_depth hq hi
    · exact (Prod.eta q).symm ▸ (h.symm ▸ (hfix q.1).1)
    · exact (Prod.eta q).symm ▸ (h.symm ▸ (hfix q.1).2)
  let V : Set Cylinder := {y | y.2 ≠ 0 ∧ y.2 ≠ 1}
  have hlocal : IsLocalHomeomorphOn f (Subtype.val ⁻¹' openBand) :=
    htop.comp localHomeomorphOn_bandInclusion (fun _ hx ↦ openBand_subset_closedBand hx)
  have hc : IsCoveringMapOn f V := IsCoveringMapOn.of_isLocalHomeomorphOn hf
    (hlocal.mono fun q hq ↦ by
      by_contra h
      have hb := band_boundary_depth q.property h
      have he := hboundary q.val q.property h
      change (D q.val).2 ≠ 0 ∧ (D q.val).2 ≠ 1 at hq
      rw [he] at hq
      exact hb.elim hq.1 hq.2)
  have havoid {W : Set Cylinder} (hW : IsPreconnected W) (hWV : W ⊆ V)
      {a : Cylinder} (ha : a ∈ W) (ha' : a ∉ range f) {y : Cylinder} (hy : y ∈ W) :
      y ∉ range f := by
    rintro ⟨q, rfl⟩
    obtain ⟨e⟩ := covering_fiber_equiv hW (fun z hz ↦ hc z (hWV hz)) hy ha
    let x := e ⟨q, rfl⟩
    exact ha' ⟨x.val, x.property⟩
  have hcompact := isCompact_range hf
  obtain ⟨m, hm⟩ := hcompact.bddBelow_image continuous_snd.continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image continuous_snd.continuousOn
  have hlow (y : Cylinder) (hy : y.2 < 0) : y ∉ range f := by
    let a : Cylinder := (1, min m 0 - 1)
    have ha : a.2 < 0 := by
      change min m 0 - 1 < 0
      linarith [min_le_right m (0 : ℝ)]
    have hna : a ∉ range f := by
      intro h
      have h' := hm (mem_image_of_mem Prod.snd h)
      change m ≤ min m 0 - 1 at h'
      linarith [min_le_left m (0 : ℝ)]
    exact havoid (isPreconnected_depthBand (isPreconnected_Iio (a := (0 : ℝ))))
      (fun z hz ↦ ⟨ne_of_lt hz, by linarith [show z.2 < 0 from hz]⟩) ha hna hy
  have hhigh (y : Cylinder) (hy : 1 < y.2) : y ∉ range f := by
    let a : Cylinder := (1, max M 1 + 1)
    have ha : 1 < a.2 := by
      change 1 < max M 1 + 1
      linarith [le_max_right M (1 : ℝ)]
    have hna : a ∉ range f := by
      intro h
      have h' := hM (mem_image_of_mem Prod.snd h)
      change max M 1 + 1 ≤ M at h'
      linarith [le_max_left M (1 : ℝ)]
    exact havoid (isPreconnected_depthBand (isPreconnected_Ioi (a := (1 : ℝ))))
      (fun z hz ↦ ⟨by linarith [show 1 < z.2 from hz], ne_of_gt hz⟩) ha hna hy
  have hmap : MapsTo D closedBand closedBand := by
    intro q hq
    have hr : D q ∈ range f := ⟨⟨q, hq⟩, rfl⟩
    exact ⟨le_of_not_gt (fun h ↦ hlow _ h hr), le_of_not_gt (fun h ↦ hhigh _ h hr)⟩
  have hmapI : MapsTo D openBand openBand := by
    intro q hq
    have hsub : D '' openBand ⊆ closedBand := image_subset_iff.mpr
      (fun _ hz ↦ hmap (openBand_subset_closedBand hz))
    have hopen := (htop.mono openBand_subset_closedBand).isOpen_image isOpen_openBand
    have h := interior_maximal hsub hopen (mem_image_of_mem D hq)
    have hInt : interior closedBand = openBand := by
      rw [closedBand, openBand, snd_preimage_eq_prod, snd_preimage_eq_prod,
        interior_prod_eq, interior_univ, interior_Icc]
    exact hInt ▸ h
  have hpre_boundary (y : Cylinder) (hy : y ∉ openBand) {q : closedBand} (he : f q = y) :
      q.val = y := by
    have hn : q.val ∉ openBand := fun h ↦ hy (he ▸ hmapI h)
    exact (hboundary q.val q.property hn).symm.trans he
  let x₀ : Cylinder := (1, 0)
  have hx₀ : x₀ ∈ closedBand := by change (0 : ℝ) ∈ Icc 0 1; simp
  have hx₀' : x₀ ∉ openBand := by change (0 : ℝ) ∉ Ioo 0 1; simp
  obtain ⟨U, hU, hUinj⟩ := (hD ⟨x₀, hx₀⟩).exists_mem_nhds_injOn
  have hxU : x₀ ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  let T : Set closedBand := (Subtype.val ⁻¹' interior U)ᶜ
  let W := (f '' T)ᶜ
  have hW : IsOpen W :=
    (hf.isClosedMap _ (isOpen_interior.preimage continuous_subtypeVal).isClosed_compl).isOpen_compl
  have hxW : x₀ ∈ W := by
    rintro ⟨q, hq, he⟩
    have hn : q.val ∉ interior U := hq
    exact hn ((hpre_boundary x₀ hx₀' he).symm ▸ hxU)
  let g (t : ℝ) : Cylinder := (1, t)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hD₀ : ContinuousAt D x₀ := htop.continuousAt hx₀
  have hDW : D x₀ ∈ W := by rwa [hboundary x₀ hx₀ hx₀']
  have hn : g ⁻¹' (D ⁻¹' W) ∈ 𝓝 (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (hD₀.preimage_mem_nhds (hW.mem_nhds hDW))
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; simp
  obtain ⟨t, htW, ht⟩ := mem_closure_iff_nhds.mp hz _ hn
  let x : closedBand := ⟨g t, openBand_subset_closedBand ht⟩
  let y := f x
  have hyI : y ∈ openBand := hmapI ht
  have hyW : y ∈ W := htW
  have hxy (q : f ⁻¹' ({y} : Set Cylinder)) : q.val = x := by
    have hUq : q.val.val ∈ interior U := by
      by_contra hn
      exact hyW ⟨q.val, hn, q.property⟩
    have hUx : x.val ∈ interior U := by
      by_contra hn
      exact hyW ⟨x, hn, rfl⟩
    exact Subtype.ext (hUinj (interior_subset hUq) (interior_subset hUx) q.property)
  have hunique (z : Cylinder) (hz : z ∈ closedBand) :
      ∃! q : closedBand, f q = z := by
    by_cases hzI : z ∈ openBand
    · have hIV : openBand ⊆ V := fun p hp ↦ ⟨ne_of_gt hp.1, ne_of_lt hp.2⟩
      obtain ⟨e⟩ := covering_fiber_equiv (isPreconnected_depthBand isPreconnected_Ioo)
        (fun p hp ↦ hc p (hIV hp)) hzI hyI
      let q := e.symm ⟨x, rfl⟩
      refine ⟨q.val, q.property, fun r hr ↦ ?_⟩
      have he : e ⟨r, hr⟩ = e q := Subtype.ext ((hxy _).trans (hxy _).symm)
      exact congrArg Subtype.val (e.injective he)
    · exact ⟨⟨z, hz⟩, hboundary z hz hzI, fun _ h ↦ Subtype.ext (hpre_boundary z hzI h)⟩
  refine ⟨hmap, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨_, _, h⟩ := hunique (D q) (hmap hq)
    exact congrArg Subtype.val ((h ⟨p, hp⟩ hpq).trans (h ⟨q, hq⟩ rfl).symm)
  · intro y hy
    obtain ⟨q, hq, _⟩ := hunique y hy
    exact ⟨q.val, q.property, hq⟩

end ExoticS4.KnotBar.SignedDepth
