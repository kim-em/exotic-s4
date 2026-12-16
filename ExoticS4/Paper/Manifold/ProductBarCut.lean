/-
Comparison of the rounded torus cut with the punctured square torus.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarCore
public import ExoticS4.Paper.Manifold.ProductBarPuncture
public import ExoticS4.Paper.Manifold.ProductBarSmoothRadius

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import ExoticS4.Paper.Manifold.OpensGlue
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import ExoticS4.Paper.Manifold.OpenGlueMap
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic

/-!
# Radial opening of the product-bar puncture

The rounded model of X l.624–632 cuts out a closed disk of radius `√(1/2)` in its
half-angle coordinates. Move each positive radius below one outward by an
increasing smooth change of coordinates. The change fixes all points of radius
at least one. This lets the marked coordinate circles survive the comparison.
-/

public section

open Set Topology TopologicalSpace
open scoped ContDiff Manifold commutatorElement

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private def cutRadius : ℝ := Real.sqrt (1 / 2)

private theorem cutRadius_pos : 0 < cutRadius := Real.sqrt_pos.2 (by norm_num)
private theorem cutRadius_lt_one : cutRadius < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  nlinarith [cutRadius_pos, show cutRadius ^ 2 = 1 / 2 from hs]
private theorem one_lt_diskRadius : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private def radiusDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  collapseRadiusDiffeomorph cutRadius_pos.le cutRadius_lt_one

private def radiusIso : ℝ ≃o ℝ :=
  ({ toEquiv := radiusDiffeomorph.toEquiv
     map_rel_iff' := fun {r s} ↦ by
       simpa only [Diffeomorph.coe_toEquiv, radiusDiffeomorph, collapseRadiusDiffeomorph_apply]
         using (collapseRadius_strictMono cutRadius_pos.le cutRadius_lt_one).le_iff_le
           (a := r) (b := s) } : ℝ ≃o ℝ).symm

private theorem radiusIso_symm_apply (r : ℝ) : radiusIso.symm r = collapseRadius cutRadius 1 r := by
  exact collapseRadiusDiffeomorph_apply cutRadius_pos.le cutRadius_lt_one r

private theorem radiusIso_zero : radiusIso 0 = cutRadius :=
  radiusIso.eq_symm_apply.mp
    ((radiusIso_symm_apply _).trans (collapseRadius_at_inner cutRadius_lt_one)).symm

private theorem radiusIso_fixed {r : ℝ} (hr : 1 ≤ r) : radiusIso r = r :=
  radiusIso.eq_symm_apply.mp
    ((radiusIso_symm_apply _).trans (collapseRadius_at_outer cutRadius_lt_one hr)).symm

private theorem radiusIso_symm_fixed {r : ℝ} (hr : 1 ≤ r) : radiusIso.symm r = r :=
  (radiusIso_symm_apply _).trans (collapseRadius_at_outer cutRadius_lt_one hr)

private theorem radiusIso_pos {r : ℝ} (h : 0 < r) : 0 < radiusIso r :=
  cutRadius_pos.trans (radiusIso_zero ▸ radiusIso.strictMono h)

private theorem radiusIso_symm_pos {r : ℝ} (h : cutRadius < r) : 0 < radiusIso.symm r := by
  rw [← radiusIso_zero] at h
  simpa only [OrderIso.symm_apply_apply] using radiusIso.symm.strictMono h

private def radScale (r : ℝ → ℝ) (z : ℂ) : ℂ := (r ‖z‖ / ‖z‖) • z

private theorem norm_radScale (r : ℝ → ℝ) {z : ℂ} (hz : 0 < ‖z‖)
    (hr : 0 ≤ r ‖z‖) : ‖radScale r z‖ = r ‖z‖ := by
  rw [radScale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hz.le),
    div_mul_cancel₀ _ hz.ne']

private theorem continuousOn_radScale (r : ℝ → ℝ) (hr : Continuous r) (S : Set ℂ)
    (hS : ∀ z ∈ S, 0 < ‖z‖) : ContinuousOn (radScale r) S :=
  ((hr.comp continuous_norm).continuousOn.div continuous_norm.continuousOn
    (fun z hz ↦ (hS z hz).ne')).smul continuous_id.continuousOn

private theorem radScale_fixed (r : ℝ → ℝ) {z : ℂ} (hz : 0 < ‖z‖) (hr : r ‖z‖ = ‖z‖) :
    radScale r z = z := by
  rw [radScale, hr, div_self hz.ne', one_smul]

private theorem radScale_comp_eq {r s : ℝ → ℝ} {z : ℂ} (hz : 0 < ‖z‖)
    (hr : 0 < r ‖z‖) (h : s (r ‖z‖) = ‖z‖) :
    radScale s (radScale r z) = z := by
  have hn := norm_radScale r hz hr.le
  unfold radScale
  change (s ‖radScale r z‖ / ‖radScale r z‖) • ((r ‖z‖ / ‖z‖) • z) = z
  rw [hn, h, smul_smul]
  rw [show (‖z‖ / r ‖z‖) * (r ‖z‖ / ‖z‖) = 1 by field_simp, one_smul]

private def radialOpen : OpenPartialHomeomorph ℂ ℂ where
  toFun := radScale radiusIso
  invFun := radScale radiusIso.symm
  source := {z | 0 < ‖z‖}
  target := {z | cutRadius < ‖z‖}
  map_source' z hz := by
    change cutRadius < ‖radScale radiusIso z‖
    rw [norm_radScale radiusIso hz (radiusIso_pos hz).le, ← radiusIso_zero]
    exact radiusIso.strictMono hz
  map_target' z hz := by
    change 0 < ‖radScale radiusIso.symm z‖
    rw [norm_radScale radiusIso.symm (cutRadius_pos.trans hz) (radiusIso_symm_pos hz).le]
    exact radiusIso_symm_pos hz
  left_inv' z hz :=
    radScale_comp_eq hz (radiusIso_pos hz) (radiusIso.symm_apply_apply _)
  right_inv' z hz :=
    radScale_comp_eq (cutRadius_pos.trans hz) (radiusIso_symm_pos hz) (radiusIso.apply_symm_apply _)
  open_source := isOpen_lt continuous_const continuous_norm
  open_target := isOpen_lt continuous_const continuous_norm
  continuousOn_toFun := continuousOn_radScale radiusIso radiusIso.continuous _ (fun _ h ↦ h)
  continuousOn_invFun :=
    continuousOn_radScale radiusIso.symm radiusIso.symm.continuous _
      (fun _ h ↦ cutRadius_pos.trans h)

private abbrev diskRadius := Real.sqrt (2 : ℝ)

private instance : Nonempty punctureDisk :=
  ⟨⟨(-1, -1), by change torusRadiusSq (-1, -1) < 2; norm_num [torusRadiusSq]⟩⟩

private def diskChartSmooth : PartialDiffeomorph ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
    (Circle × Circle) ℂ ∞ :=
  ((PartialDiffeomorph.subtypeVal _ ∞ punctureDisk inferInstance).symm.trans
    punctureDiskDiffeomorph.toPartialDiffeomorph).trans
      (PartialDiffeomorph.subtypeVal _ ∞ roundDiskOpen
        ⟨punctureDiskDiffeomorph (Classical.choice inferInstance)⟩)

private abbrev diskChart : OpenPartialHomeomorph (Circle × Circle) ℂ :=
  diskChartSmooth.toOpenPartialHomeomorph

private theorem diskChart_source : diskChart.source = (punctureDisk : Set (Circle × Circle)) := by
  simp [diskChartSmooth, Diffeomorph.toPartialDiffeomorph]

private theorem diskChart_source_iff (q : Circle × Circle) :
    q ∈ diskChart.source ↔ torusRadiusSq q < 2 := by
  rw [diskChart_source]
  rfl

private theorem diskChart_target : diskChart.target = Metric.ball 0 diskRadius := by
  change diskChartSmooth.target = _
  have hs : (PartialDiffeomorph.subtypeVal ((𝓡 1).prod (𝓡 1)) ∞ punctureDisk
      inferInstance).symm.target = univ :=
    PartialDiffeomorph.subtypeVal_source punctureDisk inferInstance
  rw [diskChartSmooth, PartialDiffeomorph.trans_target, PartialDiffeomorph.trans_target,
    PartialDiffeomorph.subtypeVal_target, hs, Set.preimage_univ, Set.inter_univ]
  have ht : punctureDiskDiffeomorph.toPartialDiffeomorph.target = univ := by
    rfl
  rw [ht, Set.preimage_univ, Set.inter_univ]
  rfl

private theorem diskChart_apply (v : punctureDisk) :
    diskChart v.val = (punctureDiskDiffeomorph v).val := by
  simp [diskChartSmooth, PartialDiffeomorph.subtypeVal_symm_apply _ _ v.property,
    Diffeomorph.toPartialDiffeomorph]

private theorem diskChart_sq {q : Circle × Circle} (hq : q ∈ diskChart.source) :
    ‖diskChart q‖ ^ 2 = torusRadiusSq q := by
  have hv : q ∈ (punctureDisk : Set (Circle × Circle)) := diskChart_source ▸ hq
  let v : punctureDisk := ⟨q, hv⟩
  change ‖diskChart v.val‖ ^ 2 = _
  rw [diskChart_apply v, punctureDiskDiffeomorph_apply]
  exact punctureDiskHomeomorph_norm_sq v

private theorem radialOpen_source_mem {z : ℂ} (hz : 0 < ‖z‖) (hr : ‖z‖ < diskRadius) :
    radialOpen z ∈ diskChart.target := by
  rw [diskChart_target, Metric.mem_ball, dist_zero_right]
  change ‖radScale radiusIso z‖ < diskRadius
  rw [norm_radScale radiusIso hz (radiusIso_pos hz).le]
  exact (radiusIso.strictMono hr).trans_eq (radiusIso_fixed one_lt_diskRadius.le)

private theorem radialOpen_target_mem {z : ℂ} (hz : cutRadius < ‖z‖) (hr : ‖z‖ < diskRadius) :
    radialOpen.symm z ∈ diskChart.target := by
  rw [diskChart_target, Metric.mem_ball, dist_zero_right]
  change ‖radScale radiusIso.symm z‖ < diskRadius
  rw [norm_radScale radiusIso.symm (cutRadius_pos.trans hz) (radiusIso_symm_pos hz).le]
  exact (radiusIso.symm.strictMono hr).trans_eq (radiusIso_symm_fixed one_lt_diskRadius.le)

private theorem contDiffOn_radScale (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (S : Set ℂ)
    (hS : ∀ z ∈ S, 0 < ‖z‖) : ContDiffOn ℝ ∞ (radScale r) S :=
  ((hr.comp_contDiffOn hn).div hn (fun z hz ↦ (hS z hz).ne')).smul contDiffOn_id
where
  hn := contDiffOn_id.norm ℂ (fun z hz ↦ (norm_pos_iff.mp (hS z hz)))

private def radialOpenSmooth : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
  TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph radialOpen
    (contDiffOn_radScale radiusIso radiusDiffeomorph.symm.contMDiff.contDiff
      _ (fun _ h ↦ h))
    (contDiffOn_radScale radiusIso.symm radiusDiffeomorph.contMDiff.contDiff
      _ (fun _ h ↦ cutRadius_pos.trans h))

private def diskStretchSmooth : PartialDiffeomorph ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
    (Circle × Circle) (Circle × Circle) ∞ :=
  (diskChartSmooth.trans radialOpenSmooth).trans diskChartSmooth.symm

private abbrev diskStretch : OpenPartialHomeomorph (Circle × Circle) (Circle × Circle) :=
  diskStretchSmooth.toOpenPartialHomeomorph

private theorem diskStretch_source (q : Circle × Circle) :
    q ∈ diskStretch.source ↔ 0 < torusRadiusSq q ∧ torusRadiusSq q < 2 := by
  constructor
  · rintro ⟨⟨hq, hr⟩, _⟩
    exact ⟨diskChart_sq hq ▸ sq_pos_of_pos hr, (diskChart_source_iff q).mp hq⟩
  · rintro ⟨hp, hq⟩
    have hS : q ∈ diskChart.source := (diskChart_source_iff q).mpr hq
    have hp' : 0 < ‖diskChart q‖ := by
      have hh := diskChart_sq hS
      exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at hh; simp at hh; linarith)
    have hR := diskChart.map_source hS
    rw [diskChart_target, Metric.mem_ball, dist_zero_right] at hR
    exact ⟨⟨hS, hp'⟩, radialOpen_source_mem hp' hR⟩

private theorem diskStretch_target (q : Circle × Circle) :
    q ∈ diskStretch.target ↔ 1 / 2 < torusRadiusSq q ∧ torusRadiusSq q < 2 := by
  change q ∈ diskStretch.symm.source ↔ _
  -- The inverse is the same chain of charts, with the radial change undone.
  constructor
  · rintro ⟨hq, ⟨hr, _⟩⟩
    change q ∈ diskChart.source at hq
    change cutRadius < ‖diskChart q‖ at hr
    have hs := (sq_lt_sq₀ cutRadius_pos.le (norm_nonneg _)).mpr hr
    rw [diskChart_sq hq] at hs
    exact ⟨by simpa [cutRadius, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hs,
      (diskChart_source_iff q).mp hq⟩
  · rintro ⟨hp, hq⟩
    have hS : q ∈ diskChart.source := (diskChart_source_iff q).mpr hq
    have hp' : cutRadius < ‖diskChart q‖ := by
      apply (sq_lt_sq₀ cutRadius_pos.le (norm_nonneg _)).mp
      rw [diskChart_sq hS, cutRadius, Real.sq_sqrt (by norm_num)]
      exact hp
    have hR := diskChart.map_source hS
    rw [diskChart_target, Metric.mem_ball, dist_zero_right] at hR
    exact ⟨hS, hp', radialOpen_target_mem hp' hR⟩

private theorem diskStretch_fixed {q : Circle × Circle} (hq : q ∈ diskStretch.source)
    (h : 1 ≤ torusRadiusSq q) : diskStretch q = q := by
  have hS : q ∈ diskChart.source := hq.1.1
  have hn : 1 ≤ ‖diskChart q‖ := by
    by_contra! hn
    have hh := (sq_lt_sq₀ (norm_nonneg (diskChart q)) (zero_le_one : (0 : ℝ) ≤ 1)).mpr hn
    rw [diskChart_sq hS, one_pow] at hh
    exact (not_lt_of_ge h) hh
  change diskChart.symm (radScale radiusIso (diskChart q)) = q
  rw [radScale_fixed radiusIso (zero_lt_one.trans_le hn) (radiusIso_fixed hn)]
  exact diskChart.left_inv hS

private def outsideIdentity : OpenPartialHomeomorph (Circle × Circle) (Circle × Circle) :=
  OpenPartialHomeomorph.ofSet {q | 1 < torusRadiusSq q}
    (isOpen_lt continuous_const torusRadiusSq_continuous)

private theorem compatible_agree (p : Circle × Circle) (hp : p ∈ diskStretch.source)
    (hq : p ∈ outsideIdentity.source) : diskStretch p = outsideIdentity p :=
  diskStretch_fixed hp (show 1 < torusRadiusSq p from hq).le

private theorem compatible_inj (p : Circle × Circle) (hp : p ∈ diskStretch.source)
    (q : Circle × Circle) (hq : q ∈ outsideIdentity.source)
    (he : diskStretch p = outsideIdentity q) : p = q := by
  change diskStretch p = q at he
  have ht : q ∈ diskStretch.target := he ▸ diskStretch.map_source hp
  have h : 1 < torusRadiusSq q := hq
  have hs : q ∈ diskStretch.source := (diskStretch_source q).mpr
    ⟨zero_lt_one.trans h, ((diskStretch_target q).mp ht).2⟩
  exact diskStretch.injOn hp hs (he.trans (diskStretch_fixed hs h.le).symm)

private def ambientCut : OpenPartialHomeomorph (Circle × Circle) (Circle × Circle) :=
  OpenPartialHomeomorph.unionOfCompatible diskStretch outsideIdentity
    compatible_agree compatible_inj

private theorem ambientCut_source :
    ambientCut.source = (puncturedTorus : Set (Circle × Circle)) := by
  ext q
  change q ∈ diskStretch.source ∨ q ∈ outsideIdentity.source ↔ q ≠ (-1, -1)
  rw [diskStretch_source, ← torusRadiusSq_pos_iff]
  change (0 < torusRadiusSq q ∧ torusRadiusSq q < 2) ∨ 1 < torusRadiusSq q ↔ _
  constructor
  · exact fun h ↦ h.elim And.left (zero_lt_one.trans)
  · intro h
    rcases lt_or_ge (torusRadiusSq q) 2 with hl | hg
    · exact .inl ⟨h, hl⟩
    · exact .inr ((by norm_num : (1 : ℝ) < 2).trans_le hg)

private theorem ambientCut_target : ambientCut.target = (cutTorus : Set (Circle × Circle)) := by
  ext q
  change q ∈ diskStretch.target ∨ q ∈ outsideIdentity.target ↔ 1 / 2 < torusRadiusSq q
  rw [diskStretch_target]
  change (1 / 2 < torusRadiusSq q ∧ torusRadiusSq q < 2) ∨ 1 < torusRadiusSq q ↔ _
  constructor
  · exact fun h ↦ h.elim And.left ((by norm_num : (1 / 2 : ℝ) < 1).trans)
  · intro h
    rcases lt_or_ge (torusRadiusSq q) 2 with hl | hg
    · exact .inl ⟨h, hl⟩
    · exact .inr ((by norm_num : (1 : ℝ) < 2).trans_le hg)

private instance : Nonempty cutTorus :=
  ⟨⟨(1, 1), by change (1 / 2 : ℝ) < torusRadiusSq (1, 1); norm_num [torusRadiusSq]⟩⟩

private def cutPartial : OpenPartialHomeomorph puncturedTorus cutTorus :=
  Opens.restr ambientCut puncturedTorus cutTorus ambientCut_source.le ambientCut_target.le

/-- The punctured square torus is homeomorphic to the interior of the cut torus.
The comparison fixes both cutting circles (X l.624–632 and l.720–721). -/
def cutTorusHomeomorph : puncturedTorus ≃ₜ cutTorus :=
  cutPartial.toHomeomorphOfSourceEqUnivTargetEqUniv
    (Set.eq_univ_of_forall fun q ↦
      show q.val ∈ ambientCut.source from ambientCut_source.symm ▸ q.property)
    (Set.eq_univ_of_forall fun q ↦
      show q.val ∈ ambientCut.target from ambientCut_target.symm ▸ q.property)

private theorem ambientCut_contMDiffOn :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ambientCut ambientCut.source :=
  (contMDiffOn_union_iff_of_isOpen diskStretch.open_source outsideIdentity.open_source).mpr
    ⟨diskStretchSmooth.contMDiffOn.congr
      (fun _ hp ↦ OpenPartialHomeomorph.unionOfCompatible_apply_left diskStretch outsideIdentity
        compatible_agree compatible_inj hp),
     contMDiff_id.contMDiffOn.congr
      (fun _ hp ↦ OpenPartialHomeomorph.unionOfCompatible_apply_right diskStretch outsideIdentity
        compatible_agree compatible_inj hp)⟩

private theorem ambientCut_symm_contMDiffOn :
    ContMDiffOn ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ambientCut.symm ambientCut.target :=
  (contMDiffOn_union_iff_of_isOpen diskStretch.open_target outsideIdentity.open_target).mpr
    ⟨diskStretchSmooth.symm.contMDiffOn.congr
      (fun _ hp ↦ OpenPartialHomeomorph.unionOfCompatible_symm_apply_left diskStretch outsideIdentity
        compatible_agree compatible_inj hp),
     contMDiff_id.contMDiffOn.congr
      (fun _ hp ↦ OpenPartialHomeomorph.unionOfCompatible_symm_apply_right diskStretch outsideIdentity
        compatible_agree compatible_inj hp)⟩

/-- The radial comparison with the punctured torus is smooth in both directions
on the open tori (X l.624–632). -/
def cutTorusDiffeomorph :
    puncturedTorus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ cutTorus where
  toEquiv := cutTorusHomeomorph.toEquiv
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff cutTorus _).mp
    ((ambientCut_contMDiffOn.comp_contMDiff contMDiff_subtypeVal
      (fun q ↦ ambientCut_source.symm ▸ q.property)).congr
      (fun q ↦ (Opens.restr_apply (E := ambientCut) (A := puncturedTorus) (B := cutTorus)
        (hA := ambientCut_source.le) (hB := ambientCut_target.le)
        (show q.val ∈ ambientCut.source from ambientCut_source.symm ▸ q.property))))
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff puncturedTorus _).mp
    ((ambientCut_symm_contMDiffOn.comp_contMDiff contMDiff_subtypeVal
      (fun q ↦ ambientCut_target.symm ▸ q.property)).congr
      (fun q ↦ (Opens.restr_symm_apply (E := ambientCut) (A := puncturedTorus) (B := cutTorus)
        (hA := ambientCut_source.le) (hB := ambientCut_target.le)
        (show q.val ∈ ambientCut.target from ambientCut_target.symm ▸ q.property))))

/-- Points beyond squared radius one are kept fixed, including both cutting circles. -/
theorem cutTorusHomeomorph_val_of_gt {q : puncturedTorus} (hq : 1 < torusRadiusSq q.val) :
    (cutTorusHomeomorph q).val = q.val := by
  change ((Opens.restr ambientCut puncturedTorus cutTorus ambientCut_source.le
    ambientCut_target.le) q).val = q.val
  rw [Opens.restr_apply (show q.val ∈ ambientCut.source from ambientCut_source.symm ▸ q.property)]
  exact OpenPartialHomeomorph.unionOfCompatible_apply_right _ _ _ _
    (show q.val ∈ outsideIdentity.source from hq)


/-- The smooth radial comparison agrees with torus projection outside the change of radius. -/
theorem cutTorusDiffeomorph_val_of_gt {q : puncturedTorus} (hq : 1 < torusRadiusSq q.val) :
    (cutTorusDiffeomorph q).val = q.val :=
  cutTorusHomeomorph_val_of_gt hq

/-- The inverse radial comparison near the puncture preserves the angular direction
in half-angle coordinates (X l.624–632). -/
theorem cutTorusDiffeomorph_symm_in_disk (q : cutTorus) (v : punctureDisk) (hv : v.val = q.val) :
    let z := (punctureDiskDiffeomorph v).val
    ∃ w : roundDiskOpen,
      w.val = (collapseRadius (Real.sqrt (1 / 2)) 1 ‖z‖ / ‖z‖) • z ∧
        (cutTorusDiffeomorph.symm q).val = (punctureDiskDiffeomorph.symm w).val := by
  have hq : q.val ∈ diskStretch.target :=
    (diskStretch_target _).mpr ⟨q.property, hv ▸ v.property⟩
  have hw : radialOpen.symm (diskChart q.val) ∈ diskChart.target := hq.2.2
  have hw' : radialOpen.symm (diskChart q.val) ∈ Metric.ball (0 : ℂ) diskRadius :=
    diskChart_target ▸ hw
  let w : roundDiskOpen := ⟨radialOpen.symm (diskChart q.val), hw'⟩
  have hcoord : diskChart q.val = (punctureDiskDiffeomorph v).val :=
    hv ▸ diskChart_apply v
  refine ⟨w, ?_, ?_⟩
  · change radScale radiusIso.symm (diskChart q.val) = _
    rw [hcoord, radScale, radiusIso_symm_apply]
    rfl
  · have he := Opens.restr_symm_apply (E := ambientCut) (A := puncturedTorus) (B := cutTorus)
      (hA := ambientCut_source.le) (hB := ambientCut_target.le)
      (show q.val ∈ ambientCut.target from ambientCut_target.symm ▸ q.property)
    change (cutTorusDiffeomorph.symm q).val = _ at he
    rw [he, ambientCut, OpenPartialHomeomorph.unionOfCompatible_symm_apply_left
      diskStretch outsideIdentity compatible_agree compatible_inj hq]
    let u := punctureDiskDiffeomorph.symm w
    have hu : u.val ∈ diskChart.source := diskChart_source.symm ▸ u.property
    have hd : diskChart u.val = w.val :=
      (diskChart_apply u).trans (congrArg Subtype.val (punctureDiskDiffeomorph.apply_symm_apply w))
    change diskChart.symm w.val = u.val
    rw [← hd, diskChart.left_inv hu]

/-- The inverse radius change also fixes every torus coordinate outside its support. -/
theorem cutTorusDiffeomorph_symm_val_of_gt {q : cutTorus} (hq : 1 < torusRadiusSq q.val) :
    (cutTorusDiffeomorph.symm q).val = q.val := by
  let p : puncturedTorus := ⟨q.val, (torusRadiusSq_pos_iff _).mp (zero_lt_one.trans hq)⟩
  have he : cutTorusDiffeomorph p = q := Subtype.ext (cutTorusDiffeomorph_val_of_gt hq)
  rw [← he, Diffeomorph.symm_apply_apply]
  exact (congrArg Subtype.val he).symm

/-- The horizontal cutting circle is fixed pointwise by the radial comparison
(X l.624–632 and l.720–721). -/
theorem cutTorusHomeomorph_horizontal (t : unitInterval) :
    (cutTorusHomeomorph (horizontalLoop t)).val = (horizontalLoop t).val := by
  apply cutTorusHomeomorph_val_of_gt
  have h := (abs_le.mp (Complex.abs_re_le_norm (Circle.expLoop t : ℂ))).1
  simp only [Circle.norm_coe] at h
  rw [horizontalLoop_val]
  simp only [torusRadiusSq, Circle.coe_one, Complex.one_re]
  linarith

/-- The vertical cutting circle is fixed pointwise by the radial comparison
(X l.624–632 and l.720–721). -/
theorem cutTorusHomeomorph_vertical (t : unitInterval) :
    (cutTorusHomeomorph (verticalLoop t)).val = (verticalLoop t).val := by
  apply cutTorusHomeomorph_val_of_gt
  have h := (abs_le.mp (Complex.abs_re_le_norm (Circle.expLoop t : ℂ))).1
  simp only [Circle.norm_coe] at h
  rw [verticalLoop_val]
  simp only [torusRadiusSq, Circle.coe_one, Complex.one_re]
  linarith

/-- The rounded and punctured-torus models have homeomorphic interiors, with the same
torus coordinates along the cutting circles. -/
def roundedProductHomeomorph : roundedInterior ≃ₜ Interior :=
  roundedInteriorHomeomorph.trans (cutTorusHomeomorph.symm.prodCongr (Homeomorph.refl ℝ))

/-- The product basepoint read in the rounded model (X l.624–632). -/
abbrev roundedBase : roundedInterior := roundedProductHomeomorph.symm interiorBase

private def roundedFundamentalGroupEquiv :
    FundamentalGroup roundedInterior roundedBase ≃* FundamentalGroup Interior interiorBase :=
  FundamentalGroup.homeomorphMulEquivOfEq roundedProductHomeomorph
    (roundedProductHomeomorph.apply_symm_apply interiorBase)

/-- The comparison computes the fundamental group of the actual rounded interior
in the positive cutting-circle basis (X l.720–721). -/
def roundedGroupEquiv : PathGroup roundedInterior roundedBase ≃* FreeGroup (Fin 2) :=
  pathGroupEquiv.trans (roundedFundamentalGroupEquiv.trans
    (pathGroupEquiv.symm.trans interiorGroupEquiv))

/-- A loop carried to the rounded model retains its class in the free basis
(X l.720–721). -/
theorem roundedGroupEquiv_map (p : Path interiorBase interiorBase) :
    roundedGroupEquiv (pathClass (p.map roundedProductHomeomorph.symm.continuous)) =
      interiorGroupEquiv (pathClass p) := by
  have hp : roundedFundamentalGroupEquiv.symm (FundamentalGroup.fromPath (.mk p.symm)) =
      FundamentalGroup.fromPath (.mk (p.map roundedProductHomeomorph.symm.continuous).symm) := by
    rw [roundedFundamentalGroupEquiv, FundamentalGroup.homeomorphMulEquivOfEq_symm_apply]
    change FundamentalGroup.mapOfEq roundedProductHomeomorph.symm.toContinuousMap rfl _ = _
    rw [FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath, Path.map_symm]
    rfl
  rw [roundedGroupEquiv, MulEquiv.trans_apply, pathGroupEquiv_pathClass,
    ← hp, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.trans_apply,
    ← pathGroupEquiv_pathClass, MulEquiv.symm_apply_apply]

/-- A based loop in the punctured torus carried to the corresponding slice in the
rounded interior (X l.624–632). -/
def roundedSliceLoop (p : Path torusBase torusBase) : Path roundedBase roundedBase :=
  let q : Path interiorBase interiorBase := p.prod (Path.refl (0 : ℝ))
  q.map roundedProductHomeomorph.symm.continuous

/-- The rounded slice loop has the cut torus coordinate and zero fiber coordinate. -/
theorem roundedSliceLoop_coords (p : Path torusBase torusBase) (t : unitInterval) :
    roundedInteriorHomeomorph (roundedSliceLoop p t) = (cutTorusHomeomorph (p t), 0) := by
  change roundedInteriorHomeomorph (roundedProductHomeomorph.symm (p t, 0)) = _
  change roundedInteriorHomeomorph
    (roundedInteriorHomeomorph.symm (cutTorusHomeomorph (p t), 0)) = _
  exact roundedInteriorHomeomorph.apply_symm_apply _

/-- A torus-slice loop in the rounded interior retains its marked free group word
(X l.624–632 and l.720–721). -/
theorem roundedGroupEquiv_slice (p : Path torusBase torusBase) :
    roundedGroupEquiv (pathClass (roundedSliceLoop p)) = torusGroupEquiv (pathClass p) := by
  let q : Path interiorBase interiorBase := p.prod (Path.refl (0 : ℝ))
  exact (roundedGroupEquiv_map q).trans ((interiorGroupEquiv_pathClass q).trans
    (congrArg (torusGroupEquiv ∘ pathClass) (Path.ext (by rfl))))

/-- The two positive cutting circles retain their specified free generators in the
rounded interior (X l.720–721). -/
theorem roundedGroupEquiv_cuttingCircles :
    roundedGroupEquiv (pathClass (roundedSliceLoop horizontalLoop)) = FreeGroup.of 0 ∧
    roundedGroupEquiv (pathClass (roundedSliceLoop verticalLoop)) = FreeGroup.of 1 :=
  ⟨(roundedGroupEquiv_slice horizontalLoop).trans torusGroupEquiv_horizontal,
    (roundedGroupEquiv_slice verticalLoop).trans torusGroupEquiv_vertical⟩

/-- The transported small puncture meridian has the product-bar commutator word
in the rounded interior (X l.624–632). -/
theorem roundedGroupEquiv_puncture :
    roundedGroupEquiv (pathClass (roundedSliceLoop basedSmallSquareLoop)) =
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ :=
  (roundedGroupEquiv_slice basedSmallSquareLoop).trans torusGroupEquiv_basedSmallSquareLoop

end

end ExoticS4.KnotBar.ProductBar
