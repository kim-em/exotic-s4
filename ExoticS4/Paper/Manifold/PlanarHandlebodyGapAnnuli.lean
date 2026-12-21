import ExoticS4.Paper.Manifold.PlanarHandlebodyGapDrawing
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # Smooth annuli about the real-gap cuffs

Concentric annuli on the open cap graphs give smooth neighborhoods of the
parametrized cuffs in X 1493–1496. Their angular coordinate is the direction
from the diameter midpoint and their transverse coordinate is a rescaled
inverse hyperbolic tangent of the radius.
-/

open TauCeti Set Topology Function Filter
open scoped Manifold ContDiff
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

private def radialPoint (c : ℂ) (r ε : ℝ) (p : Circle × ℝ) : ℂ :=
  c + (r + ε * Real.tanh p.2) • (p.1 : ℂ)

private theorem radius_mem {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |ε * Real.tanh t| < ε := by
  simpa only [abs_mul, abs_of_pos hε, mul_one] using
    mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one t) hε

private theorem radialPoint_norm (c : ℂ) {r ε : ℝ} (hε : 0 < ε) (hr : ε < r)
    (p : Circle × ℝ) : ‖radialPoint c r ε p - c‖ = r + ε * Real.tanh p.2 := by
  simp only [radialPoint, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_of_pos (show 0 < r + ε * Real.tanh p.2 from
      by linarith [(abs_lt.mp (radius_mem hε p.2)).1])]

private def radialAnnulus (c : ℂ) (r ε : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨{z | |‖z - c‖ - r| < ε},
    isOpen_lt (((continuous_id.sub continuous_const).norm.sub continuous_const).abs)
      continuous_const⟩

private theorem radialPoint_mem (c : ℂ) {r ε : ℝ} (hε : 0 < ε) (hr : ε < r)
    (p : Circle × ℝ) : radialPoint c r ε p ∈ radialAnnulus c r ε := by
  change |‖radialPoint c r ε p - c‖ - r| < ε
  rw [radialPoint_norm c hε hr, add_sub_cancel_left]
  exact radius_mem hε p.2

private theorem radialAnnulus_norm_pos {c : ℂ} {r ε : ℝ} (hr : ε < r)
    (z : radialAnnulus c r ε) : 0 < ‖(z : ℂ) - c‖ := by
  have hz : |‖(z : ℂ) - c‖ - r| < ε := z.property
  linarith [(abs_lt.mp hz).1]

private def radialDirection {c : ℂ} {r ε : ℝ} (hr : ε < r)
    (z : radialAnnulus c r ε) : Circle :=
  ⟨NormedSpace.normalize ((z : ℂ) - c), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (norm_pos_iff.mp (radialAnnulus_norm_pos hr z)))⟩

private theorem radialDirection_smooth {c : ℂ} {r ε : ℝ} (hr : ε < r) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (radialDirection (c := c) hr) := by
  let subCenter (z : radialAnnulus c r ε) : puncturedSpace ℂ :=
    ⟨(z : ℂ) - c, mem_puncturedSpace.mpr (norm_pos_iff.mp (radialAnnulus_norm_pos hr z))⟩
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ subCenter :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedSpace ℂ) subCenter).mp
      (contMDiff_subtypeVal.sub contMDiff_const)
  exact ((contMDiff_normalize_sphere (E := ℂ) (n := 1)).comp hs).congr (fun _ => rfl)

private theorem radialPoint_smooth (c : ℂ) (r ε : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (radialPoint c r ε) := by
  exact contMDiff_const.add
    ((contMDiff_const.add (contMDiff_const.mul
      (Real.contDiff_tanh.contMDiff.comp contMDiff_snd))).smul
        (contMDiff_coe_sphere.comp contMDiff_fst))

private theorem contDiffAt_artanh_of_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ Real.artanh x := by
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  exact (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
    (by linarith [hx.2] : 1 - x ≠ 0)).sqrt hpos.ne').log (Real.sqrt_pos.2 hpos).ne'

private theorem radialDepth_mem {c : ℂ} {r ε : ℝ} (hε : 0 < ε)
    (z : radialAnnulus c r ε) : (‖(z : ℂ) - c‖ - r) / ε ∈ Ioo (-1 : ℝ) 1 := by
  have hz : |‖(z : ℂ) - c‖ - r| < ε := z.property
  exact ⟨(lt_div_iff₀ hε).2 (by simpa using (abs_lt.mp hz).1),
    (div_lt_iff₀ hε).2 (by simpa using (abs_lt.mp hz).2)⟩

private theorem radialDepth_smooth {c : ℂ} {r ε : ℝ} (hε : 0 < ε) (hr : ε < r) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun z : radialAnnulus c r ε => Real.artanh ((‖(z : ℂ) - c‖ - r) / ε)) := by
  intro z
  have hn := (contDiffAt_norm (n := ∞) ℝ
    (norm_pos_iff.mp (radialAnnulus_norm_pos hr z))).contMDiffAt
  have hd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞
      (fun w : radialAnnulus c r ε => (‖(w : ℂ) - c‖ - r) / ε) z :=
    ((hn.comp z (contMDiff_subtypeVal.sub contMDiff_const).contMDiffAt).sub
      contMDiffAt_const).div_const ε
  have ha : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ Real.artanh ((‖(z : ℂ) - c‖ - r) / ε) :=
    (contDiffAt_artanh_of_mem (radialDepth_mem hε z)).contMDiffAt
  exact ha.comp (g := Real.artanh)
    (f := fun w : radialAnnulus c r ε => (‖(w : ℂ) - c‖ - r) / ε) z hd

private def radialAnnulusDiffeomorph (c : ℂ) {r ε : ℝ} (hε : 0 < ε) (hr : ε < r) :
    (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ), 𝓘(ℝ, ℂ)⟯ radialAnnulus c r ε where
  toFun p := ⟨radialPoint c r ε p, radialPoint_mem c hε hr p⟩
  invFun z := (radialDirection hr z, Real.artanh ((‖(z : ℂ) - c‖ - r) / ε))
  left_inv p := by
    have hnorm := radialPoint_norm c hε hr p
    have hne : r + ε * Real.tanh p.2 ≠ 0 := by linarith [(abs_lt.mp (radius_mem hε p.2)).1]
    apply Prod.ext
    · apply Circle.ext
      change ‖radialPoint c r ε p - c‖⁻¹ • (radialPoint c r ε p - c) = (p.1 : ℂ)
      rw [hnorm, radialPoint, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · change Real.artanh ((‖radialPoint c r ε p - c‖ - r) / ε) = p.2
      rw [hnorm, add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne', Real.artanh_tanh]
  right_inv z := by
    apply Subtype.ext
    change radialPoint c r ε (radialDirection hr z,
      Real.artanh ((‖(z : ℂ) - c‖ - r) / ε)) = (z : ℂ)
    simp only [radialPoint, Real.tanh_artanh (radialDepth_mem hε z)]
    have hadd : r + ε * ((‖(z : ℂ) - c‖ - r) / ε) = ‖(z : ℂ) - c‖ := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hε.ne']
      abel
    change c + (r + ε * ((‖(z : ℂ) - c‖ - r) / ε)) •
      (‖(z : ℂ) - c‖⁻¹ • ((z : ℂ) - c)) = (z : ℂ)
    rw [hadd, smul_smul, mul_inv_cancel₀ (radialAnnulus_norm_pos hr z).ne', one_smul]
    abel
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (radialAnnulus c r ε) _).mp (radialPoint_smooth c r ε)
  contMDiff_invFun := (radialDirection_smooth hr).prodMk (radialDepth_smooth hε hr)

private def capCoordinates (g : ℕ) (top : Bool) (z : planarInterior g) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ (Boundary g) ∞ :=
  (capInteriorDiffeomorph g top).toPartialDiffeomorph.liftOpens
    ⟨z⟩ ⟨(capInteriorDiffeomorph g top) z⟩

private theorem capCoordinates_source (g : ℕ) (top : Bool) (z : planarInterior g) :
    (capCoordinates g top z).source = planarInterior g := by
  rw [capCoordinates, PartialDiffeomorph.liftOpens_source]
  exact image_univ.trans Subtype.range_coe_subtype

private def capAnnulus {g : ℕ} (top : Bool) (c : ℂ) {r ε : ℝ}
    (hε : 0 < ε) (hr : ε < r) (hA : (radialAnnulus c r ε : Set ℂ) ⊆ planarInterior g) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (Circle × ℝ) (Boundary g) ∞ :=
  let z : radialAnnulus c r ε := ⟨radialPoint c r ε (1, 0), radialPoint_mem c hε hr (1, 0)⟩
  (radialAnnulusDiffeomorph c hε hr).toPartialDiffeomorph.trans
    ((PartialDiffeomorph.subtypeVal 𝓘(ℝ, ℂ) ∞ (radialAnnulus c r ε) ⟨z⟩).trans
      (capCoordinates g top (inclusion hA z)))

private theorem capAnnulus_source {g : ℕ} (top : Bool) (c : ℂ) {r ε : ℝ}
    (hε : 0 < ε) (hr : ε < r) (hA : (radialAnnulus c r ε : Set ℂ) ⊆ planarInterior g) :
    (capAnnulus top c hε hr hA).source = univ := by
  unfold capAnnulus
  rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source,
    PartialDiffeomorph.subtypeVal_source, capCoordinates_source]
  ext p
  exact ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, hA (radialPoint_mem c hε hr p)⟩⟩

private theorem capAnnulus_apply {g : ℕ} (top : Bool) (c : ℂ) {r ε : ℝ}
    (hε : 0 < ε) (hr : ε < r) (hA : (radialAnnulus c r ε : Set ℂ) ⊆ planarInterior g)
    (p : Circle × ℝ) :
    capAnnulus top c hε hr hA p =
      capInteriorGraph g top ⟨radialPoint c r ε p, hA (radialPoint_mem c hε hr p)⟩ := by
  simp only [capAnnulus, capCoordinates, PartialDiffeomorph.coe_trans, comp_apply,
    PartialDiffeomorph.coe_subtypeVal]
  exact PartialDiffeomorph.liftOpens_apply_coe _ _ _
    ⟨radialPoint c r ε p, hA (radialPoint_mem c hε hr p)⟩

private def drawingGapPlanarCuff {n : ℕ} (e : Pants.Edge n) : Circle → ℂ :=
  realDiameterCircle (separatedGapLeft (gapEdgePair e).1 (gapEdgePair e).2)
    (separatedGapRight (gapEdgePair e).1 (gapEdgePair e).2)

private def gapCuffCenter {n : ℕ} (e : Pants.Edge n) : ℂ :=
  (((separatedGapLeft (gapEdgePair e).1 (gapEdgePair e).2 +
    separatedGapRight (gapEdgePair e).1 (gapEdgePair e).2) / 2 : ℝ) : ℂ)

private def gapCuffRadius {n : ℕ} (e : Pants.Edge n) : ℝ :=
  (separatedGapRight (gapEdgePair e).1 (gapEdgePair e).2 -
    separatedGapLeft (gapEdgePair e).1 (gapEdgePair e).2) / 2

private theorem gapCuffRadius_pos {n : ℕ} (e : Pants.Edge n) : 0 < gapCuffRadius e :=
  half_pos (sub_pos.mpr (separatedGapLeft_lt_right (gapEdgePair_lt e)))

private theorem radialPoint_gap_zero {n : ℕ} (e : Pants.Edge n) (ε : ℝ) (u : Circle) :
    radialPoint (gapCuffCenter e) (gapCuffRadius e) ε (u, 0) = drawingGapPlanarCuff e u := by
  simp [radialPoint, drawingGapPlanarCuff, realDiameterCircle, gapCuffCenter, gapCuffRadius,
    Real.tanh_zero]

private theorem radialAnnulus_subset_thickening {n : ℕ} (e : Pants.Edge n) {ε : ℝ}
    (hε : 0 < ε) (hr : ε < gapCuffRadius e) :
    (radialAnnulus (gapCuffCenter e) (gapCuffRadius e) ε : Set ℂ) ⊆
      Metric.thickening ε (range (drawingGapPlanarCuff e)) := by
  intro z hz
  obtain ⟨p, hp⟩ := (radialAnnulusDiffeomorph (gapCuffCenter e) hε hr).surjective ⟨z, hz⟩
  have hpoint : radialPoint (gapCuffCenter e) (gapCuffRadius e) ε p = z :=
    congrArg Subtype.val hp
  refine Metric.mem_thickening_iff.mpr ⟨_, ⟨p.1, rfl⟩, ?_⟩
  rw [← hpoint, ← radialPoint_gap_zero e ε p.1, dist_eq_norm]
  simpa only [radialPoint, Real.tanh_zero, mul_zero, add_zero, add_sub_add_left_eq_sub,
    ← sub_smul, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs]
    using radius_mem hε p.2

private theorem exists_gapCuffWidth (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ e : Pants.Edge n, ε < gapCuffRadius e ∧
        Metric.thickening ε (range (drawingGapPlanarCuff e)) ⊆ planarInterior (Pants.genus n)) ∧
      (∀ e f : Pants.Edge n, e ≠ f → Pants.edgePage e = Pants.edgePage f →
        Disjoint (Metric.thickening ε (range (drawingGapPlanarCuff e)))
          (Metric.thickening ε (range (drawingGapPlanarCuff f)))) := by
  have hcompact (e : Pants.Edge n) : IsCompact (range (drawingGapPlanarCuff e)) :=
    isCompact_range (realDiameterCircle_smooth _ _).continuous
  have hcap (e : Pants.Edge n) : range (drawingGapPlanarCuff e) ⊆ planarInterior (Pants.genus n) :=
    range_subset_iff.mpr fun u =>
      gapDiameterCircle_planar_pos (gapEdgePair_lt e) (gapLeftShift_mem _) (gapRightShift_mem _) u
  have hwithin (e : Pants.Edge n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < gapCuffRadius e ∧
      Metric.thickening ε (range (drawingGapPlanarCuff e)) ⊆ planarInterior (Pants.genus n) := by
    obtain ⟨δ, hδ, hsub⟩ := (hcompact e).exists_thickening_subset_open
      (planarInterior (Pants.genus n)).isOpen (hcap e)
    filter_upwards [(eventually_lt_nhds (gapCuffRadius_pos e)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hr he
    exact ⟨hr, (Metric.thickening_mono he.le _).trans hsub⟩
  have hsep (e f : Pants.Edge n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      e ≠ f → Pants.edgePage e = Pants.edgePage f →
      Disjoint (Metric.thickening ε (range (drawingGapPlanarCuff e)))
        (Metric.thickening ε (range (drawingGapPlanarCuff f))) := by
    by_cases h : e ≠ f ∧ Pants.edgePage e = Pants.edgePage f
    · have hd := separatedGapDiameters_disjoint (gapEdgePair_lt e) (gapEdgePair_lt f)
        ((gapEdgePair_injective n).ne h.1) (gapEdgePairs_noninterleaving e f h.2)
      obtain ⟨δ, hδ, hd⟩ := hd.exists_thickenings (hcompact e) (hcompact f).isClosed
      filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε he
      exact fun _ _ => hd.mono (Metric.thickening_mono he.le _) (Metric.thickening_mono he.le _)
    · exact Eventually.of_forall fun _ hef hpage => (h ⟨hef, hpage⟩).elim
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hp.and ((eventually_all.mpr hwithin).and
    (eventually_all.mpr fun e => eventually_all.mpr (hsep e)))).exists

private def gapCuffWidth (n : ℕ) : ℝ := (exists_gapCuffWidth n).choose

private theorem gapCuffWidth_pos (n : ℕ) : 0 < gapCuffWidth n :=
  (exists_gapCuffWidth n).choose_spec.1

private theorem gapCuffWidth_lt {n : ℕ} (e : Pants.Edge n) : gapCuffWidth n < gapCuffRadius e :=
  ((exists_gapCuffWidth n).choose_spec.2.1 e).1

private theorem drawingGapAnnulus_subset_cap {n : ℕ} (e : Pants.Edge n) :
    (radialAnnulus (gapCuffCenter e) (gapCuffRadius e) (gapCuffWidth n) : Set ℂ) ⊆
      planarInterior (Pants.genus n) :=
  (radialAnnulus_subset_thickening e (gapCuffWidth_pos n) (gapCuffWidth_lt e)).trans
    ((exists_gapCuffWidth n).choose_spec.2.1 e).2

/-- The concentric smooth annulus about an original labelled gap cuff (X 1493–1496).
All edges of a given refinement use the same radial width. -/
def drawingGapCollar {n : ℕ} (e : Pants.Edge n) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (Circle × ℝ) (Boundary (Pants.genus n)) ∞ :=
  capAnnulus (Pants.edgePage e) (gapCuffCenter e) (gapCuffWidth_pos n)
    (gapCuffWidth_lt e) (drawingGapAnnulus_subset_cap e)

/-- The transverse coordinate of a gap annulus takes every real value (X 1493–1496). -/
@[simp] theorem drawingGapCollar_source {n : ℕ} (e : Pants.Edge n) :
    (drawingGapCollar e).source = univ :=
  capAnnulus_source _ _ _ _ _

/-- The zero section retains the actual parametrized cuff (X 1493–1496). -/
@[simp] theorem drawingGapCollar_zero {n : ℕ} (e : Pants.Edge n) (u : Circle) :
    drawingGapCollar e (u, 0) = drawingGapCuff e u := by
  rw [drawingGapCollar, capAnnulus_apply]
  apply congrArg (capInteriorGraph (Pants.genus n) (Pants.edgePage e))
  exact Subtype.ext (radialPoint_gap_zero e _ u)

private theorem drawingGapCollar_range {n : ℕ} (e : Pants.Edge n) :
    range (drawingGapCollar e) = (drawingGapCollar e).target := by
  change range (drawingGapCollar e).toOpenPartialHomeomorph =
    (drawingGapCollar e).toOpenPartialHomeomorph.target
  rw [← (drawingGapCollar e).toOpenPartialHomeomorph.image_source_eq_target,
    show (drawingGapCollar e).toOpenPartialHomeomorph.source = univ from drawingGapCollar_source e,
    image_univ]

private theorem drawingGapCollar_planar {n : ℕ} (e : Pants.Edge n) (p : Circle × ℝ) :
    ((drawingGapCollar e p).val.val.1) ∈
      radialAnnulus (gapCuffCenter e) (gapCuffRadius e) (gapCuffWidth n) := by
  rw [drawingGapCollar, capAnnulus_apply]
  exact radialPoint_mem _ (gapCuffWidth_pos n) (gapCuffWidth_lt e) p

private theorem drawingGapCollar_cap {n : ℕ} (e : Pants.Edge n) (p : Circle × ℝ) :
    drawingGapCollar e p ∈ range (capGraph (Pants.genus n) (Pants.edgePage e)) := by
  rw [drawingGapCollar, capAnnulus_apply]
  exact ⟨_, rfl⟩

/-- The entire smooth annuli are pairwise disjoint on the actual handlebody boundary
(X 1493–1496). -/
theorem drawingGapCollars_pairwise_disjoint (n : ℕ) :
    Pairwise fun e f : Pants.Edge n => Disjoint (drawingGapCollar e).target
      (drawingGapCollar f).target := by
  intro e f hef
  rw [← drawingGapCollar_range e, ← drawingGapCollar_range f]
  refine disjoint_left.mpr ?_
  rintro x ⟨p, rfl⟩ ⟨q, hq⟩
  by_cases hpage : Pants.edgePage e = Pants.edgePage f
  · have hd := (exists_gapCuffWidth n).choose_spec.2.2 e f hef hpage
    have hp := radialAnnulus_subset_thickening e (gapCuffWidth_pos n) (gapCuffWidth_lt e)
      (drawingGapCollar_planar e p)
    have hq' := radialAnnulus_subset_thickening f (gapCuffWidth_pos n) (gapCuffWidth_lt f)
      (drawingGapCollar_planar f q)
    rw [hq] at hq'
    exact disjoint_left.mp hd hp hq'
  · have hp := drawingGapCollar_cap e p
    have hq' := drawingGapCollar_cap f q
    rw [hq] at hq'
    cases he : Pants.edgePage e <;> cases hf : Pants.edgePage f <;> simp_all only [ne_eq]
    · exact disjoint_left.mp (capGraphs_disjoint _) hq' hp
    · exact disjoint_left.mp (capGraphs_disjoint _) hp hq'

end ExoticS4.KnotBar.PlanarHandlebody
