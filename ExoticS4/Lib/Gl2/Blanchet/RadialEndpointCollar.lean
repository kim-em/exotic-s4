module

public import ExoticS4.Lib.Gl2.Blanchet.EmbeddedBlueTangle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.EqLine

/-!
# Radial endpoint collars for embedded disk tangles

Disk foams have fixed side boundary in the thickened disk (BHPW
l.597–620; F l.1213–1219). Here a radial collar is a condition on the
entire embedded tangle in an annulus, including exclusion of other
components from that annulus. It is separate from the height collars.
-/

@[expose] public noncomputable section


namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

/-- Depth `r` on the inward radius through a boundary point
(BHPW l.597–620; F l.1213–1219). -/
def radialPoint (x : DiskPlane) (r : ℝ) : DiskPlane := (1 - r) • x

/-- The closed annulus of depth `ε` along the disk boundary
(BHPW l.597–620; F l.1213–1219). -/
def radialBand (ε : ℝ) : Set DiskPlane := {x | 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- The radial band of depth zero is the actual boundary circle
(BHPW l.597–600). -/
theorem radialBand_zero : radialBand 0 = Metric.sphere (0 : DiskPlane) 1 := by
  ext x
  simp only [radialBand, mem_ofPred_eq, sub_zero, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

namespace EmbeddedBlueTangle

variable {m n : ℕ} (W : EmbeddedBlueTangle m n)

/-- Labels and radial depths for all arc endpoints
(BHPW l.597–620; F l.1213–1219). -/
abbrev RadialSource (m : ℕ) (ε : ℝ) := (Fin m × Bool) × Icc (0 : ℝ) ε

/-- The actual radial intervals on every specified endpoint
(BHPW l.597–620; F l.1213–1219). -/
def radialParametrization (ε : ℝ) (z : RadialSource m ε) : DiskPlane :=
  radialPoint (W.endpoint z.1) z.2

/-- The distinct oriented arc ends have distinct positions, including
ends on the same arc (BHPW l.597–600). -/
theorem injective_endpoint : Injective W.endpoint := by
  intro ⟨i, b⟩ ⟨j, c⟩ h
  have hs := W.injective_parametrization (a₁ := .inl ⟨i, if b then 1 else 0⟩)
    (a₂ := .inl ⟨j, if c then 1 else 0⟩) h
  cases b <;> cases c <;> simp_all

/-- Radial depth is determined by the norm, without identifying distinct
endpoints (BHPW l.597–620; F l.1213–1219). -/
theorem norm_radialParametrization {ε : ℝ} (hε : ε < 1) (z : RadialSource m ε) :
    ‖W.radialParametrization ε z‖ = 1 - z.2 := by
  simp only [radialParametrization, radialPoint, norm_smul, Real.norm_eq_abs,
    W.norm_endpoint z.1.1 z.1.2, mul_one, abs_of_nonneg
      (sub_nonneg.mpr (z.2.property.2.trans hε.le))]

/-- All radial segments depend continuously on their depth and on the
finite endpoint labels (BHPW l.597–620; F l.1213–1219). -/
theorem continuous_radialParametrization (ε : ℝ) :
    Continuous (W.radialParametrization ε) := by
  exact (continuous_const.sub continuous_snd.subtypeVal).smul
    ((continuous_of_discreteTopology : Continuous W.endpoint).comp continuous_fst)

/-- Distinct radial depths and endpoint labels give distinct points
for every collar not reaching the centre (BHPW l.597–620). -/
theorem injective_radialParametrization {ε : ℝ} (hε : ε < 1) :
    Injective (W.radialParametrization ε) := by
  intro z w h
  have hd : (z.2 : ℝ) = w.2 := by
    simpa only [W.norm_radialParametrization hε, sub_right_inj] using congrArg norm h
  refine Prod.ext (W.injective_endpoint ?_) (Subtype.ext hd)
  exact (smul_right_injective _ (sub_pos.mpr (z.2.property.2.trans_lt hε)).ne')
    (by simpa only [radialParametrization, radialPoint, ← hd] using h)

/-- Every radial collar is a closed embedded union of intervals, without
intersections between different endpoints (BHPW l.597–620). -/
theorem isClosedEmbedding_radialParametrization {ε : ℝ} (hε : ε < 1) :
    IsClosedEmbedding (W.radialParametrization ε) :=
  (W.continuous_radialParametrization ε).isClosedEmbedding
    (W.injective_radialParametrization hε)

/-- The whole tangle in a positive annular collar is exactly the radial
intervals on its endpoints (BHPW l.597–620; F l.1213–1219). -/
def HasRadialEnds (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ W.carrier ∩ radialBand ε = range (W.radialParametrization ε)

/-- The arc parametrizations are radial near both ends. The factor two
normalizes the diameter parametrization on the unit interval. This is a
local boundary condition, not a claim of radiality of arbitrary arcs
(BHPW l.597–620; F l.1213–1219). -/
def RadialNearEnds (a : ℝ) : Prop :=
  ∀ (i : Fin m) (b : Bool) (t : unitInterval), (t : ℝ) ≤ a →
    W.arc i (if b then unitInterval.symm t else t) =
      radialPoint (W.endpoint (i, b)) (2 * (t : ℝ))

/-- The closed middle part of each arc, together with every circle
component (BHPW l.597–620; F l.1213–1219). -/
def radialCore (a : ℝ) : Set DiskPlane :=
  (⋃ i, W.arc i '' {t : unitInterval | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - a}) ∪
    ⋃ i, range (W.circles i)

/-- The part away from the parametrized arc ends is compact, including
all circle components (BHPW l.597–620). -/
theorem isCompact_radialCore (a : ℝ) : IsCompact (W.radialCore a) := by
  exact (isCompact_iUnion (fun i =>
    (((isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)).isCompact.image
        (W.arc i).isEmbedding.continuous))).union
    (isCompact_iUnion (fun i => isCompact_range (W.circles i).isEmbedding.continuous))

/-- The compact middle part stays strictly inside the disk, because
no arc endpoint belongs to it (BHPW l.597–620). -/
theorem norm_lt_one_of_mem_radialCore {a : ℝ} (ha : 0 < a) {x : DiskPlane}
    (hx : x ∈ W.radialCore a) : ‖x‖ < 1 := by
  rcases hx with hx | hx
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact W.arc_interior i t (ha.trans_le ht.1) (ht.2.trans_lt (sub_lt_self 1 ha))
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
    exact W.circle_interior i t

/-- A single radius strictly below one bounds all components away
from their arc ends (BHPW l.597–620). -/
theorem exists_radialCore_bound {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, c < 1 ∧ ∀ x ∈ W.radialCore a, ‖x‖ ≤ c := by
  by_cases h : (W.radialCore a).Nonempty
  · obtain ⟨x, hx, hmax⟩ := (W.isCompact_radialCore a).exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨‖x‖, W.norm_lt_one_of_mem_radialCore ha hx, hmax⟩
  · exact ⟨0, zero_lt_one, fun x hx => (h ⟨x, hx⟩).elim⟩

/-- Radial endpoint parametrizations provide every sufficiently short
radial segment inside the actual tangle (BHPW l.597–620). -/
theorem radialRange_subset_carrier {a ε : ℝ} (h : W.RadialNearEnds a)
    (hε : ε ≤ 2 * a) (hε1 : ε ≤ 1) :
    range (W.radialParametrization ε) ⊆ W.carrier := by
  rintro _ ⟨⟨⟨i, b⟩, r⟩, rfl⟩
  let t : unitInterval := ⟨(r : ℝ) / 2, by constructor <;> linarith [r.property.1, r.property.2]⟩
  have ht := h i b t (by dsimp [t]; linarith [r.property.2])
  simpa only [radialParametrization, t, show (2 : ℝ) * ((r : ℝ) / 2) = r by ring] using
    (ht ▸ W.arc_mem_carrier i (if b then unitInterval.symm t else t) :
      radialPoint (W.endpoint (i, b)) (2 * (t : ℝ)) ∈ W.carrier)

/-- The norm on a radial interval is one minus its depth
(BHPW l.597–620). -/
theorem norm_radialPoint_endpoint (i : Fin m) (b : Bool) {r : ℝ} (hr : r ≤ 1) :
    ‖radialPoint (W.endpoint (i, b)) r‖ = 1 - r := by
  simp only [radialPoint, norm_smul, Real.norm_eq_abs, W.norm_endpoint i b,
    mul_one, abs_of_nonneg (sub_nonneg.mpr hr)]

/-- A point on a radial arc end belongs to the prescribed collar
whenever its norm lies in the annular band (BHPW l.597–620). -/
theorem arcEnd_mem_radialRange {a ε : ℝ} (h : W.RadialNearEnds a) (ha : a ≤ 1 / 2)
    (i : Fin m) (b : Bool) (t : unitInterval) (ht : (t : ℝ) ≤ a)
    (hx : 1 - ε ≤ ‖W.arc i (if b then unitInterval.symm t else t)‖) :
    W.arc i (if b then unitInterval.symm t else t) ∈
      range (W.radialParametrization ε) := by
  have hn := W.norm_radialPoint_endpoint i b (r := 2 * (t : ℝ)) (by linarith)
  rw [h i b t ht, hn] at hx
  exact ⟨((i, b), ⟨2 * (t : ℝ), ⟨mul_nonneg (by norm_num) t.property.1, by linarith⟩⟩),
    (h i b t ht).symm⟩

/-- Every tangle point outside the compact middle parts is on one of
the specified radial arc ends (BHPW l.597–620). -/
theorem mem_radialRange_of_not_mem_core {a ε : ℝ} (h : W.RadialNearEnds a)
    (ha : a ≤ 1 / 2) {x : DiskPlane} (hx : x ∈ W.carrier)
    (hc : x ∉ W.radialCore a) (hn : 1 - ε ≤ ‖x‖) :
    x ∈ range (W.radialParametrization ε) := by
  obtain ⟨z | z, rfl⟩ := hx
  · by_cases ht : (z.2 : ℝ) ≤ a
    · exact W.arcEnd_mem_radialRange h ha z.1 false z.2 ht hn
    · have ht1 : (unitInterval.symm z.2 : ℝ) ≤ a := by
        by_contra! hh
        exact hc (Or.inl (mem_iUnion.mpr ⟨z.1, z.2,
          ⟨(not_le.mp ht).le, by change a < 1 - (z.2 : ℝ) at hh; linarith⟩, rfl⟩))
      simpa only [parametrization, Sum.elim_inl, Bool.true_eq, ↓reduceIte,
        unitInterval.symm_symm] using
        W.arcEnd_mem_radialRange h ha z.1 true (unitInterval.symm z.2) ht1
          (by simpa only [parametrization, Sum.elim_inl, Bool.true_eq, ↓reduceIte,
            unitInterval.symm_symm] using hn)
  · exact (hc (Or.inr (mem_iUnion.mpr ⟨z.1, mem_range_self z.2⟩))).elim

/-- A radial parametrization gives an exact geometric collar whenever
the middle parts lie strictly below its inner radius (BHPW l.597–620). -/
theorem hasRadialEnds_of_core_bound {a ε c : ℝ} (h : W.RadialNearEnds a)
    (ha : a ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (hεa : ε ≤ 2 * a)
    (hc : ∀ x ∈ W.radialCore a, ‖x‖ ≤ c) (hcε : c < 1 - ε) :
    W.HasRadialEnds ε := by
  refine ⟨hε0, hε1, Set.Subset.antisymm ?_ ?_⟩
  · exact fun x hx => W.mem_radialRange_of_not_mem_core h ha hx.1
      (fun hxc => (hcε.trans_le hx.2.1).not_ge (hc x hxc)) hx.2.1
  · rintro _ ⟨z, rfl⟩
    exact ⟨W.radialRange_subset_carrier h hεa hε1.le (mem_range_self z),
      by simp only [radialBand, mem_ofPred_eq, W.norm_radialParametrization hε1];
         constructor <;> linarith [z.2.property.1, z.2.property.2]⟩

/-- Radial parametrizations near the finitely many endpoints give a
positive uniform radial collar of the whole tangle. Compactness excludes
all remaining arc portions and all circle components (BHPW l.597–620;
F l.1213–1219). -/
theorem exists_hasRadialEnds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (h : W.RadialNearEnds a) : ∃ ε : ℝ, W.HasRadialEnds ε := by
  obtain ⟨c, hc1, hc⟩ := W.exists_radialCore_bound ha0
  refine ⟨min a ((1 - c) / 2), W.hasRadialEnds_of_core_bound h ha
    (lt_min ha0 (by linarith)) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (le_trans (min_le_left _ _) (by linarith)) hc ?_⟩
  linarith [min_le_right a ((1 - c) / 2)]

/-- Intersecting the radial intervals with a smaller annulus restricts
their depths, without changing their endpoint labels (BHPW l.597–620). -/
theorem radialRange_inter_band {δ ε : ℝ} (hε : ε < 1) (hδε : δ ≤ ε) :
    range (W.radialParametrization ε) ∩ radialBand δ =
      range (W.radialParametrization δ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    have hn : 1 - δ ≤ 1 - (z.2 : ℝ) := by
      simpa only [W.norm_radialParametrization hε] using hz.1
    exact ⟨(z.1, ⟨z.2, z.2.property.1, by linarith⟩), rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨(z.1, ⟨z.2, z.2.property.1, z.2.property.2.trans hδε⟩), rfl⟩,
      by simp only [radialBand, mem_ofPred_eq,
           W.norm_radialParametrization (hδε.trans_lt hε)];
         constructor <;> linarith [z.2.property.1, z.2.property.2]⟩

/-- A smaller positive collar retains the same exact radial boundary
condition. This permits a common collar width for finitely many fillings
(BHPW l.597–620). -/
theorem HasRadialEnds.mono {ε δ : ℝ} (h : W.HasRadialEnds ε)
    (hδ : 0 < δ) (hδε : δ ≤ ε) : W.HasRadialEnds δ := by
  refine ⟨hδ, hδε.trans_lt h.2.1, ?_⟩
  have hb : radialBand δ ⊆ radialBand ε := fun _ hx =>
    ⟨(sub_le_sub_left hδε 1).trans hx.1, hx.2⟩
  rw [← W.radialRange_inter_band h.2.1 hδε, ← h.2.2, inter_assoc, inter_eq_right.mpr hb]

/-- The radial subset depends only on the actual endpoint set, not on
the arc pairing or its labels (BHPW l.597–620). -/
theorem range_radialParametrization_eq_image (ε : ℝ) :
    range (W.radialParametrization ε) =
      (fun z : DiskPlane × ℝ => radialPoint z.1 z.2) ''
        (range W.endpoint ×ˢ Icc 0 ε) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, r⟩, rfl⟩
    exact ⟨(W.endpoint i, r), ⟨mem_range_self i, r.property⟩, rfl⟩
  · rintro _ ⟨⟨y, r⟩, ⟨⟨i, rfl⟩, hr⟩, rfl⟩
    exact ⟨(i, ⟨r, hr⟩), rfl⟩

/-- Two embedded tangles with the same endpoint set determine the same
radial intervals, irrespective of their arc pairing (BHPW l.597–620). -/
theorem radialRange_eq_of_endpoints {k l : ℕ} (V : EmbeddedBlueTangle k l)
    (h : range W.endpoint = range V.endpoint) (ε : ℝ) :
    range (W.radialParametrization ε) = range (V.radialParametrization ε) := by
  simp only [range_radialParametrization_eq_image, h]

/-- Radial intervals of depth zero consist of precisely the actual
arc endpoints (BHPW l.597–600). -/
theorem range_radialParametrization_zero :
    range (W.radialParametrization 0) = range W.endpoint := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, r⟩, rfl⟩
    have hr : (r : ℝ) = 0 := le_antisymm r.property.2 r.property.1
    exact ⟨i, by simp only [radialParametrization, radialPoint, hr, sub_zero, one_smul]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(i, ⟨0, le_rfl, le_rfl⟩), by simp only [radialParametrization,
      radialPoint, sub_zero, one_smul]⟩

/-- The radial collar meets the disk boundary at precisely its prescribed
endpoints (BHPW l.597–600). -/
theorem radialRange_inter_sphere {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    range (W.radialParametrization ε) ∩ Metric.sphere 0 1 = range W.endpoint := by
  rw [← radialBand_zero, W.radialRange_inter_band hε1 hε0,
    W.range_radialParametrization_zero]

/-- A radial endpoint line is smooth on the entire ambient real line
(BHPW l.597–620; F l.1213–1219). -/
theorem contDiff_radialEndpoint (i : Fin m) (b : Bool) :
    ContDiff ℝ ∞ (radialPoint (W.endpoint (i, b))) := by
  exact (contDiff_const.sub contDiff_id).smul contDiff_const

/-- The inward radial derivative is the negative unit endpoint vector,
including at depth zero (BHPW l.597–620; F l.1213–1219). -/
theorem hasDerivAt_radialEndpoint (i : Fin m) (b : Bool) (r : ℝ) :
    HasDerivAt (radialPoint (W.endpoint (i, b))) (-W.endpoint (i, b)) r := by
  change HasDerivAt (fun s : ℝ => (1 - s) • W.endpoint (i, b)) _ r
  simpa only [Pi.sub_apply, id_eq, zero_sub, neg_smul, one_smul] using
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).smul_const (W.endpoint (i, b))

/-- A radial endpoint vector is nonzero because it lies on the unit
circle (BHPW l.597–600). -/
theorem endpoint_ne_zero (i : Fin m) (b : Bool) : W.endpoint (i, b) ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [W.norm_endpoint i b]; exact one_ne_zero)

/-- Each radial collar interval extends to an actual smooth embedded
line; its compact interval is not merely a continuous radial map
(BHPW l.597–620; F l.1213–1219). -/
def radialLineEmbedding (i : Fin m) (b : Bool) :
    TauCeti.SmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, DiskPlane) ∞ ℝ DiskPlane :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (radialPoint (W.endpoint (i, b))) (by
    apply TauCeti.isSmoothEmbedding_of_eq_line (by norm_num)
      (W.contDiff_radialEndpoint i b)
      (fun s t h => sub_right_inj.mp (smul_left_injective ℝ (W.endpoint_ne_zero i b) h))
      (W.hasDerivAt_radialEndpoint i b) (fun _ => neg_ne_zero.mpr (W.endpoint_ne_zero i b))
      (p := W.endpoint (i, b)) (e := -W.endpoint (i, b))
      (neg_ne_zero.mpr (W.endpoint_ne_zero i b)) (R := 0)
    intro s _
    change (1 - s) • W.endpoint (i, b) = _
    rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg])

/-- The smooth extension agrees with the actual inward radial formula
at every depth (BHPW l.597–620). -/
@[simp] theorem radialLineEmbedding_apply (i : Fin m) (b : Bool) (r : ℝ) :
    W.radialLineEmbedding i b r = radialPoint (W.endpoint (i, b)) r := by
  simp only [radialLineEmbedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

end EmbeddedBlueTangle
end ExoticS4.Gl2.Blanchet
